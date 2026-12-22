module

public import PaperLib.Combinatorics.Ramsey.LinearRado
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal Rado Numbers, LCM Duality, and Unconditional Finiteness

This module develops the canonical definitions, least-common-multiple duality, unconditional
finiteness, threshold characterizations, and baseline bounds for reciprocal Rado numbers
$f_r(k)$ and 2-color weighted reciprocal Rado numbers $f(a_1, \dots, a_k)$ associated with the
unit-fraction equations $\sum_{i=1}^k 1 / x_i = 1 / y$ and $\sum_{i=1}^k a_i / x_i = 1 / y$,
proved under standard Lean axioms.

## Main declarations

- `Nat.IsWeightedRecipSol`, `Nat.IsUnitFractionSol`, `Nat.IsUnitFractionSol.lt`,
  `Nat.isUnitFractionSol_const`: positive-integer solutions to weighted and unweighted
  unit-fraction equations, strict denominator dominance, and uniform solutions.
- `Nat.HasMonoUnitFractionSol`, `Nat.IsRecipRadoRamsey`, `Nat.recipRado`,
  `Nat.HasMonoWeightedRecipSol`, `Nat.IsWeightedRecipRadoRamsey`, `Nat.weightedRecipRado₂`:
  monochromatic unit-fraction solutions, Ramsey threshold predicates, reciprocal Rado numbers
  $f_r(k)$ and $f(a_1, \dots, a_k)$, color-class avoidance criteria, and dilation forcing.
- `Nat.isWeightedRecipRadoRamsey_lcm_of_finset`, `Nat.isRecipRadoRamsey_lcm_of_finset`,
  `Nat.isWeightedRecipRadoRamsey_lcm_of_isWeightedLinearRadoRamsey`,
  `Nat.isRecipRadoRamsey_lcm_of_isLinearRadoRamsey`: Brown--Rödl least-common-multiple duality
  transporting monochromatic linear solutions on finite sets of positive integers to monochromatic
  reciprocal solutions on $\{1, \dots, \mathrm{lcm}(A)\}$.
- `Nat.exists_isRecipRadoRamsey`, `Nat.isLeast_recipRado`, `Nat.recipRado_le_iff`,
  `Nat.exists_isWeightedRecipRadoRamsey_two`, `Nat.one_le_weightedRecipRado₂`,
  `Nat.isLeast_weightedRecipRado₂`, `Nat.weightedRecipRado₂_le_iff`: unconditional finiteness and
  least-threshold equivalences for $f_r(k)$ ($1 \le k$) and $f(a_1, \dots, a_k)$ ($2 \le k$,
  $a_i \ge 1$).
- `Nat.recipRado_one`, `Nat.recipRado_mono_left`, `Nat.pow_le_recipRado`: exact 1-color evaluation
  $f_1(k) = k$, color-count monotonicity, and the geometric-shell baseline bound $k^r \le f_r(k)$
  for $1 \le r$ and $2 \le k$.

## Source correspondence

- T. C. Brown and V. Rödl, *Bull. Aust. Math. Soc.* 43 (1991), 387–392; H. Lefmann,
  *J. Combin. Theory Ser. A* 58 (1991), 35–53 (
   ).
- C. Gaiser, *Discrete Math.* 347 (2024), no. 11, 114156 (
 ).

## References

* Collier Gaiser, Mojtaba Ramezanpour, *A sharp lower bound for some reciprocal Rado numbers*,
  arXiv:2607.04373 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Nat

/-! ### 1. Weighted and Unweighted Unit-Fraction Equations -/

section Equations

/-- Positive-integer solution `(x, y)` to the weighted reciprocal equation
`∑ i : Fin k, a i / x i = 1 / y`. -/
def IsWeightedRecipSol {k : ℕ} (a x : Fin k → ℕ) (y : ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ 0 < y ∧ ∑ i : Fin k, (a i : ℚ) / (x i : ℚ) = 1 / (y : ℚ)

theorem isWeightedRecipSol_def {k : ℕ} (a x : Fin k → ℕ) (y : ℕ) :
    IsWeightedRecipSol a x y =
      ((∀ i, 0 < x i) ∧ 0 < y ∧ ∑ i : Fin k, (a i : ℚ) / (x i : ℚ) = 1 / (y : ℚ)) := by rfl

@[simp, grind =] theorem isWeightedRecipSol_iff {k : ℕ} {a x : Fin k → ℕ} {y : ℕ} :
    IsWeightedRecipSol a x y ↔
      (∀ i, 0 < x i) ∧ 0 < y ∧ ∑ i : Fin k, (a i : ℚ) / (x i : ℚ) = 1 / (y : ℚ) := by rfl

/-- Positivity of the `i`-th left-hand denominator in `Nat.IsWeightedRecipSol`. -/
theorem IsWeightedRecipSol.pos_left {k : ℕ} {a x : Fin k → ℕ} {y : ℕ}
    (h : IsWeightedRecipSol a x y) (i : Fin k) : 0 < x i := by exact h.1 i

/-- Positivity of the right-hand denominator in `Nat.IsWeightedRecipSol`. -/
theorem IsWeightedRecipSol.pos_right {k : ℕ} {a x : Fin k → ℕ} {y : ℕ}
    (h : IsWeightedRecipSol a x y) : 0 < y := by exact h.2.1

/-- Rational reciprocal identity underlying `Nat.IsWeightedRecipSol`. -/
theorem IsWeightedRecipSol.sum_eq {k : ℕ} {a x : Fin k → ℕ} {y : ℕ}
    (h : IsWeightedRecipSol a x y) : ∑ i : Fin k, (a i : ℚ) / (x i : ℚ) = 1 / (y : ℚ) := by
  exact h.2.2

/-- Real-valued characterization of `Nat.IsWeightedRecipSol`. -/
theorem isWeightedRecipSol_iff_real {k : ℕ} {a x : Fin k → ℕ} {y : ℕ} :
    IsWeightedRecipSol a x y ↔
      (∀ i, 0 < x i) ∧ 0 < y ∧ ∑ i : Fin k, (a i : ℝ) / (x i : ℝ) = 1 / (y : ℝ) := by
  rw [isWeightedRecipSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hlhs : ((∑ i : Fin k, (a i : ℚ) / (x i : ℚ) : ℚ) : ℝ) =
      ∑ i : Fin k, (a i : ℝ) / (x i : ℝ) := by
    change (Rat.castHom ℝ) _ = _
    rw [map_sum]; simp
  have hrhs : ((1 / (y : ℚ) : ℚ) : ℝ) = 1 / (y : ℝ) := by simp
  rw [← hlhs, ← hrhs, Rat.cast_inj]

/-- Variable-permutation invariance of `Nat.IsWeightedRecipSol`. -/
theorem isWeightedRecipSol_comp_equiv {k k' : ℕ} (σ : Fin k' ≃ Fin k) {a x : Fin k → ℕ}
    {y : ℕ} : IsWeightedRecipSol (a ∘ σ) (x ∘ σ) y ↔ IsWeightedRecipSol a x y := by
  simp only [isWeightedRecipSol_iff, Function.comp_apply]
  refine and_congr ⟨fun h j ↦ by simpa using h (σ.symm j), fun h i ↦ h (σ i)⟩
    (and_congr_right fun _ ↦ ?_)
  rw [Fintype.sum_equiv σ (fun i ↦ (a (σ i) : ℚ) / (x (σ i) : ℚ))
    (fun j ↦ (a j : ℚ) / (x j : ℚ)) (fun _ ↦ rfl)]

/-- Positive-integer solution `(x, y)` to the unit-fraction equation
`∑ i : Fin k, 1 / x i = 1 / y`. -/
def IsUnitFractionSol (k : ℕ) (x : Fin k → ℕ) (y : ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ 0 < y ∧ ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) = 1 / (y : ℚ)

theorem isUnitFractionSol_def (k : ℕ) (x : Fin k → ℕ) (y : ℕ) :
    IsUnitFractionSol k x y =
      ((∀ i, 0 < x i) ∧ 0 < y ∧ ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) = 1 / (y : ℚ)) := by rfl

@[simp, grind =] theorem isUnitFractionSol_iff {k : ℕ} {x : Fin k → ℕ} {y : ℕ} :
    IsUnitFractionSol k x y ↔
      (∀ i, 0 < x i) ∧ 0 < y ∧ ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) = 1 / (y : ℚ) := by rfl

/-- Unit-weight specialization linking `Nat.IsUnitFractionSol` and `Nat.IsWeightedRecipSol`. -/
theorem isUnitFractionSol_iff_weighted {k : ℕ} {x : Fin k → ℕ} {y : ℕ} :
    IsUnitFractionSol k x y ↔ IsWeightedRecipSol (fun _ ↦ 1) x y := by
  simp [isUnitFractionSol_iff, isWeightedRecipSol_iff]

/-- Positivity of the `i`-th left-hand denominator in `Nat.IsUnitFractionSol`. -/
theorem IsUnitFractionSol.pos_left {k : ℕ} {x : Fin k → ℕ} {y : ℕ}
    (h : IsUnitFractionSol k x y) (i : Fin k) : 0 < x i := by exact h.1 i

/-- Positivity of the right-hand denominator in `Nat.IsUnitFractionSol`. -/
theorem IsUnitFractionSol.pos_right {k : ℕ} {x : Fin k → ℕ} {y : ℕ}
    (h : IsUnitFractionSol k x y) : 0 < y := by exact h.2.1

/-- Rational unit-fraction identity underlying `Nat.IsUnitFractionSol`. -/
theorem IsUnitFractionSol.sum_eq {k : ℕ} {x : Fin k → ℕ} {y : ℕ}
    (h : IsUnitFractionSol k x y) : ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) = 1 / (y : ℚ) := by
  exact h.2.2

/-- Real-valued characterization of `Nat.IsUnitFractionSol`. -/
theorem isUnitFractionSol_iff_real {k : ℕ} {x : Fin k → ℕ} {y : ℕ} :
    IsUnitFractionSol k x y ↔
      (∀ i, 0 < x i) ∧ 0 < y ∧ ∑ i : Fin k, (1 : ℝ) / (x i : ℝ) = 1 / (y : ℝ) := by
  simpa using isWeightedRecipSol_iff_real (a := fun _ : Fin k ↦ 1) (x := x) (y := y)

/-- Every left-hand denominator strictly exceeds `y` whenever `2 ≤ k`. -/
theorem IsUnitFractionSol.lt {k : ℕ} {x : Fin k → ℕ} {y : ℕ} (hk : 2 ≤ k)
    (h : IsUnitFractionSol k x y) (i : Fin k) : y < x i := by
  let j : Fin k := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := fun hij ↦ by
    have hval : j.val = i.val := congrArg Fin.val hij
    by_cases hi0 : i.val = 0
    · simp [j, hi0] at hval
    · simp [j, hi0] at hval; omega
  have hjpos : (0 : ℚ) < (x j : ℚ) := Nat.cast_pos.mpr (h.pos_left j)
  have hterm_j : 0 < (1 : ℚ) / (x j : ℚ) := by positivity
  have hsum_le : (1 : ℚ) / (x i : ℚ) + (1 : ℚ) / (x j : ℚ) ≤
      ∑ m : Fin k, (1 : ℚ) / (x m : ℚ) := by
    have hp := (Finset.sum_pair (f := fun m : Fin k ↦ (1 : ℚ) / (x m : ℚ)) hji.symm).symm
    rw [hp]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
  have hlt_rat : (1 : ℚ) / (x i : ℚ) < 1 / (y : ℚ) := by rw [← h.sum_eq]; linarith
  have hxi_pos : (0 : ℚ) < (x i : ℚ) := Nat.cast_pos.mpr (h.pos_left i)
  have hy_pos : (0 : ℚ) < (y : ℚ) := Nat.cast_pos.mpr h.pos_right
  exact_mod_cast (one_div_lt_one_div hxi_pos hy_pos).mp hlt_rat

/-- The constant tuple `fun _ ↦ y * k` solves `∑ i : Fin k, 1 / x i = 1 / y` for `0 < y` and
`0 < k`. -/
theorem isUnitFractionSol_const {k y : ℕ} (hy : 0 < y) (hk : 0 < k) :
    IsUnitFractionSol k (fun _ ↦ y * k) y := by
  refine isUnitFractionSol_iff.mpr ⟨fun _ ↦ Nat.mul_pos hy hk, hy, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

end Equations

/-! ### 2. Monochromatic Solutions and Reciprocal Rado Numbers -/

section MonochromaticRecip

/-- Monochromatic solution to `1 / x₁ + ⋯ + 1 / x_k = 1 / y` under an `r`-coloring
`c : Finset.Icc 1 n → Fin r` of `{1, ..., n}`. -/
def HasMonoUnitFractionSol (r k n : ℕ) (c : Finset.Icc 1 n → Fin r) : Prop :=
  ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
    (∀ i, c (x i) = col) ∧ c y = col ∧
      ∑ i : Fin k, (1 : ℚ) / ((x i : ℕ) : ℚ) = 1 / ((y : ℕ) : ℚ)

theorem hasMonoUnitFractionSol_def (r k n : ℕ) (c : Finset.Icc 1 n → Fin r) :
    HasMonoUnitFractionSol r k n c =
      (∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (x i) = col) ∧ c y = col ∧
          ∑ i : Fin k, (1 : ℚ) / ((x i : ℕ) : ℚ) = 1 / ((y : ℕ) : ℚ)) := by rfl

@[simp, grind =] theorem hasMonoUnitFractionSol_iff {r k n : ℕ}
    {c : Finset.Icc 1 n → Fin r} :
    HasMonoUnitFractionSol r k n c ↔
      ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (x i) = col) ∧ c y = col ∧
          ∑ i : Fin k, (1 : ℚ) / ((x i : ℕ) : ℚ) = 1 / ((y : ℕ) : ℚ) := by rfl

/-- `(k + 1)`-tuple characterization of `Nat.HasMonoUnitFractionSol`. -/
theorem hasMonoUnitFractionSol_iff_fin_succ {r k n : ℕ} {c : Finset.Icc 1 n → Fin r} :
    HasMonoUnitFractionSol r k n c ↔
      ∃ (z : Fin (k + 1) → Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (z i) = col) ∧
          ∑ i : Fin k, (1 : ℚ) / ((z i.castSucc : ℕ) : ℚ) =
            1 / ((z (Fin.last k) : ℕ) : ℚ) := by
  rw [hasMonoUnitFractionSol_iff]
  exact ⟨fun ⟨x, y, col, hx, hy, hsum⟩ ↦ ⟨Fin.snoc x y, col,
    Fin.forall_fin_succ'.mpr ⟨by simpa using hx, by simpa using hy⟩, by simpa using hsum⟩,
   fun ⟨z, col, hz, hsum⟩ ↦ ⟨fun i ↦ z i.castSucc, z (Fin.last k), col,
    fun i ↦ hz i.castSucc, hz (Fin.last k), hsum⟩⟩

/-- Natural-number tuple characterization of `Nat.HasMonoUnitFractionSol`. -/
theorem hasMonoUnitFractionSol_iff_exists_nat {r k n : ℕ} {c : Finset.Icc 1 n → Fin r} :
    HasMonoUnitFractionSol r k n c ↔
      ∃ (x : Fin k → ℕ) (y : ℕ) (col : Fin r)
        (hx : ∀ i, x i ∈ Finset.Icc 1 n) (hy : y ∈ Finset.Icc 1 n),
        (∀ i, c ⟨x i, hx i⟩ = col) ∧ c ⟨y, hy⟩ = col ∧ IsUnitFractionSol k x y := by
  rw [hasMonoUnitFractionSol_iff]
  exact ⟨fun ⟨x, y, col, hx, hy, hsum⟩ ↦ ⟨fun i ↦ (x i : ℕ), (y : ℕ), col,
    fun i ↦ (x i).property, y.property, fun i ↦ by simpa using hx i, by simpa using hy,
    isUnitFractionSol_iff.mpr
      ⟨fun i ↦ (Finset.mem_Icc.mp (x i).property).1, (Finset.mem_Icc.mp y.property).1, hsum⟩⟩,
   fun ⟨x, y, col, hx, hy, hcx, hcy, hsol⟩ ↦
    ⟨fun i ↦ ⟨x i, hx i⟩, ⟨y, hy⟩, col, hcx, hcy, hsol.sum_eq⟩⟩

/-- Palette-equivalence invariance of `Nat.HasMonoUnitFractionSol`. -/
theorem hasMonoUnitFractionSol_comp_equiv {r r' k n : ℕ} (e : Fin r ≃ Fin r')
    {c : Finset.Icc 1 n → Fin r} :
    HasMonoUnitFractionSol r' k n (e ∘ c) ↔ HasMonoUnitFractionSol r k n c := by
  simp only [hasMonoUnitFractionSol_iff]
  exact ⟨fun ⟨x, y, col', hx, hy, hsum⟩ ↦ ⟨x, y, e.symm col',
    fun i ↦ e.injective (by simpa using hx i), e.injective (by simpa using hy), hsum⟩,
   fun ⟨x, y, col, hx, hy, hsum⟩ ↦ ⟨x, y, e col,
    fun i ↦ congrArg e (hx i), congrArg e hy, hsum⟩⟩

/-- Swapping the two colors preserves `Nat.HasMonoUnitFractionSol 2`. -/
theorem hasMonoUnitFractionSol_swap_iff {k n : ℕ} {c : Finset.Icc 1 n → Fin 2} :
    HasMonoUnitFractionSol 2 k n (Equiv.swap (0 : Fin 2) 1 ∘ c) ↔
      HasMonoUnitFractionSol 2 k n c := by
  exact hasMonoUnitFractionSol_comp_equiv (Equiv.swap (0 : Fin 2) 1)

/-- Color-class avoidance criterion for `Nat.HasMonoUnitFractionSol`. -/
theorem not_hasMonoUnitFractionSol_of_color_classes {r k n : ℕ} {c : Finset.Icc 1 n → Fin r}
    (A : Fin r → Set ℕ) (hmem : ∀ z : Finset.Icc 1 n, (z : ℕ) ∈ A (c z))
    (havoid : ∀ (col : Fin r) (x : Fin k → ℕ) (y : ℕ),
      (∀ i, x i ∈ A col) → y ∈ A col → ¬ IsUnitFractionSol k x y) :
    ¬ HasMonoUnitFractionSol r k n c := by
  rw [hasMonoUnitFractionSol_iff_exists_nat]
  rintro ⟨x, y, col, hx, hy, hcx, hcy, hsol⟩
  exact havoid col x y (fun i ↦ hcx i ▸ hmem ⟨x i, hx i⟩) (hcy ▸ hmem ⟨y, hy⟩) hsol

/-- Under any avoiding coloring, `a` and `a * k` have distinct colors whenever `1 ≤ k` and both
belong to `{1, ..., n}`. -/
theorem HasMonoUnitFractionSol.color_mul_ne {r k n a : ℕ} {c : Finset.Icc 1 n → Fin r}
    (hno : ¬ HasMonoUnitFractionSol r k n c) (hk : 1 ≤ k)
    (ha : a ∈ Finset.Icc 1 n) (hak : a * k ∈ Finset.Icc 1 n) :
    c ⟨a * k, hak⟩ ≠ c ⟨a, ha⟩ := by
  intro heq; apply hno; rw [hasMonoUnitFractionSol_iff_exists_nat]
  exact ⟨fun _ ↦ a * k, a, c ⟨a, ha⟩, fun _ ↦ hak, ha, fun _ ↦ heq, rfl,
    isUnitFractionSol_const (Finset.mem_Icc.mp ha).1 hk⟩

/-- `n` is reciprocal-Rado Ramsey for `(r, k)` if `1 ≤ n` and every `r`-coloring of `{1, ..., n}`
has a monochromatic solution to `1 / x₁ + ⋯ + 1 / x_k = 1 / y`. -/
def IsRecipRadoRamsey (r k n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoUnitFractionSol r k n c

theorem isRecipRadoRamsey_def (r k n : ℕ) :
    IsRecipRadoRamsey r k n =
      (1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoUnitFractionSol r k n c) := by rfl

@[simp, grind =] theorem isRecipRadoRamsey_iff {r k n : ℕ} :
    IsRecipRadoRamsey r k n ↔
      1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoUnitFractionSol r k n c := by rfl

/-- Upward interval monotonicity of `Nat.IsRecipRadoRamsey`. -/
theorem IsRecipRadoRamsey.mono {r k m n : ℕ} (hmn : m ≤ n) (hm : IsRecipRadoRamsey r k m) :
    IsRecipRadoRamsey r k n := by
  refine ⟨le_trans hm.1 hmn, fun c ↦ ?_⟩
  obtain ⟨x, y, col, hx, hy, hsum⟩ :=
    hasMonoUnitFractionSol_iff.mp
      (hm.2 fun z ↦ c ⟨z.val, Finset.Icc_subset_Icc le_rfl hmn z.property⟩)
  exact hasMonoUnitFractionSol_iff.mpr
    ⟨fun i ↦ ⟨(x i).val, Finset.Icc_subset_Icc le_rfl hmn (x i).property⟩,
      ⟨y.val, Finset.Icc_subset_Icc le_rfl hmn y.property⟩, col, hx, hy, hsum⟩

/-- Ambient-coloring characterization of `Nat.IsRecipRadoRamsey` for `1 ≤ r`. -/
theorem isRecipRadoRamsey_iff_ambient {r k n : ℕ} (hr : 1 ≤ r) :
    IsRecipRadoRamsey r k n ↔
      1 ≤ n ∧ ∀ c : ℕ → Fin r,
        ∃ (x : Fin k → ℕ) (y : ℕ) (col : Fin r),
          (∀ i, x i ∈ Finset.Icc 1 n) ∧ y ∈ Finset.Icc 1 n ∧
            (∀ i, c (x i) = col) ∧ c y = col ∧ IsUnitFractionSol k x y := by
  refine ⟨fun ⟨hn, hram⟩ ↦ ⟨hn, fun c ↦ ?_⟩, fun ⟨hn, hram⟩ ↦ ⟨hn, fun c ↦ ?_⟩⟩
  · obtain ⟨x, y, col, hx, hy, hcx, hcy, hsol⟩ :=
      hasMonoUnitFractionSol_iff_exists_nat.mp (hram fun z ↦ c z.val)
    exact ⟨x, y, col, hx, hy, hcx, hcy, hsol⟩
  · classical
    let c' : ℕ → Fin r := fun m ↦ if hm : m ∈ Finset.Icc 1 n then c ⟨m, hm⟩ else ⟨0, hr⟩
    obtain ⟨x, y, col, hx, hy, hcx, hcy, hsol⟩ := hram c'
    rw [hasMonoUnitFractionSol_iff_exists_nat]
    refine ⟨x, y, col, hx, hy, fun i ↦ ?_, ?_, hsol⟩
    · have hcxi : c' (x i) = c ⟨x i, hx i⟩ := by simp only [c', hx i, ↓reduceDIte]
      exact hcxi ▸ hcx i
    · have hcyi : c' y = c ⟨y, hy⟩ := by simp only [c', hy, ↓reduceDIte]
      exact hcyi ▸ hcy

private def finEquivIccOnePalette (r : ℕ) : Fin r ≃ Finset.Icc 1 r where
  toFun i := ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun y := ⟨y.val - 1, by have := Finset.mem_Icc.mp y.property; omega⟩
  left_inv i := by ext; simp
  right_inv y := by ext; have := (Finset.mem_Icc.mp y.property).1; simp; omega

/-- Characterization of `Nat.IsRecipRadoRamsey` using colorings into `{1, ..., r}`. -/
theorem isRecipRadoRamsey_iff_iccOne_palette {r k n : ℕ} :
    IsRecipRadoRamsey r k n ↔
      1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Finset.Icc 1 r,
        ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Finset.Icc 1 r),
          (∀ i, c (x i) = col) ∧ c y = col ∧
            ∑ i : Fin k, (1 : ℚ) / ((x i : ℕ) : ℚ) = 1 / ((y : ℕ) : ℚ) := by
  let e := finEquivIccOnePalette r
  refine ⟨fun ⟨hn, hram⟩ ↦ ⟨hn, fun c ↦ ?_⟩, fun ⟨hn, hram⟩ ↦ ⟨hn, fun c ↦ ?_⟩⟩
  · obtain ⟨x, y, col, hx, hy, hsum⟩ := hasMonoUnitFractionSol_iff.mp (hram (e.symm ∘ c))
    exact ⟨x, y, e col, fun i ↦ e.symm.injective (by simpa using hx i),
      e.symm.injective (by simpa using hy), hsum⟩
  · obtain ⟨x, y, col, hx, hy, hsum⟩ := hram (e ∘ c)
    exact hasMonoUnitFractionSol_iff.mpr ⟨x, y, e.symm col,
      fun i ↦ e.injective (by simpa using hx i),
      e.injective (by simpa using hy), hsum⟩

/-- The $r$-color reciprocal Rado number `f_r(k)`, defined as the least `n ≥ 1` such that every
`r`-coloring of `{1, ..., n}` admits a monochromatic solution to `1 / x₁ + ⋯ + 1 / x_k = 1 / y`. -/
noncomputable def recipRado (r k : ℕ) : ℕ := sInf {n : ℕ | IsRecipRadoRamsey r k n}

theorem recipRado_def (r k : ℕ) : recipRado r k = sInf {n : ℕ | IsRecipRadoRamsey r k n} := by
  rfl

/-- Monochromatic solution to `∑ i : Fin k, a i / x i = 1 / y` under an `r`-coloring
`c : Finset.Icc 1 n → Fin r` of `{1, ..., n}`. -/
def HasMonoWeightedRecipSol (r : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ)
    (c : Finset.Icc 1 n → Fin r) : Prop :=
  ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
    (∀ i, c (x i) = col) ∧ c y = col ∧
      ∑ i : Fin k, (a i : ℚ) / ((x i : ℕ) : ℚ) = 1 / ((y : ℕ) : ℚ)

theorem hasMonoWeightedRecipSol_def (r : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ)
    (c : Finset.Icc 1 n → Fin r) :
    HasMonoWeightedRecipSol r a n c =
      (∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (x i) = col) ∧ c y = col ∧
          ∑ i : Fin k, (a i : ℚ) / ((x i : ℕ) : ℚ) = 1 / ((y : ℕ) : ℚ)) := by rfl

@[simp, grind =] theorem hasMonoWeightedRecipSol_iff {r k : ℕ} {a : Fin k → ℕ} {n : ℕ}
    {c : Finset.Icc 1 n → Fin r} :
    HasMonoWeightedRecipSol r a n c ↔
      ∃ (x : Fin k → Finset.Icc 1 n) (y : Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (x i) = col) ∧ c y = col ∧
          ∑ i : Fin k, (a i : ℚ) / ((x i : ℕ) : ℚ) = 1 / ((y : ℕ) : ℚ) := by rfl

/-- `(k + 1)`-tuple characterization of `Nat.HasMonoWeightedRecipSol`. -/
theorem hasMonoWeightedRecipSol_iff_fin_succ {r k : ℕ} {a : Fin k → ℕ} {n : ℕ}
    {c : Finset.Icc 1 n → Fin r} :
    HasMonoWeightedRecipSol r a n c ↔
      ∃ (z : Fin (k + 1) → Finset.Icc 1 n) (col : Fin r),
        (∀ i, c (z i) = col) ∧
          ∑ i : Fin k, (a i : ℚ) / ((z i.castSucc : ℕ) : ℚ) =
            1 / ((z (Fin.last k) : ℕ) : ℚ) := by
  rw [hasMonoWeightedRecipSol_iff]
  exact ⟨fun ⟨x, y, col, hx, hy, hsum⟩ ↦ ⟨Fin.snoc x y, col,
    Fin.forall_fin_succ'.mpr ⟨by simpa using hx, by simpa using hy⟩, by simpa using hsum⟩,
   fun ⟨z, col, hz, hsum⟩ ↦ ⟨fun i ↦ z i.castSucc, z (Fin.last k), col,
    fun i ↦ hz i.castSucc, hz (Fin.last k), hsum⟩⟩

/-- Natural-number tuple characterization of `Nat.HasMonoWeightedRecipSol`. -/
theorem hasMonoWeightedRecipSol_iff_exists_nat {r k : ℕ} {a : Fin k → ℕ} {n : ℕ}
    {c : Finset.Icc 1 n → Fin r} :
    HasMonoWeightedRecipSol r a n c ↔
      ∃ (x : Fin k → ℕ) (y : ℕ) (col : Fin r)
        (hx : ∀ i, x i ∈ Finset.Icc 1 n) (hy : y ∈ Finset.Icc 1 n),
        (∀ i, c ⟨x i, hx i⟩ = col) ∧ c ⟨y, hy⟩ = col ∧ IsWeightedRecipSol a x y := by
  rw [hasMonoWeightedRecipSol_iff]
  exact ⟨fun ⟨x, y, col, hx, hy, hsum⟩ ↦ ⟨fun i ↦ (x i : ℕ), (y : ℕ), col,
    fun i ↦ (x i).property, y.property, fun i ↦ by simpa using hx i, by simpa using hy,
    isWeightedRecipSol_iff.mpr
      ⟨fun i ↦ (Finset.mem_Icc.mp (x i).property).1, (Finset.mem_Icc.mp y.property).1, hsum⟩⟩,
   fun ⟨x, y, col, hx, hy, hcx, hcy, hsol⟩ ↦
    ⟨fun i ↦ ⟨x i, hx i⟩, ⟨y, hy⟩, col, hcx, hcy, hsol.sum_eq⟩⟩

/-- Color-class avoidance criterion for `Nat.HasMonoWeightedRecipSol`. -/
theorem not_hasMonoWeightedRecipSol_of_color_classes {r k : ℕ} {a : Fin k → ℕ} {n : ℕ}
    {c : Finset.Icc 1 n → Fin r} (A : Fin r → Set ℕ)
    (hmem : ∀ z : Finset.Icc 1 n, (z : ℕ) ∈ A (c z))
    (havoid : ∀ (col : Fin r) (x : Fin k → ℕ) (y : ℕ),
      (∀ i, x i ∈ A col) → y ∈ A col → ¬ IsWeightedRecipSol a x y) :
    ¬ HasMonoWeightedRecipSol r a n c := by
  rw [hasMonoWeightedRecipSol_iff_exists_nat]
  rintro ⟨x, y, col, hx, hy, hcx, hcy, hsol⟩
  exact havoid col x y (fun i ↦ hcx i ▸ hmem ⟨x i, hx i⟩) (hcy ▸ hmem ⟨y, hy⟩) hsol

theorem hasMonoWeightedRecipSol_ones_iff {r k n : ℕ} {c : Finset.Icc 1 n → Fin r} :
    HasMonoWeightedRecipSol r (fun _ : Fin k ↦ 1) n c ↔ HasMonoUnitFractionSol r k n c := by
  simp [hasMonoWeightedRecipSol_iff, hasMonoUnitFractionSol_iff]

/-- Variable-permutation invariance of `Nat.HasMonoWeightedRecipSol`. -/
theorem hasMonoWeightedRecipSol_comp_equiv {r k k' : ℕ} (σ : Fin k' ≃ Fin k)
    {a : Fin k → ℕ} {n : ℕ} {c : Finset.Icc 1 n → Fin r} :
    HasMonoWeightedRecipSol r (a ∘ σ) n c ↔ HasMonoWeightedRecipSol r a n c := by
  simp only [hasMonoWeightedRecipSol_iff]
  refine ⟨fun ⟨x, y, col, hx, hy, hsum⟩ ↦ ⟨x ∘ σ.symm, y, col, fun j ↦ hx _, hy, ?_⟩,
    fun ⟨x, y, col, hx, hy, hsum⟩ ↦ ⟨x ∘ σ, y, col, fun i ↦ hx _, hy, ?_⟩⟩
  · rw [← hsum]
    exact (Fintype.sum_equiv σ (fun i ↦ (a (σ i) : ℚ) / ((x i : ℕ) : ℚ))
      (fun j ↦ (a j : ℚ) / (((x ∘ σ.symm) j : ℕ) : ℚ)) fun i ↦ by simp).symm
  · rw [← hsum]
    exact Fintype.sum_equiv σ (fun i ↦ ((a ∘ σ) i : ℚ) / (((x ∘ σ) i : ℕ) : ℚ))
      (fun j ↦ (a j : ℚ) / ((x j : ℕ) : ℚ)) fun _ ↦ rfl

/-- `n` is weighted reciprocal-Rado Ramsey for `(r, a)` if `1 ≤ n` and every `r`-coloring of
`{1, ..., n}` admits a monochromatic solution to `∑ i : Fin k, a i / x i = 1 / y`. -/
def IsWeightedRecipRadoRamsey (r : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoWeightedRecipSol r a n c

theorem isWeightedRecipRadoRamsey_def (r : ℕ) {k : ℕ} (a : Fin k → ℕ) (n : ℕ) :
    IsWeightedRecipRadoRamsey r a n =
      (1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoWeightedRecipSol r a n c) := by rfl

@[simp, grind =] theorem isWeightedRecipRadoRamsey_iff {r k : ℕ} {a : Fin k → ℕ} {n : ℕ} :
    IsWeightedRecipRadoRamsey r a n ↔
      1 ≤ n ∧ ∀ c : Finset.Icc 1 n → Fin r, HasMonoWeightedRecipSol r a n c := by rfl

/-- Upward interval monotonicity of `Nat.IsWeightedRecipRadoRamsey`. -/
theorem IsWeightedRecipRadoRamsey.mono {r k m n : ℕ} {a : Fin k → ℕ} (hmn : m ≤ n)
    (hm : IsWeightedRecipRadoRamsey r a m) : IsWeightedRecipRadoRamsey r a n := by
  refine ⟨le_trans hm.1 hmn, fun c ↦ ?_⟩
  obtain ⟨x, y, col, hx, hy, hsum⟩ :=
    hasMonoWeightedRecipSol_iff.mp
      (hm.2 fun z ↦ c ⟨z.val, Finset.Icc_subset_Icc le_rfl hmn z.property⟩)
  exact hasMonoWeightedRecipSol_iff.mpr
    ⟨fun i ↦ ⟨(x i).val, Finset.Icc_subset_Icc le_rfl hmn (x i).property⟩,
      ⟨y.val, Finset.Icc_subset_Icc le_rfl hmn y.property⟩, col, hx, hy, hsum⟩

theorem isWeightedRecipRadoRamsey_ones_iff {r k n : ℕ} :
    IsWeightedRecipRadoRamsey r (fun _ : Fin k ↦ 1) n ↔ IsRecipRadoRamsey r k n := by
  simp [isWeightedRecipRadoRamsey_iff, isRecipRadoRamsey_iff]

/-- The 2-color weighted reciprocal Rado number `f(a₁, ..., a_k)`, defined as the least `n ≥ 1`
such that every 2-coloring of `{1, ..., n}` admits a monochromatic solution to
`∑ i : Fin k, a i / x i = 1 / y`. -/
noncomputable def weightedRecipRado₂ {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  sInf {n : ℕ | IsWeightedRecipRadoRamsey 2 a n}

theorem weightedRecipRado₂_def {k : ℕ} (a : Fin k → ℕ) :
    weightedRecipRado₂ a = sInf {n : ℕ | IsWeightedRecipRadoRamsey 2 a n} := by rfl

@[simp] theorem weightedRecipRado₂_ones {k : ℕ} :
    weightedRecipRado₂ (fun _ : Fin k ↦ 1) = recipRado 2 k := by
  simp [weightedRecipRado₂_def, recipRado_def]

/-- Variable-permutation invariance of `Nat.weightedRecipRado₂`. -/
theorem weightedRecipRado₂_comp_equiv {k k' : ℕ} (σ : Fin k' ≃ Fin k) (a : Fin k → ℕ) :
    weightedRecipRado₂ (a ∘ σ) = weightedRecipRado₂ a := by
  have hset : {n : ℕ | IsWeightedRecipRadoRamsey 2 (a ∘ σ) n} =
      {n : ℕ | IsWeightedRecipRadoRamsey 2 a n} := by
    ext n; simp only [Set.mem_ofPred_eq, isWeightedRecipRadoRamsey_iff,
      hasMonoWeightedRecipSol_comp_equiv σ]
  rw [weightedRecipRado₂_def, weightedRecipRado₂_def, hset]

end MonochromaticRecip

/-! ### 3. Brown–Rödl LCM Duality and Unconditional Finiteness -/

section DualityAndFiniteness

/-- Least-common-multiple duality (weighted): if every `r`-coloring of a nonempty finite set `A`
of positive integers admits a monochromatic solution to `∑ i : Fin k, a i * x i = y`, then
`A.lcm id` is weighted reciprocal-Rado Ramsey for `(r, a)`. -/
theorem isWeightedRecipRadoRamsey_lcm_of_finset {r k : ℕ} {a : Fin k → ℕ} {A : Finset ℕ}
    (hAne : A.Nonempty) (hApos : ∀ m ∈ A, 1 ≤ m)
    (hA : ∀ cA : A → Fin r, ∃ (x : Fin k → A) (y : A) (col : Fin r),
      (∀ i, cA (x i) = col) ∧ cA y = col ∧ ∑ i : Fin k, a i * (x i : ℕ) = (y : ℕ)) :
    IsWeightedRecipRadoRamsey r a (A.lcm id) := by
  let L : ℕ := A.lcm id
  have hL_ne : L ≠ 0 := by
    intro h0; obtain ⟨m, hmA, hm0⟩ := Finset.lcm_eq_zero_iff.mp h0
    exact (Nat.pos_iff_ne_zero.mp (hApos m hmA)) hm0
  obtain ⟨m₀, hm₀⟩ := hAne
  have hL_pos : 1 ≤ L :=
    le_trans (hApos m₀ hm₀) (Nat.le_of_dvd (Nat.pos_of_ne_zero hL_ne) (Finset.dvd_lcm hm₀))
  have hdiv_mem : ∀ m : A, L / m.val ∈ Finset.Icc 1 L := fun m ↦ by
    have hmul : L / m.val * m.val = L := Nat.div_mul_cancel (Finset.dvd_lcm m.property)
    have hpos : 1 ≤ L / m.val := by
      rcases Nat.eq_zero_or_pos (L / m.val) with h0 | hpos
      · rw [h0, zero_mul] at hmul; exact absurd hmul.symm hL_ne
      · exact hpos
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_self L m.val⟩
  refine isWeightedRecipRadoRamsey_iff.mpr ⟨hL_pos, fun c ↦ hasMonoWeightedRecipSol_iff.mpr ?_⟩
  obtain ⟨x, y, col, hx, hy, hsum⟩ := hA fun m ↦ c ⟨L / m.val, hdiv_mem m⟩
  refine ⟨fun i ↦ ⟨L / (x i).val, hdiv_mem (x i)⟩, ⟨L / y.val, hdiv_mem y⟩, col, hx, hy, ?_⟩
  have hL_q : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_ne
  have hterm : ∀ m : A, (1 : ℚ) / ((L / m.val : ℕ) : ℚ) = (m.val : ℚ) / (L : ℚ) := fun m ↦ by
    have hm_ne : (m.val : ℚ) ≠ 0 := (Nat.cast_pos.mpr (hApos m.val m.property)).ne'
    have hmul_q : ((L / m.val : ℕ) : ℚ) * (m.val : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_lcm m.property)
    have hdiv_ne : ((L / m.val : ℕ) : ℚ) ≠ 0 :=
      (Nat.cast_pos.mpr (Finset.mem_Icc.mp (hdiv_mem m)).1).ne'
    field_simp; linarith
  have hLterm : ∀ i : Fin k, (a i : ℚ) / ((L / (x i).val : ℕ) : ℚ) =
      ((a i * (x i).val : ℕ) : ℚ) * (L : ℚ)⁻¹ := fun i ↦ by
    rw [div_eq_mul_one_div, hterm (x i), Nat.cast_mul]; ring
  calc
    ∑ i : Fin k, (a i : ℚ) / ((L / (x i).val : ℕ) : ℚ)
        = ∑ i : Fin k, ((a i * (x i).val : ℕ) : ℚ) * (L : ℚ)⁻¹ :=
            Finset.sum_congr rfl fun i _ ↦ hLterm i
    _ = (∑ i : Fin k, ((a i * (x i).val : ℕ) : ℚ)) * (L : ℚ)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = ((∑ i : Fin k, a i * (x i).val : ℕ) : ℚ) / (L : ℚ) := by push_cast; rw [div_eq_mul_inv]
    _ = (y.val : ℚ) / (L : ℚ) := by rw [hsum]
    _ = 1 / ((L / y.val : ℕ) : ℚ) := (hterm y).symm

/-- Least-common-multiple duality (unit coefficients): if every `r`-coloring of a nonempty finite
set `A` of positive integers admits a monochromatic solution to `x₁ + ⋯ + x_k = y`, then
`A.lcm id` is reciprocal-Rado Ramsey for `(r, k)`. -/
theorem isRecipRadoRamsey_lcm_of_finset {r k : ℕ} {A : Finset ℕ}
    (hAne : A.Nonempty) (hApos : ∀ m ∈ A, 1 ≤ m)
    (hA : ∀ cA : A → Fin r, ∃ (x : Fin k → A) (y : A) (col : Fin r),
      (∀ i, cA (x i) = col) ∧ cA y = col ∧ ∑ i : Fin k, (x i : ℕ) = (y : ℕ)) :
    IsRecipRadoRamsey r k (A.lcm id) := by
  rw [← isWeightedRecipRadoRamsey_ones_iff]
  exact isWeightedRecipRadoRamsey_lcm_of_finset hAne hApos fun cA ↦
    let ⟨x, y, col, hx, hy, hsum⟩ := hA cA; ⟨x, y, col, hx, hy, by simpa using hsum⟩

/-- Least-common-multiple duality from `Nat.IsWeightedLinearRadoRamsey` on `{1, ..., m}`. -/
theorem isWeightedRecipRadoRamsey_lcm_of_isWeightedLinearRadoRamsey {r k m : ℕ} {a : Fin k → ℕ}
    (hm : IsWeightedLinearRadoRamsey r a m) :
    IsWeightedRecipRadoRamsey r a ((Finset.Icc 1 m).lcm id) := by
  exact isWeightedRecipRadoRamsey_lcm_of_finset
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (isWeightedLinearRadoRamsey_iff.mp hm).1⟩⟩
    (fun _ hz ↦ (Finset.mem_Icc.mp hz).1)
    fun cA ↦ hasMonoWeightedLinearSol_iff.mp ((isWeightedLinearRadoRamsey_iff.mp hm).2 cA)

/-- Least-common-multiple duality from `Nat.IsLinearRadoRamsey` on `{1, ..., m}`. -/
theorem isRecipRadoRamsey_lcm_of_isLinearRadoRamsey {r k m : ℕ} (hm : IsLinearRadoRamsey r k m) :
    IsRecipRadoRamsey r k ((Finset.Icc 1 m).lcm id) := by
  exact isWeightedRecipRadoRamsey_ones_iff.mp
    (isWeightedRecipRadoRamsey_lcm_of_isWeightedLinearRadoRamsey
      (isWeightedLinearRadoRamsey_ones_iff.mpr hm))

/-- Unconditional finiteness of reciprocal Rado numbers `f_r(k)` for `1 ≤ k`. -/
theorem exists_isRecipRadoRamsey {r k : ℕ} (hk : 1 ≤ k) : ∃ n, IsRecipRadoRamsey r k n := by
  obtain ⟨_, hm⟩ := exists_isLinearRadoRamsey (r := r) hk
  exact ⟨_, isRecipRadoRamsey_lcm_of_isLinearRadoRamsey hm⟩

/-- The threshold `Nat.recipRado r k` satisfies `Nat.IsRecipRadoRamsey r k` whenever `1 ≤ k`. -/
theorem isRecipRadoRamsey_recipRado {r k : ℕ} (hk : 1 ≤ k) :
    IsRecipRadoRamsey r k (recipRado r k) := by
  exact Nat.sInf_mem (s := {n : ℕ | IsRecipRadoRamsey r k n}) (exists_isRecipRadoRamsey hk)

/-- Positivity `1 ≤ recipRado r k` for `1 ≤ k`. -/
theorem one_le_recipRado {r k : ℕ} (hk : 1 ≤ k) : 1 ≤ recipRado r k := by
  exact (isRecipRadoRamsey_recipRado hk).1

/-- `Nat.recipRado r k` is the least Ramsey threshold for `1 / x₁ + ⋯ + 1 / x_k = 1 / y` when
`1 ≤ k`. -/
theorem isLeast_recipRado {r k : ℕ} (hk : 1 ≤ k) :
    IsLeast {n : ℕ | IsRecipRadoRamsey r k n} (recipRado r k) := by
  exact ⟨isRecipRadoRamsey_recipRado hk, fun _ hn ↦ Nat.sInf_le hn⟩

@[simp, grind =] theorem recipRado_le_iff {r k n : ℕ} (hk : 1 ≤ k) :
    recipRado r k ≤ n ↔ IsRecipRadoRamsey r k n := by
  exact ⟨fun h ↦ (isRecipRadoRamsey_recipRado hk).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization `n < recipRado r k ↔ ¬ IsRecipRadoRamsey r k n` for
`1 ≤ k`. -/
theorem lt_recipRado_iff {r k n : ℕ} (hk : 1 ≤ k) :
    n < recipRado r k ↔ ¬ IsRecipRadoRamsey r k n := by
  rw [← not_le, recipRado_le_iff hk]

/-- Unconditional finiteness of `f(a₁, ..., a_k)` for `2 ≤ k` and positive integer weights
`∀ i, 1 ≤ a i`. -/
theorem exists_isWeightedRecipRadoRamsey_two {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i) : ∃ n, IsWeightedRecipRadoRamsey 2 a n := by
  obtain ⟨_, hm⟩ := exists_isWeightedLinearRadoRamsey_two hk a ha
  exact ⟨_, isWeightedRecipRadoRamsey_lcm_of_isWeightedLinearRadoRamsey hm⟩

/-- The threshold `Nat.weightedRecipRado₂ a` satisfies `Nat.IsWeightedRecipRadoRamsey 2 a`
whenever `2 ≤ k` and `∀ i, 1 ≤ a i`. -/
theorem isWeightedRecipRadoRamsey_weightedRecipRado₂ {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ i, 1 ≤ a i) : IsWeightedRecipRadoRamsey 2 a (weightedRecipRado₂ a) := by
  exact Nat.sInf_mem (s := {n : ℕ | IsWeightedRecipRadoRamsey 2 a n})
    (exists_isWeightedRecipRadoRamsey_two hk a ha)

/-- Positivity `1 ≤ weightedRecipRado₂ a` for `2 ≤ k` and positive integer weights. -/
theorem one_le_weightedRecipRado₂ {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) :
    1 ≤ weightedRecipRado₂ a := by
  exact (isWeightedRecipRadoRamsey_weightedRecipRado₂ hk ha).1

/-- `Nat.weightedRecipRado₂ a` is the least 2-color Ramsey threshold for
`∑ i : Fin k, a i / x i = 1 / y` when `2 ≤ k` and `∀ i, 1 ≤ a i`. -/
theorem isLeast_weightedRecipRado₂ {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i) :
    IsLeast {n : ℕ | IsWeightedRecipRadoRamsey 2 a n} (weightedRecipRado₂ a) := by
  exact ⟨isWeightedRecipRadoRamsey_weightedRecipRado₂ hk ha, fun _ hn ↦ Nat.sInf_le hn⟩

@[simp, grind =] theorem weightedRecipRado₂_le_iff {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ i, 1 ≤ a i) {n : ℕ} :
    weightedRecipRado₂ a ≤ n ↔ IsWeightedRecipRadoRamsey 2 a n := by
  exact ⟨fun h ↦ (isWeightedRecipRadoRamsey_weightedRecipRado₂ hk ha).mono h,
    fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization
`n < weightedRecipRado₂ a ↔ ¬ IsWeightedRecipRadoRamsey 2 a n` for `2 ≤ k` and positive
weights. -/
theorem lt_weightedRecipRado₂_iff {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 1 ≤ a i)
    {n : ℕ} : n < weightedRecipRado₂ a ↔ ¬ IsWeightedRecipRadoRamsey 2 a n := by
  rw [← not_le, weightedRecipRado₂_le_iff hk ha]

end DualityAndFiniteness

/-! ### 4. Exact 1-Color Value, Monotonicity, and Geometric-Shell Baseline Bound -/

section BasicBounds

/-- Exact 1-color reciprocal Rado number `f₁(k) = k` for `1 ≤ k`. -/
@[simp] theorem recipRado_one {k : ℕ} (hk : 1 ≤ k) : recipRado 1 k = k := by
  apply le_antisymm
  · rw [recipRado_le_iff hk, isRecipRadoRamsey_iff]
    refine ⟨hk, fun _ ↦ hasMonoUnitFractionSol_iff.mpr
      ⟨fun _ ↦ ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩,
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩, 0,
        fun _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩⟩
    simpa [div_eq_mul_inv] using (isUnitFractionSol_const (k := k) Nat.zero_lt_one hk).sum_eq
  · obtain ⟨x, y, _, _, _, hsum⟩ :=
      hasMonoUnitFractionSol_iff.mp ((isRecipRadoRamsey_recipRado (r := 1) hk).2 (fun _ ↦ 0))
    have hn_pos : (0 : ℚ) < (recipRado 1 k : ℚ) := Nat.cast_pos.mpr (one_le_recipRado hk)
    have hsum_ge : (k : ℚ) / (recipRado 1 k : ℚ) ≤ ∑ i : Fin k, (1 : ℚ) / ((x i : ℕ) : ℚ) := by
      have := Finset.sum_le_sum fun (i : Fin k) (_ : i ∈ Finset.univ) ↦
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (Finset.mem_Icc.mp (x i).property).1)
          ((Nat.cast_le (α := ℚ)).mpr (Finset.mem_Icc.mp (x i).property).2)
      simpa [div_eq_mul_inv] using this
    have hy1 : (1 : ℚ) ≤ ((y : ℕ) : ℚ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp y.property).1
    have hy_le : (1 : ℚ) / ((y : ℕ) : ℚ) ≤ 1 := div_le_one_of_le₀ hy1 (by positivity)
    have hk_le_q : (k : ℚ) ≤ (recipRado 1 k : ℚ) :=
      (div_le_one hn_pos).mp (le_trans hsum_ge (hsum ▸ hy_le))
    exact (Nat.cast_le (α := ℚ)).mp hk_le_q

/-- Color-count monotonicity `recipRado r k ≤ recipRado r' k` for `1 ≤ r ≤ r'` and `1 ≤ k`. -/
theorem recipRado_mono_left {r r' k : ℕ} (hr : 1 ≤ r) (hrr' : r ≤ r') (hk : 1 ≤ k) :
    recipRado r k ≤ recipRado r' k := by
  rw [recipRado_le_iff hk, isRecipRadoRamsey_iff_ambient hr]
  have hram' :=
    (isRecipRadoRamsey_iff_ambient (le_trans hr hrr')).mp (isRecipRadoRamsey_recipRado hk)
  refine ⟨hram'.1, fun c ↦ ?_⟩
  obtain ⟨x, y, col', hx, hy, hcx, hcy, hsol⟩ := hram'.2 (fun m ↦ Fin.castLE hrr' (c m))
  exact ⟨x, y, c y, hx, hy, fun i ↦ Fin.castLE_injective hrr' ((hcx i).trans hcy.symm), rfl, hsol⟩

private lemma exists_pow_shell {k r z : ℕ} (hz1 : 1 ≤ z) (hz : z < k ^ r) :
    ∃ i : ℕ, i < r ∧ k ^ i ≤ z ∧ z < k ^ (i + 1) := by
  induction r with
  | zero => simp at hz; omega
  | succ r ih =>
    by_cases hlt : z < k ^ r
    · obtain ⟨i, hir, hlo, hhi⟩ := ih hlt
      exact ⟨i, by omega, hlo, hhi⟩
    · exact ⟨r, Nat.lt_succ_self r, not_lt.mp hlt, hz⟩

/-- Geometric-shell baseline lower bound `k ^ r ≤ recipRado r k` for `1 ≤ r` and `2 ≤ k`, obtained
by coloring `{1, ..., k^r - 1}` into the `r` geometric shells `[k^i, k^(i+1) - 1]`. -/
theorem pow_le_recipRado {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    k ^ r ≤ recipRado r k := by
  have h2_le_kr : 2 ≤ k ^ r := le_trans hk (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hr) k)
  suffices hlt : k ^ r - 1 < recipRado r k by omega
  rw [lt_recipRado_iff (by omega), isRecipRadoRamsey_iff]
  push Not
  intro _
  classical
  let c : Finset.Icc 1 (k ^ r - 1) → Fin r := fun z ↦
    let hex : ∃ i, i < r ∧ k ^ i ≤ z.val ∧ z.val < k ^ (i + 1) :=
      exists_pow_shell (Finset.mem_Icc.mp z.property).1
        (by have := (Finset.mem_Icc.mp z.property).2; omega)
    ⟨Nat.find hex, (Nat.find_spec hex).1⟩
  refine ⟨c, not_hasMonoUnitFractionSol_of_color_classes
    (fun col ↦ {z : ℕ | k ^ col.val ≤ z ∧ z < k ^ (col.val + 1)})
    (fun z ↦ ?_) (fun col x y hx hy hsol ↦ ?_)⟩
  · have hex : ∃ i, i < r ∧ k ^ i ≤ z.val ∧ z.val < k ^ (i + 1) :=
      exists_pow_shell (Finset.mem_Icc.mp z.property).1
        (by have := (Finset.mem_Icc.mp z.property).2; omega)
    exact (Nat.find_spec hex).2
  · simp only [Set.mem_ofPred_eq] at hx hy
    have hterm : ∀ j : Fin k, (1 : ℚ) / ((k ^ (col.val + 1) : ℕ) : ℚ) < 1 / (x j : ℚ) := fun j ↦
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hsol.pos_left j)) (Nat.cast_lt.mpr (hx j).2)
    have hsum_gt : ∑ _j : Fin k, (1 : ℚ) / ((k ^ (col.val + 1) : ℕ) : ℚ) <
        ∑ j : Fin k, (1 : ℚ) / (x j : ℚ) :=
      Finset.sum_lt_sum (fun j _ ↦ (hterm j).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hterm _⟩
    have hconst : ∑ _j : Fin k, (1 : ℚ) / ((k ^ (col.val + 1) : ℕ) : ℚ) =
        1 / ((k ^ col.val : ℕ) : ℚ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ',
        Nat.cast_mul, Nat.cast_pow]
      have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hgt_y : (1 : ℚ) / ((k ^ col.val : ℕ) : ℚ) < 1 / (y : ℚ) := by
      rw [← hconst]; exact hsum_gt.trans_eq hsol.sum_eq
    have hy_lt : y < k ^ col.val := by
      have hq := (one_div_lt_one_div (by positivity : (0 : ℚ) < ((k ^ col.val : ℕ) : ℚ))
        (Nat.cast_pos.mpr hsol.pos_right)).mp hgt_y
      exact_mod_cast hq
    omega

end BasicBounds

end Nat
