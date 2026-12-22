module

public import PaperLib.NumberTheory.DiophantineApproximation.EgyptianGreedy.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Best Egyptian Underapproximations and Reciprocal-Product Bounds

This module develops finite-length best underapproximations by the infinite greedy Egyptian
fraction algorithm (`Real.egyptianGreedy`), establishing Nathanson's two-term bounding lemma
(Nathanson 2023) and the Ambro–Barcău–Muirhead reciprocal-product inequality (Soundararajan 2005;
Ambro and Barcău 2015; Nathanson 2023) together with a sharpness witness showing that
monotonicity of the dominating sequence cannot be omitted.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- Best and unique best $m$-term underapproximations:
  `Real.IsBestEgyptianUnderapprox`, `Real.IsUniqueBestEgyptianUnderapprox`,
  `Real.isBestEgyptianUnderapprox_iff`, `Real.isUniqueBestEgyptianUnderapprox_iff`,
  `Real.IsUniqueBestEgyptianUnderapprox.isBest`,
  `Real.IsUniqueBestEgyptianUnderapprox.eq_egyptianGreedy_of_monotone`,
  `Real.IsUniqueBestEgyptianUnderapprox.eq_of_sum_le`,
  `Real.isUniqueBestEgyptianUnderapprox_of_monotone`,
  `Real.isUniqueBestEgyptianUnderapprox_zero`, `Real.isUniqueBestEgyptianUnderapprox_one`,
  `Real.isBestEgyptianUnderapprox_one`.
- Nathanson's two-term greedy bounding lemmas:
  `Real.two_term_egyptian_bounds`, `Real.two_term_egyptianGreedy_bounds`.
- Ambro–Barcău–Muirhead reciprocal-product inequality and sharpness:
  `Real.sum_inv_lt_sum_inv_of_prod_le`, `Real.sum_inv_lt_sum_inv_of_prod_le_nat`,
  `Real.not_sum_inv_lt_of_not_monotone_fin_two`.

## References

* Hung Viet Chu, *A Threshold for the Best Two-term Underapproximation by Egyptian Fractions*,
  arXiv:2306.12564 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-! ### 1. Best and Unique Best $m$-Term Egyptian Underapproximations -/

/-- The `m`-term greedy Egyptian sum `∑ i : Fin m, 1 / egyptianGreedy θ i` is a **best `m`-term
underapproximation** of `θ` if it is strictly smaller than `θ` and maximizes `∑ i, 1 / x i` among
all tuples `x : Fin m → ℕ` of positive integers whose reciprocal sum is strictly less than `θ`. -/
def IsBestEgyptianUnderapprox (θ : ℝ) (m : ℕ) : Prop :=
  (∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ)) < θ ∧
    ∀ x : Fin m → ℕ, (∀ i, 0 < x i) →
      (∑ i : Fin m, 1 / (x i : ℝ)) < θ →
        ∑ i : Fin m, 1 / (x i : ℝ) ≤ ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ)

/-- Definitional characterization of `Real.IsBestEgyptianUnderapprox`. -/
@[simp, grind =]
theorem isBestEgyptianUnderapprox_iff (θ : ℝ) (m : ℕ) :
    IsBestEgyptianUnderapprox θ m ↔
      (∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ)) < θ ∧
        ∀ x : Fin m → ℕ, (∀ i, 0 < x i) →
          (∑ i : Fin m, 1 / (x i : ℝ)) < θ →
            ∑ i : Fin m, 1 / (x i : ℝ) ≤ ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) :=
  Iff.rfl

/-- The `m`-term greedy Egyptian sum is the **unique best `m`-term underapproximation** of `θ` if
it is a best `m`-term underapproximation and every nondecreasing positive tuple `x : Fin m → ℕ`
achieving equality `∑ i, 1 / x i = ∑ i, 1 / egyptianGreedy θ i` equals `egyptianGreedy θ` on
`Fin m`. -/
def IsUniqueBestEgyptianUnderapprox (θ : ℝ) (m : ℕ) : Prop :=
  IsBestEgyptianUnderapprox θ m ∧
    ∀ x : Fin m → ℕ, (∀ i, 0 < x i) → Monotone x →
      (∑ i : Fin m, 1 / (x i : ℝ)) = ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) →
        x = fun i : Fin m ↦ egyptianGreedy θ i

/-- Definitional characterization of `Real.IsUniqueBestEgyptianUnderapprox`. -/
@[simp, grind =]
theorem isUniqueBestEgyptianUnderapprox_iff (θ : ℝ) (m : ℕ) :
    IsUniqueBestEgyptianUnderapprox θ m ↔
      IsBestEgyptianUnderapprox θ m ∧
        ∀ x : Fin m → ℕ, (∀ i, 0 < x i) → Monotone x →
          (∑ i : Fin m, 1 / (x i : ℝ)) = ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) →
            x = fun i : Fin m ↦ egyptianGreedy θ i :=
  Iff.rfl

/-- A unique best `m`-term underapproximation is in particular a best `m`-term
underapproximation. -/
theorem IsUniqueBestEgyptianUnderapprox.isBest {θ : ℝ} {m : ℕ}
    (h : IsUniqueBestEgyptianUnderapprox θ m) : IsBestEgyptianUnderapprox θ m :=
  h.1

/-- If `θ` admits a unique best `m`-term underapproximation and `x : Fin m → ℕ` is a positive
nondecreasing tuple with `∑ i, 1 / egyptianGreedy θ i ≤ ∑ i, 1 / x i < θ`, then `x` agrees with
`egyptianGreedy θ` on `Fin m`. -/
theorem IsUniqueBestEgyptianUnderapprox.eq_egyptianGreedy_of_monotone {θ : ℝ} {m : ℕ}
    (h : IsUniqueBestEgyptianUnderapprox θ m) {x : Fin m → ℕ} (hx_pos : ∀ i, 0 < x i)
    (hx_mono : Monotone x) (hlt : (∑ i : Fin m, 1 / (x i : ℝ)) < θ)
    (hle : ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) ≤ ∑ i : Fin m, 1 / (x i : ℝ)) :
    x = fun i : Fin m ↦ egyptianGreedy θ i := by
  have hle' : ∑ i : Fin m, 1 / (x i : ℝ) ≤ ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) :=
    h.1.2 x hx_pos hlt
  exact h.2 x hx_pos hx_mono (hle'.antisymm hle)

/-- From an arbitrary positive tuple `x : Fin m → ℕ` satisfying
`∑ i, 1 / egyptianGreedy θ i ≤ ∑ i, 1 / x i < θ` under `IsUniqueBestEgyptianUnderapprox θ m`, a
permutation of `x` equals `egyptianGreedy θ`. -/
theorem IsUniqueBestEgyptianUnderapprox.eq_of_sum_le {θ : ℝ} {m : ℕ}
    (h : IsUniqueBestEgyptianUnderapprox θ m) {x : Fin m → ℕ} (hx_pos : ∀ i, 0 < x i)
    (hlt : (∑ i : Fin m, 1 / (x i : ℝ)) < θ)
    (hle : ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) ≤ ∑ i : Fin m, 1 / (x i : ℝ)) :
    ∃ σ : Equiv.Perm (Fin m), x ∘ σ = fun i : Fin m ↦ egyptianGreedy θ i := by
  let σ := Tuple.sort x
  refine ⟨σ, h.eq_egyptianGreedy_of_monotone (fun i ↦ hx_pos (σ i)) (Tuple.monotone_sort x) ?_ ?_⟩
  · simp only [Function.comp_apply]
    rwa [Equiv.sum_comp σ fun i ↦ 1 / (x i : ℝ)]
  · simp only [Function.comp_apply]
    rwa [Equiv.sum_comp σ fun i ↦ 1 / (x i : ℝ)]

/-- Constructor for `IsUniqueBestEgyptianUnderapprox θ m` on `θ ∈ (0, 1]` from the monotone
equality-implication condition on `Fin m → ℕ`. -/
theorem isUniqueBestEgyptianUnderapprox_of_monotone {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {m : ℕ}
    (hmain : ∀ x : Fin m → ℕ, (∀ i, 0 < x i) → Monotone x →
      ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) ≤ ∑ i : Fin m, 1 / (x i : ℝ) →
      (∑ i : Fin m, 1 / (x i : ℝ)) < θ → x = fun i : Fin m ↦ egyptianGreedy θ i) :
    IsUniqueBestEgyptianUnderapprox θ m := by
  have hg_lt : (∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ)) < θ := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ 1 / (egyptianGreedy θ n : ℝ))]
    exact sum_range_egyptianGreedy_lt h0 h1 m
  have hbest : IsBestEgyptianUnderapprox θ m := by
    refine ⟨hg_lt, fun x hx_pos hlt ↦ ?_⟩
    by_contra! hgt
    let σ := Tuple.sort x
    have hsort : x ∘ σ = fun i : Fin m ↦ egyptianGreedy θ i :=
      hmain (x ∘ σ) (fun i ↦ hx_pos (σ i)) (Tuple.monotone_sort x)
        (by
          simp only [Function.comp_apply]
          rw [Equiv.sum_comp σ fun i ↦ 1 / (x i : ℝ)]
          exact hgt.le)
        (by
          simp only [Function.comp_apply]
          rw [Equiv.sum_comp σ fun i ↦ 1 / (x i : ℝ)]
          exact hlt)
    have heq : ∑ i : Fin m, 1 / (x i : ℝ) = ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) := by
      calc ∑ i : Fin m, 1 / (x i : ℝ)
          = ∑ i : Fin m, 1 / ((x ∘ σ) i : ℝ) :=
            (Equiv.sum_comp σ fun i ↦ 1 / (x i : ℝ)).symm
        _ = ∑ i : Fin m, 1 / (egyptianGreedy θ i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [congrFun hsort i]
    linarith
  refine ⟨hbest, fun x hx_pos hx_mono heq ↦ ?_⟩
  have hx_lt : (∑ i : Fin m, 1 / (x i : ℝ)) < θ := by rwa [heq]
  exact hmain x hx_pos hx_mono heq.symm.le hx_lt

/-- For every `θ > 0`, the empty sum (`m = 0`) is the unique best `0`-term underapproximation of
`θ`. -/
theorem isUniqueBestEgyptianUnderapprox_zero {θ : ℝ} (h0 : 0 < θ) :
    IsUniqueBestEgyptianUnderapprox θ 0 := by
  refine ⟨⟨by simp [h0], fun x _ _ ↦ by simp⟩, fun x _ _ _ ↦ ?_⟩
  ext i
  exact Fin.elim0 i

/-- For every `θ > 0`, `1 / egyptianGreedy θ 0` is the unique best `1`-term underapproximation of
`θ`. -/
theorem isUniqueBestEgyptianUnderapprox_one {θ : ℝ} (h0 : 0 < θ) :
    IsUniqueBestEgyptianUnderapprox θ 1 := by
  have hg0 : 1 / (egyptianGreedy θ 0 : ℝ) < θ := by
    rw [egyptianGreedy_zero]
    exact one_div_egyptianGreedyStep_lt h0
  refine ⟨⟨by simpa using hg0, fun x hx_pos hlt ↦ ?_⟩, fun x hx_pos _ heq ↦ ?_⟩
  · simp only [Fin.sum_univ_one, Fin.val_zero] at hlt ⊢
    have hle : egyptianGreedy θ 0 ≤ x 0 := by
      rw [egyptianGreedy_zero, ← one_div_lt_iff_egyptianGreedyStep_le h0 (hx_pos 0)]
      exact hlt
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (egyptianGreedy_pos θ 0))
      (Nat.cast_le.mpr hle)
  · simp only [Fin.sum_univ_one, Fin.val_zero, one_div] at heq
    have hinj : x 0 = egyptianGreedy θ 0 := by
      exact_mod_cast inv_injective heq
    ext i
    rw [Fin.eq_zero i]
    exact hinj

/-- For every `θ > 0`, `1 / egyptianGreedy θ 0` is a best `1`-term underapproximation of `θ`. -/
theorem isBestEgyptianUnderapprox_one {θ : ℝ} (h0 : 0 < θ) : IsBestEgyptianUnderapprox θ 1 :=
  (isUniqueBestEgyptianUnderapprox_one h0).isBest

/-! ### 2. Nathanson's Two-Term Bounding Lemma -/

/-- Nathanson's two-term bounding lemma: if `2 ≤ a₁`, `a₁ * (a₁ - 1) + 1 ≤ a₂`, `2 ≤ x₁ ≤ x₂`,
`(x₁, x₂) ≠ (a₁, a₂)`, and `1 / a₁ + 1 / a₂ ≤ 1 / x₁ + 1 / x₂ < 1 / a₁ + 1 / (a₂ - 1)`, then
`a₁ + 1 ≤ x₁ ≤ 2 * a₁ - 1 ≤ x₂`, `x₂ < a₁ * x₁ / (x₁ - a₁)`, and `x₂ ≤ a₂ - 1`. -/
theorem two_term_egyptian_bounds {a₁ a₂ x₁ x₂ : ℕ} (ha₁ : 2 ≤ a₁)
    (ha₂ : a₁ * (a₁ - 1) + 1 ≤ a₂) (hx₁ : 2 ≤ x₁) (hx₁₂ : x₁ ≤ x₂)
    (hne : (x₁, x₂) ≠ (a₁, a₂))
    (hlo : (1 : ℝ) / a₁ + 1 / a₂ ≤ 1 / x₁ + 1 / x₂)
    (hhi : (1 : ℝ) / x₁ + 1 / x₂ < 1 / a₁ + 1 / ((a₂ : ℝ) - 1)) :
    a₁ + 1 ≤ x₁ ∧ x₁ ≤ 2 * a₁ - 1 ∧ 2 * a₁ - 1 ≤ x₂ ∧
      (x₂ : ℝ) < (a₁ : ℝ) * x₁ / ((x₁ : ℝ) - a₁) ∧ x₂ ≤ a₂ - 1 := by
  have ha₂_gt : a₁ < a₂ := by
    have : a₁ ≤ a₁ * (a₁ - 1) := Nat.le_mul_of_pos_right a₁ (by omega)
    omega
  have ha₁_pos : (0 : ℝ) < a₁ := by positivity
  have ha₂_pos : (0 : ℝ) < a₂ := Nat.cast_pos.mpr (by omega)
  have ha₂_sub_pos : (0 : ℝ) < (a₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ a₂ := by exact_mod_cast (show 2 ≤ a₂ by omega)
    linarith
  have ha₁_sub_pos : (0 : ℝ) < (a₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ a₁ := by exact_mod_cast ha₁
    linarith
  have hx₁_pos : (0 : ℝ) < x₁ := Nat.cast_pos.mpr (by omega)
  have hx₂_pos : (0 : ℝ) < x₂ := Nat.cast_pos.mpr (by omega)
  have hx₁_le_x₂ : (x₁ : ℝ) ≤ x₂ := by exact_mod_cast hx₁₂
  have hupper : (1 : ℝ) / a₁ + 1 / ((a₂ : ℝ) - 1) ≤ 1 / ((a₁ : ℝ) - 1) := by
    have ha₂_mul : (a₁ : ℝ) * ((a₁ : ℝ) - 1) ≤ (a₂ : ℝ) - 1 := by
      have : ((a₁ * (a₁ - 1) : ℕ) : ℝ) ≤ ((a₂ - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at this
      exact this
    have hinv : 1 / ((a₂ : ℝ) - 1) ≤ 1 / ((a₁ : ℝ) * ((a₁ : ℝ) - 1)) :=
      one_div_le_one_div_of_le (mul_pos ha₁_pos ha₁_sub_pos) ha₂_mul
    have hid : (1 : ℝ) / a₁ + 1 / ((a₁ : ℝ) * ((a₁ : ℝ) - 1)) = 1 / ((a₁ : ℝ) - 1) := by
      field_simp
      ring
    linarith
  have hx₁_ge_succ : a₁ + 1 ≤ x₁ := by
    by_contra! hx₁_le
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx₁_le) with hx₁_lt | rfl
    · have hx₁_le_sub : (x₁ : ℝ) ≤ (a₁ : ℝ) - 1 := by
        have : x₁ ≤ a₁ - 1 := by omega
        have : (x₁ : ℝ) ≤ ((a₁ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      have h1 : 1 / ((a₁ : ℝ) - 1) ≤ 1 / x₁ :=
        one_div_le_one_div_of_le hx₁_pos hx₁_le_sub
      have h2 : (0 : ℝ) < 1 / x₂ := one_div_pos.mpr hx₂_pos
      linarith
    · have hlt_inv : 1 / (x₂ : ℝ) < 1 / ((a₂ : ℝ) - 1) := by linarith
      have hle_inv : 1 / (a₂ : ℝ) ≤ 1 / (x₂ : ℝ) := by linarith
      have hlt_sub : (a₂ : ℝ) - 1 < x₂ := (one_div_lt_one_div hx₂_pos ha₂_sub_pos).mp hlt_inv
      have hle_a₂ : (x₂ : ℝ) ≤ a₂ := (one_div_le_one_div ha₂_pos hx₂_pos).mp hle_inv
      have hx₂_eq : x₂ = a₂ := by
        have : (a₂ : ℕ) - 1 < x₂ ∧ x₂ ≤ a₂ := by
          refine ⟨?_, by exact_mod_cast hle_a₂⟩
          have hcast : (((a₂ - 1 : ℕ) : ℝ)) < x₂ := by
            rwa [Nat.cast_sub (by omega), Nat.cast_one]
          exact_mod_cast hcast
        omega
      exact hne (Prod.ext rfl hx₂_eq)
  have hx₁_le_two : x₁ ≤ 2 * a₁ - 1 := by
    have hsum_le : (1 : ℝ) / x₁ + 1 / x₂ ≤ 2 / x₁ := by
      have : (1 : ℝ) / x₂ ≤ 1 / x₁ := one_div_le_one_div_of_le hx₁_pos hx₁_le_x₂
      linarith [show (1 : ℝ) / x₁ + 1 / x₁ = 2 / x₁ by ring]
    have hgt : (1 : ℝ) / a₁ < 2 / x₁ := by
      have : (0 : ℝ) < 1 / a₂ := one_div_pos.mpr ha₂_pos
      linarith
    rw [div_lt_div_iff₀ ha₁_pos hx₁_pos, one_mul] at hgt
    have : (x₁ : ℕ) < 2 * a₁ := by exact_mod_cast hgt
    omega
  have hx₂_ge_two : 2 * a₁ - 1 ≤ x₂ := by
    by_contra! hx₂_lt
    have hx₂_le_sub : (x₂ : ℝ) ≤ 2 * ((a₁ : ℝ) - 1) := by
      have : x₂ ≤ 2 * a₁ - 2 := by omega
      have hcast : (x₂ : ℝ) ≤ ((2 * a₁ - 2 : ℕ) : ℝ) := Nat.cast_le.mpr this
      rw [Nat.cast_sub (by omega), Nat.cast_mul] at hcast
      push_cast at hcast
      linarith
    have hx₁_le_sub : (x₁ : ℝ) ≤ 2 * ((a₁ : ℝ) - 1) := hx₁_le_x₂.trans hx₂_le_sub
    have h1 : 1 / (2 * ((a₁ : ℝ) - 1)) ≤ 1 / x₁ :=
      one_div_le_one_div_of_le hx₁_pos hx₁_le_sub
    have h2 : 1 / (2 * ((a₁ : ℝ) - 1)) ≤ 1 / x₂ :=
      one_div_le_one_div_of_le hx₂_pos hx₂_le_sub
    have hid : 1 / (2 * ((a₁ : ℝ) - 1)) + 1 / (2 * ((a₁ : ℝ) - 1)) = 1 / ((a₁ : ℝ) - 1) := by
      field_simp
      ring
    linarith
  have hx₂_lt_ratio : (x₂ : ℝ) < (a₁ : ℝ) * x₁ / ((x₁ : ℝ) - a₁) := by
    have hdiff_pos : (0 : ℝ) < (x₁ : ℝ) - a₁ := by
      have : a₁ < x₁ := by omega
      have : (a₁ : ℝ) < x₁ := by exact_mod_cast this
      linarith
    have hlt_x₂ : (1 : ℝ) / a₁ - 1 / x₁ < 1 / x₂ := by
      have : (0 : ℝ) < 1 / a₂ := one_div_pos.mpr ha₂_pos
      linarith
    have hid : (1 : ℝ) / a₁ - 1 / x₁ = ((x₁ : ℝ) - a₁) / ((a₁ : ℝ) * x₁) := by
      field_simp
    rw [hid, div_lt_div_iff₀ (mul_pos ha₁_pos hx₁_pos) hx₂_pos, one_mul] at hlt_x₂
    rw [lt_div_iff₀ hdiff_pos]
    linarith
  have hx₂_le_sub : x₂ ≤ a₂ - 1 := by
    have hx₁_gt : (a₁ : ℝ) < x₁ := by exact_mod_cast (show a₁ < x₁ by omega)
    have hinv_x₁ : (1 : ℝ) / x₁ < 1 / a₁ := one_div_lt_one_div_of_lt ha₁_pos hx₁_gt
    have hinv_x₂ : (1 : ℝ) / a₂ < 1 / x₂ := by linarith
    have hx₂_lt_a₂ : (x₂ : ℝ) < a₂ := (one_div_lt_one_div ha₂_pos hx₂_pos).mp hinv_x₂
    have : x₂ < a₂ := by exact_mod_cast hx₂_lt_a₂
    omega
  exact ⟨hx₁_ge_succ, hx₁_le_two, hx₂_ge_two, hx₂_lt_ratio, hx₂_le_sub⟩

/-- Specialization of `Real.two_term_egyptian_bounds` to the first two greedy denominators
`a₁ = egyptianGreedy θ 0` and `a₂ = egyptianGreedy θ 1` of any `θ ∈ (0, 1]`. -/
theorem two_term_egyptianGreedy_bounds {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) {x₁ x₂ : ℕ}
    (hx₁ : 2 ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hne : (x₁, x₂) ≠ (egyptianGreedy θ 0, egyptianGreedy θ 1))
    (hlo : 1 / (egyptianGreedy θ 0 : ℝ) + 1 / (egyptianGreedy θ 1 : ℝ) ≤ 1 / x₁ + 1 / x₂)
    (hhi : 1 / (x₁ : ℝ) + 1 / x₂ < θ) :
    egyptianGreedy θ 0 + 1 ≤ x₁ ∧ x₁ ≤ 2 * egyptianGreedy θ 0 - 1 ∧
      2 * egyptianGreedy θ 0 - 1 ≤ x₂ ∧
      (x₂ : ℝ) < (egyptianGreedy θ 0 : ℝ) * x₁ / ((x₁ : ℝ) - egyptianGreedy θ 0) ∧
      x₂ ≤ egyptianGreedy θ 1 - 1 := by
  have ha₁ : 2 ≤ egyptianGreedy θ 0 := two_le_egyptianGreedy h0 h1 0
  have ha₂ : egyptianGreedy θ 0 * (egyptianGreedy θ 0 - 1) + 1 ≤ egyptianGreedy θ 1 := by
    have hsq := sq_sub_add_one_le_egyptianGreedy_succ h0 h1 0
    have hmul : egyptianGreedy θ 0 * (egyptianGreedy θ 0 - 1) =
        (egyptianGreedy θ 0) ^ 2 - egyptianGreedy θ 0 := by
      obtain ⟨k, hk⟩ : ∃ k, egyptianGreedy θ 0 = k + 1 := ⟨egyptianGreedy θ 0 - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, show (k + 1) ^ 2 = (k + 1) * k + (k + 1) by ring,
        Nat.add_sub_cancel]
    rw [hmul]
    omega
  have hθ_le : θ ≤ 1 / (egyptianGreedy θ 0 : ℝ) + 1 / ((egyptianGreedy θ 1 : ℝ) - 1) := by
    have hr := egyptianGreedyRem_le_one_div_sub_one h0 h1 1
    rw [egyptianGreedyRem_succ, egyptianGreedyRem_zero] at hr
    linarith
  exact two_term_egyptian_bounds ha₁ ha₂ hx₁ hx₁₂ hne hlo (hhi.trans_le hθ_le)

/-! ### 3. Ambro–Barcău–Muirhead Reciprocal-Product Inequality -/

private lemma sum_by_parts_range (S g : ℕ → ℝ) (hS0 : S 0 = 0) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (S (k + 1) - S k) * g k =
      (∑ k ∈ Finset.range m, S (k + 1) * (g k - g (k + 1))) + S (m + 1) * g m := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Finset.range_one,
      Finset.sum_singleton, hS0, sub_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Ambro–Barcău–Muirhead reciprocal inequality: if `a, x : Fin v → ℝ` are positive sequences
with `x` nondecreasing (`Monotone x`), `x ≠ a`, and every prefix product of `a` at most the
corresponding prefix product of `x`, then `∑ i, 1 / x i < ∑ i, 1 / a i`. -/
theorem sum_inv_lt_sum_inv_of_prod_le {v : ℕ} {a x : Fin v → ℝ} (ha_pos : ∀ i, 0 < a i)
    (hx_pos : ∀ i, 0 < x i) (hx_mono : Monotone x) (hne : x ≠ a)
    (hprod : ∀ k : Fin v, ∏ i ∈ Finset.Iic k, a i ≤ ∏ i ∈ Finset.Iic k, x i) :
    ∑ i : Fin v, 1 / x i < ∑ i : Fin v, 1 / a i := by
  have hi₀ : ∃ i₀ : Fin v, x i₀ ≠ a i₀ := by
    by_contra! heq
    exact hne (funext heq)
  obtain ⟨i₀, hi₀⟩ := hi₀
  obtain ⟨m, hm⟩ : ∃ m, v = m + 1 := Nat.exists_eq_add_one.mpr (Fin.pos i₀)
  let z : Fin v → ℝ := fun i ↦ Real.log (x i / a i)
  have hterm_le : ∀ i : Fin v, 1 / x i + z i / x i ≤ 1 / a i := fun i ↦ by
    have hdiv_pos : 0 < x i / a i := div_pos (hx_pos i) (ha_pos i)
    have hexp : z i + 1 ≤ x i / a i := by
      simpa only [z, Real.exp_log hdiv_pos] using Real.add_one_le_exp (z i)
    have hdiv := div_le_div_of_nonneg_right hexp (hx_pos i).le
    have hne_x : x i ≠ 0 := (hx_pos i).ne'
    have hid1 : (z i + 1) / x i = 1 / x i + z i / x i := by ring
    have hid2 : x i / a i / x i = 1 / a i := by field_simp
    rwa [hid1, hid2] at hdiv
  have hterm_lt : 1 / x i₀ + z i₀ / x i₀ < 1 / a i₀ := by
    have hdiv_pos : 0 < x i₀ / a i₀ := div_pos (hx_pos i₀) (ha_pos i₀)
    have hdiv_ne_one : x i₀ / a i₀ ≠ 1 := by
      intro h1
      rw [div_eq_one_iff_eq (ha_pos i₀).ne'] at h1
      exact hi₀ h1
    have hz_ne : z i₀ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hdiv_pos hdiv_ne_one
    have hexp : z i₀ + 1 < x i₀ / a i₀ := by
      simpa only [z, Real.exp_log hdiv_pos] using Real.add_one_lt_exp hz_ne
    have hdiv := div_lt_div_of_pos_right hexp (hx_pos i₀)
    have hne_x : x i₀ ≠ 0 := (hx_pos i₀).ne'
    have hid1 : (z i₀ + 1) / x i₀ = 1 / x i₀ + z i₀ / x i₀ := by ring
    have hid2 : x i₀ / a i₀ / x i₀ = 1 / a i₀ := by field_simp
    rwa [hid1, hid2] at hdiv
  have hsum_lt : (∑ i : Fin v, 1 / x i) + ∑ i : Fin v, z i / x i < ∑ i : Fin v, 1 / a i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
  let f : ℕ → ℝ := fun k ↦ if hk : k < v then z ⟨k, hk⟩ else 0
  let g : ℕ → ℝ := fun k ↦ if hk : k < v then 1 / x ⟨k, hk⟩ else 0
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, f j
  have hS0 : S 0 = 0 := by simp [S]
  have hf_eq : ∀ k, f k = S (k + 1) - S k := fun k ↦ by
    simp only [S, Finset.sum_range_succ, add_sub_cancel_left]
  have hS_nonneg : ∀ k, k ≤ m → 0 ≤ S (k + 1) := fun k hk ↦ by
    have hk_lt : k < v := by omega
    let kf : Fin v := ⟨k, hk_lt⟩
    have heq_Iic : S (k + 1) = ∑ i ∈ Finset.Iic kf, z i := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j, by rw [Finset.mem_range] at hj; omega⟩)
        (fun j hj ↦ Finset.mem_Iic.mpr
          (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
        (fun j₁ _ j₂ _ heq ↦ by simpa using congrArg Fin.val heq)
        (fun i hi ↦ ⟨i.val,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_Iic.mp hi))), rfl⟩)
        (fun j hj ↦ by
          have hj_lt : j < v := by rw [Finset.mem_range] at hj; omega
          simp only [f, hj_lt, ↓reduceDIte])
    have hlog_eq : ∑ i ∈ Finset.Iic kf, z i =
        Real.log (∏ i ∈ Finset.Iic kf, (x i / a i)) :=
      (Real.log_prod fun i _ ↦ (div_pos (hx_pos i) (ha_pos i)).ne').symm
    rw [heq_Iic, hlog_eq]
    refine Real.log_nonneg ?_
    have hprod_pos : 0 < ∏ i ∈ Finset.Iic kf, a i := Finset.prod_pos fun i _ ↦ ha_pos i
    have hdiv_prod : (∏ i ∈ Finset.Iic kf, (x i / a i)) =
        (∏ i ∈ Finset.Iic kf, x i) / ∏ i ∈ Finset.Iic kf, a i := by
      rw [Finset.prod_div_distrib]
    rw [hdiv_prod, one_le_div hprod_pos]
    exact hprod kf
  have hsum_nonneg : 0 ≤ ∑ i : Fin v, z i / x i := by
    have hreidx : ∑ i : Fin v, z i / x i = ∑ k ∈ Finset.range (m + 1), f k * g k := by
      rw [← hm, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f, g, i.isLt, ↓reduceDIte, mul_one_div]
    rw [hreidx]
    have hrewrite : (∑ k ∈ Finset.range (m + 1), f k * g k) =
        ∑ k ∈ Finset.range (m + 1), (S (k + 1) - S k) * g k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hf_eq k]
    rw [hrewrite, sum_by_parts_range S g hS0 m]
    have hsum1 : 0 ≤ ∑ k ∈ Finset.range m, S (k + 1) * (g k - g (k + 1)) := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk_lt : k < v := by omega
      have hk1_lt : k + 1 < v := by omega
      have hS : 0 ≤ S (k + 1) := hS_nonneg k (by omega)
      have hg : 0 ≤ g k - g (k + 1) := by
        simp only [g, hk_lt, hk1_lt, ↓reduceDIte, sub_nonneg]
        exact one_div_le_one_div_of_le (hx_pos ⟨k, hk_lt⟩)
          (hx_mono (Fin.mk_le_mk.mpr (Nat.le_succ k)))
      exact mul_nonneg hS hg
    have hm_lt : m < v := by omega
    have hlast : 0 ≤ S (m + 1) * g m := by
      refine mul_nonneg (hS_nonneg m le_rfl) ?_
      simp only [g, hm_lt, ↓reduceDIte]
      exact (one_div_pos.mpr (hx_pos ⟨m, hm_lt⟩)).le
    linarith
  linarith

/-- Specialization of `Real.sum_inv_lt_sum_inv_of_prod_le` to positive integer sequences
`a, x : Fin v → ℕ`. -/
theorem sum_inv_lt_sum_inv_of_prod_le_nat {v : ℕ} {a x : Fin v → ℕ} (ha_pos : ∀ i, 0 < a i)
    (hx_pos : ∀ i, 0 < x i) (hx_mono : Monotone x) (hne : x ≠ a)
    (hprod : ∀ k : Fin v, ∏ i ∈ Finset.Iic k, a i ≤ ∏ i ∈ Finset.Iic k, x i) :
    ∑ i : Fin v, 1 / (x i : ℝ) < ∑ i : Fin v, 1 / (a i : ℝ) := by
  refine sum_inv_lt_sum_inv_of_prod_le (fun i ↦ Nat.cast_pos.mpr (ha_pos i))
    (fun i ↦ Nat.cast_pos.mpr (hx_pos i)) (fun i j hij ↦ Nat.cast_le.mpr (hx_mono hij))
    (fun h ↦ hne (funext fun i ↦ Nat.cast_injective (congrFun h i))) fun k ↦ ?_
  simpa only [Nat.cast_prod] using Nat.cast_le (α := ℝ).mpr (hprod k)

/-- Sharpness of `Monotone x` in `Real.sum_inv_lt_sum_inv_of_prod_le`: for `a = ![2, 4]` and
non-monotone `x = ![8, 1]`, the prefix products satisfy `2 ≤ 8` and `8 ≤ 8`, yet
`1 / 2 + 1 / 4 < 1 / 8 + 1 / 1`. -/
theorem not_sum_inv_lt_of_not_monotone_fin_two :
    let a : Fin 2 → ℝ := ![2, 4]
    let x : Fin 2 → ℝ := ![8, 1]
    (∀ k : Fin 2, ∏ i ∈ Finset.Iic k, a i ≤ ∏ i ∈ Finset.Iic k, x i) ∧
      ∑ i : Fin 2, 1 / a i < ∑ i : Fin 2, 1 / x i := by
  dsimp only
  refine ⟨fun k ↦ ?_, ?_⟩
  · fin_cases k
    · change ∏ i ∈ Finset.Iic (0 : Fin 2), ![2, 4] i ≤ ∏ i ∈ Finset.Iic (0 : Fin 2), ![8, 1] i
      rw [show Finset.Iic (0 : Fin 2) = {0} by decide, Finset.prod_singleton]
      norm_num
    · change ∏ i ∈ Finset.Iic (1 : Fin 2), ![2, 4] i ≤ ∏ i ∈ Finset.Iic (1 : Fin 2), ![8, 1] i
      rw [show Finset.Iic (1 : Fin 2) = {0, 1} by decide, Finset.prod_pair (by decide)]
      norm_num
  · norm_num [Fin.sum_univ_two]

end Real
