module

public import PaperLib.Computability.RegularSequence.LinearRep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Entry-Sum Matrix Norms, Polynomial Growth Bounds, and Exponential Non-Regularity

This module establishes the polynomial growth bound for `k`-regular sequences over seminormed
Noetherian rings (`2 ≤ k`) on top of `PaperLib.Computability.RegularSequence.LinearRep` and
`PaperLib.Computability.IsKRegular`, and provides the exponential non-regularity witness
`n ↦ (2 ^ n : ℤ)` together with its base-`1` sharpness.

We establish:
- **Entry-sum matrix norm (`Computability.matrixSumNorm`)**: submultiplicativity under matrix
  multiplication (`matrixSumNorm_mul_le`), compatibility with dot products and matrix-vector
  multiplication (`norm_dotProduct_mulVec_le`), and exponential word bounds along a linear
  representation (`matrixSumNorm_evalMat_le`).
- **Polynomial growth bound (`RegularLinearRep.norm_eval_le_rpow`,
  `PaperLib.Computability.IsKRegular.norm_le_rpow`, `IsRegularSequence.norm_le_rpow`)**:
  combining `matrixSumNorm_evalMat_le` with the base-`k` digit-length bound
  `Nat.base_pow_length_digits_le` gives `‖a n‖ ≤ C * (n : ℝ) ^ α` for `n ≥ 1` and
  `a =O[Filter.atTop] fun n ↦ (n : ℝ) ^ α` for every `(R, k)`-regular sequence (`2 ≤ k`) over a
  seminormed Noetherian ring, together with specialized integer-valued bounds
  (`IsRegularSequence.abs_int_le_rpow`, `IsRegularSequence.isBigO_rpow_int`).
- **Non-regularity and sharpness witnesses under standard Lean axioms**: `n ↦ (2 ^ n : ℤ)` is not
  `k`-regular over `ℤ` for any `2 ≤ k` (`not_isRegularSequence_two_pow`, delegating to
  `PaperLib.Computability.not_isKRegular_pow_int`), whereas it is `1`-regular in base `1`
  (`isRegularSequence_one_two_pow`).

## Main declarations

- `Computability.matrixSumNorm`, `Computability.matrixSumNorm_def`,
  `Computability.matrixSumNorm_nonneg`, `Computability.matrixSumNorm_zero`,
  `Computability.matrixSumNorm_mul_le`, `Computability.norm_dotProduct_mulVec_le`,
  `Computability.matrixSumNorm_evalMat_le`.
- `Computability.RegularLinearRep.norm_eval_le_rpow`,
  `Computability.RegularLinearRep.isBigO_rpow`,
  `PaperLib.Computability.IsKRegular.norm_le_rpow`,
  `PaperLib.Computability.IsKRegular.isBigO_rpow`,
  `Computability.IsRegularSequence.norm_le_rpow`, `Computability.IsRegularSequence.isBigO_rpow`,
  `Computability.IsRegularSequence.abs_int_le_rpow`,
  `Computability.IsRegularSequence.isBigO_rpow_int`.
- `Computability.not_isRegularSequence_two_pow`, `Computability.isRegularSequence_one_two_pow`.

## References

* Antoine Renard, Michel Rigo, Markus A. Whiteland, *q-Parikh matrices and q-deformed binomial
  coefficients of words*, arXiv:2402.05657 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Computability

open TauCeti

/-! ### Entry-sum matrix norm and word bounds -/

section MatrixSumNorm

/-- The entrywise `ℓ¹`-sum norm `∑ i, ∑ j, ‖M i j‖` on `d × d` matrices over a normed type `R`.
-/
def matrixSumNorm {d : ℕ} {R : Type*} [Norm R] (M : Matrix (Fin d) (Fin d) R) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖

/-- Definitional unfolding of `matrixSumNorm`. -/
theorem matrixSumNorm_def {d : ℕ} {R : Type*} [Norm R] (M : Matrix (Fin d) (Fin d) R) :
    matrixSumNorm M = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ :=
  (rfl)

/-- The entry-sum matrix norm `matrixSumNorm M` is nonnegative over any seminormed additive group.
-/
theorem matrixSumNorm_nonneg {d : ℕ} {R : Type*} [SeminormedAddGroup R]
    (M : Matrix (Fin d) (Fin d) R) : 0 ≤ matrixSumNorm M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The entry-sum matrix norm of the zero matrix vanishes. -/
@[simp, grind =]
theorem matrixSumNorm_zero {d : ℕ} {R : Type*} [SeminormedAddGroup R] :
    matrixSumNorm (0 : Matrix (Fin d) (Fin d) R) = 0 := by
  simp [matrixSumNorm_def]

/-- The entry-sum matrix norm is submultiplicative over any seminormed ring `R`:
`matrixSumNorm (A * B) ≤ matrixSumNorm A * matrixSumNorm B`. -/
theorem matrixSumNorm_mul_le {d : ℕ} {R : Type*} [SeminormedRing R]
    (A B : Matrix (Fin d) (Fin d) R) :
    matrixSumNorm (A * B) ≤ matrixSumNorm A * matrixSumNorm B := by
  rw [matrixSumNorm_def, matrixSumNorm_def, matrixSumNorm_def]
  calc ∑ i : Fin d, ∑ j : Fin d, ‖(A * B) i j‖
      = ∑ i : Fin d, ∑ j : Fin d, ‖∑ m : Fin d, A i m * B m j‖ := by
        simp [Matrix.mul_apply]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ m : Fin d, ‖A i m * B m j‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ m : Fin d, ‖A i m‖ * ‖B m j‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine Finset.sum_le_sum fun m _ ↦ norm_mul_le _ _
    _ = ∑ i : Fin d, ∑ m : Fin d, ‖A i m‖ * ∑ j : Fin d, ‖B m j‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin d, ∑ m : Fin d, ‖A i m‖ * ∑ l : Fin d, ∑ j : Fin d, ‖B l j‖ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f := fun l : Fin d ↦ ∑ j : Fin d, ‖B l j‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)
    _ = (∑ i : Fin d, ∑ m : Fin d, ‖A i m‖) * ∑ l : Fin d, ∑ j : Fin d, ‖B l j‖ := by
        simp_rw [← Finset.sum_mul]

/-- The norm of `u ⬝ᵥ (A *ᵥ v)` is bounded by the product of the `ℓ¹` entry norms of `u`, `A`,
and `v`. -/
theorem norm_dotProduct_mulVec_le {d : ℕ} {R : Type*} [SeminormedRing R]
    (u : Fin d → R) (A : Matrix (Fin d) (Fin d) R) (v : Fin d → R) :
    ‖u ⬝ᵥ (A *ᵥ v)‖ ≤ (∑ i : Fin d, ‖u i‖) * matrixSumNorm A * (∑ j : Fin d, ‖v j‖) := by
  rw [matrixSumNorm_def]
  have hrow : ∀ i : Fin d,
      ‖(A *ᵥ v) i‖ ≤ (∑ m : Fin d, ∑ j : Fin d, ‖A m j‖) * ∑ j : Fin d, ‖v j‖ := by
    intro i
    calc ‖(A *ᵥ v) i‖
        = ‖∑ j : Fin d, A i j * v j‖ := by rw [Matrix.mulVec_apply_eq_sum]
      _ ≤ ∑ j : Fin d, ‖A i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖A i j‖ * ‖v j‖ := Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _
      _ ≤ ∑ j : Fin d, ‖A i j‖ * ∑ l : Fin d, ‖v l‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Finset.single_le_sum (f := fun l : Fin d ↦ ‖v l‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      _ = (∑ j : Fin d, ‖A i j‖) * ∑ l : Fin d, ‖v l‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ m : Fin d, ∑ j : Fin d, ‖A m j‖) * ∑ l : Fin d, ‖v l‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          exact Finset.single_le_sum (f := fun m : Fin d ↦ ∑ j : Fin d, ‖A m j‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  calc ‖u ⬝ᵥ (A *ᵥ v)‖
      = ‖∑ i : Fin d, u i * (A *ᵥ v) i‖ := rfl
    _ ≤ ∑ i : Fin d, ‖u i * (A *ᵥ v) i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖u i‖ * ‖(A *ᵥ v) i‖ := Finset.sum_le_sum fun i _ ↦ norm_mul_le _ _
    _ ≤ ∑ i : Fin d, ‖u i‖ * ((∑ m : Fin d, ∑ j : Fin d, ‖A m j‖) * ∑ j : Fin d, ‖v j‖) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (norm_nonneg _)
    _ = (∑ i : Fin d, ‖u i‖) * ((∑ m : Fin d, ∑ j : Fin d, ‖A m j‖) * ∑ j : Fin d, ‖v j‖) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin d, ‖u i‖) * (∑ m : Fin d, ∑ j : Fin d, ‖A m j‖) * ∑ j : Fin d, ‖v j‖ :=
        (mul_assoc _ _ _).symm

/-- If every digit matrix `rep.mat r` has entry-sum norm at most `M₀` (`0 ≤ M₀`), then
`matrixSumNorm (rep.evalMat w) ≤ matrixSumNorm 1 * M₀ ^ w.length` for every digit word `w`. -/
theorem matrixSumNorm_evalMat_le {k d : ℕ} {R : Type*} [SeminormedRing R]
    (rep : RegularLinearRep k R d) {M₀ : ℝ} (hM₀_nonneg : 0 ≤ M₀)
    (hM₀ : ∀ r : Fin k, matrixSumNorm (rep.mat r) ≤ M₀) (w : List (Fin k)) :
    matrixSumNorm (rep.evalMat w) ≤
      matrixSumNorm (1 : Matrix (Fin d) (Fin d) R) * M₀ ^ w.length := by
  induction w with
  | nil => simp
  | cons r w ih =>
    rw [RegularLinearRep.evalMat_cons, List.length_cons, pow_succ]
    calc matrixSumNorm (rep.mat r * rep.evalMat w)
        ≤ matrixSumNorm (rep.mat r) * matrixSumNorm (rep.evalMat w) := matrixSumNorm_mul_le _ _
      _ ≤ M₀ * matrixSumNorm (rep.evalMat w) :=
          mul_le_mul_of_nonneg_right (hM₀ r) (matrixSumNorm_nonneg _)
      _ ≤ M₀ * (matrixSumNorm (1 : Matrix (Fin d) (Fin d) R) * M₀ ^ w.length) :=
          mul_le_mul_of_nonneg_left ih hM₀_nonneg
      _ = matrixSumNorm (1 : Matrix (Fin d) (Fin d) R) * (M₀ ^ w.length * M₀) := by ring

end MatrixSumNorm

/-! ### Polynomial growth bounds -/

section GrowthBounds

/-- Every sequence computed by a `k`-regular linear representation (`2 ≤ k`) over a seminormed
ring `R` satisfies a polynomial norm bound `‖rep.eval n‖ ≤ C * (n : ℝ) ^ α` for all `1 ≤ n`. -/
theorem RegularLinearRep.norm_eval_le_rpow {k d : ℕ} [NeZero k] {R : Type*}
    [SeminormedRing R] (rep : RegularLinearRep k R d) (hk : 2 ≤ k) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n → ‖rep.eval n‖ ≤ C * (n : ℝ) ^ α := by
  let M₀ : ℝ := max (k : ℝ) (∑ r : Fin k, matrixSumNorm (rep.mat r))
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ne_one : (k : ℝ) ≠ 1 := hk1.ne'
  have hM₀_ge_k : (k : ℝ) ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hk_pos hM₀_ge_k
  have hM₀_mat : ∀ r : Fin k, matrixSumNorm (rep.mat r) ≤ M₀ := fun r ↦
    (Finset.single_le_sum (f := fun s : Fin k ↦ matrixSumNorm (rep.mat s))
      (fun _ _ ↦ matrixSumNorm_nonneg _) (Finset.mem_univ r)).trans (le_max_right _ _)
  let α : ℝ := Real.logb (k : ℝ) M₀
  have hα_ge_one : 1 ≤ α := by
    calc (1 : ℝ) = Real.logb (k : ℝ) (k : ℝ) := (Real.logb_self_eq_one hk1).symm
      _ ≤ Real.logb (k : ℝ) M₀ := Real.logb_le_logb_of_le hk1 hk_pos hM₀_ge_k
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge_one
  let U : ℝ := ∑ i : Fin d, ‖rep.leftVec i‖
  let I₁ : ℝ := matrixSumNorm (1 : Matrix (Fin d) (Fin d) R)
  let V : ℝ := ∑ j : Fin d, ‖rep.rightVec j‖
  let C : ℝ := U * I₁ * V * M₀ + 1
  have hU : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hI₁ : 0 ≤ I₁ := matrixSumNorm_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC_pos : 0 < C := by positivity
  refine ⟨C, α, hC_pos, hα_pos, fun n hn ↦ ?_⟩
  let L : ℕ := (Nat.digits k n).length
  have hpow_nat : k ^ L ≤ k * n := Nat.base_pow_length_digits_le k n (by omega) (by omega)
  have hpow_real : ((k ^ L : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) := by exact_mod_cast hpow_nat
  have hrpow_M₀ : (k : ℝ) ^ α = M₀ := Real.rpow_logb hk_pos hk_ne_one hM₀_pos
  have hM₀_pow : M₀ ^ L ≤ M₀ * (n : ℝ) ^ α := by
    calc M₀ ^ L
        = ((k : ℝ) ^ α) ^ L := by rw [hrpow_M₀]
      _ = (k : ℝ) ^ (α * (L : ℝ)) := (Real.rpow_mul_natCast hk_pos.le α L).symm
      _ = (k : ℝ) ^ ((L : ℝ) * α) := by rw [mul_comm]
      _ = ((k : ℝ) ^ (L : ℝ)) ^ α := Real.rpow_mul hk_pos.le (L : ℝ) α
      _ = ((k ^ L : ℕ) : ℝ) ^ α := by rw [Real.rpow_natCast, Nat.cast_pow]
      _ ≤ ((k : ℝ) * (n : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hpow_real hα_pos.le
      _ = (k : ℝ) ^ α * (n : ℝ) ^ α := Real.mul_rpow hk_pos.le (Nat.cast_nonneg n)
      _ = M₀ * (n : ℝ) ^ α := by rw [hrpow_M₀]
  have hmat : matrixSumNorm (rep.evalMat ((Nat.digits k n).map (Fin.ofNat k))) ≤ I₁ * M₀ ^ L := by
    simpa [L, List.length_map] using
      matrixSumNorm_evalMat_le rep hM₀_pos.le hM₀_mat ((Nat.digits k n).map (Fin.ofNat k))
  have heval_le : ‖rep.eval n‖ ≤ U * (I₁ * M₀ ^ L) * V := by
    rw [RegularLinearRep.eval_def]
    refine (norm_dotProduct_mulVec_le rep.leftVec _ rep.rightVec).trans ?_
    gcongr
  calc ‖rep.eval n‖
      ≤ U * (I₁ * M₀ ^ L) * V := heval_le
    _ = U * I₁ * V * M₀ ^ L := by ring
    _ ≤ U * I₁ * V * (M₀ * (n : ℝ) ^ α) := by gcongr
    _ = (U * I₁ * V * M₀) * (n : ℝ) ^ α := by ring
    _ ≤ C * (n : ℝ) ^ α := by
        refine mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg n) α)

/-- Every sequence computed by a `k`-regular linear representation (`2 ≤ k`) over a seminormed
ring `R` is `O(n ^ α)` as `n → ∞` for some `α > 0`. -/
theorem RegularLinearRep.isBigO_rpow {k d : ℕ} [NeZero k] {R : Type*}
    [SeminormedRing R] (rep : RegularLinearRep k R d) (hk : 2 ≤ k) :
    ∃ α : ℝ, 0 < α ∧ rep.eval =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α := by
  obtain ⟨C, α, _, hα, hbound⟩ := rep.norm_eval_le_rpow hk
  refine ⟨α, hα, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)]
  exact hbound n hn

end GrowthBounds

end Computability

section CanonicalGrowthBounds

namespace PaperLib.Computability

/-- Every `(R, k)`-regular sequence (`2 ≤ k`) taking values in a seminormed Noetherian ring `R`
satisfies `‖a n‖ ≤ C * (n : ℝ) ^ α` for some `C > 0`, `α > 0`, and all `n ≥ 1`. -/
theorem IsKRegular.norm_le_rpow {k : ℕ} [NeZero k] {R : Type*}
    [SeminormedRing R] [IsNoetherianRing R] {a : ℕ → R} (hk : 2 ≤ k)
    (ha : IsKRegular R k a) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ α := by
  obtain ⟨_, rep, rfl, -⟩ := ha.exists_regularLinearRep hk
  exact rep.norm_eval_le_rpow hk

/-- Every `(R, k)`-regular sequence (`2 ≤ k`) taking values in a seminormed Noetherian ring `R` is
`O(n ^ α)` as `n → ∞` for some `α > 0`. -/
theorem IsKRegular.isBigO_rpow {k : ℕ} [NeZero k] {R : Type*}
    [SeminormedRing R] [IsNoetherianRing R] {a : ℕ → R} (hk : 2 ≤ k)
    (ha : IsKRegular R k a) :
    ∃ α : ℝ, 0 < α ∧ a =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α := by
  obtain ⟨_, rep, rfl, -⟩ := ha.exists_regularLinearRep hk
  exact rep.isBigO_rpow hk

end PaperLib.Computability

end CanonicalGrowthBounds

namespace Computability

section CompatibilityGrowthBounds

/-- Every `k`-regular sequence (`2 ≤ k`) taking values in a seminormed Noetherian ring `R`
satisfies `‖a n‖ ≤ C * (n : ℝ) ^ α` for some `C > 0`, `α > 0`, and all `n ≥ 1`. -/
theorem IsRegularSequence.norm_le_rpow {k : ℕ} [NeZero k] {R : Type*}
    [SeminormedRing R] [IsNoetherianRing R] {a : ℕ → R} (hk : 2 ≤ k)
    (ha : IsRegularSequence k R a) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ α :=
  PaperLib.Computability.IsKRegular.norm_le_rpow hk ha

/-- Every `k`-regular sequence (`2 ≤ k`) taking values in a seminormed Noetherian ring `R` is
`O(n ^ α)` as `n → ∞` for some `α > 0`. -/
theorem IsRegularSequence.isBigO_rpow {k : ℕ} [NeZero k] {R : Type*}
    [SeminormedRing R] [IsNoetherianRing R] {a : ℕ → R} (hk : 2 ≤ k)
    (ha : IsRegularSequence k R a) :
    ∃ α : ℝ, 0 < α ∧ a =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α :=
  PaperLib.Computability.IsKRegular.isBigO_rpow hk ha

/-- Every integer-valued `k`-regular sequence (`2 ≤ k`) satisfies `|(a n : ℝ)| ≤ C * (n : ℝ) ^ α`
for some `C > 0`, `α > 0`, and all `n ≥ 1`. -/
theorem IsRegularSequence.abs_int_le_rpow {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℤ}
    (ha : IsRegularSequence k ℤ a) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, 1 ≤ n → |(a n : ℝ)| ≤ C * (n : ℝ) ^ α := by
  have hk_nz : NeZero k := ⟨by omega⟩
  obtain ⟨C, α, hC, hα, hbound⟩ := ha.norm_le_rpow hk
  refine ⟨C, α, hC, hα, fun n hn ↦ ?_⟩
  simpa [Int.norm_eq_abs] using hbound n hn

/-- Every integer-valued `k`-regular sequence (`2 ≤ k`) satisfies
`(fun n ↦ (a n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ α` for some `α > 0`. -/
theorem IsRegularSequence.isBigO_rpow_int {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℤ}
    (ha : IsRegularSequence k ℤ a) :
    ∃ α : ℝ, 0 < α ∧ (fun n : ℕ ↦ (a n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ α := by
  obtain ⟨C, α, _, hα, hbound⟩ := ha.abs_int_le_rpow hk
  refine ⟨α, hα, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α)]
  exact hbound n hn

end CompatibilityGrowthBounds

/-! ### Non-regularity and sharpness witnesses under standard Lean axioms -/

section Witnesses

/-- The exponential sequence `n ↦ (2 ^ n : ℤ)` is not `k`-regular over `ℤ` in any base `k ≥ 2`,
since every `k`-regular integer sequence grows at most polynomially. -/
theorem not_isRegularSequence_two_pow {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsRegularSequence k ℤ fun n : ℕ ↦ (2 ^ n : ℤ) := by
  simpa [Nat.cast_pow] using PaperLib.Computability.not_isKRegular_pow_int (b := 2) hk le_rfl

/-- In base `1`, the exponential sequence `n ↦ (2 ^ n : ℤ)` is `1`-regular over `ℤ`, showing that
the base hypothesis `2 ≤ k` in `not_isRegularSequence_two_pow` and the polynomial growth theorems
is sharp. -/
theorem isRegularSequence_one_two_pow :
    IsRegularSequence 1 ℤ fun n : ℕ ↦ (2 ^ n : ℤ) :=
  PaperLib.Computability.isKRegular_of_le_one le_rfl _

end Witnesses

end Computability
