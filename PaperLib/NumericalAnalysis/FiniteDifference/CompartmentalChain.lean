module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservative Finite-Chain Advection-Diffusion-Removal Operators

This module develops the discrete operator theory of conservative nearest-neighbor compartmental
chains `Fin (N + 1) → ℝ` with forward transition rates `kPlus`, backward transition rates
`kMinus`, and linear removal rates `beta`:

1. **Operator definition and boundary/interior evaluation (`chainAdvDiffOp`)**: defines the
   conservative finite-chain operator `chainAdvDiffOp`, its definitional expansion
   (`chainAdvDiffOp_def`), boundary/interior coordinate lemmas (`chainAdvDiffOp_zero_eq`,
   `chainAdvDiffOp_zero`, `chainAdvDiffOp_of_pos_of_lt`, `chainAdvDiffOp_last`), and linearity
   (`chainAdvDiffOp_add`, `chainAdvDiffOp_sub`, `chainAdvDiffOp_neg`, `chainAdvDiffOp_smul`).
2. **Telescoping conservation and column-diagonal dominance**: proves exact internal flux
   cancellation (`sum_chainAdvDiffOp`), the `ℓ¹` column-diagonal-dominance a priori estimate
   (`sum_mul_abs_le_sum_abs_chainAdvDiffOp`), and inverse-positivity / nonnegativity preservation
   (`nonneg_of_neg_chainAdvDiffOp_nonneg`).
3. **Steady-state solvability and `ℓ¹` residual stability**: establishes unique steady solvability
   under uniform positive removal `0 < βmin ≤ beta` (`existsUnique_chainAdvDiffOp_steady`),
   componentwise nonnegativity under nonnegative forcing (`nonneg_of_chainAdvDiffOp_add_eq_zero`),
   the `ℓ¹` residual stability inequality (`sum_abs_sub_le_of_chainAdvDiffOp_res`), and a 3-node
   benchmark witness (`chainAdvDiffOp_witness_real`).

## Main declarations

* `NumericalAnalysis.chainAdvDiffOp`, `NumericalAnalysis.chainAdvDiffOp_def`,
  `NumericalAnalysis.chainAdvDiffOp_zero_eq`, `NumericalAnalysis.chainAdvDiffOp_zero`,
  `NumericalAnalysis.chainAdvDiffOp_of_pos_of_lt`, `NumericalAnalysis.chainAdvDiffOp_last`.
* `NumericalAnalysis.chainAdvDiffOp_add`, `NumericalAnalysis.chainAdvDiffOp_sub`,
  `NumericalAnalysis.chainAdvDiffOp_neg`, `NumericalAnalysis.chainAdvDiffOp_smul`.
* `NumericalAnalysis.sum_chainAdvDiffOp`, `NumericalAnalysis.sum_mul_abs_le_sum_abs_chainAdvDiffOp`,
  `NumericalAnalysis.nonneg_of_neg_chainAdvDiffOp_nonneg`,
  `NumericalAnalysis.existsUnique_chainAdvDiffOp_steady`,
  `NumericalAnalysis.nonneg_of_chainAdvDiffOp_add_eq_zero`,
  `NumericalAnalysis.sum_abs_sub_le_of_chainAdvDiffOp_res`,
  `NumericalAnalysis.chainAdvDiffOp_witness_real`.

## References

* Eleonora Agostinelli, Keith L. Chambers, Helen M. Byrne, Mohit P. Dalwadi, *A multiscale
  discrete-to-continuum framework for structured population models*, arXiv:2603.15217 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

section FiniteChain

/-- Conservative finite-chain advection-diffusion-removal operator on `Fin (N + 1) → ℝ`. -/
@[expose] def chainAdvDiffOp (N : ℕ) (kPlus kMinus beta : Fin (N + 1) → ℝ)
    (v : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦
    (if h0 : 0 < n.val then kPlus ⟨n.val - 1, by omega⟩ * v ⟨n.val - 1, by omega⟩ else 0) -
      (if n.val < N then kPlus n * v n else 0) +
      (if hN : n.val < N then kMinus ⟨n.val + 1, by omega⟩ * v ⟨n.val + 1, by omega⟩ else 0) -
      (if 0 < n.val then kMinus n * v n else 0) -
      beta n * v n

/-- Definitional expansion of `chainAdvDiffOp`. -/
theorem chainAdvDiffOp_def (N : ℕ) (kPlus kMinus beta : Fin (N + 1) → ℝ)
    (v : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    chainAdvDiffOp N kPlus kMinus beta v n =
      (if h0 : 0 < n.val then kPlus ⟨n.val - 1, by omega⟩ * v ⟨n.val - 1, by omega⟩ else 0) -
        (if n.val < N then kPlus n * v n else 0) +
        (if hN : n.val < N then kMinus ⟨n.val + 1, by omega⟩ * v ⟨n.val + 1, by omega⟩ else 0) -
        (if 0 < n.val then kMinus n * v n else 0) -
        beta n * v n := rfl

/-- Evaluation of `chainAdvDiffOp` on a single-node chain (`N = 0`). -/
@[simp, grind =]
theorem chainAdvDiffOp_zero_eq (kPlus kMinus beta : Fin 1 → ℝ) (v : Fin 1 → ℝ) :
    chainAdvDiffOp 0 kPlus kMinus beta v 0 = -(beta 0 * v 0) := by simp [chainAdvDiffOp_def]

/-- Evaluation of `chainAdvDiffOp` at the left boundary node `0` when `0 < N`. -/
@[simp, grind =]
theorem chainAdvDiffOp_zero {N : ℕ} (hN : 0 < N) (kPlus kMinus beta : Fin (N + 1) → ℝ)
    (v : Fin (N + 1) → ℝ) :
    chainAdvDiffOp N kPlus kMinus beta v 0 =
      -(kPlus 0 * v 0) + kMinus ⟨1, by omega⟩ * v ⟨1, by omega⟩ - beta 0 * v 0 := by
  rw [chainAdvDiffOp_def, dite_eq_right (by simp), ite_eq_left (by simpa using hN),
    dite_eq_left (by simpa using hN), ite_eq_right (by simp)]
  simp only [Fin.val_zero]; ring

/-- Evaluation of `chainAdvDiffOp` at an interior node `0 < n.val` and `n.val < N`. -/
@[simp, grind =]
theorem chainAdvDiffOp_of_pos_of_lt {N : ℕ} {n : Fin (N + 1)} (h0 : 0 < n.val) (hN : n.val < N)
    (kPlus kMinus beta : Fin (N + 1) → ℝ) (v : Fin (N + 1) → ℝ) :
    chainAdvDiffOp N kPlus kMinus beta v n =
      kPlus ⟨n.val - 1, by omega⟩ * v ⟨n.val - 1, by omega⟩ - kPlus n * v n +
        kMinus ⟨n.val + 1, by omega⟩ * v ⟨n.val + 1, by omega⟩ - kMinus n * v n -
        beta n * v n := by
  rw [chainAdvDiffOp_def, dite_eq_left h0, ite_eq_left hN, dite_eq_left hN, ite_eq_left h0]

/-- Evaluation of `chainAdvDiffOp` at the right boundary node `Fin.last N` when `0 < N`. -/
@[simp, grind =]
theorem chainAdvDiffOp_last {N : ℕ} (hN : 0 < N) (kPlus kMinus beta : Fin (N + 1) → ℝ)
    (v : Fin (N + 1) → ℝ) :
    chainAdvDiffOp N kPlus kMinus beta v (Fin.last N) =
      kPlus ⟨N - 1, by omega⟩ * v ⟨N - 1, by omega⟩ - kMinus (Fin.last N) * v (Fin.last N) -
        beta (Fin.last N) * v (Fin.last N) := by
  rw [chainAdvDiffOp_def, dite_eq_left (by simpa using hN), ite_eq_right (by simp),
    dite_eq_right (by simp), ite_eq_left (by simpa using hN)]
  simp only [Fin.val_last]; ring

/-- `chainAdvDiffOp` is additive in `v`. -/
@[simp, grind =]
theorem chainAdvDiffOp_add (N : ℕ) (kPlus kMinus beta : Fin (N + 1) → ℝ)
    (u v : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : chainAdvDiffOp N kPlus kMinus beta (u + v) n =
      chainAdvDiffOp N kPlus kMinus beta u n + chainAdvDiffOp N kPlus kMinus beta v n := by
  simp only [chainAdvDiffOp_def, Pi.add_apply]; split_ifs <;> ring

/-- `chainAdvDiffOp` preserves differences in `v`. -/
@[simp, grind =]
theorem chainAdvDiffOp_sub (N : ℕ) (kPlus kMinus beta : Fin (N + 1) → ℝ)
    (u v : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : chainAdvDiffOp N kPlus kMinus beta (u - v) n =
      chainAdvDiffOp N kPlus kMinus beta u n - chainAdvDiffOp N kPlus kMinus beta v n := by
  simp only [chainAdvDiffOp_def, Pi.sub_apply]; split_ifs <;> ring

/-- `chainAdvDiffOp` commutes with negation in `v`. -/
@[simp, grind =]
theorem chainAdvDiffOp_neg (N : ℕ) (kPlus kMinus beta : Fin (N + 1) → ℝ)
    (v : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : chainAdvDiffOp N kPlus kMinus beta (-v) n =
      -chainAdvDiffOp N kPlus kMinus beta v n := by
  simp only [chainAdvDiffOp_def, Pi.neg_apply]; split_ifs <;> ring

/-- `chainAdvDiffOp` commutes with scalar multiplication in `v`. -/
@[simp, grind =]
theorem chainAdvDiffOp_smul (N : ℕ) (kPlus kMinus beta : Fin (N + 1) → ℝ)
    (c : ℝ) (v : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    chainAdvDiffOp N kPlus kMinus beta (c • v) n = c * chainAdvDiffOp N kPlus kMinus beta v n := by
  simp only [chainAdvDiffOp_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Telescoping conservation identity for `chainAdvDiffOp`: all internal forward and backward
fluxes cancel in the total sum, leaving `- ∑ n, beta n * v n`. -/
theorem sum_chainAdvDiffOp (N : ℕ) (kPlus kMinus beta v : Fin (N + 1) → ℝ) :
    ∑ n : Fin (N + 1), chainAdvDiffOp N kPlus kMinus beta v n =
      - ∑ n : Fin (N + 1), beta n * v n := by
  let f : Fin (N + 1) → ℝ := fun n ↦ kPlus n * v n
  let g : Fin (N + 1) → ℝ := fun n ↦ kMinus n * v n
  have hfwd :
      (∑ n : Fin (N + 1), if h0 : 0 < n.val then f ⟨n.val - 1, by omega⟩ else 0) =
        ∑ n : Fin (N + 1), if n.val < N then f n else 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, dite_eq_right (by simp), zero_add,
      ite_eq_right (by simp), add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dite_eq_left (by simp), ite_eq_left (by simp [m.isLt])]; congr 1
  have hbwd :
      (∑ n : Fin (N + 1), if hN : n.val < N then g ⟨n.val + 1, by omega⟩ else 0) =
        ∑ n : Fin (N + 1), if 0 < n.val then g n else 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, dite_eq_right (by simp), add_zero,
      ite_eq_right (by simp), zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dite_eq_left (by simp [m.isLt]), ite_eq_left (by simp)]; congr 1
  simp only [chainAdvDiffOp_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change (∑ n : Fin (N + 1), if h0 : 0 < n.val then f ⟨n.val - 1, by omega⟩ else 0) -
      (∑ n : Fin (N + 1), if n.val < N then f n else 0) +
      (∑ n : Fin (N + 1), if hN : n.val < N then g ⟨n.val + 1, by omega⟩ else 0) -
      (∑ n : Fin (N + 1), if 0 < n.val then g n else 0) -
      ∑ n : Fin (N + 1), beta n * v n = - ∑ n : Fin (N + 1), beta n * v n
  rw [hfwd, hbwd]; ring

private lemma abs_sub_add_le (x y z d : ℝ) (hd : 0 ≤ d) :
    d * |x| - |y| - |z| ≤ |y + z - d * x| := by
  have h1 : |d * x| - |y + z| ≤ |(d * x) - (y + z)| := abs_sub_abs_le_abs_sub _ _
  have h2 : |(d * x) - (y + z)| = |y + z - d * x| := abs_sub_comm _ _
  have h3 : |d * x| = d * |x| := by rw [abs_mul, abs_of_nonneg hd]
  have h4 : |y + z| ≤ |y| + |z| := abs_add_le y z
  linarith

private lemma sum_mul_abs_le_sum_abs_chainAdvDiffOp_aux {N : ℕ}
    {kPlus kMinus beta : Fin (N + 1) → ℝ} (hkPlus : ∀ n, 0 ≤ kPlus n)
    (hkMinus : ∀ n, 0 ≤ kMinus n) (hbeta : ∀ n, 0 ≤ beta n) (v : Fin (N + 1) → ℝ) :
    ∑ n : Fin (N + 1), beta n * |v n| ≤
      ∑ n : Fin (N + 1), |chainAdvDiffOp N kPlus kMinus beta v n| := by
  have hpoint : ∀ n : Fin (N + 1),
      -chainAdvDiffOp N kPlus kMinus beta (fun m ↦ |v m|) n ≤
        |chainAdvDiffOp N kPlus kMinus beta v n| := by
    intro n; have hn_lt : n.val < N + 1 := n.isLt
    by_cases h0 : 0 < n.val <;> by_cases hN : n.val < N
    · rw [chainAdvDiffOp_of_pos_of_lt h0 hN, chainAdvDiffOp_of_pos_of_lt h0 hN]
      have hd : 0 ≤ kPlus n + kMinus n + beta n := by linarith [hkPlus n, hkMinus n, hbeta n]
      have htri := abs_sub_add_le (v n) (kPlus ⟨n.val - 1, by omega⟩ * v ⟨n.val - 1, by omega⟩)
        (kMinus ⟨n.val + 1, by omega⟩ * v ⟨n.val + 1, by omega⟩) (kPlus n + kMinus n + beta n) hd
      have heq : kPlus ⟨n.val - 1, by omega⟩ * v ⟨n.val - 1, by omega⟩ +
          kMinus ⟨n.val + 1, by omega⟩ * v ⟨n.val + 1, by omega⟩ -
          (kPlus n + kMinus n + beta n) * v n =
          kPlus ⟨n.val - 1, by omega⟩ * v ⟨n.val - 1, by omega⟩ - kPlus n * v n +
          kMinus ⟨n.val + 1, by omega⟩ * v ⟨n.val + 1, by omega⟩ - kMinus n * v n -
          beta n * v n := by ring
      rw [heq, abs_mul, abs_of_nonneg (hkPlus _), abs_mul, abs_of_nonneg (hkMinus _)] at htri
      linarith
    · have hN_pos : 0 < N := by omega
      have hn_last : n = Fin.last N := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hn_last; rw [chainAdvDiffOp_last hN_pos, chainAdvDiffOp_last hN_pos]
      have hd : 0 ≤ kMinus (Fin.last N) + beta (Fin.last N) := by
        linarith [hkMinus (Fin.last N), hbeta (Fin.last N)]
      have htri := abs_sub_add_le (v (Fin.last N))
        (kPlus ⟨N - 1, by omega⟩ * v ⟨N - 1, by omega⟩) 0
        (kMinus (Fin.last N) + beta (Fin.last N)) hd
      have heq : kPlus ⟨N - 1, by omega⟩ * v ⟨N - 1, by omega⟩ + 0 -
          (kMinus (Fin.last N) + beta (Fin.last N)) * v (Fin.last N) =
          kPlus ⟨N - 1, by omega⟩ * v ⟨N - 1, by omega⟩ -
          kMinus (Fin.last N) * v (Fin.last N) - beta (Fin.last N) * v (Fin.last N) := by ring
      rw [heq, abs_mul, abs_of_nonneg (hkPlus _), abs_zero] at htri; linarith
    · have hn_zero : n = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hn_zero; rw [chainAdvDiffOp_zero hN, chainAdvDiffOp_zero hN]
      have hd : 0 ≤ kPlus 0 + beta 0 := by linarith [hkPlus 0, hbeta 0]
      have htri := abs_sub_add_le (v 0) 0
        (kMinus ⟨1, by omega⟩ * v ⟨1, by omega⟩) (kPlus 0 + beta 0) hd
      have heq : 0 + kMinus ⟨1, by omega⟩ * v ⟨1, by omega⟩ - (kPlus 0 + beta 0) * v 0 =
          -(kPlus 0 * v 0) + kMinus ⟨1, by omega⟩ * v ⟨1, by omega⟩ - beta 0 * v 0 := by ring
      rw [heq, abs_zero, abs_mul, abs_of_nonneg (hkMinus _)] at htri; linarith
    · have hN0 : N = 0 := by omega
      subst hN0; have hn0 : n = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hn0; simp only [chainAdvDiffOp_zero_eq, neg_neg, abs_neg, abs_mul,
        abs_of_nonneg (hbeta 0)]
      exact le_rfl
  calc
    ∑ n : Fin (N + 1), beta n * |v n|
        = ∑ n : Fin (N + 1), (-chainAdvDiffOp N kPlus kMinus beta (fun m ↦ |v m|) n) := by
          rw [Finset.sum_neg_distrib, sum_chainAdvDiffOp, neg_neg]
    _ ≤ ∑ n : Fin (N + 1), |chainAdvDiffOp N kPlus kMinus beta v n| :=
          Finset.sum_le_sum fun n _ ↦ hpoint n

/-- Column-diagonal-dominance `ℓ¹` a priori estimate for `chainAdvDiffOp`: when `kPlus ≥ 0`,
`kMinus ≥ 0`, and `0 < beta`,
`∑ n, beta n * |v n| ≤ ∑ n, |chainAdvDiffOp N kPlus kMinus beta v n|`. -/
theorem sum_mul_abs_le_sum_abs_chainAdvDiffOp {N : ℕ} {kPlus kMinus beta : Fin (N + 1) → ℝ}
    (hkPlus : ∀ n, 0 ≤ kPlus n) (hkMinus : ∀ n, 0 ≤ kMinus n) (hbeta : ∀ n, 0 < beta n)
    (v : Fin (N + 1) → ℝ) :
    ∑ n : Fin (N + 1), beta n * |v n| ≤
      ∑ n : Fin (N + 1), |chainAdvDiffOp N kPlus kMinus beta v n| :=
  sum_mul_abs_le_sum_abs_chainAdvDiffOp_aux hkPlus hkMinus (fun n ↦ (hbeta n).le) v

/-- Positivity preservation for `chainAdvDiffOp`: if `kPlus ≥ 0`, `kMinus ≥ 0`, `0 < beta`, and
`-chainAdvDiffOp N kPlus kMinus beta v ≥ 0` componentwise, then `v ≥ 0` componentwise. -/
theorem nonneg_of_neg_chainAdvDiffOp_nonneg {N : ℕ} {kPlus kMinus beta : Fin (N + 1) → ℝ}
    (hkPlus : ∀ n, 0 ≤ kPlus n) (hkMinus : ∀ n, 0 ≤ kMinus n) (hbeta : ∀ n, 0 < beta n)
    {v : Fin (N + 1) → ℝ} (hneg : ∀ n, 0 ≤ -chainAdvDiffOp N kPlus kMinus beta v n) :
    ∀ n, 0 ≤ v n := by
  have hsum_le : ∑ n : Fin (N + 1), beta n * |v n| ≤ ∑ n : Fin (N + 1), beta n * v n := by
    calc
      ∑ n : Fin (N + 1), beta n * |v n|
          ≤ ∑ n : Fin (N + 1), |chainAdvDiffOp N kPlus kMinus beta v n| :=
            sum_mul_abs_le_sum_abs_chainAdvDiffOp hkPlus hkMinus hbeta v
      _ = ∑ n : Fin (N + 1), (-chainAdvDiffOp N kPlus kMinus beta v n) :=
            Finset.sum_congr rfl fun n _ ↦ by rw [← abs_neg, abs_of_nonneg (hneg n)]
      _ = ∑ n : Fin (N + 1), beta n * v n := by
            rw [Finset.sum_neg_distrib, sum_chainAdvDiffOp, neg_neg]
  have hdiff_nonneg : ∀ n ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ beta n * (|v n| - v n) :=
    fun n _ ↦ mul_nonneg (hbeta n).le (sub_nonneg.mpr (le_abs_self (v n)))
  have hdiff_sum_zero : ∑ n : Fin (N + 1), beta n * (|v n| - v n) = 0 :=
    le_antisymm (by simp only [mul_sub, Finset.sum_sub_distrib]; linarith)
      (Finset.sum_nonneg hdiff_nonneg)
  rw [Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg] at hdiff_sum_zero
  intro n
  have hn : beta n * (|v n| - v n) = 0 := hdiff_sum_zero n (Finset.mem_univ n)
  have heq : v n = |v n| := (sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (hbeta n).ne')).symm
  rw [heq]; exact abs_nonneg (v n)

private noncomputable def chainAdvDiffOpLinear (N : ℕ) (kPlus kMinus beta : Fin (N + 1) → ℝ) :
    (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ) where
  toFun := chainAdvDiffOp N kPlus kMinus beta
  map_add' u v := by ext n; exact chainAdvDiffOp_add N kPlus kMinus beta u v n
  map_smul' c v := by ext n; exact chainAdvDiffOp_smul N kPlus kMinus beta c v n

/-- Unique solvability of the steady finite-chain equation
`chainAdvDiffOp N kPlus kMinus beta u + src = 0` under uniform positive removal
`0 < βmin ≤ beta`. -/
theorem existsUnique_chainAdvDiffOp_steady {N : ℕ} {kPlus kMinus beta : Fin (N + 1) → ℝ}
    (hkPlus : ∀ n, 0 ≤ kPlus n) (hkMinus : ∀ n, 0 ≤ kMinus n) {βmin : ℝ} (hβmin : 0 < βmin)
    (hbeta : ∀ n, βmin ≤ beta n) (src : Fin (N + 1) → ℝ) :
    ∃! u : Fin (N + 1) → ℝ, ∀ n, chainAdvDiffOp N kPlus kMinus beta u n + src n = 0 := by
  let L := chainAdvDiffOpLinear N kPlus kMinus beta
  have hbeta_pos : ∀ n, 0 < beta n := fun n ↦ lt_of_lt_of_le hβmin (hbeta n)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_n : ∀ n, chainAdvDiffOp N kPlus kMinus beta v n = 0 := congr_fun hv
    have hsum := sum_mul_abs_le_sum_abs_chainAdvDiffOp hkPlus hkMinus hbeta_pos v
    have hzero : ∑ n : Fin (N + 1), |chainAdvDiffOp N kPlus kMinus beta v n| = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hv_n n, abs_zero]
    have hnonneg : ∀ n ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ beta n * |v n| :=
      fun n _ ↦ mul_nonneg (hbeta_pos n).le (abs_nonneg (v n))
    have hsum_zero : ∑ n : Fin (N + 1), beta n * |v n| = 0 :=
      le_antisymm (hsum.trans hzero.le) (Finset.sum_nonneg hnonneg)
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hsum_zero
    ext n
    have hn : beta n * |v n| = 0 := hsum_zero n (Finset.mem_univ n)
    exact abs_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (hbeta_pos n).ne')
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  have hbij : Function.Bijective L := ⟨hinj, hsurj⟩
  obtain ⟨u, hu, huniq⟩ := hbij.existsUnique (-src)
  have hu_n : ∀ n, chainAdvDiffOp N kPlus kMinus beta u n = -src n := congr_fun hu
  refine ⟨u, fun n ↦ ?_, fun w hw ↦ huniq w (by ext n; exact eq_neg_of_add_eq_zero_left (hw n))⟩
  rw [hu_n n, neg_add_cancel]

/-- Nonnegativity of steady finite-chain solutions under nonnegative forcing `0 ≤ src`. -/
theorem nonneg_of_chainAdvDiffOp_add_eq_zero {N : ℕ} {kPlus kMinus beta : Fin (N + 1) → ℝ}
    (hkPlus : ∀ n, 0 ≤ kPlus n) (hkMinus : ∀ n, 0 ≤ kMinus n) {βmin : ℝ} (hβmin : 0 < βmin)
    (hbeta : ∀ n, βmin ≤ beta n) {src u : Fin (N + 1) → ℝ}
    (hu : ∀ n, chainAdvDiffOp N kPlus kMinus beta u n + src n = 0)
    (hsrc : ∀ n, 0 ≤ src n) : ∀ n, 0 ≤ u n := by
  refine nonneg_of_neg_chainAdvDiffOp_nonneg hkPlus hkMinus
    (fun n ↦ lt_of_lt_of_le hβmin (hbeta n)) fun n ↦ ?_
  rw [neg_eq_of_add_eq_zero_right (hu n)]; exact hsrc n

/-- `ℓ¹` residual stability bound for `chainAdvDiffOp`: if `u` solves
`chainAdvDiffOp N kPlus kMinus beta u + src = 0` and `0 < βmin ≤ beta`, then for every `w`,
`βmin * ∑ n, |u n - w n| ≤ ∑ n, |chainAdvDiffOp N kPlus kMinus beta w n + src n|`. -/
theorem sum_abs_sub_le_of_chainAdvDiffOp_res {N : ℕ} {kPlus kMinus beta : Fin (N + 1) → ℝ}
    (hkPlus : ∀ n, 0 ≤ kPlus n) (hkMinus : ∀ n, 0 ≤ kMinus n) {βmin : ℝ} (hβmin : 0 < βmin)
    (hbeta : ∀ n, βmin ≤ beta n) {src u : Fin (N + 1) → ℝ}
    (hu : ∀ n, chainAdvDiffOp N kPlus kMinus beta u n + src n = 0) (w : Fin (N + 1) → ℝ) :
    βmin * ∑ n : Fin (N + 1), |u n - w n| ≤
      ∑ n : Fin (N + 1), |chainAdvDiffOp N kPlus kMinus beta w n + src n| := by
  have hbeta_pos : ∀ n, 0 < beta n := fun n ↦ lt_of_lt_of_le hβmin (hbeta n)
  have hres : ∀ n : Fin (N + 1), chainAdvDiffOp N kPlus kMinus beta (w - u) n =
      chainAdvDiffOp N kPlus kMinus beta w n + src n :=
    fun n ↦ by rw [chainAdvDiffOp_sub]; linarith [hu n]
  calc
    βmin * ∑ n : Fin (N + 1), |u n - w n|
        = ∑ n : Fin (N + 1), βmin * |w n - u n| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [abs_sub_comm]
    _ ≤ ∑ n : Fin (N + 1), beta n * |w n - u n| :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (hbeta n) (abs_nonneg _)
    _ ≤ ∑ n : Fin (N + 1), |chainAdvDiffOp N kPlus kMinus beta (w - u) n| :=
          sum_mul_abs_le_sum_abs_chainAdvDiffOp hkPlus hkMinus hbeta_pos (w - u)
    _ = ∑ n : Fin (N + 1), |chainAdvDiffOp N kPlus kMinus beta w n + src n| :=
          Finset.sum_congr rfl fun n _ ↦ by rw [hres n]

/-- Nontrivial benchmark witness on a 3-node finite chain (`N = 2`) with uniform positive rates:
the steady chain equation has a unique solution, and every solution for nonnegative forcing is
componentwise nonnegative. -/
theorem chainAdvDiffOp_witness_real :
    (∃! u : Fin 3 → ℝ, ∀ n, chainAdvDiffOp 2 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) u n + 1 = 0) ∧
      ∀ u : Fin 3 → ℝ, (∀ n, chainAdvDiffOp 2 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) u n + 1 = 0) →
        ∀ n, 0 ≤ u n :=
  ⟨existsUnique_chainAdvDiffOp_steady (N := 2) (kPlus := fun _ ↦ 1) (kMinus := fun _ ↦ 2)
      (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_two) one_pos (fun _ ↦ le_rfl) (fun _ ↦ 1),
    fun _ hu ↦ nonneg_of_chainAdvDiffOp_add_eq_zero (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_le_two) one_pos (fun _ ↦ le_rfl) hu (fun _ ↦ zero_le_one)⟩

end FiniteChain

end NumericalAnalysis
