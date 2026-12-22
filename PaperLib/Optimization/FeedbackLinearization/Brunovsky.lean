/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Optimization.Control.TransferFunction

import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Brunovsky Canonical Form, Pole Placement, Routh–Hurwitz, and Separation Principle

This module develops the finite-dimensional linear control and observer theory for the `r`-th order
integrator chain (Brunovsky normal form) over `ℝ`, reusing `Matrix.HasRelativeDegree`,
`Matrix.IsControllable`, `Matrix.IsObservable`, `Matrix.IsHurwitzStable`,
`Matrix.IsControlledLinearTrajectory`, `Matrix.IsLuenbergerObserverTrajectory`, and the `3 × 3`
Routh–Hurwitz criterion from `PaperLib`:

1. **Brunovsky canonical matrices (`brunovskyA`, `brunovskyB`, `brunovskyC`, `brunovskyBCol`,
   `brunovskyCRow`)**: shift action `brunovskyA_mulVec`, Krylov powers `(A ^ k) *ᵥ b`, exact Markov
   parameters `markovParam_brunovsky`, relative degree `r` (`hasRelativeDegree_brunovsky`),
   Kalman controllability (`isControllable_brunovsky`), and Kalman observability
   (`isObservable_brunovsky`).
2. **Closed-loop state-feedback and Luenberger observer matrices**:
   `brunovskyStateFeedbackMatrix r K := brunovskyA r - vecMulVec (brunovskyB r) K` and
   `brunovskyObserverMatrix r L := brunovskyA r - vecMulVec L (brunovskyC r)`, together with the
   transpose-reversal conjugacy `transpose_brunovskyObserverMatrix_reindex`.
3. **Exact characteristic polynomials**:
   `charpoly_brunovskyStateFeedbackMatrix` and `charpoly_brunovskyObserverMatrix` for all `r : ℕ`.
4. **Arbitrary pole placement and Hurwitz stabilization**: unique gain synthesis realizing any
   monic polynomial of degree `r` (`existsUnique_brunovskyStateFeedback_charpoly_eq`,
   `existsUnique_brunovskyObserver_charpoly_eq`), arbitrary pole placement
   (`exists_brunovskyStateFeedback_poles`, `exists_brunovskyObserver_poles`), general-degree
   Hurwitz stabilization (`isHurwitzStable_of_charpoly_eq`,
   `exists_brunovskyStateFeedback_isHurwitzStable`, `exists_brunovskyObserver_isHurwitzStable`),
   real negative spectrum specialization, and standalone state-feedback setpoint tracking
   (`hasDerivAt_brunovskyTrackingError`, `exists_exp_decay_brunovskyTrackingError`,
   `tendsto_brunovskyTrackingError`, `tendsto_brunovskyOutputTracking_of_stateFeedback`).
5. **Exact `r = 3` Routh–Hurwitz criteria**:
   `isHurwitzStable_brunovskyStateFeedback_fin_three_iff` and
   `isHurwitzStable_brunovskyObserver_fin_three_iff`.
6. **General separation principle and coupled Brunovsky convergence**:
   block upper-triangular Hurwitz separation `isHurwitzStable_fromBlocks_zero₂₁_iff` via
   `Matrix.charpoly_fromBlocks_zero₂₁`, the coupled observer-feedback error ODE
   `hasDerivAt_coupledError_of_brunovskyObserverFeedback` (and setpoint-tracking counterpart),
   uniform exponential decay `exists_exp_decay_coupled_brunovsky`, and asymptotic convergence
   `tendsto_zero_coupled_brunovsky`.
7. **Concrete `Fin 3` witnesses**: positive triple-pole `-2` witnesses (`K = ![8, 12, 6]`,
   `L = ![6, 12, 8]`) and sharpness counterexamples (Hopf boundary `![1, 1, 1]`, strict Hopf
   violation `![2, 1, 1]`, and zero gain `0`).

## Main declarations

* `Matrix.brunovskyA`, `Matrix.brunovskyA_def`, `Matrix.brunovskyA_apply`,
  `Matrix.brunovskyB`, `Matrix.brunovskyB_def`, `Matrix.brunovskyB_apply`,
  `Matrix.brunovskyC`, `Matrix.brunovskyC_def`, `Matrix.brunovskyC_apply`,
  `Matrix.brunovskyBCol`, `Matrix.brunovskyBCol_def`, `Matrix.brunovskyBCol_apply`,
  `Matrix.brunovskyCRow`, `Matrix.brunovskyCRow_def`, `Matrix.brunovskyCRow_apply`,
  `Matrix.brunovskyA_mulVec`, `Matrix.brunovskyA_pow_mulVec_apply`,
  `Matrix.brunovskyA_mulVec_eq_zero_of_tail_zero`, `Matrix.brunovskyA_pow_mulVec_brunovskyB`,
  `Matrix.brunovskyA_pow_mulVec_brunovskyB_of_lt`, `Matrix.brunovskyA_pow_mulVec_brunovskyB_of_le`,
  `Matrix.markovParam_brunovsky`, `Matrix.hasRelativeDegree_brunovsky`,
  `Matrix.isControllable_brunovsky`, `Matrix.isObservable_brunovsky`.
* `Matrix.brunovskyStateFeedbackMatrix`, `Matrix.brunovskyStateFeedbackMatrix_def`,
  `Matrix.brunovskyStateFeedbackMatrix_apply`, `Matrix.brunovskyObserverMatrix`,
  `Matrix.brunovskyObserverMatrix_def`, `Matrix.brunovskyObserverMatrix_apply`,
  `Matrix.transpose_brunovskyObserverMatrix_reindex`,
  `Matrix.transpose_brunovskyStateFeedbackMatrix_reindex`.
* `Matrix.charpoly_brunovskyStateFeedbackMatrix`, `Matrix.charpoly_brunovskyObserverMatrix`.
* `Matrix.existsUnique_brunovskyStateFeedback_charpoly_eq`,
  `Matrix.existsUnique_brunovskyObserver_charpoly_eq`,
  `Matrix.exists_brunovskyStateFeedback_poles`, `Matrix.exists_brunovskyObserver_poles`,
  `Matrix.isHurwitzStable_of_charpoly_eq`,
  `Matrix.exists_brunovskyStateFeedback_isHurwitzStable`,
  `Matrix.exists_brunovskyObserver_isHurwitzStable`,
  `Matrix.isHurwitzStable_of_charpoly_eq_prod_sub`,
  `Matrix.spectrum_eq_range_of_charpoly_eq_prod_sub`,
  `Matrix.exists_brunovskyStateFeedback_isHurwitzStable_of_neg`,
  `Matrix.exists_brunovskyObserver_isHurwitzStable_of_neg`,
  `Matrix.hasDerivAt_brunovskyTrackingError`,
  `Matrix.exists_exp_decay_brunovskyTrackingError`,
  `Matrix.tendsto_brunovskyTrackingError`,
  `Matrix.tendsto_brunovskyOutputTracking_of_stateFeedback`.
* `Matrix.isHurwitzStable_brunovskyStateFeedback_fin_three_iff`,
  `Matrix.isHurwitzStable_brunovskyObserver_fin_three_iff`.
* `Matrix.isHurwitzStable_fromBlocks_zero₂₁_iff`, `Matrix.isHurwitzStable_fromBlocks_zero₁₂_iff`,
  `Matrix.hasDerivAt_coupledError_of_brunovskyObserverFeedback`,
  `Matrix.exists_exp_decay_coupled_brunovsky`, `Matrix.tendsto_zero_coupled_brunovsky`,
  `Matrix.hasDerivAt_coupledTrackingError_of_brunovskyObserverFeedback`,
  `Matrix.exists_exp_decay_coupled_tracking_brunovsky`,
  `Matrix.tendsto_coupled_tracking_brunovsky`.
* `Matrix.exists_fin_three_brunovsky_triple_pole_witness`,
  `Matrix.exists_fin_three_brunovsky_sharpness_witnesses`.

## References

* Alexey Starykh, *Nonlinear Control Synthesis for a Self-energizing Electro-Hydraulic Brake*,
  arXiv:1005.2694 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section


open PaperLib PaperLib.Matrix
open Filter Polynomial
open scoped Matrix Topology

namespace Matrix

/-! ### 1. Brunovsky Canonical Matrices, Relative Degree, Controllability, and Observability -/

section BrunovskyCanonical

/-- The `r × r` Brunovsky integrator-chain state matrix with `1` on the first superdiagonal
(`j = i + 1`) and `0` elsewhere. -/
def brunovskyA (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0

/-- Definitional unfolding of `Matrix.brunovskyA`. -/
theorem brunovskyA_def (r : ℕ) :
    brunovskyA r = Matrix.of fun i j : Fin r ↦ if i.val + 1 = j.val then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `Matrix.brunovskyA`. -/
@[simp, grind =]
theorem brunovskyA_apply (r : ℕ) (i j : Fin r) :
    brunovskyA r i j = if i.val + 1 = j.val then 1 else 0 := rfl

/-- The `r`-dimensional Brunovsky canonical input vector `[0, …, 0, 1]ᵀ`. -/
def brunovskyB (r : ℕ) : Fin r → ℝ :=
  fun i ↦ if i.val + 1 = r then 1 else 0

/-- Definitional unfolding of `Matrix.brunovskyB`. -/
theorem brunovskyB_def (r : ℕ) :
    brunovskyB r = fun i : Fin r ↦ if i.val + 1 = r then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `Matrix.brunovskyB`. -/
@[simp, grind =]
theorem brunovskyB_apply (r : ℕ) (i : Fin r) :
    brunovskyB r i = if i.val + 1 = r then 1 else 0 := rfl

/-- The `r`-dimensional Brunovsky canonical output vector `[1, 0, …, 0]`. -/
def brunovskyC (r : ℕ) : Fin r → ℝ :=
  fun i ↦ if i.val = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.brunovskyC`. -/
theorem brunovskyC_def (r : ℕ) :
    brunovskyC r = fun i : Fin r ↦ if i.val = 0 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `Matrix.brunovskyC`. -/
@[simp, grind =]
theorem brunovskyC_apply (r : ℕ) (i : Fin r) :
    brunovskyC r i = if i.val = 0 then 1 else 0 := rfl

/-- The `r × 1` Brunovsky input column matrix `Matrix.replicateCol (Fin 1) (brunovskyB r)`. -/
def brunovskyBCol (r : ℕ) : Matrix (Fin r) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) (brunovskyB r)

/-- Definitional unfolding of `Matrix.brunovskyBCol`. -/
theorem brunovskyBCol_def (r : ℕ) :
    brunovskyBCol r = Matrix.replicateCol (Fin 1) (brunovskyB r) := rfl

/-- Entrywise evaluation of `Matrix.brunovskyBCol`. -/
@[simp, grind =]
theorem brunovskyBCol_apply (r : ℕ) (i : Fin r) (j : Fin 1) :
    brunovskyBCol r i j = if i.val + 1 = r then 1 else 0 := rfl

/-- The `1 × r` Brunovsky output row matrix `Matrix.replicateRow (Fin 1) (brunovskyC r)`. -/
def brunovskyCRow (r : ℕ) : Matrix (Fin 1) (Fin r) ℝ :=
  Matrix.replicateRow (Fin 1) (brunovskyC r)

/-- Definitional unfolding of `Matrix.brunovskyCRow`. -/
theorem brunovskyCRow_def (r : ℕ) :
    brunovskyCRow r = Matrix.replicateRow (Fin 1) (brunovskyC r) := rfl

/-- Entrywise evaluation of `Matrix.brunovskyCRow`. -/
@[simp, grind =]
theorem brunovskyCRow_apply (r : ℕ) (i : Fin 1) (j : Fin r) :
    brunovskyCRow r i j = if j.val = 0 then 1 else 0 := rfl

/-- Action of `Matrix.brunovskyA r` on a vector `x : Fin r → ℝ`: each coordinate shifts upward
and the final coordinate maps to `0`. -/
theorem brunovskyA_mulVec (r : ℕ) (x : Fin r → ℝ) :
    brunovskyA r *ᵥ x = fun i ↦ if h : i.val + 1 < r then x ⟨i.val + 1, h⟩ else 0 := by
  ext i
  rw [mulVec, dotProduct]
  by_cases hi : i.val + 1 < r
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.val + 1, hi⟩]
    · simp
    · intro j _ hji
      have hne : i.val + 1 ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.val + 1 ≠ j.val := by omega
    simp [hne]

/-- Coordinatewise action of `(brunovskyA r) ^ k` on any vector `x : Fin r → ℝ`. -/
theorem brunovskyA_pow_mulVec_apply (r k : ℕ) (x : Fin r → ℝ) (i : Fin r) :
    ((brunovskyA r ^ k) *ᵥ x) i = if h : i.val + k < r then x ⟨i.val + k, h⟩ else 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, one_mulVec]
    simp [i.isLt]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, brunovskyA_mulVec]
    by_cases h1 : i.val + 1 < r
    · dsimp only
      rw [dite_eq_left h1, ih ⟨i.val + 1, h1⟩]
      by_cases h2 : i.val + 1 + k < r
      · rw [dite_eq_left h2, dite_eq_left (by omega)]
        congr 1; ext; dsimp; omega
      · rw [dite_eq_right h2, dite_eq_right (by omega)]
    · dsimp only
      rw [dite_eq_right h1, dite_eq_right (by omega)]

/-- Constant vectors supported in coordinate `0` (such as `[p*, 0, …, 0]ᵀ`) lie in the kernel of
`Matrix.brunovskyA r`. -/
theorem brunovskyA_mulVec_eq_zero_of_tail_zero {r : ℕ} {zRef : Fin r → ℝ}
    (hz : ∀ i : Fin r, 0 < i.val → zRef i = 0) :
    brunovskyA r *ᵥ zRef = 0 := by
  rw [brunovskyA_mulVec]
  ext i
  by_cases h : i.val + 1 < r
  · rw [dite_eq_left h, Pi.zero_apply]
    exact hz ⟨i.val + 1, h⟩ (Nat.succ_pos i.val)
  · rw [dite_eq_right h, Pi.zero_apply]

/-- Exact action of `(brunovskyA r) ^ k` on the canonical input vector `brunovskyB r`. -/
theorem brunovskyA_pow_mulVec_brunovskyB (r k : ℕ) :
    (brunovskyA r ^ k) *ᵥ brunovskyB r = fun i : Fin r ↦ if i.val + 1 + k = r then 1 else 0 := by
  ext i
  rw [brunovskyA_pow_mulVec_apply]
  by_cases h : i.val + k < r
  · rw [dite_eq_left h, brunovskyB_apply]
    have heq : (i.val + k + 1 = r) ↔ (i.val + 1 + k = r) := by omega
    simp only [heq]
  · rw [dite_eq_right h]
    exact (ite_eq_right_iff.mpr fun heq ↦ by omega).symm

/-- For `k < r`, `(brunovskyA r ^ k) *ᵥ brunovskyB r` equals the standard basis vector
`Pi.single ⟨r - 1 - k, _⟩ 1`. -/
theorem brunovskyA_pow_mulVec_brunovskyB_of_lt {r k : ℕ} (hk : k < r) :
    (brunovskyA r ^ k) *ᵥ brunovskyB r = Pi.single ⟨r - 1 - k, by omega⟩ (1 : ℝ) := by
  ext i
  rw [brunovskyA_pow_mulVec_brunovskyB, Pi.single_apply]
  have hiff : (i = ⟨r - 1 - k, by omega⟩) ↔ (i.val + 1 + k = r) := by
    rw [Fin.ext_iff]
    dsimp
    omega
  by_cases h : i.val + 1 + k = r
  · dsimp only
    rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · dsimp only
    rw [ite_eq_right h, ite_eq_right (fun hi ↦ h (hiff.mp hi))]

/-- For `r ≤ k`, `(brunovskyA r ^ k) *ᵥ brunovskyB r = 0`. -/
theorem brunovskyA_pow_mulVec_brunovskyB_of_le {r k : ℕ} (hk : r ≤ k) :
    (brunovskyA r ^ k) *ᵥ brunovskyB r = 0 := by
  ext i
  rw [brunovskyA_pow_mulVec_brunovskyB, Pi.zero_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- The `k`-th Markov parameter of `(brunovskyA r, brunovskyB r, brunovskyC r)` equals `1` if
`k + 1 = r` and `0` otherwise. -/
theorem markovParam_brunovsky (r k : ℕ) :
    markovParam (brunovskyA r) (brunovskyB r) (brunovskyC r) k =
      if k + 1 = r then 1 else 0 := by
  rw [markovParam_def, brunovskyA_pow_mulVec_brunovskyB, dotProduct]
  cases r with
  | zero => simp
  | succ d =>
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · simp [brunovskyC_apply, add_comm]
    · intro i _ hi
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [brunovskyC_apply, hi0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- For every `r > 0`, the Brunovsky canonical triple `(brunovskyA r, brunovskyB r, brunovskyC r)`
has exact relative degree `r`. -/
theorem hasRelativeDegree_brunovsky {r : ℕ} (hr : 0 < r) :
    HasRelativeDegree (brunovskyA r) (brunovskyB r) (brunovskyC r) r := by
  rw [hasRelativeDegree_iff]
  refine ⟨hr, fun k hk ↦ ?_, ?_⟩
  · rw [markovParam_brunovsky, ite_eq_right_iff]
    omega
  · rw [markovParam_brunovsky, ite_eq_left_iff.mpr (by omega)]
    exact one_ne_zero

/-- The Brunovsky pair `(brunovskyA r, brunovskyBCol r)` is Kalman controllable for every
`r : ℕ`. -/
theorem isControllable_brunovsky (r : ℕ) :
    IsControllable (brunovskyA r) (brunovskyBCol r) := by
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  rw [show x = ∑ i : Fin r, x i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) ?_
  have hB : brunovskyBCol r *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = brunovskyB r := by
    ext j
    simp [mulVec, dotProduct, brunovskyBCol_apply, brunovskyB_apply]
  have hpow : (brunovskyA r ^ (r - 1 - i.val) * brunovskyBCol r) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) =
      Pi.single i (1 : ℝ) := by
    rw [← mulVec_mulVec, hB, brunovskyA_pow_mulVec_brunovskyB_of_lt (by omega)]
    congr 1
    ext
    dsimp
    omega
  rw [← hpow]
  exact pow_mul_mulVec_mem_reachableSubmodule (brunovskyA r) (brunovskyBCol r) (r - 1 - i.val) _

/-- The Brunovsky pair `(brunovskyA r, brunovskyCRow r)` is Kalman observable for every `r : ℕ`. -/
theorem isObservable_brunovsky (r : ℕ) :
    IsObservable (brunovskyA r) (brunovskyCRow r) := by
  rw [isObservable_iff_forall_fin]
  intro v hv
  ext k
  have hk := congrFun (hv ⟨k.val, (Fintype.card_fin r).symm ▸ k.isLt⟩) 0
  rw [← mulVec_mulVec, mulVec, dotProduct, Finset.sum_eq_single (⟨0, k.pos⟩ : Fin r)] at hk
  · have hpow := brunovskyA_pow_mulVec_apply r k.val v ⟨0, k.pos⟩
    have hk_lt : (⟨0, k.pos⟩ : Fin r).val + k.val < r := by dsimp; omega
    rw [dite_eq_left hk_lt] at hpow
    simpa [brunovskyCRow_apply, hpow] using hk
  · intro j _ hj0
    have hj_ne : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    simp [brunovskyCRow_apply, hj_ne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end BrunovskyCanonical

/-! ### 2. Closed-Loop State-Feedback and Observer Matrices -/

section FeedbackAndObserverMatrices

/-- Closed-loop Brunovsky state-feedback matrix `A - b K` for gain row `K : Fin r → ℝ`. -/
def brunovskyStateFeedbackMatrix (r : ℕ) (K : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  brunovskyA r - vecMulVec (brunovskyB r) K

/-- Definitional unfolding of `Matrix.brunovskyStateFeedbackMatrix`. -/
theorem brunovskyStateFeedbackMatrix_def (r : ℕ) (K : Fin r → ℝ) :
    brunovskyStateFeedbackMatrix r K = brunovskyA r - vecMulVec (brunovskyB r) K := rfl

/-- Entrywise evaluation of `Matrix.brunovskyStateFeedbackMatrix`. -/
@[simp, grind =]
theorem brunovskyStateFeedbackMatrix_apply (r : ℕ) (K : Fin r → ℝ) (i j : Fin r) :
    brunovskyStateFeedbackMatrix r K i j =
      (if i.val + 1 = j.val then 1 else 0) - (if i.val + 1 = r then 1 else 0) * K j := rfl

/-- Closed-loop Brunovsky Luenberger observer error matrix `A - L cᵀ` for observer gain column
`L : Fin r → ℝ`. -/
def brunovskyObserverMatrix (r : ℕ) (L : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  brunovskyA r - vecMulVec L (brunovskyC r)

/-- Definitional unfolding of `Matrix.brunovskyObserverMatrix`. -/
theorem brunovskyObserverMatrix_def (r : ℕ) (L : Fin r → ℝ) :
    brunovskyObserverMatrix r L = brunovskyA r - vecMulVec L (brunovskyC r) := rfl

/-- Entrywise evaluation of `Matrix.brunovskyObserverMatrix`. -/
@[simp, grind =]
theorem brunovskyObserverMatrix_apply (r : ℕ) (L : Fin r → ℝ) (i j : Fin r) :
    brunovskyObserverMatrix r L i j =
      (if i.val + 1 = j.val then 1 else 0) - L i * (if j.val = 0 then 1 else 0) := rfl

/-- **Brunovsky observer-controller duality**: transposing `brunovskyObserverMatrix r L` and
reindexing both rows and columns by order reversal `Fin.revPerm` produces
`brunovskyStateFeedbackMatrix r (L ∘ Fin.rev)`. -/
theorem transpose_brunovskyObserverMatrix_reindex (r : ℕ) (L : Fin r → ℝ) :
    Matrix.reindex Fin.revPerm Fin.revPerm (brunovskyObserverMatrix r L)ᵀ =
      brunovskyStateFeedbackMatrix r (L ∘ Fin.rev) := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply, transpose_apply,
    brunovskyObserverMatrix_apply, brunovskyStateFeedbackMatrix_apply, Function.comp_apply,
    Fin.val_rev]
  have hi : i.val < r := i.isLt
  have hj : j.val < r := j.isLt
  have h1 : (r - (j.val + 1) + 1 = r - (i.val + 1)) ↔ (i.val + 1 = j.val) := by omega
  have h2 : (r - (i.val + 1) = 0) ↔ (i.val + 1 = r) := by omega
  simp only [h1, h2]
  ring

/-- Dual transpose-reversal conjugacy sending `brunovskyStateFeedbackMatrix r K` to
`brunovskyObserverMatrix r (K ∘ Fin.rev)`. -/
theorem transpose_brunovskyStateFeedbackMatrix_reindex (r : ℕ) (K : Fin r → ℝ) :
    Matrix.reindex Fin.revPerm Fin.revPerm (brunovskyStateFeedbackMatrix r K)ᵀ =
      brunovskyObserverMatrix r (K ∘ Fin.rev) := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply, transpose_apply,
    brunovskyStateFeedbackMatrix_apply, brunovskyObserverMatrix_apply, Function.comp_apply,
    Fin.val_rev]
  have hi : i.val < r := i.isLt
  have hj : j.val < r := j.isLt
  have h1 : (r - (j.val + 1) + 1 = r - (i.val + 1)) ↔ (i.val + 1 = j.val) := by omega
  have h2 : (r - (j.val + 1) + 1 = r) ↔ (j.val = 0) := by omega
  simp only [h1, h2]
  ring

private lemma brunovskyBCol_mulVec_feedback (r : ℕ) (K v : Fin r → ℝ) :
    brunovskyBCol r *ᵥ (fun _ : Fin 1 ↦ -(K ⬝ᵥ v)) = -(vecMulVec (brunovskyB r) K *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, brunovskyBCol_apply, brunovskyB_apply, vecMulVec_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul,
    Pi.neg_apply]
  rw [mul_neg, Finset.mul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

end FeedbackAndObserverMatrices

/-! ### 3. Exact Characteristic Polynomials and Arbitrary Pole Placement -/

section CharpolyAndPolePlacement

private lemma brunovskyStateFeedbackMatrix_eq_transpose_companion (r : ℕ) (K : Fin r → ℝ) :
    brunovskyStateFeedbackMatrix r K =
      (companion r (X ^ r + ∑ j : Fin r, C (K j) * X ^ (j : ℕ)))ᵀ := by
  ext i j
  rw [brunovskyStateFeedbackMatrix_apply, transpose_apply, companion_apply]
  have hi : i.val < r := i.isLt
  have hj : j.val < r := j.isLt
  by_cases hlt : i.val + 1 < r
  · rw [ite_eq_left hlt, ite_eq_right (Nat.ne_of_lt hlt), zero_mul, sub_zero]
    simp only [eq_comm]
  · have hlast : i.val + 1 = r := by omega
    have hne : i.val + 1 ≠ j.val := by omega
    rw [ite_eq_right hlt, ite_eq_right hne, ite_eq_left hlast, one_mul, zero_sub,
      coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hj), zero_add,
      coeff_sum_fin_C_mul_X_pow, dite_eq_left hj]

/-- **Exact characteristic polynomial of the Brunovsky state-feedback matrix** for every `r : ℕ`:
`(brunovskyStateFeedbackMatrix r K).charpoly = X ^ r + ∑ i : Fin r, C (K i) * X ^ (i : ℕ)`. -/
theorem charpoly_brunovskyStateFeedbackMatrix (r : ℕ) (K : Fin r → ℝ) :
    (brunovskyStateFeedbackMatrix r K).charpoly =
      X ^ r + ∑ i : Fin r, C (K i) * X ^ (i : ℕ) := by
  rw [brunovskyStateFeedbackMatrix_eq_transpose_companion, charpoly_transpose,
    charpoly_companion_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt k.isLt), zero_add,
    coeff_sum_fin_C_mul_X_pow, dite_eq_left k.isLt]

/-- **Exact characteristic polynomial of the Brunovsky observer matrix** for every `r : ℕ`:
`(brunovskyObserverMatrix r L).charpoly = X ^ r + ∑ i : Fin r, C (L i) * X ^ (r - 1 - i.1)`. -/
theorem charpoly_brunovskyObserverMatrix (r : ℕ) (L : Fin r → ℝ) :
    (brunovskyObserverMatrix r L).charpoly =
      X ^ r + ∑ i : Fin r, C (L i) * X ^ (r - 1 - i.val) := by
  rw [← charpoly_transpose, ← charpoly_reindex Fin.revPerm,
    transpose_brunovskyObserverMatrix_reindex, charpoly_brunovskyStateFeedbackMatrix]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
  congr 2
  have hi : i.val < r := i.isLt
  omega

private lemma monic_natDegree_eq_sum (r : ℕ) {p : ℝ[X]} (hp : p.Monic) (hdeg : p.natDegree = r) :
    X ^ r + ∑ i : Fin r, C (p.coeff i.val) * X ^ (i : ℕ) = p := by
  ext m
  rw [coeff_add, coeff_X_pow, coeff_sum_fin_C_mul_X_pow]
  rcases lt_trichotomy m r with hm | rfl | hm
  · rw [ite_eq_right hm.ne, zero_add, dite_eq_left hm]
  · rw [ite_eq_left rfl, dite_eq_right (Nat.lt_irrefl m), add_zero, ← hdeg, hp.coeff_natDegree]
  · rw [ite_eq_right hm.ne', zero_add, dite_eq_right (Nat.not_lt.mpr hm.le),
      (coeff_eq_zero_of_natDegree_lt (hdeg ▸ hm)).symm]

/-- **Unique Brunovsky state-feedback pole placement**: for any monic polynomial `p : ℝ[X]` of
`natDegree = r`, there is a unique feedback gain `K : Fin r → ℝ` with
`(brunovskyStateFeedbackMatrix r K).charpoly = p`. -/
theorem existsUnique_brunovskyStateFeedback_charpoly_eq {r : ℕ} {p : ℝ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = r) :
    ∃! K : Fin r → ℝ, (brunovskyStateFeedbackMatrix r K).charpoly = p := by
  refine ⟨fun i ↦ p.coeff i.val, ?_, fun K' hK' ↦ ?_⟩
  · dsimp only
    rw [charpoly_brunovskyStateFeedbackMatrix]
    exact monic_natDegree_eq_sum r hp hdeg
  · ext i
    have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff i.val) hK'
    rw [charpoly_brunovskyStateFeedbackMatrix, coeff_add, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt i.isLt), zero_add, coeff_sum_fin_C_mul_X_pow,
      dite_eq_left i.isLt] at hcoeff
    exact hcoeff

/-- **Unique Brunovsky observer pole placement**: for any monic polynomial `p : ℝ[X]` of
`natDegree = r`, there is a unique observer gain `L : Fin r → ℝ` with
`(brunovskyObserverMatrix r L).charpoly = p`. -/
theorem existsUnique_brunovskyObserver_charpoly_eq {r : ℕ} {p : ℝ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = r) :
    ∃! L : Fin r → ℝ, (brunovskyObserverMatrix r L).charpoly = p := by
  refine ⟨fun i ↦ p.coeff (r - 1 - i.val), ?_, fun L' hL' ↦ ?_⟩
  · dsimp only
    rw [charpoly_brunovskyObserverMatrix]
    have hsum : ∑ i : Fin r, C (p.coeff (r - 1 - i.val)) * X ^ (r - 1 - i.val) =
        ∑ j : Fin r, C (p.coeff j.val) * X ^ (j : ℕ) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
      have hi : i.val < r := i.isLt
      rw [Fin.revPerm_apply, Fin.val_rev, show r - 1 - i.val = r - (i.val + 1) by omega]
    rw [hsum]
    exact monic_natDegree_eq_sum r hp hdeg
  · ext i
    have hlt : r - 1 - i.val < r := by omega
    have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (r - 1 - i.val)) hL'
    rw [charpoly_brunovskyObserverMatrix, coeff_add, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt hlt), zero_add, finsetSum_coeff] at hcoeff
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      exact ite_eq_right fun h ↦ hji (Fin.ext (by omega))
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private lemma monic_prod_sub_C {r : ℕ} (lam : Fin r → ℝ) :
    (∏ i : Fin r, (X - C (lam i))).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (lam i)

private lemma natDegree_prod_sub_C {r : ℕ} (lam : Fin r → ℝ) :
    (∏ i : Fin r, (X - C (lam i))).natDegree = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_succ, (monic_X_sub_C (lam 0)).natDegree_mul (monic_prod_sub_C _),
      natDegree_X_sub_C, ih (fun i ↦ lam i.succ), add_comm]

/-- **Arbitrary Brunovsky state-feedback pole placement**: for any prescribed poles
`lam : Fin r → ℝ`, there exists `K : Fin r → ℝ` realizing
`(brunovskyStateFeedbackMatrix r K).charpoly = ∏ i : Fin r, (X - C (lam i))`. -/
theorem exists_brunovskyStateFeedback_poles (r : ℕ) (lam : Fin r → ℝ) :
    ∃ K : Fin r → ℝ, (brunovskyStateFeedbackMatrix r K).charpoly = ∏ i : Fin r, (X - C (lam i)) :=
  (existsUnique_brunovskyStateFeedback_charpoly_eq
    (monic_prod_sub_C lam) (natDegree_prod_sub_C lam)).exists

/-- **Arbitrary Brunovsky observer pole placement**: for any prescribed poles
`lam : Fin r → ℝ`, there exists `L : Fin r → ℝ` realizing
`(brunovskyObserverMatrix r L).charpoly = ∏ i : Fin r, (X - C (lam i))`. -/
theorem exists_brunovskyObserver_poles (r : ℕ) (lam : Fin r → ℝ) :
    ∃ L : Fin r → ℝ, (brunovskyObserverMatrix r L).charpoly = ∏ i : Fin r, (X - C (lam i)) :=
  (existsUnique_brunovskyObserver_charpoly_eq
    (monic_prod_sub_C lam) (natDegree_prod_sub_C lam)).exists

/-- If the characteristic polynomial of `M : Matrix (Fin r) (Fin r) ℝ` equals `p : ℝ[X]` and every
complex root of `p` has strictly negative real part, then `M` is Hurwitz stable. -/
theorem isHurwitzStable_of_charpoly_eq {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} {p : ℝ[X]}
    (hchar : M.charpoly = p) (hp : ∀ z : ℂ, aeval z p = 0 → z.re < 0) :
    M.IsHurwitzStable := by
  rw [isHurwitzStable_iff, hchar]
  exact hp

/-- **General Hurwitz stabilization by Brunovsky state feedback**: for any monic polynomial
`p : ℝ[X]` of degree `r` whose complex roots all have strictly negative real part, there exists a
state-feedback gain `K : Fin r → ℝ` realizing `(brunovskyStateFeedbackMatrix r K).charpoly = p`
and making `brunovskyStateFeedbackMatrix r K` Hurwitz stable. -/
theorem exists_brunovskyStateFeedback_isHurwitzStable {r : ℕ} {p : ℝ[X]}
    (hp_monic : p.Monic) (hdeg : p.natDegree = r)
    (hp : ∀ z : ℂ, aeval z p = 0 → z.re < 0) :
    ∃ K : Fin r → ℝ,
      (brunovskyStateFeedbackMatrix r K).charpoly = p ∧
        (brunovskyStateFeedbackMatrix r K).IsHurwitzStable := by
  obtain ⟨K, hchar⟩ := (existsUnique_brunovskyStateFeedback_charpoly_eq hp_monic hdeg).exists
  exact ⟨K, hchar, isHurwitzStable_of_charpoly_eq hchar hp⟩

/-- **General Hurwitz stabilization by Brunovsky Luenberger observer**: for any monic polynomial
`p : ℝ[X]` of degree `r` whose complex roots all have strictly negative real part, there exists an
observer gain `L : Fin r → ℝ` realizing `(brunovskyObserverMatrix r L).charpoly = p` and making
`brunovskyObserverMatrix r L` Hurwitz stable. -/
theorem exists_brunovskyObserver_isHurwitzStable {r : ℕ} {p : ℝ[X]}
    (hp_monic : p.Monic) (hdeg : p.natDegree = r)
    (hp : ∀ z : ℂ, aeval z p = 0 → z.re < 0) :
    ∃ L : Fin r → ℝ,
      (brunovskyObserverMatrix r L).charpoly = p ∧
        (brunovskyObserverMatrix r L).IsHurwitzStable := by
  obtain ⟨L, hchar⟩ := (existsUnique_brunovskyObserver_charpoly_eq hp_monic hdeg).exists
  exact ⟨L, hchar, isHurwitzStable_of_charpoly_eq hchar hp⟩

/-- If the characteristic polynomial of `M : Matrix (Fin r) (Fin r) ℝ` splits into real linear
factors `∏ i : Fin r, (X - C (lam i))` with `∀ i, lam i < 0`, then `M` is Hurwitz stable and
every complex characteristic root is real and strictly negative. -/
theorem isHurwitzStable_of_charpoly_eq_prod_sub {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    {lam : Fin r → ℝ} (hchar : M.charpoly = ∏ i : Fin r, (X - C (lam i)))
    (hlam : ∀ i, lam i < 0) :
    M.IsHurwitzStable ∧ ∀ z : ℂ, aeval z M.charpoly = 0 → z.im = 0 ∧ z.re < 0 := by
  have hroot : ∀ z : ℂ, aeval z M.charpoly = 0 → ∃ i : Fin r, z = (lam i : ℂ) := by
    intro z hz
    rw [hchar, map_prod] at hz
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, map_sub, aeval_X, aeval_C] at hz
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, sub_eq_zero.mp hi⟩
  refine ⟨isHurwitzStable_iff.mpr fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hroot z hz
    simpa only [Complex.ofReal_re] using hlam i
  · obtain ⟨i, rfl⟩ := hroot z hz
    exact ⟨Complex.ofReal_im (lam i), by simpa only [Complex.ofReal_re] using hlam i⟩

/-- If `M.charpoly = ∏ i : Fin r, (X - C (lam i))`, then `spectrum ℝ M = Set.range lam`. -/
theorem spectrum_eq_range_of_charpoly_eq_prod_sub {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    {lam : Fin r → ℝ} (hchar : M.charpoly = ∏ i : Fin r, (X - C (lam i))) :
    spectrum ℝ M = Set.range lam := by
  ext μ
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, hchar, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- **Hurwitz stabilization by Brunovsky state feedback**: whenever `∀ i : Fin r, lam i < 0`,
there exists a state-feedback gain `K` realizing `∏ i, (X - C (lam i))`, making
`brunovskyStateFeedbackMatrix r K` Hurwitz stable with real negative spectrum `Set.range lam`. -/
theorem exists_brunovskyStateFeedback_isHurwitzStable_of_neg {r : ℕ} {lam : Fin r → ℝ}
    (hlam : ∀ i, lam i < 0) :
    ∃ K : Fin r → ℝ,
      (brunovskyStateFeedbackMatrix r K).charpoly = ∏ i : Fin r, (X - C (lam i)) ∧
      (brunovskyStateFeedbackMatrix r K).IsHurwitzStable ∧
      (∀ z : ℂ, aeval z (brunovskyStateFeedbackMatrix r K).charpoly = 0 →
        z.im = 0 ∧ z.re < 0) ∧
      spectrum ℝ (brunovskyStateFeedbackMatrix r K) = Set.range lam ∧
      ∀ μ ∈ spectrum ℝ (brunovskyStateFeedbackMatrix r K), μ < 0 := by
  obtain ⟨K, hK⟩ := exists_brunovskyStateFeedback_poles r lam
  obtain ⟨hH, hreal⟩ := isHurwitzStable_of_charpoly_eq_prod_sub hK hlam
  have hspec := spectrum_eq_range_of_charpoly_eq_prod_sub hK
  refine ⟨K, hK, hH, hreal, hspec, fun μ hμ ↦ ?_⟩
  rw [hspec] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact hlam i

/-- **Hurwitz stabilization by Brunovsky Luenberger observer**: whenever `∀ i : Fin r, lam i < 0`,
there exists an observer gain `L` realizing `∏ i, (X - C (lam i))`, making
`brunovskyObserverMatrix r L` Hurwitz stable with real negative spectrum `Set.range lam`. -/
theorem exists_brunovskyObserver_isHurwitzStable_of_neg {r : ℕ} {lam : Fin r → ℝ}
    (hlam : ∀ i, lam i < 0) :
    ∃ L : Fin r → ℝ,
      (brunovskyObserverMatrix r L).charpoly = ∏ i : Fin r, (X - C (lam i)) ∧
      (brunovskyObserverMatrix r L).IsHurwitzStable ∧
      (∀ z : ℂ, aeval z (brunovskyObserverMatrix r L).charpoly = 0 →
        z.im = 0 ∧ z.re < 0) ∧
      spectrum ℝ (brunovskyObserverMatrix r L) = Set.range lam ∧
      ∀ μ ∈ spectrum ℝ (brunovskyObserverMatrix r L), μ < 0 := by
  obtain ⟨L, hL⟩ := exists_brunovskyObserver_poles r lam
  obtain ⟨hH, hreal⟩ := isHurwitzStable_of_charpoly_eq_prod_sub hL hlam
  have hspec := spectrum_eq_range_of_charpoly_eq_prod_sub hL
  refine ⟨L, hL, hH, hreal, hspec, fun μ hμ ↦ ?_⟩
  rw [hspec] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact hlam i

/-- **Standalone state-feedback setpoint-tracking error ODE**: for any constant equilibrium
setpoint `zRef : Fin r → ℝ` satisfying `brunovskyA r *ᵥ zRef = 0` and any controlled Brunovsky
trajectory `z` under state feedback `u s = fun _ ↦ K ⬝ᵥ (zRef - z s)`, the tracking error
`t ↦ z t - zRef` solves the autonomous closed-loop ODE driven by
`brunovskyStateFeedbackMatrix r K`. -/
theorem hasDerivAt_brunovskyTrackingError {r : ℕ} {K : Fin r → ℝ} {zRef : Fin r → ℝ}
    (hzRef : brunovskyA r *ᵥ zRef = 0) {u : ℝ → Fin 1 → ℝ} {z : ℝ → Fin r → ℝ}
    (hz : IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z)
    (hu : ∀ s, u s = fun _ ↦ K ⬝ᵥ (zRef - z s)) (t : ℝ) :
    HasDerivAt (fun s ↦ z s - zRef) (brunovskyStateFeedbackMatrix r K *ᵥ (z t - zRef)) t := by
  refine ((isControlledLinearTrajectory_iff.1 hz t).sub_const zRef).congr_deriv ?_
  have hu_t : u t = fun _ ↦ -(K ⬝ᵥ (z t - zRef)) := by
    rw [hu t]
    ext j
    rw [dotProduct_sub, dotProduct_sub]
    ring
  rw [hu_t, brunovskyBCol_mulVec_feedback, brunovskyStateFeedbackMatrix_def, sub_mulVec]
  simp_rw [mulVec_sub]
  rw [hzRef, sub_zero]
  abel

/-- **Uniform exponential decay for Brunovsky state-feedback setpoint tracking**: when
`brunovskyStateFeedbackMatrix r K` is Hurwitz stable, there exist uniform constants `C > 0` and
`α > 0` such that `‖z t - zRef‖ ≤ C * Real.exp (-α * t) * ‖z 0 - zRef‖` for all `t ≥ 0` and
every equilibrium setpoint `zRef` with `brunovskyA r *ᵥ zRef = 0`. -/
theorem exists_exp_decay_brunovskyTrackingError {r : ℕ} {K : Fin r → ℝ}
    (hK : (brunovskyStateFeedbackMatrix r K).IsHurwitzStable) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (zRef : Fin r → ℝ), brunovskyA r *ᵥ zRef = 0 →
        ∀ (u : ℝ → Fin 1 → ℝ) (z : ℝ → Fin r → ℝ),
          IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z →
          (∀ s, u s = fun _ ↦ K ⬝ᵥ (zRef - z s)) →
          ‖z t - zRef‖ ≤ C * Real.exp (-α * t) * ‖z 0 - zRef‖ := by
  obtain ⟨C, α, hC, hα, hdecay⟩ := hK.exists_exp_decay
  exact ⟨C, α, hC, hα, fun t ht zRef hzRef u z hz hu ↦
    hdecay t ht (fun s ↦ z s - zRef) (hasDerivAt_brunovskyTrackingError hzRef hz hu)⟩

/-- **Asymptotic convergence for Brunovsky state-feedback setpoint tracking**: when
`brunovskyStateFeedbackMatrix r K` is Hurwitz stable and `brunovskyA r *ᵥ zRef = 0`, the error
`z t - zRef` converges to `0`, the state `z t` converges to `zRef`, and the scalar output
`(brunovskyCRow r *ᵥ z t) 0` converges to `(brunovskyCRow r *ᵥ zRef) 0` as `t → +∞`. -/
theorem tendsto_brunovskyTrackingError {r : ℕ} {K : Fin r → ℝ}
    (hK : (brunovskyStateFeedbackMatrix r K).IsHurwitzStable)
    {zRef : Fin r → ℝ} (hzRef : brunovskyA r *ᵥ zRef = 0)
    {u : ℝ → Fin 1 → ℝ} {z : ℝ → Fin r → ℝ}
    (hz : IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z)
    (hu : ∀ s, u s = fun _ ↦ K ⬝ᵥ (zRef - z s)) :
    Tendsto (fun t ↦ z t - zRef) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 zRef) ∧
      Tendsto (fun t ↦ (brunovskyCRow r *ᵥ z t) 0) atTop (𝓝 ((brunovskyCRow r *ᵥ zRef) 0)) := by
  have herr : Tendsto (fun t ↦ z t - zRef) atTop (𝓝 0) :=
    hK.tendsto_atTop_zero (hasDerivAt_brunovskyTrackingError hzRef hz hu)
  have hz_lim : Tendsto z atTop (𝓝 zRef) := by
    have hadd : (fun t ↦ (z t - zRef) + zRef) = z := by funext t; abel
    simpa only [hadd, zero_add] using herr.add_const zRef
  have hmul : Tendsto (fun t ↦ brunovskyCRow r *ᵥ z t) atTop (𝓝 (brunovskyCRow r *ᵥ zRef)) :=
    (LinearMap.toContinuousLinearMap
      (brunovskyCRow r).mulVecLin).continuous.continuousAt.tendsto.comp hz_lim
  exact ⟨herr, hz_lim, (tendsto_pi_nhds.1 hmul) 0⟩

/-- **Exponential step-reference output tracking for Brunovsky state feedback (`0 < r`)**:
for any constant output reference `yRef : ℝ`, setting `zRef := yRef • brunovskyC r` yields
`brunovskyA r *ᵥ zRef = 0` and `(brunovskyCRow r *ᵥ zRef) 0 = yRef`, so under Hurwitz-stable
state feedback `u s = fun _ ↦ K ⬝ᵥ (yRef • brunovskyC r - z s)`, `z t` converges exponentially
to `yRef • brunovskyC r` and `(brunovskyCRow r *ᵥ z t) 0` converges to `yRef`. -/
theorem tendsto_brunovskyOutputTracking_of_stateFeedback {r : ℕ} (hr : 0 < r) {K : Fin r → ℝ}
    (hK : (brunovskyStateFeedbackMatrix r K).IsHurwitzStable) (yRef : ℝ)
    {u : ℝ → Fin 1 → ℝ} {z : ℝ → Fin r → ℝ}
    (hz : IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z)
    (hu : ∀ s, u s = fun _ ↦ K ⬝ᵥ (yRef • brunovskyC r - z s)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖z t - yRef • brunovskyC r‖ ≤ C * Real.exp (-α * t) * ‖z 0 - yRef • brunovskyC r‖) ∧
      Tendsto z atTop (𝓝 (yRef • brunovskyC r)) ∧
      Tendsto (fun t ↦ (brunovskyCRow r *ᵥ z t) 0) atTop (𝓝 yRef) := by
  have hzRef : brunovskyA r *ᵥ (yRef • brunovskyC r) = 0 := by
    refine brunovskyA_mulVec_eq_zero_of_tail_zero fun i hi ↦ ?_
    simp [brunovskyC_apply, hi.ne']
  have hyRef : (brunovskyCRow r *ᵥ (yRef • brunovskyC r)) 0 = yRef := by
    rw [mulVec, dotProduct, Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
    · simp [brunovskyCRow_apply, brunovskyC_apply]
    · intro j _ hj0
      have hj_ne : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp [brunovskyCRow_apply, hj_ne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  obtain ⟨C, α, hC, hα, hdecay⟩ := exists_exp_decay_brunovskyTrackingError hK
  obtain ⟨_, hz_lim, hy_lim⟩ := tendsto_brunovskyTrackingError hK hzRef hz hu
  rw [hyRef] at hy_lim
  exact ⟨C, α, hC, hα, fun t ht ↦ hdecay t ht (yRef • brunovskyC r) hzRef u z hz hu,
    hz_lim, hy_lim⟩

end CharpolyAndPolePlacement

/-! ### 4. Exact `r = 3` Routh–Hurwitz Criteria -/

section FinThreeRouthHurwitz

/-- **Exact `r = 3` Routh–Hurwitz criterion for Brunovsky state feedback**:
`brunovskyStateFeedbackMatrix 3 K` is Hurwitz stable if and only if
`0 < K 2 ∧ 0 < K 1 ∧ 0 < K 0 ∧ K 0 < K 2 * K 1`. -/
theorem isHurwitzStable_brunovskyStateFeedback_fin_three_iff (K : Fin 3 → ℝ) :
    (brunovskyStateFeedbackMatrix 3 K).IsHurwitzStable ↔
      0 < K 2 ∧ 0 < K 1 ∧ 0 < K 0 ∧ K 0 < K 2 * K 1 := by
  have hchar :
      (brunovskyStateFeedbackMatrix 3 K).charpoly =
        X ^ 3 + C (K 2) * X ^ 2 + C (K 1) * X + C (K 0) := by
    rw [charpoly_brunovskyStateFeedbackMatrix, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two]
    ring
  exact isHurwitzStable_fin_three_iff_of_charpoly hchar

/-- **Exact `r = 3` Routh–Hurwitz criterion for Brunovsky Luenberger observer**:
`brunovskyObserverMatrix 3 L` is Hurwitz stable if and only if
`0 < L 0 ∧ 0 < L 1 ∧ 0 < L 2 ∧ L 2 < L 0 * L 1`. -/
theorem isHurwitzStable_brunovskyObserver_fin_three_iff (L : Fin 3 → ℝ) :
    (brunovskyObserverMatrix 3 L).IsHurwitzStable ↔
      0 < L 0 ∧ 0 < L 1 ∧ 0 < L 2 ∧ L 2 < L 0 * L 1 := by
  have hchar :
      (brunovskyObserverMatrix 3 L).charpoly =
        X ^ 3 + C (L 0) * X ^ 2 + C (L 1) * X + C (L 2) := by
    rw [charpoly_brunovskyObserverMatrix, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceSub, pow_zero,
      mul_one, pow_one]
    ring
  exact isHurwitzStable_fin_three_iff_of_charpoly hchar

end FinThreeRouthHurwitz

/-! ### 5. General Separation Principle and Coupled Brunovsky Observer-Feedback Convergence -/

section SeparationPrinciple

/-- **General block upper-triangular separation principle**: for any square real matrices
`A₁ : Matrix ι₁ ι₁ ℝ`, `A₂ : Matrix ι₂ ι₂ ℝ` and coupling block `B₁₂ : Matrix ι₁ ι₂ ℝ`,
the block matrix `fromBlocks A₁ B₁₂ 0 A₂` is Hurwitz stable if and only if both `A₁` and `A₂`
are Hurwitz stable. -/
theorem isHurwitzStable_fromBlocks_zero₂₁_iff
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁ : Matrix ι₁ ι₁ ℝ) (B₁₂ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₂ ι₂ ℝ) :
    (fromBlocks A₁ B₁₂ 0 A₂).IsHurwitzStable ↔ A₁.IsHurwitzStable ∧ A₂.IsHurwitzStable := by
  simp only [isHurwitzStable_iff, Matrix.charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero,
    or_imp, forall_and]

/-- **Block lower-triangular separation principle**: `(fromBlocks A₁ 0 B₂₁ A₂).IsHurwitzStable`
if and only if `A₁.IsHurwitzStable ∧ A₂.IsHurwitzStable`. -/
theorem isHurwitzStable_fromBlocks_zero₁₂_iff
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁ : Matrix ι₁ ι₁ ℝ) (B₂₁ : Matrix ι₂ ι₁ ℝ) (A₂ : Matrix ι₂ ι₂ ℝ) :
    (fromBlocks A₁ 0 B₂₁ A₂).IsHurwitzStable ↔ A₁.IsHurwitzStable ∧ A₂.IsHurwitzStable := by
  simp only [isHurwitzStable_iff, Matrix.charpoly_fromBlocks_zero₁₂, map_mul, mul_eq_zero,
    or_imp, forall_and]

private lemma brunovsky_replicateCol_mul_row (r : ℕ) (L : Fin r → ℝ) :
    Matrix.replicateCol (Fin 1) L * brunovskyCRow r = vecMulVec L (brunovskyC r) := by
  ext i j
  simp [Matrix.mul_apply, brunovskyCRow_apply, brunovskyC_apply, vecMulVec_apply]

private lemma fromBlocks_mulVec_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A₁₁ : Matrix ι₁ ι₁ ℝ) (A₁₂ : Matrix ι₁ ι₂ ℝ)
    (A₂₁ : Matrix ι₂ ι₁ ℝ) (A₂₂ : Matrix ι₂ ι₂ ℝ)
    (v₁ : ι₁ → ℝ) (v₂ : ι₂ → ℝ) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ Sum.elim v₁ v₂ =
      Sum.elim (A₁₁ *ᵥ v₁ + A₁₂ *ᵥ v₂) (A₂₁ *ᵥ v₁ + A₂₂ *ᵥ v₂) := by
  rw [← fromRows_fromCols_eq_fromBlocks, fromRows_mulVec, fromCols_mulVec_sumElim,
    fromCols_mulVec_sumElim]

private lemma isHurwitzStable_coupledBrunovsky {r : ℕ} {K L : Fin r → ℝ}
    (hK : (brunovskyStateFeedbackMatrix r K).IsHurwitzStable)
    (hL : (brunovskyObserverMatrix r L).IsHurwitzStable) :
    (fromBlocks (brunovskyStateFeedbackMatrix r K) (vecMulVec (brunovskyB r) K) 0
      (brunovskyObserverMatrix r L)).IsHurwitzStable :=
  (isHurwitzStable_fromBlocks_zero₂₁_iff _ _ _).mpr ⟨hK, hL⟩

private lemma tendsto_zero_components_of_sum_elim {r : ℕ} {a b : ℝ → Fin r → ℝ}
    (hlim : Tendsto (fun t ↦ Sum.elim (a t) (b t)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  have hcoord := tendsto_pi_nhds.1 hlim
  exact ⟨tendsto_pi_nhds.2 fun i ↦ by simpa using hcoord (Sum.inl i),
    tendsto_pi_nhds.2 fun i ↦ by simpa using hcoord (Sum.inr i)⟩

/-- **Coupled Brunovsky observer-feedback error ODE**: when `z` solves the Brunovsky plant
`IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z`, `zHat` solves the Luenberger
observer `IsLuenbergerObserverTrajectory (brunovskyA r) (brunovskyBCol r) (brunovskyCRow r)
(Matrix.replicateCol (Fin 1) L) u y zHat` with exact output `y t = brunovskyCRow r *ᵥ z t`, and
the controller applies estimated state feedback `u t = fun _ ↦ -(K ⬝ᵥ zHat t)`, the coupled error
`e t := Sum.elim (z t) (z t - zHat t)` solves the upper block-triangular autonomous linear ODE
with block diagonal `(brunovskyStateFeedbackMatrix r K, brunovskyObserverMatrix r L)`. -/
theorem hasDerivAt_coupledError_of_brunovskyObserverFeedback {r : ℕ} {K L : Fin r → ℝ}
    {u y : ℝ → Fin 1 → ℝ} {z zHat : ℝ → Fin r → ℝ}
    (hz : IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z)
    (hzHat : IsLuenbergerObserverTrajectory (brunovskyA r) (brunovskyBCol r)
      (brunovskyCRow r) (Matrix.replicateCol (Fin 1) L) u y zHat)
    (hy : ∀ s, y s = brunovskyCRow r *ᵥ z s)
    (hu : ∀ s, u s = fun _ ↦ -(K ⬝ᵥ zHat s)) (t : ℝ) :
    HasDerivAt (fun s ↦ Sum.elim (z s) (z s - zHat s))
      (fromBlocks (brunovskyStateFeedbackMatrix r K) (vecMulVec (brunovskyB r) K) 0
        (brunovskyObserverMatrix r L) *ᵥ Sum.elim (z t) (z t - zHat t)) t := by
  have hz_t := hasDerivAt_pi.1 ((isControlledLinearTrajectory_iff.1 hz) t)
  have herr_t := hasDerivAt_pi.1
    (hasDerivAt_sub_of_isLuenbergerObserverTrajectory hz hzHat hy t)
  rw [fromBlocks_mulVec_elim, zero_mulVec, zero_add]
  refine hasDerivAt_pi.2 fun p ↦ ?_
  cases p with
  | inl i =>
    refine (hz_t i).congr_deriv ?_
    have hcalc : brunovskyA r *ᵥ z t + brunovskyBCol r *ᵥ u t =
        brunovskyStateFeedbackMatrix r K *ᵥ z t + vecMulVec (brunovskyB r) K *ᵥ (z t - zHat t) := by
      rw [hu t, brunovskyBCol_mulVec_feedback, brunovskyStateFeedbackMatrix_def, sub_mulVec,
        mulVec_sub]
      abel
    exact congrFun hcalc i
  | inr i =>
    refine (herr_t i).congr_deriv ?_
    rw [brunovsky_replicateCol_mul_row, ← brunovskyObserverMatrix_def]
    rfl

/-- **Uniform exponential decay for coupled Brunovsky observer-feedback regulation**: if both
`brunovskyStateFeedbackMatrix r K` and `brunovskyObserverMatrix r L` are Hurwitz stable, there
exist uniform constants `C > 0` and `α > 0` such that every coupled trajectory `(z, zHat)` obeys
`‖Sum.elim (z t) (z t - zHat t)‖ ≤ C * Real.exp (-α * t) * ‖Sum.elim (z 0) (z 0 - zHat 0)‖`
for all `t ≥ 0`. -/
theorem exists_exp_decay_coupled_brunovsky {r : ℕ} {K L : Fin r → ℝ}
    (hK : (brunovskyStateFeedbackMatrix r K).IsHurwitzStable)
    (hL : (brunovskyObserverMatrix r L).IsHurwitzStable) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (u y : ℝ → Fin 1 → ℝ) (z zHat : ℝ → Fin r → ℝ),
        IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z →
        IsLuenbergerObserverTrajectory (brunovskyA r) (brunovskyBCol r)
          (brunovskyCRow r) (Matrix.replicateCol (Fin 1) L) u y zHat →
        (∀ s, y s = brunovskyCRow r *ᵥ z s) →
        (∀ s, u s = fun _ ↦ -(K ⬝ᵥ zHat s)) →
        ‖Sum.elim (z t) (z t - zHat t)‖ ≤
          C * Real.exp (-α * t) * ‖Sum.elim (z 0) (z 0 - zHat 0)‖ := by
  obtain ⟨C, α, hC, hα, hdecay⟩ := (isHurwitzStable_coupledBrunovsky hK hL).exists_exp_decay
  exact ⟨C, α, hC, hα, fun t ht u y z zHat hz hzHat hy hu ↦
    hdecay t ht (fun s ↦ Sum.elim (z s) (z s - zHat s))
      (hasDerivAt_coupledError_of_brunovskyObserverFeedback hz hzHat hy hu)⟩

/-- **Asymptotic convergence for coupled Brunovsky observer-feedback regulation**: when both
`brunovskyStateFeedbackMatrix r K` and `brunovskyObserverMatrix r L` are Hurwitz stable, the
coupled state-and-estimation error `Sum.elim (z t) (z t - zHat t)`, the plant state `z t`, and
the observer state `zHat t` all converge to `0` as `t → +∞`. -/
theorem tendsto_zero_coupled_brunovsky {r : ℕ} {K L : Fin r → ℝ}
    (hK : (brunovskyStateFeedbackMatrix r K).IsHurwitzStable)
    (hL : (brunovskyObserverMatrix r L).IsHurwitzStable)
    {u y : ℝ → Fin 1 → ℝ} {z zHat : ℝ → Fin r → ℝ}
    (hz : IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z)
    (hzHat : IsLuenbergerObserverTrajectory (brunovskyA r) (brunovskyBCol r)
      (brunovskyCRow r) (Matrix.replicateCol (Fin 1) L) u y zHat)
    (hy : ∀ s, y s = brunovskyCRow r *ᵥ z s)
    (hu : ∀ s, u s = fun _ ↦ -(K ⬝ᵥ zHat s)) :
    Tendsto (fun t ↦ Sum.elim (z t) (z t - zHat t)) atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 0) ∧ Tendsto zHat atTop (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ Sum.elim (z t) (z t - zHat t)) atTop (𝓝 0) :=
    (isHurwitzStable_coupledBrunovsky hK hL).tendsto_atTop_zero
      (hasDerivAt_coupledError_of_brunovskyObserverFeedback hz hzHat hy hu)
  obtain ⟨hz_lim, herr_lim⟩ := tendsto_zero_components_of_sum_elim hlim
  have hzHat_lim : Tendsto zHat atTop (𝓝 0) := by
    have hsub : (fun t ↦ z t - (z t - zHat t)) = zHat := by funext t; abel
    simpa [hsub, sub_zero] using hz_lim.sub herr_lim
  exact ⟨hlim, hz_lim, hzHat_lim⟩

/-- **Coupled Brunovsky setpoint-tracking error ODE**: for any constant equilibrium setpoint
`zRef : Fin r → ℝ` satisfying `brunovskyA r *ᵥ zRef = 0` (such as `[p*, 0, …, 0]ᵀ`), using
feedback `u s = fun _ ↦ K ⬝ᵥ (zRef - zHat s)` makes `Sum.elim (z t - zRef) (z t - zHat t)`
solve the same upper block-triangular autonomous linear ODE. -/
theorem hasDerivAt_coupledTrackingError_of_brunovskyObserverFeedback {r : ℕ} {K L : Fin r → ℝ}
    {zRef : Fin r → ℝ} (hzRef : brunovskyA r *ᵥ zRef = 0)
    {u y : ℝ → Fin 1 → ℝ} {z zHat : ℝ → Fin r → ℝ}
    (hz : IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z)
    (hzHat : IsLuenbergerObserverTrajectory (brunovskyA r) (brunovskyBCol r)
      (brunovskyCRow r) (Matrix.replicateCol (Fin 1) L) u y zHat)
    (hy : ∀ s, y s = brunovskyCRow r *ᵥ z s)
    (hu : ∀ s, u s = fun _ ↦ K ⬝ᵥ (zRef - zHat s)) (t : ℝ) :
    HasDerivAt (fun s ↦ Sum.elim (z s - zRef) (z s - zHat s))
      (fromBlocks (brunovskyStateFeedbackMatrix r K) (vecMulVec (brunovskyB r) K) 0
        (brunovskyObserverMatrix r L) *ᵥ Sum.elim (z t - zRef) (z t - zHat t)) t := by
  have hz_shift : IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u
      (fun s ↦ z s - zRef) := by
    rw [isControlledLinearTrajectory_iff]
    intro s
    refine ((isControlledLinearTrajectory_iff.1 hz s).sub_const zRef).congr_deriv ?_
    rw [mulVec_sub, hzRef, sub_zero]
  have hzHat_shift : IsLuenbergerObserverTrajectory (brunovskyA r) (brunovskyBCol r)
      (brunovskyCRow r) (Matrix.replicateCol (Fin 1) L) u
      (fun s ↦ y s - brunovskyCRow r *ᵥ zRef) (fun s ↦ zHat s - zRef) := by
    rw [isLuenbergerObserverTrajectory_iff]
    intro s
    refine ((isLuenbergerObserverTrajectory_iff.1 hzHat s).sub_const zRef).congr_deriv ?_
    simp only [mulVec_sub, hzRef, sub_zero]
    abel
  have hy_shift : ∀ s, y s - brunovskyCRow r *ᵥ zRef = brunovskyCRow r *ᵥ (z s - zRef) :=
    fun s ↦ by rw [hy s, mulVec_sub]
  have hu_shift : ∀ s, u s = fun _ ↦ -(K ⬝ᵥ (zHat s - zRef)) := fun s ↦ by
    rw [hu s]; ext j; rw [dotProduct_sub, dotProduct_sub]; ring
  have hsub (s : ℝ) : (z s - zRef) - (zHat s - zRef) = z s - zHat s := by abel
  have hres := hasDerivAt_coupledError_of_brunovskyObserverFeedback hz_shift hzHat_shift hy_shift
    hu_shift t
  simpa only [hsub] using hres

/-- **Uniform exponential decay for coupled Brunovsky setpoint tracking** around any equilibrium
`zRef` with `brunovskyA r *ᵥ zRef = 0`. -/
theorem exists_exp_decay_coupled_tracking_brunovsky {r : ℕ} {K L : Fin r → ℝ}
    (hK : (brunovskyStateFeedbackMatrix r K).IsHurwitzStable)
    (hL : (brunovskyObserverMatrix r L).IsHurwitzStable) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (zRef : Fin r → ℝ), brunovskyA r *ᵥ zRef = 0 →
        ∀ (u y : ℝ → Fin 1 → ℝ) (z zHat : ℝ → Fin r → ℝ),
          IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z →
          IsLuenbergerObserverTrajectory (brunovskyA r) (brunovskyBCol r)
            (brunovskyCRow r) (Matrix.replicateCol (Fin 1) L) u y zHat →
          (∀ s, y s = brunovskyCRow r *ᵥ z s) →
          (∀ s, u s = fun _ ↦ K ⬝ᵥ (zRef - zHat s)) →
          ‖Sum.elim (z t - zRef) (z t - zHat t)‖ ≤
            C * Real.exp (-α * t) * ‖Sum.elim (z 0 - zRef) (z 0 - zHat 0)‖ := by
  obtain ⟨C, α, hC, hα, hdecay⟩ := (isHurwitzStable_coupledBrunovsky hK hL).exists_exp_decay
  exact ⟨C, α, hC, hα, fun t ht zRef hzRef u y z zHat hz hzHat hy hu ↦
    hdecay t ht (fun s ↦ Sum.elim (z s - zRef) (z s - zHat s))
      (hasDerivAt_coupledTrackingError_of_brunovskyObserverFeedback hzRef hz hzHat hy hu)⟩

/-- **Asymptotic setpoint tracking for coupled Brunovsky observer-feedback control**: when both
`brunovskyStateFeedbackMatrix r K` and `brunovskyObserverMatrix r L` are Hurwitz stable and
`brunovskyA r *ᵥ zRef = 0`, both `z t` and `zHat t` converge to `zRef` as `t → +∞`. -/
theorem tendsto_coupled_tracking_brunovsky {r : ℕ} {K L : Fin r → ℝ}
    (hK : (brunovskyStateFeedbackMatrix r K).IsHurwitzStable)
    (hL : (brunovskyObserverMatrix r L).IsHurwitzStable)
    {zRef : Fin r → ℝ} (hzRef : brunovskyA r *ᵥ zRef = 0)
    {u y : ℝ → Fin 1 → ℝ} {z zHat : ℝ → Fin r → ℝ}
    (hz : IsControlledLinearTrajectory (brunovskyA r) (brunovskyBCol r) u z)
    (hzHat : IsLuenbergerObserverTrajectory (brunovskyA r) (brunovskyBCol r)
      (brunovskyCRow r) (Matrix.replicateCol (Fin 1) L) u y zHat)
    (hy : ∀ s, y s = brunovskyCRow r *ᵥ z s)
    (hu : ∀ s, u s = fun _ ↦ K ⬝ᵥ (zRef - zHat s)) :
    Tendsto z atTop (𝓝 zRef) ∧ Tendsto zHat atTop (𝓝 zRef) := by
  have hlim : Tendsto (fun t ↦ Sum.elim (z t - zRef) (z t - zHat t)) atTop (𝓝 0) :=
    (isHurwitzStable_coupledBrunovsky hK hL).tendsto_atTop_zero
      (hasDerivAt_coupledTrackingError_of_brunovskyObserverFeedback hzRef hz hzHat hy hu)
  obtain ⟨hz_sub, herr_lim⟩ := tendsto_zero_components_of_sum_elim hlim
  have hz_lim : Tendsto z atTop (𝓝 zRef) := by
    have hadd : (fun t ↦ (z t - zRef) + zRef) = z := by funext t; abel
    simpa [hadd] using hz_sub.add_const zRef
  have hzHat_lim : Tendsto zHat atTop (𝓝 zRef) := by
    have hsub : (fun t ↦ z t - (z t - zHat t)) = zHat := by funext t; abel
    simpa [hsub, sub_zero] using hz_lim.sub herr_lim
  exact ⟨hz_lim, hzHat_lim⟩

end SeparationPrinciple

/-! ### 6. Concrete `Fin 3` Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma charpoly_triple_neg_two_expand :
    ((X + C (2 : ℝ)) ^ 3 : ℝ[X]) = X ^ 3 + C 6 * X ^ 2 + C 12 * X + C 8 := by
  simp only [map_ofNat]
  ring

/-- Concrete `Fin 3` positive witness for Brunovsky canonical triple `(A, B, C)` and triple-pole
`-2` controller/observer design (`K = ![8, 12, 6]`, `L = ![6, 12, 8]`):
1. `HasRelativeDegree (brunovskyA 3) (brunovskyB 3) (brunovskyC 3) 3`,
   `IsControllable (brunovskyA 3) (brunovskyBCol 3)`, and
   `IsObservable (brunovskyA 3) (brunovskyCRow 3)`.
2. Both closed-loop matrices have characteristic polynomial `(X + C 2) ^ 3`, are Hurwitz stable,
   and have real negative spectrum `{-2}`.
3. The coupled `6 × 6` observer-feedback block matrix is Hurwitz stable. -/
theorem exists_fin_three_brunovsky_triple_pole_witness :
    let K : Fin 3 → ℝ := ![8, 12, 6]
    let L : Fin 3 → ℝ := ![6, 12, 8]
    HasRelativeDegree (brunovskyA 3) (brunovskyB 3) (brunovskyC 3) 3 ∧
      IsControllable (brunovskyA 3) (brunovskyBCol 3) ∧
      IsObservable (brunovskyA 3) (brunovskyCRow 3) ∧
      (brunovskyStateFeedbackMatrix 3 K).charpoly = (X + C 2) ^ 3 ∧
      (brunovskyObserverMatrix 3 L).charpoly = (X + C 2) ^ 3 ∧
      (brunovskyStateFeedbackMatrix 3 K).IsHurwitzStable ∧
      (brunovskyObserverMatrix 3 L).IsHurwitzStable ∧
      spectrum ℝ (brunovskyStateFeedbackMatrix 3 K) = {-2} ∧
      spectrum ℝ (brunovskyObserverMatrix 3 L) = {-2} ∧
      (fromBlocks (brunovskyStateFeedbackMatrix 3 K) (vecMulVec (brunovskyB 3) K) 0
        (brunovskyObserverMatrix 3 L)).IsHurwitzStable := by
  let K : Fin 3 → ℝ := ![8, 12, 6]
  let L : Fin 3 → ℝ := ![6, 12, 8]
  have hK0 : K 0 = 8 := rfl
  have hK1 : K 1 = 12 := rfl
  have hK2 : K 2 = 6 := rfl
  have hL0 : L 0 = 6 := rfl
  have hL1 : L 1 = 12 := rfl
  have hL2 : L 2 = 8 := rfl
  have hK_char : (brunovskyStateFeedbackMatrix 3 K).charpoly = (X + C 2) ^ 3 := by
    rw [charpoly_brunovskyStateFeedbackMatrix, Fin.sum_univ_three, charpoly_triple_neg_two_expand,
      hK0, hK1, hK2]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two]; ring
  have hL_char : (brunovskyObserverMatrix 3 L).charpoly = (X + C 2) ^ 3 := by
    rw [charpoly_brunovskyObserverMatrix, Fin.sum_univ_three, charpoly_triple_neg_two_expand,
      hL0, hL1, hL2]
    simp only [Fin.val_zero, Nat.reduceSub, Fin.val_one, pow_one, Fin.val_two, pow_zero, mul_one]
    ring
  have hK_prod :
      (brunovskyStateFeedbackMatrix 3 K).charpoly = ∏ _ : Fin 3, (X - C (-2 : ℝ)) := by
    rw [hK_char, Finset.prod_const, Finset.card_fin, map_neg, sub_neg_eq_add]
  have hL_prod :
      (brunovskyObserverMatrix 3 L).charpoly = ∏ _ : Fin 3, (X - C (-2 : ℝ)) := by
    rw [hL_char, Finset.prod_const, Finset.card_fin, map_neg, sub_neg_eq_add]
  have hK_stab : (brunovskyStateFeedbackMatrix 3 K).IsHurwitzStable := by
    rw [isHurwitzStable_brunovskyStateFeedback_fin_three_iff, hK0, hK1, hK2]; norm_num
  have hL_stab : (brunovskyObserverMatrix 3 L).IsHurwitzStable := by
    rw [isHurwitzStable_brunovskyObserver_fin_three_iff, hL0, hL1, hL2]; norm_num
  have hK_spec : spectrum ℝ (brunovskyStateFeedbackMatrix 3 K) = {-2} := by
    rw [spectrum_eq_range_of_charpoly_eq_prod_sub hK_prod]; ext x; simp
  have hL_spec : spectrum ℝ (brunovskyObserverMatrix 3 L) = {-2} := by
    rw [spectrum_eq_range_of_charpoly_eq_prod_sub hL_prod]; ext x; simp
  refine ⟨hasRelativeDegree_brunovsky (by decide), isControllable_brunovsky 3,
    isObservable_brunovsky 3, hK_char, hL_char, hK_stab, hL_stab, hK_spec, hL_spec,
    (isHurwitzStable_fromBlocks_zero₂₁_iff _ _ _).mpr ⟨hK_stab, hL_stab⟩⟩

/-- Concrete `Fin 3` sharpness counterexamples for the Routh–Hurwitz and separation criteria:
1. **Hopf boundary** `K = ![1, 1, 1]` and `L = ![1, 1, 1]`: all gains are strictly positive, yet
   `Complex.I` is a characteristic root and neither matrix is Hurwitz stable; moreover, coupling
   the Hopf-boundary controller `![1, 1, 1]` with the stable observer `![6, 12, 8]` (or vice versa)
   destroys Hurwitz stability of the `6 × 6` coupled block matrix.
2. **Strict Hopf violation** `K = ![2, 1, 1]`: `0 < K 2`, `0 < K 1`, `0 < K 0` hold, yet
   `K 0 > K 2 * K 1` so `¬ IsHurwitzStable`.
3. **Zero gain** `K = 0` and `L = 0`: `0` is a characteristic root and `¬ IsHurwitzStable`. -/
theorem exists_fin_three_brunovsky_sharpness_witnesses :
    let K_hopf : Fin 3 → ℝ := ![1, 1, 1]
    let K_viol : Fin 3 → ℝ := ![2, 1, 1]
    let L_stab : Fin 3 → ℝ := ![6, 12, 8]
    let K_stab : Fin 3 → ℝ := ![8, 12, 6]
    (∀ i : Fin 3, 0 < K_hopf i) ∧
      aeval Complex.I (brunovskyStateFeedbackMatrix 3 K_hopf).charpoly = 0 ∧
      ¬ (brunovskyStateFeedbackMatrix 3 K_hopf).IsHurwitzStable ∧
      ¬ (brunovskyObserverMatrix 3 K_hopf).IsHurwitzStable ∧
      ¬ (fromBlocks (brunovskyStateFeedbackMatrix 3 K_hopf) (vecMulVec (brunovskyB 3) K_hopf) 0
        (brunovskyObserverMatrix 3 L_stab)).IsHurwitzStable ∧
      ¬ (fromBlocks (brunovskyStateFeedbackMatrix 3 K_stab) (vecMulVec (brunovskyB 3) K_stab) 0
        (brunovskyObserverMatrix 3 K_hopf)).IsHurwitzStable ∧
      (∀ i : Fin 3, 0 < K_viol i) ∧
      ¬ (brunovskyStateFeedbackMatrix 3 K_viol).IsHurwitzStable ∧
      aeval (0 : ℂ) (brunovskyStateFeedbackMatrix 3 0).charpoly = 0 ∧
      ¬ (brunovskyStateFeedbackMatrix 3 0).IsHurwitzStable ∧
      ¬ (brunovskyObserverMatrix 3 0).IsHurwitzStable := by
  let K_hopf : Fin 3 → ℝ := ![1, 1, 1]
  let K_viol : Fin 3 → ℝ := ![2, 1, 1]
  let L_stab : Fin 3 → ℝ := ![6, 12, 8]
  let K_stab : Fin 3 → ℝ := ![8, 12, 6]
  have hHopf_pos : ∀ i : Fin 3, 0 < K_hopf i := fun i ↦ by fin_cases i <;> norm_num [K_hopf]
  have hHopf_root : aeval Complex.I (brunovskyStateFeedbackMatrix 3 K_hopf).charpoly = 0 := by
    rw [charpoly_brunovskyStateFeedbackMatrix, Fin.sum_univ_three]; simp [K_hopf]
  have hHopf_K_not : ¬ (brunovskyStateFeedbackMatrix 3 K_hopf).IsHurwitzStable := by
    rw [isHurwitzStable_brunovskyStateFeedback_fin_three_iff]; norm_num [K_hopf]
  have hHopf_L_not : ¬ (brunovskyObserverMatrix 3 K_hopf).IsHurwitzStable := by
    rw [isHurwitzStable_brunovskyObserver_fin_three_iff]; norm_num [K_hopf]
  have hCoupled_left_not :
      ¬ (fromBlocks (brunovskyStateFeedbackMatrix 3 K_hopf) (vecMulVec (brunovskyB 3) K_hopf) 0
        (brunovskyObserverMatrix 3 L_stab)).IsHurwitzStable := by
    rw [isHurwitzStable_fromBlocks_zero₂₁_iff]; exact fun h ↦ hHopf_K_not h.1
  have hCoupled_right_not :
      ¬ (fromBlocks (brunovskyStateFeedbackMatrix 3 K_stab) (vecMulVec (brunovskyB 3) K_stab) 0
        (brunovskyObserverMatrix 3 K_hopf)).IsHurwitzStable := by
    rw [isHurwitzStable_fromBlocks_zero₂₁_iff]; exact fun h ↦ hHopf_L_not h.2
  have hViol_pos : ∀ i : Fin 3, 0 < K_viol i := fun i ↦ by fin_cases i <;> norm_num [K_viol]
  have hViol_not : ¬ (brunovskyStateFeedbackMatrix 3 K_viol).IsHurwitzStable := by
    rw [isHurwitzStable_brunovskyStateFeedback_fin_three_iff]; norm_num [K_viol]
  have hZero_root : aeval (0 : ℂ) (brunovskyStateFeedbackMatrix 3 0).charpoly = 0 := by
    rw [charpoly_brunovskyStateFeedbackMatrix]; simp
  have hZero_K_not : ¬ (brunovskyStateFeedbackMatrix 3 0).IsHurwitzStable := by
    rw [isHurwitzStable_brunovskyStateFeedback_fin_three_iff]; norm_num
  have hZero_L_not : ¬ (brunovskyObserverMatrix 3 0).IsHurwitzStable := by
    rw [isHurwitzStable_brunovskyObserver_fin_three_iff]; norm_num
  exact ⟨hHopf_pos, hHopf_root, hHopf_K_not, hHopf_L_not, hCoupled_left_not, hCoupled_right_not,
    hViol_pos, hViol_not, hZero_root, hZero_K_not, hZero_L_not⟩

end Witnesses

end Matrix
