module

public import TauCeti.Analysis.Semigroups.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Bidiagonal Multiple-Shooting Formulation and Nilpotent Preconditioning of Parareal

Operator-theoretic formulation of Parareal multiple-shooting time integration
over arbitrary real normed spaces $E$: block lower-bidiagonal linear time-stepping operators
`blockLowerBidiag` and `blockLowerBidiagOp` on $\ell^2(\mathrm{Fin}\ N; E)$, explicit
lower-triangular power inverses `blockLowerTriPowers` and `blockLowerTriPowersOp` computed via
sequential forward substitution `forwardSub` without invertibility assumptions on the propagator,
unforced and forced shooting right-hand sides `shootingRHS` and `forcedShootingRHS`, exact
$C_0$-semigroup orbit characterization, nilpotent preconditioned defect operators
`precondDefectOp` satisfying $(\mathrm{precondDefectOp}\ N\ F\ G)^N = 0$, dimension-independent
Krylov subspace stabilization at step $N$, equivalence of the Parareal predictor–corrector sweep
(`pararealStep`, `pararealPrecondStep`) with preconditioned Richardson iteration converging in at
most $N$ iterations to the fine solution, and Hilbert/Banach $L^2$-in-time defect norm bounds.

## Main declarations

- `NumericalAnalysis.MultipleShooting.blockLowerBidiag`,
  `NumericalAnalysis.MultipleShooting.blockLowerBidiagOp`,
  `NumericalAnalysis.MultipleShooting.blockLowerTriPowers`,
  `NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp`,
  `NumericalAnalysis.MultipleShooting.forwardSub`,
  `NumericalAnalysis.MultipleShooting.shootingRHS`,
  `NumericalAnalysis.MultipleShooting.forcedShootingRHS`,
  `NumericalAnalysis.MultipleShooting.precondDefectOp`,
  `NumericalAnalysis.MultipleShooting.pararealStep`,
  `NumericalAnalysis.MultipleShooting.pararealPrecondStep`: block lower-bidiagonal and
  lower-triangular power operators, forward substitution, shooting right-hand sides, preconditioned
  defect operator, and Parareal predictor–corrector sweeps.
- `NumericalAnalysis.MultipleShooting.forwardSub_eq_blockLowerTriPowers`,
  `NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_comp_blockLowerTriPowersOp`,
  `NumericalAnalysis.MultipleShooting.blockLowerTriPowersOp_comp_blockLowerBidiagOp`,
  `NumericalAnalysis.MultipleShooting.blockLowerBidiagEquiv`,
  `NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_eq_shootingRHS_iff`,
  `NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_eq_forcedShootingRHS_iff`,
  `NumericalAnalysis.MultipleShooting.blockLowerBidiagOp_eq_shootingRHS_iff_pow`,
  `NumericalAnalysis.MultipleShooting.semigroup_orbit_eq_shootingRHS`,
  `NumericalAnalysis.MultipleShooting.precond_blockLowerBidiag_eq_iff`: unconditional two-sided
  inversion of the block lower-bidiagonal operator, shooting orbit characterizations, and
  preconditioned system equivalence.
- `NumericalAnalysis.MultipleShooting.precondDefectOp_apply`,
  `NumericalAnalysis.MultipleShooting.precondDefectOp_pow_apply_eq_zero_of_lt`,
  `NumericalAnalysis.MultipleShooting.precondDefectOp_pow_eq_zero`,
  `NumericalAnalysis.MultipleShooting.krylovSubspace_precond_stabilizes`,
  `NumericalAnalysis.MultipleShooting.pararealStep_eq_pararealPrecondStep`,
  `NumericalAnalysis.MultipleShooting.pararealPrecondStep_iterate_eq_of_le`,
  `NumericalAnalysis.MultipleShooting.pararealStep_iterate_eq_of_le`,
  `NumericalAnalysis.MultipleShooting.semigroup_pararealStep_iterate_eq_of_le`,
  `NumericalAnalysis.MultipleShooting.norm_precondDefectOp_le`,
  `NumericalAnalysis.MultipleShooting.norm_precondDefectOp_le_mul`: explicit lower-triangular defect
  expansion, index-$N$ nilpotency, dimension-independent Krylov stabilization, finite-step
  Parareal convergence, and $L^2$-in-time operator norm bounds.

## References

* Mohamed Kamel Riahi, *PiTSBiCG: Parallel in Time Stable Bi-Conjugate Gradient Algorithm*,
  arXiv:2203.10148 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal

namespace NumericalAnalysis.MultipleShooting

section ShootingRHS

/-- Forced multiple-shooting right-hand side in `PiLp 2 (fun _ : Fin N ↦ E)` with initial value
`y0` at index `0` and step-forcing terms `g k` at indices `k + 1`. -/
def forcedShootingRHS {E : Type*} (N : ℕ) (y0 : E) (g : Fin (N - 1) → E) :
    PiLp 2 (fun _ : Fin N ↦ E) :=
  WithLp.toLp 2 fun i : Fin N ↦
    if h : (i : ℕ) = 0 then y0
    else g ⟨(i : ℕ) - 1, Nat.pred_lt_pred h i.isLt⟩

/-- Definitional expansion of `forcedShootingRHS`. -/
theorem forcedShootingRHS_def {E : Type*} (N : ℕ) (y0 : E) (g : Fin (N - 1) → E) :
    forcedShootingRHS N y0 g = WithLp.toLp 2 fun i : Fin N ↦
      if h : (i : ℕ) = 0 then y0
      else g ⟨(i : ℕ) - 1, Nat.pred_lt_pred h i.isLt⟩ :=
  rfl

/-- Initial coordinate evaluation of `forcedShootingRHS` at `0 : Fin N`. -/
@[simp, grind =]
theorem forcedShootingRHS_zero {E : Type*} (N : ℕ) [NeZero N] (y0 : E)
    (g : Fin (N - 1) → E) :
    forcedShootingRHS N y0 g 0 = y0 := by
  dsimp only [forcedShootingRHS]
  simp only [Fin.val_zero]
  rfl

/-- Successor coordinate evaluation of `forcedShootingRHS` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem forcedShootingRHS_succ {E : Type*} {n : ℕ} (y0 : E) (g : Fin n → E) (i : Fin n) :
    forcedShootingRHS (n + 1) y0 g i.succ = g i := by
  dsimp only [forcedShootingRHS]
  split_ifs with h
  · exact False.elim (Nat.succ_ne_zero _ h)
  · congr 1

/-- Index-constructor successor evaluation of `forcedShootingRHS`. -/
@[simp, grind =]
theorem forcedShootingRHS_mk_succ {E : Type*} {N : ℕ} (y0 : E) (g : Fin (N - 1) → E) (k : ℕ)
    (hk : k + 1 < N) :
    forcedShootingRHS N y0 g ⟨k + 1, hk⟩ = g ⟨k, Nat.lt_pred_of_succ_lt hk⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  exact forcedShootingRHS_succ y0 g ⟨k, Nat.lt_pred_of_succ_lt hk⟩

/-- Unforced multiple-shooting right-hand side in `PiLp 2 (fun _ : Fin N ↦ E)` with `y0` at
index `0` and `0` at all subsequent indices. -/
def shootingRHS {E : Type*} [Zero E] (N : ℕ) (y0 : E) : PiLp 2 (fun _ : Fin N ↦ E) :=
  WithLp.toLp 2 fun i : Fin N ↦ if (i : ℕ) = 0 then y0 else 0

/-- Definitional expansion of `shootingRHS`. -/
theorem shootingRHS_def {E : Type*} [Zero E] (N : ℕ) (y0 : E) :
    shootingRHS N y0 = WithLp.toLp 2 fun i : Fin N ↦ if (i : ℕ) = 0 then y0 else 0 :=
  rfl

/-- Coordinatewise evaluation of `shootingRHS`. -/
@[simp, grind =]
theorem shootingRHS_apply {E : Type*} [Zero E] (N : ℕ) (y0 : E) (i : Fin N) :
    shootingRHS N y0 i = if (i : ℕ) = 0 then y0 else 0 :=
  rfl

/-- Vanishing forcing reduces `forcedShootingRHS` to `shootingRHS`. -/
@[simp, grind =]
theorem forcedShootingRHS_zero_right {E : Type*} [Zero E] (N : ℕ) (y0 : E) :
    forcedShootingRHS N y0 0 = shootingRHS N y0 := by
  ext i
  dsimp only [forcedShootingRHS, shootingRHS]
  split_ifs <;> rfl

end ShootingRHS

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma filter_le_zero_fin {N : ℕ} (i : Fin N) (hi : (i : ℕ) = 0) :
    Finset.univ.filter (· ≤ i) = {i} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.le_def, hi]
  omega

private lemma filter_le_mk_succ_fin {N k : ℕ} (hk : k + 1 < N) :
    Finset.univ.filter (· ≤ (⟨k + 1, hk⟩ : Fin N)) =
      insert ⟨k + 1, hk⟩ (Finset.univ.filter (· ≤ (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N))) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.le_def]
  omega

private lemma filter_lt_zero_fin {N : ℕ} (i : Fin N) (hi : (i : ℕ) = 0) :
    Finset.univ.filter (· < i) = ∅ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    Fin.lt_def, hi]
  omega

private lemma filter_lt_mk_succ_fin {N k : ℕ} (hk : k + 1 < N) :
    Finset.univ.filter (· < (⟨k + 1, hk⟩ : Fin N)) =
      insert ⟨k, Nat.lt_of_succ_lt hk⟩
        (Finset.univ.filter (· < (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N))) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.lt_def]
  omega

private lemma clm_pow_succ_apply (F : E →L[ℝ] E) (m : ℕ) (v : E) :
    (F ^ (m + 1)) v = F ((F ^ m) v) := by
  rw [pow_succ', mul_apply_eq_comp]

/-- Block lower-bidiagonal linear operator on `Fin N → E` associated with one-step propagator `F`,
mapping `x` to `(x 0, x 1 - F (x 0), ..., x (N - 1) - F (x (N - 2)))`. -/
def blockLowerBidiag (N : ℕ) (F : E →L[ℝ] E) : (Fin N → E) →ₗ[ℝ] (Fin N → E) where
  toFun x i :=
    if (i : ℕ) = 0 then x i
    else x i - F (x ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩)
  map_add' x y := by
    ext i
    by_cases h : (i : ℕ) = 0
    · simp only [Pi.add_apply, h, ↓reduceIte]
    · simp only [Pi.add_apply, h, ↓reduceIte, map_add]
      abel
  map_smul' c x := by
    ext i
    by_cases h : (i : ℕ) = 0
    · simp only [Pi.smul_apply, RingHom.id_apply, h, ↓reduceIte]
    · simp only [Pi.smul_apply, RingHom.id_apply, h, ↓reduceIte, map_smul, smul_sub]

/-- Definitional coordinate expansion of `blockLowerBidiag`. -/
theorem blockLowerBidiag_def (N : ℕ) (F : E →L[ℝ] E) (x : Fin N → E) (i : Fin N) :
    blockLowerBidiag N F x i =
      if (i : ℕ) = 0 then x i
      else x i - F (x ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩) :=
  rfl

/-- Evaluation of `blockLowerBidiag` at an index `i : Fin N` with `(i : ℕ) = 0`. -/
theorem blockLowerBidiag_of_val_eq_zero {N : ℕ} (F : E →L[ℝ] E) (x : Fin N → E) {i : Fin N}
    (hi : (i : ℕ) = 0) : blockLowerBidiag N F x i = x i := by
  simp only [blockLowerBidiag_def, hi, ↓reduceIte]

/-- Evaluation of `blockLowerBidiag` at an index `i : Fin N` with `0 < (i : ℕ)`. -/
theorem blockLowerBidiag_of_pos {N : ℕ} (F : E →L[ℝ] E) (x : Fin N → E) {i : Fin N}
    (hi : 0 < (i : ℕ)) :
    blockLowerBidiag N F x i =
      x i - F (x ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩) := by
  simp only [blockLowerBidiag_def, hi.ne', ↓reduceIte]

/-- Initial coordinate evaluation of `blockLowerBidiag` at `0 : Fin N`. -/
@[simp, grind =]
theorem blockLowerBidiag_zero (N : ℕ) [NeZero N] (F : E →L[ℝ] E) (x : Fin N → E) :
    blockLowerBidiag N F x 0 = x 0 :=
  blockLowerBidiag_of_val_eq_zero F x (Fin.val_zero N)

/-- Successor coordinate evaluation of `blockLowerBidiag` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem blockLowerBidiag_succ {n : ℕ} (F : E →L[ℝ] E) (x : Fin (n + 1) → E) (i : Fin n) :
    blockLowerBidiag (n + 1) F x i.succ = x i.succ - F (x i.castSucc) := by
  rw [blockLowerBidiag_of_pos F x (Nat.succ_pos _)]
  congr 2

/-- Index-constructor successor evaluation of `blockLowerBidiag`. -/
@[simp, grind =]
theorem blockLowerBidiag_mk_succ {N : ℕ} (F : E →L[ℝ] E) (x : Fin N → E) (k : ℕ)
    (hk : k + 1 < N) :
    blockLowerBidiag N F x ⟨k + 1, hk⟩ =
      x ⟨k + 1, hk⟩ - F (x ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  rw [blockLowerBidiag_of_pos F x (Nat.succ_pos k)]
  rfl

/-- Continuous block lower-bidiagonal linear operator on `PiLp 2 (fun _ : Fin N ↦ E)` acting by
`(x 0, x 1 - F (x 0), ..., x (N - 1) - F (x (N - 2)))`. -/
def blockLowerBidiagOp (N : ℕ) (F : E →L[ℝ] E) :
    PiLp 2 (fun _ : Fin N ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ E) :=
  let L : (Fin N → E) →L[ℝ] (Fin N → E) :=
    { toLinearMap := blockLowerBidiag N F
      cont := by
        refine continuous_pi fun i ↦ ?_
        change Continuous fun x : Fin N → E ↦ blockLowerBidiag N F x i
        by_cases h : (i : ℕ) = 0
        · simp only [blockLowerBidiag_def, h, ↓reduceIte]
          exact continuous_apply i
        · simp only [blockLowerBidiag_def, h, ↓reduceIte]
          exact (continuous_apply i).sub (F.continuous.comp (continuous_apply
            (⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩ : Fin N))) }
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).symm.toContinuousLinearMap.comp
    (L.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).toContinuousLinearMap)

/-- Definitional expansion of `blockLowerBidiagOp` via `WithLp.toLp` and `WithLp.ofLp`. -/
theorem blockLowerBidiagOp_def (N : ℕ) (F : E →L[ℝ] E) (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    blockLowerBidiagOp N F x = WithLp.toLp 2 (blockLowerBidiag N F (WithLp.ofLp x)) :=
  rfl

/-- Coordinatewise evaluation of `blockLowerBidiagOp`. -/
@[simp, grind =]
theorem blockLowerBidiagOp_apply (N : ℕ) (F : E →L[ℝ] E) (x : PiLp 2 (fun _ : Fin N ↦ E))
    (i : Fin N) :
    blockLowerBidiagOp N F x i = blockLowerBidiag N F x i :=
  rfl

/-- Block lower-triangular operator power sum on `Fin N → E` defined by
`(blockLowerTriPowers N F y) i = ∑ j ∈ Finset.univ.filter (· ≤ i), (F ^ (i.1 - j.1)) (y j)`. -/
def blockLowerTriPowers (N : ℕ) (F : E →L[ℝ] E) : (Fin N → E) →ₗ[ℝ] (Fin N → E) where
  toFun y i := ∑ j ∈ Finset.univ.filter (· ≤ i), (F ^ ((i : ℕ) - (j : ℕ))) (y j)
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum]

/-- Definitional expansion of `blockLowerTriPowers`. -/
theorem blockLowerTriPowers_def (N : ℕ) (F : E →L[ℝ] E) (y : Fin N → E) (i : Fin N) :
    blockLowerTriPowers N F y i =
      ∑ j ∈ Finset.univ.filter (· ≤ i), (F ^ ((i : ℕ) - (j : ℕ))) (y j) :=
  rfl

/-- Coordinatewise evaluation of `blockLowerTriPowers`. -/
@[simp, grind =]
theorem blockLowerTriPowers_apply (N : ℕ) (F : E →L[ℝ] E) (y : Fin N → E) (i : Fin N) :
    blockLowerTriPowers N F y i =
      ∑ j ∈ Finset.univ.filter (· ≤ i), (F ^ ((i : ℕ) - (j : ℕ))) (y j) :=
  rfl

/-- Continuous block lower-triangular operator power sum on `PiLp 2 (fun _ : Fin N ↦ E)`. -/
def blockLowerTriPowersOp (N : ℕ) (F : E →L[ℝ] E) :
    PiLp 2 (fun _ : Fin N ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ E) :=
  let L : (Fin N → E) →L[ℝ] (Fin N → E) :=
    { toLinearMap := blockLowerTriPowers N F
      cont := by
        refine continuous_pi fun i ↦ ?_
        change Continuous fun y : Fin N → E ↦ blockLowerTriPowers N F y i
        simp only [blockLowerTriPowers_def]
        have hcont : ∀ s : Finset (Fin N),
            Continuous fun y : Fin N → E ↦ ∑ j ∈ s, (F ^ ((i : ℕ) - (j : ℕ))) (y j) := by
          intro s
          classical
          refine Finset.induction_on s ?_ ?_
          · simpa using continuous_const
          · intro j s hj ih
            simp only [Finset.sum_insert hj]
            exact ((F ^ ((i : ℕ) - (j : ℕ))).continuous.comp (continuous_apply j)).add ih
        exact hcont _ }
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).symm.toContinuousLinearMap.comp
    (L.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ E)).toContinuousLinearMap)

/-- Definitional expansion of `blockLowerTriPowersOp` via `WithLp.toLp` and `WithLp.ofLp`. -/
theorem blockLowerTriPowersOp_def (N : ℕ) (F : E →L[ℝ] E) (y : PiLp 2 (fun _ : Fin N ↦ E)) :
    blockLowerTriPowersOp N F y = WithLp.toLp 2 (blockLowerTriPowers N F (WithLp.ofLp y)) :=
  rfl

/-- Coordinatewise evaluation of `blockLowerTriPowersOp`. -/
@[simp, grind =]
theorem blockLowerTriPowersOp_apply (N : ℕ) (F : E →L[ℝ] E) (y : PiLp 2 (fun _ : Fin N ↦ E))
    (i : Fin N) :
    blockLowerTriPowersOp N F y i = blockLowerTriPowers N F y i :=
  rfl

/-- Sequential forward substitution solving `(I - S F) z = y` on `Fin N → E` via
`z 0 = y 0` and `z (i + 1) = y (i + 1) + F (z i)`. -/
def forwardSub (F : E →L[ℝ] E) : ∀ {N : ℕ}, (Fin N → E) → (Fin N → E)
  | N, y, i =>
    let yExt : ℕ → E := fun k ↦ if h : k < N then y ⟨k, h⟩ else 0
    Nat.rec (yExt 0) (fun k acc ↦ yExt (k + 1) + F acc) (i : ℕ)

/-- Definitional recursive characterization of `forwardSub`. -/
theorem forwardSub_def (F : E →L[ℝ] E) {N : ℕ} (y : Fin N → E) (i : Fin N) :
    forwardSub F y i =
      if (i : ℕ) = 0 then y i
      else y i + F (forwardSub F y ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩) := by
  by_cases h : (i : ℕ) = 0
  · have hy0 : (if h' : 0 < N then y ⟨0, h'⟩ else 0) = y i := by
      split_ifs with hn
      · congr 1
        exact Fin.ext h.symm
      · exact False.elim (hn i.pos)
    dsimp only [forwardSub]
    simp only [h, ↓reduceIte]
    exact hy0
  · set k := (i : ℕ) - 1
    have hik : (i : ℕ) = k + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)).symm
    have hk1 : k + 1 < N := hik ▸ i.isLt
    have hyk1 : (if h' : k + 1 < N then y ⟨k + 1, h'⟩ else 0) = y i := by
      split_ifs
      congr 1
      exact Fin.ext hik.symm
    dsimp only [forwardSub]
    simp only [h, ↓reduceIte]
    conv_lhs => rw [hik]
    dsimp only
    rw [hyk1]

/-- Evaluation of `forwardSub` at an index `i : Fin N` with `(i : ℕ) = 0`. -/
theorem forwardSub_of_val_eq_zero (F : E →L[ℝ] E) {N : ℕ} (y : Fin N → E) {i : Fin N}
    (hi : (i : ℕ) = 0) : forwardSub F y i = y i := by
  rw [forwardSub_def]
  simp only [hi, ↓reduceIte]

/-- Evaluation of `forwardSub` at an index `i : Fin N` with `0 < (i : ℕ)`. -/
theorem forwardSub_of_pos (F : E →L[ℝ] E) {N : ℕ} (y : Fin N → E) {i : Fin N}
    (hi : 0 < (i : ℕ)) :
    forwardSub F y i =
      y i + F (forwardSub F y ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩) := by
  rw [forwardSub_def]
  simp only [hi.ne', ↓reduceIte]

/-- Initial coordinate evaluation of `forwardSub` at `0 : Fin N`. -/
@[simp, grind =]
theorem forwardSub_zero (F : E →L[ℝ] E) {N : ℕ} [NeZero N] (y : Fin N → E) :
    forwardSub F y 0 = y 0 :=
  forwardSub_of_val_eq_zero F y (Fin.val_zero N)

/-- Successor coordinate evaluation of `forwardSub` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem forwardSub_succ (F : E →L[ℝ] E) {n : ℕ} (y : Fin (n + 1) → E) (i : Fin n) :
    forwardSub F y i.succ = y i.succ + F (forwardSub F y i.castSucc) := by
  rw [forwardSub_of_pos F y (Nat.succ_pos _)]
  congr 2

/-- Index-constructor successor evaluation of `forwardSub`. -/
@[simp, grind =]
theorem forwardSub_mk_succ (F : E →L[ℝ] E) {N : ℕ} (y : Fin N → E) (k : ℕ) (hk : k + 1 < N) :
    forwardSub F y ⟨k + 1, hk⟩ =
      y ⟨k + 1, hk⟩ + F (forwardSub F y ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  rw [forwardSub_of_pos F y (Nat.succ_pos k)]
  rfl

/-- Preconditioned Parareal defect operator
`blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F - ContinuousLinearMap.id ℝ _`
measuring the discrepancy between the coarse inverse preconditioner and the fine operator. -/
def precondDefectOp (N : ℕ) (F G : E →L[ℝ] E) :
    PiLp 2 (fun _ : Fin N ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin N ↦ E) :=
  blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F - ContinuousLinearMap.id ℝ _

/-- Definitional expansion of `precondDefectOp`. -/
theorem precondDefectOp_def (N : ℕ) (F G : E →L[ℝ] E) :
    precondDefectOp N F G =
      blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F -
        ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ E)) :=
  rfl

/-- Sequential coordinate representation of one Parareal predictor–corrector sweep:
`uNext 0 = y0` and `uNext (i + 1) = G (uNext i) + F (u i) - G (u i)`. -/
def pararealStep (F G : E →L[ℝ] E) (y0 : E) : ∀ {N : ℕ}, (Fin N → E) → (Fin N → E)
  | N, u, i =>
    let uExt : ℕ → E := fun k ↦ if h : k < N then u ⟨k, h⟩ else 0
    Nat.rec y0 (fun k acc ↦ G acc + F (uExt k) - G (uExt k)) (i : ℕ)

/-- Definitional recursive characterization of `pararealStep`. -/
theorem pararealStep_def (F G : E →L[ℝ] E) (y0 : E) {N : ℕ} (u : Fin N → E) (i : Fin N) :
    pararealStep F G y0 u i =
      if (i : ℕ) = 0 then y0
      else
        let prev : Fin N := ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩
        G (pararealStep F G y0 u prev) + F (u prev) - G (u prev) := by
  by_cases h : (i : ℕ) = 0
  · dsimp only [pararealStep]
    simp only [h, ↓reduceIte]
    rfl
  · set k := (i : ℕ) - 1
    have hik : (i : ℕ) = k + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero h)).symm
    have hk : k < N := (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt
    have huk : (if h' : k < N then u ⟨k, h'⟩ else 0) =
        u ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩ := by
      split_ifs
      rfl
    dsimp only [pararealStep]
    simp only [h, ↓reduceIte]
    conv_lhs => rw [hik]
    dsimp only
    rw [huk]

/-- Evaluation of `pararealStep` at an index `i : Fin N` with `(i : ℕ) = 0`. -/
theorem pararealStep_of_val_eq_zero (F G : E →L[ℝ] E) (y0 : E) {N : ℕ} (u : Fin N → E)
    {i : Fin N} (hi : (i : ℕ) = 0) : pararealStep F G y0 u i = y0 := by
  rw [pararealStep_def]
  simp only [hi, ↓reduceIte]

/-- Evaluation of `pararealStep` at an index `i : Fin N` with `0 < (i : ℕ)`. -/
theorem pararealStep_of_pos (F G : E →L[ℝ] E) (y0 : E) {N : ℕ} (u : Fin N → E) {i : Fin N}
    (hi : 0 < (i : ℕ)) :
    pararealStep F G y0 u i =
      G (pararealStep F G y0 u ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩) +
        F (u ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩) -
        G (u ⟨(i : ℕ) - 1, (Nat.sub_le (i : ℕ) 1).trans_lt i.isLt⟩) := by
  rw [pararealStep_def]
  simp only [hi.ne', ↓reduceIte]

/-- Initial coordinate evaluation of `pararealStep` at `0 : Fin N`. -/
@[simp, grind =]
theorem pararealStep_zero (F G : E →L[ℝ] E) (y0 : E) {N : ℕ} [NeZero N] (u : Fin N → E) :
    pararealStep F G y0 u 0 = y0 :=
  pararealStep_of_val_eq_zero F G y0 u (Fin.val_zero N)

/-- Successor coordinate evaluation of `pararealStep` on `Fin (n + 1)`. -/
@[simp, grind =]
theorem pararealStep_succ (F G : E →L[ℝ] E) (y0 : E) {n : ℕ} (u : Fin (n + 1) → E) (i : Fin n) :
    pararealStep F G y0 u i.succ =
      G (pararealStep F G y0 u i.castSucc) + F (u i.castSucc) - G (u i.castSucc) := by
  rw [pararealStep_of_pos F G y0 u (Nat.succ_pos _)]
  have hprev :
      (⟨(i.succ : ℕ) - 1, (Nat.sub_le (i.succ : ℕ) 1).trans_lt i.succ.isLt⟩ : Fin (n + 1)) =
        i.castSucc := by
    ext
    simp
  rw [hprev]

/-- Index-constructor successor evaluation of `pararealStep`. -/
@[simp, grind =]
theorem pararealStep_mk_succ (F G : E →L[ℝ] E) (y0 : E) {N : ℕ} (u : Fin N → E) (k : ℕ)
    (hk : k + 1 < N) :
    pararealStep F G y0 u ⟨k + 1, hk⟩ =
      G (pararealStep F G y0 u ⟨k, Nat.lt_of_succ_lt hk⟩) +
        F (u ⟨k, Nat.lt_of_succ_lt hk⟩) -
        G (u ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  rw [pararealStep_of_pos F G y0 u (Nat.succ_pos k)]
  rfl

/-- Preconditioned Richardson iteration step for the block lower-bidiagonal system
`blockLowerBidiagOp N F x = rhs` preconditioned by `blockLowerTriPowersOp N G`. -/
def pararealPrecondStep (N : ℕ) (F G : E →L[ℝ] E) (rhs x : PiLp 2 (fun _ : Fin N ↦ E)) :
    PiLp 2 (fun _ : Fin N ↦ E) :=
  x + blockLowerTriPowersOp N G (rhs - blockLowerBidiagOp N F x)

/-- Definitional expansion of `pararealPrecondStep`. -/
theorem pararealPrecondStep_def (N : ℕ) (F G : E →L[ℝ] E)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ E)) :
    pararealPrecondStep N F G rhs x =
      x + blockLowerTriPowersOp N G (rhs - blockLowerBidiagOp N F x) :=
  rfl

/-- Evaluation lemma for `pararealPrecondStep`. -/
@[simp, grind =]
theorem pararealPrecondStep_apply (N : ℕ) (F G : E →L[ℝ] E)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ E)) :
    pararealPrecondStep N F G rhs x =
      x + blockLowerTriPowersOp N G (rhs - blockLowerBidiagOp N F x) :=
  rfl

end Operators

section InversionAndOrbits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma forwardSub_eq_blockLowerTriPowers_aux {N : ℕ} (F : E →L[ℝ] E) (y : Fin N → E) :
    ∀ (k : ℕ) (hk : k < N), forwardSub F y ⟨k, hk⟩ = blockLowerTriPowers N F y ⟨k, hk⟩
  | 0, hk => by
    have h0 : ((⟨0, hk⟩ : Fin N) : ℕ) = 0 := rfl
    rw [forwardSub_of_val_eq_zero F y h0, blockLowerTriPowers_def, filter_le_zero_fin _ h0,
      Finset.sum_singleton, Nat.sub_self, pow_zero, one_apply_eq_self]
  | k + 1, hk => by
    have hk_lt : k < N := Nat.lt_of_succ_lt hk
    rw [forwardSub_mk_succ, forwardSub_eq_blockLowerTriPowers_aux F y k hk_lt,
      blockLowerTriPowers_def, blockLowerTriPowers_def, filter_le_mk_succ_fin hk,
      Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_apply_eq_self, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : (j : ℕ) ≤ k := by simpa [Fin.le_def] using hj
    have hexp : k + 1 - (j : ℕ) = (k - (j : ℕ)) + 1 := by omega
    rw [hexp, clm_pow_succ_apply]

/-- Equivalence between sequential forward substitution `forwardSub` and the explicit block
lower-triangular operator power sum `blockLowerTriPowers`. -/
theorem forwardSub_eq_blockLowerTriPowers {N : ℕ} (F : E →L[ℝ] E) (y : Fin N → E) (i : Fin N) :
    forwardSub F y i = blockLowerTriPowers N F y i :=
  forwardSub_eq_blockLowerTriPowers_aux F y i.val i.isLt

private lemma forwardSub_comp_blockLowerBidiag_aux {N : ℕ} (F : E →L[ℝ] E) (x : Fin N → E) :
    ∀ (k : ℕ) (hk : k < N), forwardSub F (blockLowerBidiag N F x) ⟨k, hk⟩ = x ⟨k, hk⟩
  | 0, hk => by
    rw [forwardSub_of_val_eq_zero F _ rfl, blockLowerBidiag_of_val_eq_zero F _ rfl]
  | k + 1, hk => by
    have hk_lt : k < N := Nat.lt_of_succ_lt hk
    rw [forwardSub_mk_succ, forwardSub_comp_blockLowerBidiag_aux F x k hk_lt,
      blockLowerBidiag_mk_succ, sub_add_cancel]

/-- Right-inverse identity `blockLowerBidiagOp N F ∘L blockLowerTriPowersOp N F = id` for all
`N : ℕ` and all `F : E →L[ℝ] E` without invertibility of `F`. -/
@[simp, grind =]
theorem blockLowerBidiagOp_comp_blockLowerTriPowersOp (N : ℕ) (F : E →L[ℝ] E) :
    blockLowerBidiagOp N F ∘L blockLowerTriPowersOp N F =
      ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ E)) := by
  ext y i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    blockLowerBidiagOp_apply]
  change blockLowerBidiag N F (blockLowerTriPowers N F (WithLp.ofLp y)) i = y i
  have hfun : blockLowerTriPowers N F (WithLp.ofLp y) = forwardSub F (WithLp.ofLp y) :=
    funext fun j ↦ (forwardSub_eq_blockLowerTriPowers F (WithLp.ofLp y) j).symm
  rw [hfun]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · rw [blockLowerBidiag_of_val_eq_zero F _ hi, forwardSub_of_val_eq_zero F _ hi]
  · set k := (i : ℕ) - 1
    have hik : (i : ℕ) = k + 1 := (Nat.sub_add_cancel hi).symm
    have hk1 : k + 1 < N := hik ▸ i.isLt
    have hi_eq : i = ⟨k + 1, hk1⟩ := Fin.ext hik
    rw [hi_eq, blockLowerBidiag_mk_succ, forwardSub_mk_succ, add_sub_cancel_right]

/-- Left-inverse identity `blockLowerTriPowersOp N F ∘L blockLowerBidiagOp N F = id` for all
`N : ℕ` and all `F : E →L[ℝ] E` without invertibility of `F`. -/
@[simp, grind =]
theorem blockLowerTriPowersOp_comp_blockLowerBidiagOp (N : ℕ) (F : E →L[ℝ] E) :
    blockLowerTriPowersOp N F ∘L blockLowerBidiagOp N F =
      ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin N ↦ E)) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    blockLowerTriPowersOp_apply]
  change blockLowerTriPowers N F (blockLowerBidiag N F (WithLp.ofLp x)) i = x i
  rw [← forwardSub_eq_blockLowerTriPowers]
  exact forwardSub_comp_blockLowerBidiag_aux F (WithLp.ofLp x) i.val i.isLt

/-- Bundled continuous linear equivalence between `PiLp 2 (fun _ : Fin N ↦ E)` and itself
induced by `blockLowerBidiagOp N F` and its explicit lower-triangular inverse
`blockLowerTriPowersOp N F`. -/
def blockLowerBidiagEquiv (N : ℕ) (F : E →L[ℝ] E) :
    PiLp 2 (fun _ : Fin N ↦ E) ≃L[ℝ] PiLp 2 (fun _ : Fin N ↦ E) :=
  have h1 :
      (blockLowerBidiagOp N F).toLinearMap ∘ₗ (blockLowerTriPowersOp N F).toLinearMap =
        LinearMap.id := by
    ext y i
    have h := DFunLike.congr_fun (blockLowerBidiagOp_comp_blockLowerTriPowersOp N F) y
    exact congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ z i) h
  have h2 :
      (blockLowerTriPowersOp N F).toLinearMap ∘ₗ (blockLowerBidiagOp N F).toLinearMap =
        LinearMap.id := by
    ext x i
    have h := DFunLike.congr_fun (blockLowerTriPowersOp_comp_blockLowerBidiagOp N F) x
    exact congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ z i) h
  { toLinearEquiv := LinearEquiv.ofLinearMap
      (blockLowerBidiagOp N F).toLinearMap
      (blockLowerTriPowersOp N F).toLinearMap h1 h2
    continuous_toFun := (blockLowerBidiagOp N F).continuous
    continuous_invFun := (blockLowerTriPowersOp N F).continuous }

/-- Forward application of `blockLowerBidiagEquiv` agrees with `blockLowerBidiagOp`. -/
@[simp, grind =]
theorem blockLowerBidiagEquiv_apply (N : ℕ) (F : E →L[ℝ] E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    blockLowerBidiagEquiv N F x = blockLowerBidiagOp N F x :=
  rfl

/-- Inverse application of `blockLowerBidiagEquiv` agrees with `blockLowerTriPowersOp`. -/
@[simp, grind =]
theorem blockLowerBidiagEquiv_symm_apply (N : ℕ) (F : E →L[ℝ] E)
    (y : PiLp 2 (fun _ : Fin N ↦ E)) :
    (blockLowerBidiagEquiv N F).symm y = blockLowerTriPowersOp N F y :=
  rfl

/-- Equivalence between `blockLowerBidiagOp N F x = rhs` and `x = blockLowerTriPowersOp N F rhs`. -/
theorem blockLowerBidiagOp_eq_iff_eq_blockLowerTriPowersOp (N : ℕ) (F : E →L[ℝ] E)
    (x rhs : PiLp 2 (fun _ : Fin N ↦ E)) :
    blockLowerBidiagOp N F x = rhs ↔ x = blockLowerTriPowersOp N F rhs :=
  ((blockLowerBidiagEquiv N F).toEquiv.eq_symm_apply).symm

/-- Recurrence characterization of the unforced shooting equation
`blockLowerBidiagOp N F x = shootingRHS N y0`. -/
theorem blockLowerBidiagOp_eq_shootingRHS_iff (N : ℕ) (F : E →L[ℝ] E) (y0 : E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    blockLowerBidiagOp N F x = shootingRHS N y0 ↔
      (∀ h : 0 < N, x ⟨0, h⟩ = y0) ∧
        ∀ (k : ℕ) (hk : k + 1 < N), x ⟨k + 1, hk⟩ = F (x ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  constructor
  · intro h
    refine ⟨fun hN ↦ ?_, fun k hk ↦ ?_⟩
    · have h0 := congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ z ⟨0, hN⟩) h
      rw [blockLowerBidiagOp_apply, blockLowerBidiag_of_val_eq_zero F _ rfl,
        shootingRHS_apply] at h0
      exact h0
    · have hk1 := congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ z ⟨k + 1, hk⟩) h
      simp only [blockLowerBidiagOp_apply, blockLowerBidiag_mk_succ, shootingRHS_apply,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hk1
      exact sub_eq_zero.mp hk1
  · rintro ⟨h0, hstep⟩
    ext i
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · have hN : 0 < N := hi ▸ i.pos
      have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi
      rw [hi_eq, blockLowerBidiagOp_apply, blockLowerBidiag_of_val_eq_zero F _ rfl,
        shootingRHS_apply]
      exact h0 hN
    · set k := (i : ℕ) - 1
      have hik : (i : ℕ) = k + 1 := (Nat.sub_add_cancel hi).symm
      have hk1 : k + 1 < N := hik ▸ i.isLt
      have hi_eq : i = ⟨k + 1, hk1⟩ := Fin.ext hik
      rw [hi_eq, blockLowerBidiagOp_apply, blockLowerBidiag_mk_succ, shootingRHS_apply]
      simp [hstep k hk1]

private lemma orbit_pow_eq_iff_rec (N : ℕ) (F : E →L[ℝ] E) (y0 : E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    ((∀ h : 0 < N, x ⟨0, h⟩ = y0) ∧
      ∀ (k : ℕ) (hk : k + 1 < N), x ⟨k + 1, hk⟩ = F (x ⟨k, Nat.lt_of_succ_lt hk⟩)) ↔
      ∀ i : Fin N, x i = (F ^ (i : ℕ)) y0 := by
  constructor
  · rintro ⟨h0, hstep⟩ i
    have aux : ∀ (k : ℕ) (hk : k < N), x ⟨k, hk⟩ = (F ^ k) y0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [h0 hk, pow_zero, one_apply_eq_self]
      | succ k ih =>
        intro hk
        rw [hstep k hk, ih (Nat.lt_of_succ_lt hk), clm_pow_succ_apply]
    exact aux i.val i.isLt
  · intro hpow
    refine ⟨fun hN ↦ ?_, fun k hk ↦ ?_⟩
    · simpa using hpow ⟨0, hN⟩
    · rw [hpow ⟨k + 1, hk⟩, hpow ⟨k, Nat.lt_of_succ_lt hk⟩, clm_pow_succ_apply]

/-- Closed-form power characterization: `blockLowerBidiagOp N F x = shootingRHS N y0` if and only
if `x i = (F ^ i.1) y0` for every `i : Fin N`. -/
theorem blockLowerBidiagOp_eq_shootingRHS_iff_pow (N : ℕ) (F : E →L[ℝ] E) (y0 : E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    blockLowerBidiagOp N F x = shootingRHS N y0 ↔
      ∀ i : Fin N, x i = (F ^ (i : ℕ)) y0 :=
  (blockLowerBidiagOp_eq_shootingRHS_iff N F y0 x).trans (orbit_pow_eq_iff_rec N F y0 x)

/-- Exact $C_0$-semigroup orbit characterization: for a strongly continuous semigroup `S` and
step size `Δt : ℝ≥0`, `x` solves `blockLowerBidiagOp N (S Δt) x = shootingRHS N y0` if and only
if `x i = S (i.1 * Δt) y0` for every `i : Fin N`. -/
theorem semigroup_orbit_eq_shootingRHS (N : ℕ)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) (Δt : ℝ≥0) (y0 : E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    blockLowerBidiagOp N (S Δt) x = shootingRHS N y0 ↔
      ∀ i : Fin N, x i = S ((i : ℕ) * Δt) y0 := by
  rw [blockLowerBidiagOp_eq_shootingRHS_iff_pow]
  refine forall_congr' fun i ↦ ?_
  rw [S.map_natCast_mul Δt (i : ℕ)]

/-- Unique solvability of the $C_0$-semigroup shooting system
`blockLowerBidiagOp N (S Δt) x = shootingRHS N y0`. -/
theorem existsUnique_semigroup_orbit_shootingRHS (N : ℕ)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) (Δt : ℝ≥0) (y0 : E) :
    ∃! x : PiLp 2 (fun _ : Fin N ↦ E),
      blockLowerBidiagOp N (S Δt) x = shootingRHS N y0 := by
  refine ⟨WithLp.toLp 2 fun i : Fin N ↦ S ((i : ℕ) * Δt) y0, ?_, ?_⟩
  · exact (semigroup_orbit_eq_shootingRHS N S Δt y0 _).mpr fun _ ↦ rfl
  · intro x hx
    ext i
    exact (semigroup_orbit_eq_shootingRHS N S Δt y0 x).mp hx i

/-- Left-preconditioning equivalence: applying `blockLowerTriPowersOp N G` to
`blockLowerBidiagOp N F x = rhs` yields an equivalent linear system for all `N : ℕ` and
`F G : E →L[ℝ] E`. -/
theorem precond_blockLowerBidiag_eq_iff (N : ℕ) (F G : E →L[ℝ] E)
    (x rhs : PiLp 2 (fun _ : Fin N ↦ E)) :
    (blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F) x =
        blockLowerTriPowersOp N G rhs ↔
      blockLowerBidiagOp N F x = rhs := by
  constructor
  · intro h
    have hcomp := congr_arg (blockLowerBidiagOp N G) h
    have hid1 := DFunLike.congr_fun (blockLowerBidiagOp_comp_blockLowerTriPowersOp N G)
      (blockLowerBidiagOp N F x)
    have hid2 := DFunLike.congr_fun (blockLowerBidiagOp_comp_blockLowerTriPowersOp N G) rhs
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp hid1 hid2
    rwa [hid1, hid2] at hcomp
  · intro h
    simp only [ContinuousLinearMap.comp_apply, h]

/-- Recurrence characterization of the forced shooting equation
`blockLowerBidiagOp N F x = forcedShootingRHS N y0 g`. -/
theorem blockLowerBidiagOp_eq_forcedShootingRHS_iff (N : ℕ) (F : E →L[ℝ] E) (y0 : E)
    (g : Fin (N - 1) → E) (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    blockLowerBidiagOp N F x = forcedShootingRHS N y0 g ↔
      (∀ h : 0 < N, x ⟨0, h⟩ = y0) ∧
        ∀ (k : ℕ) (hk : k + 1 < N),
          x ⟨k + 1, hk⟩ = F (x ⟨k, Nat.lt_of_succ_lt hk⟩) + g ⟨k, Nat.lt_pred_of_succ_lt hk⟩ := by
  constructor
  · intro h
    refine ⟨fun hN ↦ ?_, fun k hk ↦ ?_⟩
    · have h0 := congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ z ⟨0, hN⟩) h
      rw [blockLowerBidiagOp_apply, blockLowerBidiag_of_val_eq_zero F _ rfl] at h0
      exact h0
    · have hk1 := congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ z ⟨k + 1, hk⟩) h
      rw [blockLowerBidiagOp_apply, blockLowerBidiag_mk_succ, forcedShootingRHS_mk_succ] at hk1
      exact (sub_eq_iff_eq_add.mp hk1).trans (add_comm _ _)
  · rintro ⟨h0, hstep⟩
    ext i
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · have hN : 0 < N := hi ▸ i.pos
      have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi
      rw [hi_eq, blockLowerBidiagOp_apply, blockLowerBidiag_of_val_eq_zero F _ rfl]
      exact h0 hN
    · set k := (i : ℕ) - 1
      have hik : (i : ℕ) = k + 1 := (Nat.sub_add_cancel hi).symm
      have hk1 : k + 1 < N := hik ▸ i.isLt
      have hi_eq : i = ⟨k + 1, hk1⟩ := Fin.ext hik
      rw [hi_eq, blockLowerBidiagOp_apply, blockLowerBidiag_mk_succ, forcedShootingRHS_mk_succ,
        hstep k hk1, add_sub_cancel_left]

/-- Coordinate evaluation of `blockLowerTriPowersOp N F (shootingRHS N y0)`. -/
theorem blockLowerTriPowersOp_shootingRHS_apply (N : ℕ) (F : E →L[ℝ] E) (y0 : E) (i : Fin N) :
    blockLowerTriPowersOp N F (shootingRHS N y0) i = (F ^ (i : ℕ)) y0 := by
  have h : blockLowerBidiagOp N F (WithLp.toLp 2 fun j : Fin N ↦ (F ^ (j : ℕ)) y0) =
      shootingRHS N y0 :=
    (blockLowerBidiagOp_eq_shootingRHS_iff_pow N F y0 _).mpr fun _ ↦ rfl
  have h2 := congr_arg (blockLowerTriPowersOp N F) h
  have hid := DFunLike.congr_fun (blockLowerTriPowersOp_comp_blockLowerBidiagOp N F)
    (WithLp.toLp 2 fun j : Fin N ↦ (F ^ (j : ℕ)) y0)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
  rw [hid] at h2
  exact congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ z i) h2.symm

end InversionAndOrbits

section NilpotencyKrylovAndConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma precondDefectOp_apply_aux (N : ℕ) (F G : E →L[ℝ] E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    ∀ (k : ℕ) (hk : k < N),
      precondDefectOp N F G x ⟨k, hk⟩ =
        ∑ j ∈ Finset.univ.filter (· < (⟨k, hk⟩ : Fin N)),
          (G ^ (k - 1 - (j : ℕ))) ((G - F) (x j))
  | 0, hk => by
    have h0 : ((⟨0, hk⟩ : Fin N) : ℕ) = 0 := rfl
    rw [precondDefectOp_def, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply, blockLowerTriPowersOp_apply,
      ← forwardSub_eq_blockLowerTriPowers, forwardSub_of_val_eq_zero G _ h0,
      blockLowerBidiagOp_apply, blockLowerBidiag_of_val_eq_zero F _ h0, sub_self,
      filter_lt_zero_fin _ h0, Finset.sum_empty]
  | k + 1, hk => by
    have hk_lt : k < N := Nat.lt_of_succ_lt hk
    set ik : Fin N := ⟨k, hk_lt⟩
    set ik1 : Fin N := ⟨k + 1, hk⟩
    have ih := precondDefectOp_apply_aux N F G x k hk_lt
    simp only [precondDefectOp_def, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply, blockLowerTriPowersOp_apply] at ih ⊢
    rw [← forwardSub_eq_blockLowerTriPowers] at ih ⊢
    rw [forwardSub_mk_succ, blockLowerBidiagOp_apply, blockLowerBidiag_mk_succ]
    have hstep :
        (x ik1 - F (x ik) + G (forwardSub G (WithLp.ofLp (blockLowerBidiagOp N F x)) ik)) -
            x ik1 =
          G (forwardSub G (WithLp.ofLp (blockLowerBidiagOp N F x)) ik - x ik) +
            (G - F) (x ik) := by
      simp only [map_sub, sub_apply]
      abel
    rw [hstep, ih, map_sum, filter_lt_mk_succ_fin hk, Finset.sum_insert (by simp)]
    have hzero_exp :
        (G ^ (k + 1 - 1 - (ik : ℕ))) ((G - F) (x ik)) = (G - F) (x ik) := by
      have hexp : k + 1 - 1 - (ik : ℕ) = 0 := by simp [ik]
      rw [hexp, pow_zero, one_apply_eq_self]
    simp only [sub_apply] at hzero_exp ⊢
    rw [hzero_exp, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : (j : ℕ) < k := by simpa [Fin.lt_def, ik] using hj
    have hexp : k + 1 - 1 - (j : ℕ) = (k - 1 - (j : ℕ)) + 1 := by omega
    rw [hexp, clm_pow_succ_apply]

/-- Explicit strictly lower-triangular formula for the preconditioned defect operator:
`(precondDefectOp N F G x) i =
  ∑ j ∈ Finset.univ.filter (· < i), (G ^ (i.1 - 1 - j.1)) ((G - F) (x j))`. -/
@[simp, grind =]
theorem precondDefectOp_apply (N : ℕ) (F G : E →L[ℝ] E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) (i : Fin N) :
    precondDefectOp N F G x i =
      ∑ j ∈ Finset.univ.filter (· < i),
        (G ^ ((i : ℕ) - 1 - (j : ℕ))) ((G - F) (x j)) :=
  precondDefectOp_apply_aux N F G x i.val i.isLt

/-- Vanishing of `precondDefectOp N F G` when `G = F`. -/
@[simp, grind =]
theorem precondDefectOp_self (N : ℕ) (F : E →L[ℝ] E) :
    precondDefectOp N F F = 0 := by
  ext x i
  rw [precondDefectOp_apply]
  simp only [PiLp.zero_apply, zero_apply, sub_self, map_zero, Finset.sum_const_zero]

/-- Coordinatewise nilpotency propagation: for all `k : ℕ` and `i : Fin N` with `(i : ℕ) < k`,
`((precondDefectOp N F G ^ k) x) i = 0`. -/
theorem precondDefectOp_pow_apply_eq_zero_of_lt (N : ℕ) (F G : E →L[ℝ] E) :
    ∀ (k : ℕ) (x : PiLp 2 (fun _ : Fin N ↦ E)) (i : Fin N),
      (i : ℕ) < k → ((precondDefectOp N F G ^ k) x) i = 0
  | 0, _, i, hi => False.elim (Nat.not_lt_zero _ hi)
  | k + 1, x, i, hi => by
    rw [clm_pow_succ_apply, precondDefectOp_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt_i : (j : ℕ) < (i : ℕ) := (Finset.mem_filter.mp hj).2
    have hj_lt_k : (j : ℕ) < k := Nat.lt_of_lt_of_le hj_lt_i (Nat.lt_succ_iff.mp hi)
    rw [precondDefectOp_pow_apply_eq_zero_of_lt N F G k x j hj_lt_k, map_zero, map_zero]

/-- Nilpotency of the preconditioned Parareal defect operator: `precondDefectOp N F G ^ N = 0`
on `PiLp 2 (fun _ : Fin N ↦ E)`. -/
@[simp, grind =]
theorem precondDefectOp_pow_eq_zero (N : ℕ) (F G : E →L[ℝ] E) :
    precondDefectOp N F G ^ N = 0 := by
  ext x i
  exact precondDefectOp_pow_apply_eq_zero_of_lt N F G N x i i.isLt

/-- Higher-power nilpotency of `precondDefectOp N F G` for any exponent `k ≥ N`. -/
theorem precondDefectOp_pow_eq_zero_of_le (N : ℕ) (F G : E →L[ℝ] E) {k : ℕ} (hk : N ≤ k) :
    precondDefectOp N F G ^ k = 0 := by
  ext x i
  exact precondDefectOp_pow_apply_eq_zero_of_lt N F G k x i (lt_of_lt_of_le i.isLt hk)

private lemma clm_toLinearMap_pow {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] V) (k : ℕ) :
    (T ^ k).toLinearMap = T.toLinearMap ^ k := by
  induction k with
  | zero =>
    ext v
    rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp]
    exact congr_arg (· ∘ₗ T.toLinearMap) ih

private lemma precond_pow_mem_krylovSubspace (N : ℕ) (F G : E →L[ℝ] E)
    (v : PiLp 2 (fun _ : Fin N ↦ E)) :
    let f : Module.End ℝ (PiLp 2 (fun _ : Fin N ↦ E)) :=
      (blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F).toLinearMap
    (f ^ N) v ∈ f.krylovSubspace v N := by
  intro f
  let V := PiLp 2 (fun _ : Fin N ↦ E)
  have hf_sub : f - (1 : Module.End ℝ V) = (precondDefectOp N F G).toLinearMap := by
    ext u i
    rfl
  have hnil : (f - (1 : Module.End ℝ V)) ^ N = 0 := by
    rw [hf_sub, ← clm_toLinearMap_pow, precondDefectOp_pow_eq_zero]
    rfl
  have hcomm : Commute f (-1 : Module.End ℝ V) :=
    Commute.neg_right (Commute.one_right f)
  have hbin : (f + (-1 : Module.End ℝ V)) ^ N =
      ∑ k ∈ Finset.range (N + 1), f ^ k * (-1 : Module.End ℝ V) ^ (N - k) * (N.choose k : ℕ) :=
    hcomm.add_pow N
  rw [← sub_eq_add_neg, hnil, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_self, Nat.cast_one, mul_one] at hbin
  have hpowN : (f ^ N) v =
      - ∑ k ∈ Finset.range N,
        (f ^ k * (-1 : Module.End ℝ V) ^ (N - k) * (N.choose k : ℕ)) v := by
    have hv := DFunLike.congr_fun hbin v
    simp only [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.sum_apply] at hv
    exact eq_neg_of_add_eq_zero_right hv.symm
  rw [hpowN]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk ↦ ?_)
  have hk_lt : k < N := Finset.mem_range.mp hk
  have hchoose : ((N.choose k : ℕ) : Module.End ℝ V) v = (N.choose k : ℝ) • v := by
    simp [Nat.cast_smul_eq_nsmul]
  have hneg_iter : ∀ (m : ℕ) (w : V), ((-1 : Module.End ℝ V) ^ m) w = (-1 : ℝ) ^ m • w := by
    intro m w
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ', mul_apply_eq_comp, ihm, pow_succ', neg_one_mul, neg_smul]
      rfl
  have hterm :
      (f ^ k * (-1 : Module.End ℝ V) ^ (N - k) * (N.choose k : ℕ)) v =
        ((-1 : ℝ) ^ (N - k) * (N.choose k : ℝ)) • ((f ^ k) v) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hchoose, hneg_iter (N - k)]
    simp only [map_smul, smul_smul]
  rw [hterm]
  exact Submodule.smul_mem _ _ (f.pow_apply_mem_krylovSubspace v hk_lt)

/-- Dimension-independent Krylov subspace stabilization: for
`M = blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F` on `PiLp 2 (fun _ : Fin N ↦ E)` (with
arbitrary normed space `E`), the Krylov subspace `M.toLinearMap.krylovSubspace v m` stabilizes
at step `N` for all `m ≥ N`. -/
theorem krylovSubspace_precond_stabilizes (N : ℕ) (F G : E →L[ℝ] E)
    (v : PiLp 2 (fun _ : Fin N ↦ E)) {m : ℕ} (hm : N ≤ m) :
    Module.End.krylovSubspace
        (blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F).toLinearMap v m =
      Module.End.krylovSubspace
        (blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F).toLinearMap v N := by
  let f : Module.End ℝ (PiLp 2 (fun _ : Fin N ↦ E)) :=
    (blockLowerTriPowersOp N G ∘L blockLowerBidiagOp N F).toLinearMap
  have hpowN : (f ^ N) v ∈ f.krylovSubspace v N :=
    precond_pow_mem_krylovSubspace N F G v
  have hsucc : f.krylovSubspace v (N + 1) = f.krylovSubspace v N := by
    refine le_antisymm ?_ (f.krylovSubspace_mono v (Nat.le_succ N))
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjN | rfl
    · exact f.pow_apply_mem_krylovSubspace v hjN
    · exact hpowN
  exact f.krylovSubspace_eq_of_succ_eq hsucc hm

private lemma pararealStep_eq_pararealPrecondStep_aux (N : ℕ) (F G : E →L[ℝ] E) (y0 : E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    ∀ (k : ℕ) (hk : k < N),
      pararealStep F G y0 (WithLp.ofLp x) ⟨k, hk⟩ =
        pararealPrecondStep N F G (shootingRHS N y0) x ⟨k, hk⟩
  | 0, hk => by
    have h0 : ((⟨0, hk⟩ : Fin N) : ℕ) = 0 := rfl
    rw [pararealStep_of_val_eq_zero F G y0 _ h0, pararealPrecondStep_apply, PiLp.add_apply,
      blockLowerTriPowersOp_apply, ← forwardSub_eq_blockLowerTriPowers,
      forwardSub_of_val_eq_zero G _ h0, PiLp.sub_apply, shootingRHS_apply,
      blockLowerBidiagOp_apply, blockLowerBidiag_of_val_eq_zero F _ h0]
    simp only [↓reduceIte, add_sub_cancel]
  | k + 1, hk => by
    have hk_lt : k < N := Nat.lt_of_succ_lt hk
    set ik : Fin N := ⟨k, hk_lt⟩
    set ik1 : Fin N := ⟨k + 1, hk⟩
    have ih := pararealStep_eq_pararealPrecondStep_aux N F G y0 x k hk_lt
    rw [pararealPrecondStep_apply, PiLp.add_apply, blockLowerTriPowersOp_apply,
      ← forwardSub_eq_blockLowerTriPowers] at ih ⊢
    rw [pararealStep_mk_succ, forwardSub_mk_succ, PiLp.sub_apply, shootingRHS_apply]
    simp only [ik1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      blockLowerBidiagOp_apply, blockLowerBidiag_mk_succ, zero_sub]
    have hcorr :
        forwardSub G (WithLp.ofLp (shootingRHS N y0 - blockLowerBidiagOp N F x)) ik =
          pararealStep F G y0 (WithLp.ofLp x) ik - x ik :=
      eq_sub_of_add_eq' ih.symm
    rw [hcorr, map_sub]
    abel

/-- Equivalence between the coordinate Parareal predictor–corrector sweep `pararealStep` and the
preconditioned Richardson sweep `pararealPrecondStep` at `rhs = shootingRHS N y0`. -/
theorem pararealStep_eq_pararealPrecondStep (N : ℕ) (F G : E →L[ℝ] E) (y0 : E)
    (x : PiLp 2 (fun _ : Fin N ↦ E)) :
    WithLp.toLp 2 (pararealStep F G y0 (WithLp.ofLp x)) =
      pararealPrecondStep N F G (shootingRHS N y0) x := by
  ext i
  exact pararealStep_eq_pararealPrecondStep_aux N F G y0 x i.val i.isLt

/-- Exact one-step error propagation for `pararealPrecondStep`: relative to the exact fine
solution `xStar = blockLowerTriPowersOp N F rhs`, the residual transforms by
`- precondDefectOp N F G`. -/
theorem pararealPrecondStep_sub_fine (N : ℕ) (F G : E →L[ℝ] E)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ E)) :
    pararealPrecondStep N F G rhs x - blockLowerTriPowersOp N F rhs =
      - precondDefectOp N F G (x - blockLowerTriPowersOp N F rhs) := by
  set xStar := blockLowerTriPowersOp N F rhs
  have hrhs : blockLowerBidiagOp N F xStar = rhs := by
    have h := DFunLike.congr_fun (blockLowerBidiagOp_comp_blockLowerTriPowersOp N F) rhs
    exact h
  rw [pararealPrecondStep_apply, precondDefectOp_def]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  have hmap1 :
      (blockLowerTriPowersOp N G) (rhs - (blockLowerBidiagOp N F) x) i =
        (blockLowerTriPowersOp N G) ((blockLowerBidiagOp N F) xStar) i -
          (blockLowerTriPowersOp N G) ((blockLowerBidiagOp N F) x) i := by
    rw [← hrhs, map_sub, PiLp.sub_apply]
  have hmap2 :
      (blockLowerTriPowersOp N G) ((blockLowerBidiagOp N F) (x - xStar)) i =
        (blockLowerTriPowersOp N G) ((blockLowerBidiagOp N F) x) i -
          (blockLowerTriPowersOp N G) ((blockLowerBidiagOp N F) xStar) i := by
    rw [map_sub, map_sub, PiLp.sub_apply]
  rw [hmap1, hmap2]
  abel

/-- Multi-step error propagation for `Nat.iterate (pararealPrecondStep N F G rhs) k x`. -/
theorem pararealPrecondStep_iterate_sub_fine (N : ℕ) (F G : E →L[ℝ] E)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ E)) (k : ℕ) :
    Nat.iterate (pararealPrecondStep N F G rhs) k x - blockLowerTriPowersOp N F rhs =
      (-1 : ℝ) ^ k • ((precondDefectOp N F G ^ k) (x - blockLowerTriPowersOp N F rhs)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pararealPrecondStep_sub_fine, ih, map_smul, pow_succ',
      clm_pow_succ_apply, neg_one_mul, neg_smul]

/-- Finite-step convergence of preconditioned Parareal: for any right-hand side `rhs`, any initial
iterate `x`, and any step count `k ≥ N`, `Nat.iterate (pararealPrecondStep N F G rhs) k x` equals
the exact fine solution `blockLowerTriPowersOp N F rhs`. -/
theorem pararealPrecondStep_iterate_eq_of_le (N : ℕ) (F G : E →L[ℝ] E)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ E)) {k : ℕ} (hk : N ≤ k) :
    Nat.iterate (pararealPrecondStep N F G rhs) k x = blockLowerTriPowersOp N F rhs := by
  refine sub_eq_zero.mp ?_
  rw [pararealPrecondStep_iterate_sub_fine, precondDefectOp_pow_eq_zero_of_le N F G hk]
  simp

/-- Fixed-point characterization of `pararealPrecondStep`: `pararealPrecondStep N F G rhs x = x`
if and only if `x` equals the exact fine solution `blockLowerTriPowersOp N F rhs`. -/
theorem pararealPrecondStep_fixedPoint_iff (N : ℕ) (F G : E →L[ℝ] E)
    (rhs x : PiLp 2 (fun _ : Fin N ↦ E)) :
    pararealPrecondStep N F G rhs x = x ↔ x = blockLowerTriPowersOp N F rhs := by
  rw [← blockLowerBidiagOp_eq_iff_eq_blockLowerTriPowersOp]
  constructor
  · intro h
    have hzero : blockLowerTriPowersOp N G (rhs - blockLowerBidiagOp N F x) = 0 := by
      have h1 : x + blockLowerTriPowersOp N G (rhs - blockLowerBidiagOp N F x) = x + 0 := by
        simpa [pararealPrecondStep_apply] using h
      exact add_left_cancel h1
    have hcomp := congr_arg (blockLowerBidiagOp N G) hzero
    have hid := DFunLike.congr_fun (blockLowerBidiagOp_comp_blockLowerTriPowersOp N G)
      (rhs - blockLowerBidiagOp N F x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_zero] at hcomp hid
    rw [hid] at hcomp
    exact (sub_eq_zero.mp hcomp).symm
  · intro h
    simp [pararealPrecondStep_apply, h]

private lemma toLp_pararealStep_iterate (N : ℕ) (F G : E →L[ℝ] E) (y0 : E) (u : Fin N → E)
    (k : ℕ) :
    WithLp.toLp 2 (Nat.iterate (pararealStep F G y0) k u) =
      Nat.iterate (pararealPrecondStep N F G (shootingRHS N y0)) k (WithLp.toLp 2 u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact pararealStep_eq_pararealPrecondStep N F G y0 _

/-- Finite-step convergence of the coordinate Parareal predictor–corrector sweep: for any initial
guess `u : Fin N → E` and any step count `k ≥ N`, `Nat.iterate (pararealStep F G y0) k u i`
equals `(F ^ i.1) y0` for all `i : Fin N`. -/
theorem pararealStep_iterate_eq_of_le (N : ℕ) (F G : E →L[ℝ] E) (y0 : E) (u : Fin N → E)
    {k : ℕ} (hk : N ≤ k) (i : Fin N) :
    Nat.iterate (pararealStep F G y0) k u i = (F ^ (i : ℕ)) y0 := by
  have h1 := congr_arg (fun z : PiLp 2 (fun _ : Fin N ↦ E) ↦ z i)
    (toLp_pararealStep_iterate N F G y0 u k)
  rw [pararealPrecondStep_iterate_eq_of_le N F G (shootingRHS N y0) (WithLp.toLp 2 u) hk,
    blockLowerTriPowersOp_shootingRHS_apply] at h1
  exact h1

/-- Finite-step convergence of Parareal for $C_0$-semigroup time-stepping: for any coarse
propagator `G`, step size `Δt : ℝ≥0`, initial guess `u : Fin N → E`, and step count `k ≥ N`,
`Nat.iterate (pararealStep (S Δt) G y0) k u i = S (i.1 * Δt) y0`. -/
theorem semigroup_pararealStep_iterate_eq_of_le (N : ℕ)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup E) (Δt : ℝ≥0)
    (G : E →L[ℝ] E) (y0 : E) (u : Fin N → E) {k : ℕ} (hk : N ≤ k) (i : Fin N) :
    Nat.iterate (pararealStep (S Δt) G y0) k u i = S ((i : ℕ) * Δt) y0 := by
  rw [pararealStep_iterate_eq_of_le N (S Δt) G y0 u hk i, S.map_natCast_mul Δt (i : ℕ)]

private lemma opNorm_pow_le_one (G : E →L[ℝ] E) (hG : ‖G‖ ≤ 1) (m : ℕ) : ‖G ^ m‖ ≤ 1 := by
  induction m with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [pow_succ]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    simpa using mul_le_mul ih hG (norm_nonneg G) zero_le_one

private lemma card_filter_lt_fin {N : ℕ} (i : Fin N) :
    (Finset.univ.filter (· < i)).card = (i : ℕ) := by
  refine Finset.card_eq_of_bijective (fun k hk ↦ ⟨k, hk.trans i.isLt⟩) ?_ ?_ ?_
  · rintro ⟨j, hjN⟩ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
    exact ⟨j, hj, rfl⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact hk
  · intro k₁ k₂ _ _ h
    exact Fin.mk.inj h

private lemma sum_val_fin_eq_div (N : ℕ) :
    (∑ i : Fin N, ((i : ℕ) : ℝ)) = ((N * (N - 1) : ℕ) : ℝ) / 2 := by
  have hnat : (∑ i : Fin N, (i : ℕ)) = N * (N - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) N, Finset.sum_range_id]
  have hdvd : 2 ∣ N * (N - 1) := by
    rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (m + m - 1), ?_⟩
      ring
    · refine ⟨(2 * m + 1) * m, ?_⟩
      have hsub : 2 * m + 1 - 1 = 2 * m := by omega
      rw [hsub]
      ring
  have hcast : ((∑ i : Fin N, (i : ℕ) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) / 2 := by
    rw [hnat, Nat.cast_div hdvd (by norm_num)]
    norm_num
  rw [Nat.cast_sum] at hcast
  exact hcast

/-- Operator norm bound on `precondDefectOp N F G` over an arbitrary real normed space `E`:
if `‖G‖ ≤ 1` and `‖G - F‖ ≤ η` (`0 ≤ η`), then
`‖precondDefectOp N F G‖ ≤ Real.sqrt ((N * (N - 1) : ℕ) / 2) * η`. -/
theorem norm_precondDefectOp_le (N : ℕ) (F G : E →L[ℝ] E) {η : ℝ}
    (hG : ‖G‖ ≤ 1) (hGF : ‖G - F‖ ≤ η) (hη : 0 ≤ η) :
    ‖precondDefectOp N F G‖ ≤ Real.sqrt ((N * (N - 1) : ℕ) / 2) * η := by
  have hcoeff_nonneg : 0 ≤ Real.sqrt ((N * (N - 1) : ℕ) / 2) * η := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hcoeff_nonneg fun x ↦ ?_
  have hrhs_nonneg : 0 ≤ Real.sqrt ((N * (N - 1) : ℕ) / 2) * η * ‖x‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nonneg]
  have hcoord : ∀ i : Fin N,
      ‖precondDefectOp N F G x i‖ ^ 2 ≤ η ^ 2 * ((i : ℕ) : ℝ) * ‖x‖ ^ 2 := by
    intro i
    let s : Finset (Fin N) := Finset.univ.filter (· < i)
    have htri : ‖precondDefectOp N F G x i‖ ≤ η * ∑ j ∈ s, ‖x j‖ := by
      rw [precondDefectOp_apply]
      calc
        ‖∑ j ∈ s, (G ^ ((i : ℕ) - 1 - (j : ℕ))) ((G - F) (x j))‖
            ≤ ∑ j ∈ s, ‖(G ^ ((i : ℕ) - 1 - (j : ℕ))) ((G - F) (x j))‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ s, η * ‖x j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : ‖(G ^ ((i : ℕ) - 1 - (j : ℕ))) ((G - F) (x j))‖ ≤
              ‖G ^ ((i : ℕ) - 1 - (j : ℕ))‖ * ‖(G - F) (x j)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖G ^ ((i : ℕ) - 1 - (j : ℕ))‖ * ‖(G - F) (x j)‖ ≤
              1 * (η * ‖x j‖) := by
            refine mul_le_mul (opNorm_pow_le_one G hG _)
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right hGF (norm_nonneg _)))
              (norm_nonneg _) zero_le_one
          linarith
        _ = η * ∑ j ∈ s, ‖x j‖ := (Finset.mul_sum _ _ _).symm
    have hsum_nonneg : 0 ≤ η * ∑ j ∈ s, ‖x j‖ :=
      mul_nonneg hη (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hsq1 : ‖precondDefectOp N F G x i‖ ^ 2 ≤ (η * ∑ j ∈ s, ‖x j‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).mpr htri
    have hcs : (∑ j ∈ s, (1 : ℝ) * ‖x j‖) ^ 2 ≤
        (∑ j ∈ s, (1 : ℝ) ^ 2) * (∑ j ∈ s, ‖x j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖x j‖)
    have hones : (∑ j ∈ s, (1 : ℝ) ^ 2) = ((i : ℕ) : ℝ) := by
      simp [s, card_filter_lt_fin]
    have hsub : (∑ j ∈ s, ‖x j‖ ^ 2) ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (‖x j‖)
    have hcs2 : (∑ j ∈ s, ‖x j‖) ^ 2 ≤ ((i : ℕ) : ℝ) * ‖x‖ ^ 2 := by
      have hrewrite : (∑ j ∈ s, ‖x j‖) = ∑ j ∈ s, (1 : ℝ) * ‖x j‖ := by
        simp
      rw [hrewrite]
      refine hcs.trans ?_
      rw [hones]
      exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    calc
      ‖precondDefectOp N F G x i‖ ^ 2 ≤ (η * ∑ j ∈ s, ‖x j‖) ^ 2 := hsq1
      _ = η ^ 2 * (∑ j ∈ s, ‖x j‖) ^ 2 := by ring
      _ ≤ η ^ 2 * (((i : ℕ) : ℝ) * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg η)
      _ = η ^ 2 * ((i : ℕ) : ℝ) * ‖x‖ ^ 2 := by ring
  have hrad_nonneg : 0 ≤ ((N * (N - 1) : ℕ) : ℝ) / 2 := by positivity
  calc
    ‖precondDefectOp N F G x‖ ^ 2
        = ∑ i : Fin N, ‖precondDefectOp N F G x i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
    _ ≤ ∑ i : Fin N, η ^ 2 * ((i : ℕ) : ℝ) * ‖x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin N, ((i : ℕ) : ℝ)) * η ^ 2 * ‖x‖ ^ 2 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    _ = (((N * (N - 1) : ℕ) : ℝ) / 2) * η ^ 2 * ‖x‖ ^ 2 := by rw [sum_val_fin_eq_div]
    _ = (Real.sqrt ((N * (N - 1) : ℕ) / 2)) ^ 2 * η ^ 2 * ‖x‖ ^ 2 := by
      rw [Real.sq_sqrt hrad_nonneg]
    _ = (Real.sqrt ((N * (N - 1) : ℕ) / 2) * η * ‖x‖) ^ 2 := by ring

/-- Linear-in-`N` operator norm bound `‖precondDefectOp N F G‖ ≤ N * η` when `‖G‖ ≤ 1` and
`‖G - F‖ ≤ η` (`0 ≤ η`). -/
theorem norm_precondDefectOp_le_mul (N : ℕ) (F G : E →L[ℝ] E) {η : ℝ}
    (hG : ‖G‖ ≤ 1) (hGF : ‖G - F‖ ≤ η) (hη : 0 ≤ η) :
    ‖precondDefectOp N F G‖ ≤ (N : ℝ) * η := by
  refine (norm_precondDefectOp_le N F G hG hGF hη).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hη
  rw [Real.sqrt_le_left (Nat.cast_nonneg N)]
  have hprod : ((N * (N - 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hnat : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have hreal : ((N * (N - 1) : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [sq] using hreal
  linarith [sq_nonneg (N : ℝ)]

/-- Nontrivial sharpness witness on `ℝ` for `N = 2`: `precondDefectOp 2 (2 • id) id` is nonzero
and its square vanishes, achieving the exact operator norm bound `1`. -/
theorem exists_precondDefectOp_witness_ne_zero :
    let F : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let G : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    precondDefectOp 2 F G ≠ 0 ∧
      precondDefectOp 2 F G ^ 2 = 0 ∧
      ‖precondDefectOp 2 F G‖ ≤ Real.sqrt ((2 * (2 - 1) : ℕ) / 2) * 1 := by
  dsimp only
  set F : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  set G : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  refine ⟨fun h ↦ ?_, precondDefectOp_pow_eq_zero 2 F G, ?_⟩
  · have h1 := DFunLike.congr_fun h (WithLp.toLp 2 ![1, 0])
    have h1_idx := congr_arg (fun z : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ z 1) h1
    rw [precondDefectOp_apply] at h1_idx
    simp [F, G, Finset.sum_filter] at h1_idx
    norm_num at h1_idx
  · refine norm_precondDefectOp_le 2 F G ?_ ?_ zero_le_one
    · simp [G]
    · have hsub : G - F = - ContinuousLinearMap.id ℝ ℝ := by
        ext
        simp [F, G]
        ring
      rw [hsub, norm_neg]
      simp

end NilpotencyKrylovAndConvergence

end NumericalAnalysis.MultipleShooting
