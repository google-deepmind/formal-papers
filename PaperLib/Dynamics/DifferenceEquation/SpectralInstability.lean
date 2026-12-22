module

public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Charpoly.Basic

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Delay State-Space Linearization, Clark's Criterion, and Spectral Instability

This module connects $m$-step delay difference equations $y_{n+m} = F(y_n, \dots, y_{n+m-1})$ with
finite-dimensional discrete-time dynamical systems, proves Clark's criterion for delay companion
matrices, and establishes general nonlinear spectral instability (Lyapunov's first method):

1. **Delay state-space embedding (`Dynamics.delayStateMap`)**: packages $(x_0, \dots, x_{m-1})
   \mapsto (x_1, \dots, x_{m-1}, F(x))$, matches iterates to `Dynamics.delayOrbit`, characterizes
   constant equilibria, and propagates continuity and Fr\'echet differentiability.
2. **Delay row-companion matrix and Clark's criterion (`Matrix.delayRowCompanionMatrix`)**:
   computes `(delayRowCompanionMatrix c).charpoly` for all $\tau \ge 0$, proves Clark's 1976
   $\ell^1$-criterion $\sum_{i=0}^\tau |c_i| < 1 \implies \mathrm{IsSchurStable}$, and derives
   local and nonnegative global asymptotic stability criteria for nonlinear delay equations.
3. **General nonlinear spectral instability**: if a fixed point $x^*$ of $f$ has Fr\'echet
   derivative with an eigenvalue $\mu \in \mathbb{C}$ satisfying $\|\mu\| > 1$ (without
   hyperbolicity, real eigenvalues, diagonalizability, or nonnegativity), then $x^*$ is not
   discrete-time Lyapunov stable under $f$.
4. **Nontrivial stability, instability, and sharpness witnesses**: signed and nonnegative two-step
   delay witnesses, an expanding spiral map, a nonhyperbolic center-plus-unstable map, an unstable
   two-step delay map, and sharpness counterexamples at $\|\mu\| = 1$ and $\sum |c_i| = 1$.

## Main declarations

- `Dynamics.delayStateMap`, `Dynamics.delayStateMap_def`, `Dynamics.delayStateMap_apply`,
  `Dynamics.delayStateMap_apply_castSucc`, `Dynamics.delayStateMap_apply_last`,
  `Dynamics.iterate_delayStateMap_eq_delayOrbit`, `Dynamics.delayStateMap_const_eq_iff`,
  `Dynamics.continuous_delayStateMap`, `Dynamics.continuousAt_delayStateMap`,
  `Dynamics.hasFDerivAt_delayStateMap`,
  `Dynamics.isDiscreteLocallyAsymptoticallyStable_delayStateMap_of_sum_abs_lt_one`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_nonneg_delayStateMap_of_sum_lt_one`.
- `Matrix.delayRowCompanionMatrix`, `Matrix.delayRowCompanionMatrix_def`,
  `Matrix.delayRowCompanionMatrix_apply`, `Matrix.delayRowCompanionMatrix_castSucc`,
  `Matrix.delayRowCompanionMatrix_last`, `Matrix.delayRowCompanionMatrix_charpoly`,
  `Matrix.delayRowCompanionMatrix_twoTerm_charpoly`,
  `Matrix.isSchurStable_delayRowCompanionMatrix_of_sum_abs_lt_one`,
  `Matrix.not_isSchurStable_delayRowCompanionMatrix_unitCircle`.
- `Dynamics.not_isDiscreteLyapunovStable_of_exists_eigenvalue_norm_gt_one`,
  `Dynamics.not_isDiscreteLyapunovStable_of_mulVecLin_eigenvalue_norm_gt_one`,
  `Dynamics.not_isDiscreteLyapunovStable_of_charpoly_root_norm_gt_one`,
  `Dynamics.not_isDiscreteLyapunovStable_of_fderiv_eigenvalue_norm_gt_one`,
  `Dynamics.not_isDiscreteLyapunovStable_delayStateMap_of_charpoly_root_norm_gt_one`.
- `Dynamics.isDiscreteLocallyAsymptoticallyStable_signedTwoStepDelay`,
  `Dynamics.isDiscreteGloballyAsymptoticallyStableIn_nonnegTwoStepDelay`,
  `Dynamics.not_isDiscreteLyapunovStable_spiralMap`,
  `Dynamics.not_isDiscreteLyapunovStable_centerUnstableMap`,
  `Dynamics.not_isDiscreteLyapunovStable_unstableTwoStepDelay`,
  `Dynamics.isDiscreteLyapunovStable_quarterTurnMap_sharp`.

## References

* Christopher J. Greyson-Gaito, Sabrina H. Streipert, Gail S. K. Wolkowicz, *Adding a
  fecundity-survival trade-off to a discrete population model with maturation delay*,
  arXiv:2507.18765 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology Matrix

/-! ### 1. Delay state-space embedding -/

namespace Dynamics

section DelayStateMap

variable {α : Type*}

/-- State-space shift embedding of an $m$-step delay step operator
`F : (Fin m → α) → α`, mapping `(x₀, …, x_{m-1})` to `(x₁, …, x_{m-1}, F x)`. -/
def delayStateMap {m : ℕ} (F : (Fin m → α) → α) (x : Fin m → α) : Fin m → α :=
  fun i ↦ if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else F x

/-- Definitional characterization of `Dynamics.delayStateMap`. -/
theorem delayStateMap_def {m : ℕ} (F : (Fin m → α) → α) :
    delayStateMap F = fun x i ↦ if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else F x := rfl

/-- Coordinatewise evaluation formula for `Dynamics.delayStateMap`. -/
theorem delayStateMap_apply {m : ℕ} (F : (Fin m → α) → α) (x : Fin m → α) (i : Fin m) :
    delayStateMap F x i = if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else F x := rfl

/-- On non-final coordinates `i.castSucc`, `delayStateMap F x` shifts forward to `x i.succ`. -/
@[simp, grind =]
theorem delayStateMap_apply_castSucc {τ : ℕ} (F : (Fin (τ + 1) → α) → α)
    (x : Fin (τ + 1) → α) (i : Fin τ) : delayStateMap F x i.castSucc = x i.succ := by
  rw [delayStateMap_apply, Fin.val_castSucc, dite_eq_left (Nat.add_lt_add_right i.isLt 1)]
  rfl

/-- On the final coordinate `Fin.last τ`, `delayStateMap F x` evaluates `F x`. -/
@[simp, grind =]
theorem delayStateMap_apply_last {τ : ℕ} (F : (Fin (τ + 1) → α) → α) (x : Fin (τ + 1) → α) :
    delayStateMap F x (Fin.last τ) = F x := by
  rw [delayStateMap_apply, Fin.val_last, dite_eq_right (Nat.lt_irrefl (τ + 1))]

/-- Iterates of `delayStateMap F` recover shifted windows of `delayOrbit F init`. -/
theorem iterate_delayStateMap_eq_delayOrbit {m : ℕ} (F : (Fin m → α) → α)
    (init : Fin m → α) (n : ℕ) (i : Fin m) :
    (delayStateMap F)^[n] init i = delayOrbit F init (n + i.val) := by
  induction n generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, zero_add]; exact (delayOrbit_lt F init i.isLt).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', delayStateMap_apply]
    split_ifs with h
    · have hidx : n + 1 + i.val = n + (⟨i.val + 1, h⟩ : Fin m).val := by simp only; omega
      rw [ih ⟨i.val + 1, h⟩, hidx]
    · have hidx : n + 1 + i.val = n + m := by omega
      rw [hidx, delayOrbit_add]; congr 1; ext j; exact ih j

/-- A constant state `fun _ ↦ c` is fixed by `delayStateMap F` iff `F (fun _ ↦ c) = c`. -/
theorem delayStateMap_const_eq_iff {τ : ℕ} (F : (Fin (τ + 1) → α) → α) (c : α) :
    delayStateMap F (fun _ ↦ c) = (fun _ ↦ c) ↔ F (fun _ ↦ c) = c :=
  ⟨fun h ↦ by simpa using congrFun h (Fin.last τ),
   fun h ↦ by ext i; exact Fin.lastCases (by simp [h]) (fun k ↦ by simp) i⟩

/-- Continuity of `F` implies continuity of `delayStateMap F`. -/
theorem continuous_delayStateMap [TopologicalSpace α] {m : ℕ} {F : (Fin m → α) → α}
    (hF : Continuous F) : Continuous (delayStateMap F) := by
  refine continuous_pi fun i ↦ ?_; simp only [delayStateMap_apply]
  split_ifs with h
  · exact continuous_apply (⟨i.val + 1, h⟩ : Fin m)
  · exact hF

/-- Pointwise continuity of `F` at `x` implies pointwise continuity of `delayStateMap F` at `x`. -/
theorem continuousAt_delayStateMap [TopologicalSpace α] {m : ℕ} {F : (Fin m → α) → α}
    {x : Fin m → α} (hF : ContinuousAt F x) : ContinuousAt (delayStateMap F) x := by
  refine continuousAt_pi.mpr fun i ↦ ?_; simp only [delayStateMap_apply]
  split_ifs with h
  · exact (continuous_apply (⟨i.val + 1, h⟩ : Fin m)).continuousAt
  · exact hF

end DelayStateMap

end Dynamics

/-! ### 2. Delay row-companion matrix, characteristic polynomial, and Clark's stability criterion -/

namespace Matrix

section DelayRowCompanionDef

variable {R : Type*} [Zero R] [One R] {τ : ℕ}

/-- The `(τ + 1) × (τ + 1)` row-companion matrix associated with `x_{n+τ+1} = ∑ j, c j * x_{n+j}`:
superdiagonal `1`s in rows `0, …, τ - 1` and coefficients `c` in row `Fin.last τ`. -/
def delayRowCompanionMatrix (c : Fin (τ + 1) → R) : Matrix (Fin (τ + 1)) (Fin (τ + 1)) R :=
  Matrix.of fun i j ↦ Fin.lastCases c (fun k j ↦ if k.succ = j then 1 else 0) i j

/-- Definitional characterization of `Matrix.delayRowCompanionMatrix`. -/
theorem delayRowCompanionMatrix_def (c : Fin (τ + 1) → R) :
    delayRowCompanionMatrix c =
      Matrix.of fun i j ↦ Fin.lastCases c (fun k j ↦ if k.succ = j then 1 else 0) i j := rfl

/-- Entrywise evaluation formula for `Matrix.delayRowCompanionMatrix`. -/
theorem delayRowCompanionMatrix_apply (c : Fin (τ + 1) → R) (i j : Fin (τ + 1)) :
    delayRowCompanionMatrix c i j = Fin.lastCases c (fun k j ↦ if k.succ = j then 1 else 0) i j :=
  rfl

/-- Non-final rows `i.castSucc` of `delayRowCompanionMatrix c` hold `1` at `i.succ` and `0`
elsewhere. -/
@[simp, grind =]
theorem delayRowCompanionMatrix_castSucc (c : Fin (τ + 1) → R) (i : Fin τ) (j : Fin (τ + 1)) :
    delayRowCompanionMatrix c i.castSucc j = if i.succ = j then 1 else 0 := by
  simp [delayRowCompanionMatrix]

/-- The final row `Fin.last τ` of `delayRowCompanionMatrix c` holds the coefficient vector `c`. -/
@[simp, grind =]
theorem delayRowCompanionMatrix_last (c : Fin (τ + 1) → R) (j : Fin (τ + 1)) :
    delayRowCompanionMatrix c (Fin.last τ) j = c j := by simp [delayRowCompanionMatrix]

end DelayRowCompanionDef

section DelayRowCompanionCharpoly

variable {R : Type*} [CommRing R]

private lemma delayRowCompanionMatrix_submatrix_succ {τ : ℕ} (c : Fin (τ + 2) → R) :
    (delayRowCompanionMatrix c).submatrix Fin.succ Fin.succ =
      delayRowCompanionMatrix (Fin.tail c) := by
  ext r s; rw [Matrix.submatrix_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · rw [Fin.succ_last, delayRowCompanionMatrix_last, delayRowCompanionMatrix_last, Fin.tail]
  · simp only [show k.castSucc.succ = k.succ.castSucc from rfl, delayRowCompanionMatrix_castSucc,
      Fin.succ_inj]

private lemma charmatrix_delayRowCompanionMatrix_submatrix_succ {τ : ℕ} (c : Fin (τ + 2) → R) :
    (delayRowCompanionMatrix c).charmatrix.submatrix Fin.succ Fin.succ =
      (delayRowCompanionMatrix (Fin.tail c)).charmatrix := by
  ext r s; rw [Matrix.submatrix_apply]
  by_cases hrs : r = s
  · subst hrs; rw [charmatrix_apply_eq, charmatrix_apply_eq]
    have hsub := congrFun (congrFun (delayRowCompanionMatrix_submatrix_succ c) r) r
    rw [Matrix.submatrix_apply] at hsub; rw [hsub]
  · rw [charmatrix_apply_ne _ _ _ (Fin.succ_inj.ne.mpr hrs), charmatrix_apply_ne _ _ _ hrs]
    have hsub := congrFun (congrFun (delayRowCompanionMatrix_submatrix_succ c) r) s
    rw [Matrix.submatrix_apply] at hsub; rw [hsub]

/-- **Characteristic polynomial of `Matrix.delayRowCompanionMatrix`**: for every commutative
ring `R`, every `τ : ℕ`, and every `c : Fin (τ + 1) → R`,
`(delayRowCompanionMatrix c).charpoly = X ^ (τ + 1) - ∑ i : Fin (τ + 1), C (c i) * X ^ i.1`. -/
theorem delayRowCompanionMatrix_charpoly {τ : ℕ} (c : Fin (τ + 1) → R) :
    (delayRowCompanionMatrix c).charpoly =
      X ^ (τ + 1) - ∑ i : Fin (τ + 1), C (c i) * X ^ i.val := by
  induction τ with
  | zero =>
    rw [charpoly, det_fin_one, charmatrix_apply_eq,
      show delayRowCompanionMatrix c 0 0 = c 0 from delayRowCompanionMatrix_last c 0]; simp
  | succ τ ih =>
    let M := delayRowCompanionMatrix c
    rw [charpoly, det_succ_column_zero, Fin.sum_univ_succ]
    have h0 : (-1 : R[X]) ^ (0 : Fin (τ + 2)).val * M.charmatrix 0 0 *
        (M.charmatrix.submatrix (0 : Fin (τ + 2)).succAbove Fin.succ).det =
          X * (X ^ (τ + 1) - ∑ i : Fin (τ + 1), C (Fin.tail c i) * X ^ i.val) := by
      have h00 : M 0 0 = 0 := by
        change delayRowCompanionMatrix c (0 : Fin (τ + 1)).castSucc 0 = 0
        rw [delayRowCompanionMatrix_castSucc, ite_eq_right (Fin.succ_ne_zero _)]
      rw [Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, h00, map_zero, sub_zero,
        Fin.succAbove_zero, charmatrix_delayRowCompanionMatrix_submatrix_succ, ← charpoly,
        ih (Fin.tail c)]
    have htail : ∑ j : Fin (τ + 1),
        (-1 : R[X]) ^ j.succ.val * M.charmatrix j.succ 0 *
          (M.charmatrix.submatrix j.succ.succAbove Fin.succ).det = -C (c 0) := by
      rw [Fin.sum_univ_castSucc]
      have hmid : ∑ k : Fin τ,
          (-1 : R[X]) ^ k.castSucc.succ.val * M.charmatrix k.castSucc.succ 0 *
            (M.charmatrix.submatrix k.castSucc.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hcm : M.charmatrix k.castSucc.succ 0 = 0 := by
          rw [charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero k.castSucc)]
          have hm0 : M k.castSucc.succ 0 = 0 := by
            change delayRowCompanionMatrix c k.succ.castSucc 0 = 0
            rw [delayRowCompanionMatrix_castSucc, ite_eq_right (Fin.succ_ne_zero k.succ)]
          rw [hm0, map_zero, neg_zero]
        rw [hcm, mul_zero, zero_mul]
      have htri : (M.charmatrix.submatrix Fin.castSucc Fin.succ).IsLowerTriangular := by
        intro r s hrs
        have hlt : r.val < s.val := hrs
        have hne_diag : r.castSucc ≠ s.succ := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
        rw [Matrix.submatrix_apply, charmatrix_apply_ne _ _ _ hne_diag]
        have hm0 : M r.castSucc s.succ = 0 := by
          have hne : r ≠ s := Fin.ne_of_lt hlt
          simp [M, hne]
        rw [hm0, map_zero, neg_zero]
      have hdet_last : (M.charmatrix.submatrix Fin.castSucc Fin.succ).det =
          (-1 : R[X]) ^ (τ + 1) := by
        rw [det_of_isLowerTriangular _ htri]
        have hdiag : ∀ r : Fin (τ + 1),
            (M.charmatrix.submatrix Fin.castSucc Fin.succ) r r = -1 := fun r ↦ by
          rw [Matrix.submatrix_apply, charmatrix_apply_ne _ _ _ Fin.castSucc_lt_succ.ne]
          have hm1 : M r.castSucc r.succ = 1 := by simp [M]
          rw [hm1, map_one]
        simp_rw [hdiag, Finset.prod_const, Finset.card_fin]
      rw [hmid, zero_add, Fin.succ_last, Fin.val_last, Fin.succAbove_last,
        charmatrix_apply_ne _ _ _ Fin.last_pos.ne', show M (Fin.last (τ + 1)) 0 = c 0 by simp [M],
        hdet_last, mul_comm _ (-C (c 0)), mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        mul_one]
    rw [h0, htail, mul_sub, Finset.mul_sum, ← pow_succ',
      show ∑ i : Fin (τ + 1), X * (C (Fin.tail c i) * X ^ i.val) =
          ∑ i : Fin (τ + 1), C (c i.succ) * X ^ i.succ.val from
        Finset.sum_congr rfl fun i _ ↦ by rw [Fin.tail, Fin.val_succ, pow_succ]; ring]
    conv_rhs => rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one]
    ring

/-- Two-term delay characteristic polynomial formula for `x_{n+τ+1} = a x_{n+τ} + b x_n`,
holding uniformly for all `τ : ℕ` (including `τ = 0`). -/
theorem delayRowCompanionMatrix_twoTerm_charpoly {τ : ℕ} (a b : R) :
    (delayRowCompanionMatrix (b • Pi.single 0 1 + a • Pi.single (Fin.last τ) 1)).charpoly =
      X ^ (τ + 1) - C a * X ^ τ - C b := by
  let e₀ : Fin (τ + 1) → R := Pi.single 0 1; let eτ : Fin (τ + 1) → R := Pi.single (Fin.last τ) 1
  rw [delayRowCompanionMatrix_charpoly]
  have hsplit : ∑ i : Fin (τ + 1), C ((b • e₀ + a • eτ) i) * X ^ i.val =
      (∑ i : Fin (τ + 1), C (b * e₀ i) * X ^ i.val) +
        ∑ i : Fin (τ + 1), C (a * eτ i) * X ^ i.val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, add_mul]
  have hs0 : ∑ i : Fin (τ + 1), C (b * e₀ i) * X ^ i.val = C b :=
    (Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [e₀, hi])
      (fun h0 ↦ absurd (Finset.mem_univ 0) h0)).trans (by simp [e₀])
  have hs1 : ∑ i : Fin (τ + 1), C (a * eτ i) * X ^ i.val = C a * X ^ τ :=
    (Finset.sum_eq_single (Fin.last τ) (fun i _ hi ↦ by simp [eτ, hi])
      (fun hl ↦ absurd (Finset.mem_univ (Fin.last τ)) hl)).trans (by simp [eτ])
  rw [hsplit, hs0, hs1]; ring

end DelayRowCompanionCharpoly

section ClarkCriterion

/-- **Clark's stability criterion** (1976): if `∑ i : Fin (τ + 1), |c i| < 1`, then
`Matrix.delayRowCompanionMatrix c` is Schur stable (`IsSchurStable`). -/
theorem isSchurStable_delayRowCompanionMatrix_of_sum_abs_lt_one {τ : ℕ} {c : Fin (τ + 1) → ℝ}
    (hsum : ∑ i : Fin (τ + 1), |c i| < 1) : (delayRowCompanionMatrix c).IsSchurStable := by
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk, hasRootsInUnitDisk_iff]
  intro z hz
  rw [delayRowCompanionMatrix_charpoly, map_sub, map_pow, aeval_X, map_sum, sub_eq_zero] at hz
  by_contra! hge
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hge
  have hpow_le : ∀ i : Fin (τ + 1), ‖z‖ ^ i.val ≤ ‖z‖ ^ τ := fun i ↦
    pow_le_pow_right₀ hge (Nat.le_of_lt_succ i.isLt)
  have hpow_le_succ : ‖z‖ ^ τ ≤ ‖z‖ ^ (τ + 1) := pow_le_pow_right₀ hge (Nat.le_succ τ)
  have hbound : ‖z‖ ^ (τ + 1) ≤ (∑ i : Fin (τ + 1), |c i|) * ‖z‖ ^ τ := by
    calc ‖z‖ ^ (τ + 1) = ‖z ^ (τ + 1)‖ := (norm_pow z (τ + 1)).symm
      _ = ‖∑ i : Fin (τ + 1), (c i : ℂ) * z ^ i.val‖ := by
          congr 1; rw [hz]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [map_mul, aeval_C, map_pow, aeval_X, Complex.coe_algebraMap]
      _ ≤ ∑ i : Fin (τ + 1), ‖(c i : ℂ) * z ^ i.val‖ := norm_sum_le _ _
      _ = ∑ i : Fin (τ + 1), |c i| * ‖z‖ ^ i.val := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      _ ≤ ∑ i : Fin (τ + 1), |c i| * ‖z‖ ^ τ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpow_le i) (abs_nonneg (c i))
      _ = (∑ i : Fin (τ + 1), |c i|) * ‖z‖ ^ τ := (Finset.sum_mul _ _ _).symm
  have hstrict : (∑ i : Fin (τ + 1), |c i|) * ‖z‖ ^ τ < 1 * ‖z‖ ^ τ :=
    mul_lt_mul_of_pos_right hsum (pow_pos hz_pos τ)
  linarith

end ClarkCriterion

end Matrix

namespace Dynamics

section DelayStability

/-- Fr\'echet differentiability of `delayStateMap F` at `x`: when `HasFDerivAt F L x`, the Fr\'echet
derivative of `delayStateMap F` at `x` is given by `Matrix.delayRowCompanionMatrix` applied to the
basis evaluations `fun i ↦ L (Pi.single i 1)`. -/
theorem hasFDerivAt_delayStateMap {τ : ℕ} {F : (Fin (τ + 1) → ℝ) → ℝ}
    {x : Fin (τ + 1) → ℝ} {L : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ} (hF : HasFDerivAt F L x) :
    HasFDerivAt (delayStateMap F)
      (Matrix.mulVecLin (Matrix.delayRowCompanionMatrix
        fun i ↦ L (Pi.single i 1))).toContinuousLinearMap x := by
  let c : Fin (τ + 1) → ℝ := fun i ↦ L (Pi.single i 1)
  let M : (Fin (τ + 1) → ℝ) →L[ℝ] (Fin (τ + 1) → ℝ) :=
    (Matrix.mulVecLin (Matrix.delayRowCompanionMatrix c)).toContinuousLinearMap
  change HasFDerivAt (delayStateMap F) M x
  refine hasFDerivAt_pi'.mpr fun i ↦ Fin.lastCases ?_ (fun k ↦ ?_) i
  · have hcomp : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (Fin.last τ)).comp M =
        L := by
      ext v; change (Matrix.delayRowCompanionMatrix c *ᵥ v) (Fin.last τ) = L v
      have hv : ∑ j : Fin (τ + 1), v j • Pi.single j (1 : ℝ) = v := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      calc (Matrix.delayRowCompanionMatrix c *ᵥ v) (Fin.last τ)
          = ∑ j : Fin (τ + 1), c j * v j := by simp [Matrix.mulVec, dotProduct]
        _ = ∑ j : Fin (τ + 1), L (v j • Pi.single j 1) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; simp [c, smul_eq_mul, mul_comm]
        _ = L v := by rw [← map_sum L, hv]
    rw [show (fun y : Fin (τ + 1) → ℝ ↦ delayStateMap F y (Fin.last τ)) = F from
      funext fun y ↦ delayStateMap_apply_last F y, hcomp]; exact hF
  · have hcomp : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k.castSucc).comp M =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k.succ := by
      ext v; change (Matrix.delayRowCompanionMatrix c *ᵥ v) k.castSucc = v k.succ
      simp [Matrix.mulVec, dotProduct]
    rw [show (fun y : Fin (τ + 1) → ℝ ↦ delayStateMap F y k.castSucc) = fun y ↦ y k.succ from
      funext fun y ↦ delayStateMap_apply_castSucc F y k, hcomp]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k.succ).hasFDerivAt

/-- **Local asymptotic stability of nonlinear delay equations via Clark's criterion**: if
`F (fun _ ↦ xstar) = xstar`, `HasFDerivAt F L (fun _ ↦ xstar)`, and
`∑ i : Fin (τ + 1), |L (Pi.single i 1)| < 1`, then `fun _ ↦ xstar` is discrete-time locally
asymptotically stable under `delayStateMap F`. -/
theorem isDiscreteLocallyAsymptoticallyStable_delayStateMap_of_sum_abs_lt_one {τ : ℕ}
    {F : (Fin (τ + 1) → ℝ) → ℝ} {xstar : ℝ} {L : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ}
    (hfix : F (fun _ ↦ xstar) = xstar) (hF : HasFDerivAt F L (fun _ ↦ xstar))
    (hsum : ∑ i : Fin (τ + 1), |L (Pi.single i 1)| < 1) :
    IsDiscreteLocallyAsymptoticallyStable (delayStateMap F) (fun _ ↦ xstar) :=
  isDiscreteLocallyAsymptoticallyStable_of_isSchurStable
    ((delayStateMap_const_eq_iff F xstar).mpr hfix) (hasFDerivAt_delayStateMap hF)
    (Matrix.isSchurStable_delayRowCompanionMatrix_of_sum_abs_lt_one hsum)

/-- **Global asymptotic stability on the nonnegative orthant for delay equations**: if `c ≥ 0`
satisfies `∑ i : Fin (τ + 1), c i < 1`, `F` maps `{x | ∀ i, 0 ≤ x i}` into `[0, ∞)`, and
`F x ≤ ∑ i, c i * x i` on `{x | ∀ i, 0 ≤ x i}`, then `0` is globally asymptotically stable in
`{x | ∀ i, 0 ≤ x i}` under `delayStateMap F`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_nonneg_delayStateMap_of_sum_lt_one {τ : ℕ}
    {F : (Fin (τ + 1) → ℝ) → ℝ} {c : Fin (τ + 1) → ℝ}
    (hc_nn : ∀ i : Fin (τ + 1), 0 ≤ c i) (hsum : ∑ i : Fin (τ + 1), c i < 1)
    (hF_nn : ∀ x : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ F x)
    (hF_le : ∀ x : Fin (τ + 1) → ℝ, (∀ i, 0 ≤ x i) → F x ≤ ∑ i, c i * x i) :
    IsDiscreteGloballyAsymptoticallyStableIn (delayStateMap F)
      {x : Fin (τ + 1) → ℝ | ∀ i, 0 ≤ x i} 0 :=
  isDiscreteGloballyAsymptoticallyStableIn_nonneg_of_le_mulVec
    (fun i j ↦ Fin.lastCases (by simpa using hc_nn j)
      (fun k ↦ by simp only [Matrix.delayRowCompanionMatrix_castSucc]; split_ifs <;> norm_num) i)
    (Matrix.isSchurStable_delayRowCompanionMatrix_of_sum_abs_lt_one
      (by rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hc_nn i)]; exact hsum))
    (fun x hx i ↦ Fin.lastCases (by simpa using hF_nn x hx) (fun k ↦ by simpa using hx k.succ) i)
    (fun x hx i ↦ Fin.lastCases (by simpa [Matrix.mulVec, dotProduct] using hF_le x hx)
      (fun k ↦ by simp [Matrix.mulVec, dotProduct]) i)

end DelayStability

end Dynamics

/-! ### 3. Real spectral splitting and general nonlinear spectral instability -/

section SpectralInstabilityHelpers

private lemma matrix_map_add {ι : Type*} (A B : Matrix ι ι ℝ) :
    (A + B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) := by
  ext i j; simp

private lemma matrix_map_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma matrix_map_smul {ι : Type*} (r : ℝ) (A : Matrix ι ι ℝ) :
    (r • A).map (algebraMap ℝ ℂ) = (r : ℂ) • A.map (algebraMap ℝ ℂ) := by
  ext i j; simp

private lemma matrix_map_zero {ι : Type*} :
    ((0 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) = 0 := by ext i j; simp

private lemma exists_mulVec_eq_smul_iff_aeval_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (z : ℂ) :
    (∃ v : ι → ℂ, v ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ v = z • v) ↔
      Polynomial.aeval z M.charpoly = 0 := by
  have haeval : Polynomial.aeval z M.charpoly =
      (Matrix.scalar ι z - M.map (algebraMap ℝ ℂ)).det := by
    rw [← Matrix.eval_charpoly (M.map (algebraMap ℝ ℂ)) z, Matrix.charpoly_map]
    change Polynomial.aeval z M.charpoly = (M.charpoly.map (algebraMap ℝ ℂ)).eval z
    rw [Polynomial.eval_map_algebraMap]
  rw [haeval, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hmul : Matrix.scalar ι z *ᵥ v = z • v := by
    rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl
  rw [Matrix.sub_mulVec, hmul, sub_eq_zero, eq_comm]

private lemma isCoprime_real_of_disjoint_complex_roots {f₁ f₂ : ℝ[X]} (hf₁ : f₁ ≠ 0)
    (hdisj : ∀ z : ℂ, Polynomial.aeval z f₁ = 0 → Polynomial.aeval z f₂ = 0 → False) :
    IsCoprime f₁ f₂ := by
  rw [← Polynomial.isCoprime_map (algebraMap ℝ ℂ)]
  let F₁ : ℂ[X] := f₁.map (algebraMap ℝ ℂ)
  let F₂ : ℂ[X] := f₂.map (algebraMap ℝ ℂ)
  change IsCoprime F₁ F₂
  have hF₁ : F₁ ≠ 0 := Polynomial.map_ne_zero hf₁
  let d : ℂ[X] := EuclideanDomain.gcd F₁ F₂
  by_cases hdu : IsUnit d
  · obtain ⟨u, hu⟩ := hdu
    refine ⟨(↑u⁻¹ : ℂ[X]) * EuclideanDomain.gcdA F₁ F₂,
      (↑u⁻¹ : ℂ[X]) * EuclideanDomain.gcdB F₁ F₂, ?_⟩
    calc ((↑u⁻¹ : ℂ[X]) * EuclideanDomain.gcdA F₁ F₂) * F₁ +
          ((↑u⁻¹ : ℂ[X]) * EuclideanDomain.gcdB F₁ F₂) * F₂
        = (↑u⁻¹ : ℂ[X]) * (F₁ * EuclideanDomain.gcdA F₁ F₂ + F₂ * EuclideanDomain.gcdB F₁ F₂) := by
          ring
      _ = (↑u⁻¹ : ℂ[X]) * d := by rw [← EuclideanDomain.gcd_eq_gcd_ab F₁ F₂]
      _ = 1 := by rw [← hu, Units.inv_mul]
  · exfalso
    have hd0 : d ≠ 0 := fun h0 ↦
      hF₁ (eq_zero_of_zero_dvd (h0 ▸ EuclideanDomain.gcd_dvd_left F₁ F₂))
    have hd_pos : 0 < d.degree := by
      by_contra! hle
      have hdeg0 : d.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hle
      exact hdu (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (Ne.isUnit (by simpa [Polynomial.leadingCoeff, hdeg0] using
          Polynomial.leadingCoeff_ne_zero.mpr hd0)).map C)
    obtain ⟨z, hz⟩ := Complex.exists_root hd_pos
    have hz₁ :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left F₁ F₂) hz
    have hz₂ :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right F₁ F₂) hz
    exact hdisj z (by simpa [F₁, Polynomial.eval_map_algebraMap] using hz₁)
      (by simpa [F₂, Polynomial.eval_map_algebraMap] using hz₂)

private lemma exists_monic_coprime_split_of_radius (p : ℝ[X]) (r : ℝ)
    (hp : p.Monic) (havoid : ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≠ r) :
    ∃ f₁ f₂ : ℝ[X], f₁.Monic ∧ f₂.Monic ∧ p = f₁ * f₂ ∧ IsCoprime f₁ f₂ ∧
      (∀ z : ℂ, Polynomial.aeval z f₁ = 0 → ‖z‖ < r) ∧
      (∀ z : ℂ, Polynomial.aeval z f₂ = 0 → r < ‖z‖) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hp1 : p = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hn, show p.coeff 0 = 1 by
            simpa only [Polynomial.Monic.def, Polynomial.leadingCoeff, hn] using hp, Polynomial.C_1]
      exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by simp [hp1],
        isCoprime_one_left, fun z hz ↦ by simp at hz, fun z hz ↦ by simp at hz⟩
    · have hdeg_pos : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
      obtain ⟨w, hw⟩ := Complex.exists_root hdeg_pos
      have hwa : Polynomial.aeval w p = 0 := by
        simpa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hw
      have hw_ne_r : ‖w‖ ≠ r := havoid w hwa
      have split_factor : ∀ (g q : ℝ[X]), g.Monic → q.Monic → p = g * q →
          0 < g.natDegree → (∀ z : ℂ, Polynomial.aeval z g = 0 → ‖z‖ = ‖w‖) →
          ∃ f₁ f₂ : ℝ[X], f₁.Monic ∧ f₂.Monic ∧ p = f₁ * f₂ ∧ IsCoprime f₁ f₂ ∧
            (∀ z : ℂ, Polynomial.aeval z f₁ = 0 → ‖z‖ < r) ∧
            (∀ z : ℂ, Polynomial.aeval z f₂ = 0 → r < ‖z‖) := by
        intro g q hg hq hpgq hg_pos hgw
        have hq_deg : q.natDegree < n := by
          have hm := Polynomial.natDegree_mul hg.ne_zero hq.ne_zero; rw [← hpgq, hn] at hm; omega
        obtain ⟨q₁, q₂, hq₁m, hq₂m, hq12, _, hq₁r, hq₂r⟩ :=
          ih q.natDegree hq_deg q hq (fun z hz ↦ havoid z (by rw [hpgq, map_mul, hz, mul_zero])) rfl
        rcases lt_or_gt_of_ne hw_ne_r with hlt | hgt
        · have hf₁_lt : ∀ z : ℂ, Polynomial.aeval z (g * q₁) = 0 → ‖z‖ < r := fun z hz ↦ by
            rw [map_mul, mul_eq_zero] at hz
            rcases hz with hzg | hzq₁
            · exact (hgw z hzg).symm ▸ hlt
            · exact hq₁r z hzq₁
          exact ⟨g * q₁, q₂, hg.mul hq₁m, hq₂m, by rw [hpgq, hq12, mul_assoc],
            isCoprime_real_of_disjoint_complex_roots (hg.mul hq₁m).ne_zero
              (fun z h1 h2 ↦ ((hf₁_lt z h1).trans (hq₂r z h2)).false), hf₁_lt, hq₂r⟩
        · have hf₂_gt : ∀ z : ℂ, Polynomial.aeval z (g * q₂) = 0 → r < ‖z‖ := fun z hz ↦ by
            rw [map_mul, mul_eq_zero] at hz
            rcases hz with hzg | hzq₂
            · exact (hgw z hzg).symm ▸ hgt
            · exact hq₂r z hzq₂
          exact ⟨q₁, g * q₂, hq₁m, hg.mul hq₂m, by rw [hpgq, hq12]; ring,
            isCoprime_real_of_disjoint_complex_roots hq₁m.ne_zero
              (fun z h1 h2 ↦ ((hq₁r z h1).trans (hf₂_gt z h2)).false), hq₁r, hf₂_gt⟩
      by_cases hwim : w.im = 0
      · let g : ℝ[X] := X - C w.re
        have hw_eq : (w.re : ℂ) = w := Complex.ext rfl (by simp [hwim])
        have hg : g.Monic := Polynomial.monic_X_sub_C w.re
        have hg_dvd : g ∣ p := by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
          have h0 : Polynomial.aeval (w.re : ℂ) p = 0 := hw_eq.symm ▸ hwa
          rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap]
            at h0
          exact Complex.ofReal_eq_zero.mp h0
        obtain ⟨q, hpgq⟩ := hg_dvd
        refine split_factor g q hg (hg.of_mul_monic_left (hpgq ▸ hp)) hpgq (by simp [g])
          fun z hz ↦ by
            have hz' : z - (w.re : ℂ) = 0 := by simpa [g] using hz
            rw [(sub_eq_zero.mp hz').trans hw_eq]
      · let g : ℝ[X] := X ^ 2 - C (2 * w.re) * X + C (‖w‖ ^ 2)
        have htail_deg : (-(C (2 * w.re) * X) + C (‖w‖ ^ 2) : ℝ[X]).degree <
            (X ^ 2 : ℝ[X]).degree := (Polynomial.degree_add_le _ _).trans_lt ((max_le
          ((Polynomial.degree_neg (C (2 * w.re) * X)).symm ▸ Polynomial.degree_C_mul_X_le _)
          (Polynomial.degree_C_le.trans (by decide))).trans_lt
            (by rw [Polynomial.degree_X_pow]; decide))
        have hg : g.Monic := by
          rw [show g = X ^ 2 + (-(C (2 * w.re) * X) + C (‖w‖ ^ 2)) by ring]
          exact (Polynomial.monic_X_pow 2).add_of_left htail_deg
        have hg_deg : g.natDegree = 2 := by
          have hd := Polynomial.degree_add_eq_left_of_degree_lt htail_deg
          rw [show (X ^ 2 + (-(C (2 * w.re) * X) + C (‖w‖ ^ 2)) : ℝ[X]) = g by ring] at hd
          exact Polynomial.natDegree_eq_of_degree_eq_some (hd.trans (Polynomial.degree_X_pow 2))
        obtain ⟨q, hpgq⟩ := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero p hwa hwim
        refine split_factor g q hg (hg.of_mul_monic_left (hpgq ▸ hp)) hpgq (by omega)
          fun z hz ↦ ?_
        have hmap : g.map (algebraMap ℝ ℂ) = (X - C (starRingEnd ℂ w)) * (X - C w) := by
          simp only [g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
          have hre : ((2 * w.re : ℝ) : ℂ) = starRingEnd ℂ w + w := by
            rw [add_comm, Complex.add_conj]
          have hnm : ((‖w‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ w * w := by
            rw [mul_comm, Complex.mul_conj']; norm_cast
          rw [hre, hnm, C_add, C_mul]; ring
        have h0 : (g.map (algebraMap ℝ ℂ)).eval z = 0 := by
          simpa [Polynomial.eval_map_algebraMap] using hz
        have hz' : z - starRingEnd ℂ w = 0 ∨ z - w = 0 := by simpa [hmap] using h0
        rcases hz' with hzw | hzw
        · rw [sub_eq_zero.mp hzw, Complex.norm_conj]
        · rw [sub_eq_zero.mp hzw]

private lemma aeval_mulVec_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {v : ι → ℂ} {μ : ℂ}
    (hMv : M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) (q : ℝ[X]) :
    (Polynomial.aeval M q).map (algebraMap ℝ ℂ) *ᵥ v = Polynomial.aeval μ q • v := by
  have hpow : ∀ k : ℕ, ((M ^ k).map (algebraMap ℝ ℂ)) *ᵥ v = (μ ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', matrix_map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv,
        smul_smul, pow_succ]
  refine Polynomial.induction_on' q (fun p₁ p₂ ih₁ ih₂ ↦ ?_) (fun k a ↦ ?_)
  · rw [map_add, matrix_map_add, Matrix.add_mulVec, ih₁, ih₂, map_add, add_smul]
  · simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [matrix_map_smul, Matrix.smul_mulVec, hpow k, smul_smul]
    simp [Algebra.smul_def, mul_comm]

private lemma isSchurStable_of_proj_annihilator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J P Q K : Matrix ι ι ℝ} {f : ℝ[X]} (hPQ : P + Q = 1) (hQK : Q * K = 0)
    (hJK : ∀ w : ι → ℂ, K.map (algebraMap ℝ ℂ) *ᵥ w ≠ 0 →
      ∀ lam : ℂ, K.map (algebraMap ℝ ℂ) *ᵥ w = lam • w → lam ≠ 0 →
      P.map (algebraMap ℝ ℂ) *ᵥ w = w →
      ∃ s : ℂ, J.map (algebraMap ℝ ℂ) *ᵥ w = s • w ∧ (Polynomial.aeval s f = 0 → ‖lam‖ < 1))
    (hfP : Polynomial.aeval J f * P = 0) : K.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
  intro lam w hw hmul
  by_cases hlam : lam = 0
  · rw [hlam, norm_zero]; exact zero_lt_one
  · let Pℂ : Matrix ι ι ℂ := P.map (algebraMap ℝ ℂ)
    let Qℂ : Matrix ι ι ℂ := Q.map (algebraMap ℝ ℂ)
    have hsumℂ : Pℂ + Qℂ = 1 := by
      rw [← matrix_map_add, hPQ]; ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    have hQw : Qℂ *ᵥ w = 0 := by
      have h1 : lam • (Qℂ *ᵥ w) = 0 := by
        calc lam • (Qℂ *ᵥ w) = Qℂ *ᵥ (lam • w) := (Matrix.mulVec_smul Qℂ lam w).symm
          _ = Qℂ *ᵥ (K.map (algebraMap ℝ ℂ) *ᵥ w) := by rw [hmul]
          _ = ((Q * K).map (algebraMap ℝ ℂ)) *ᵥ w := by rw [Matrix.mulVec_mulVec, matrix_map_mul]
          _ = 0 := by rw [hQK, matrix_map_zero, Matrix.zero_mulVec]
      exact (smul_eq_zero.mp h1).resolve_left hlam
    have hPw : Pℂ *ᵥ w = w := by
      have hsum : Pℂ *ᵥ w + Qℂ *ᵥ w = w := by rw [← Matrix.add_mulVec, hsumℂ, Matrix.one_mulVec]
      rwa [hQw, add_zero] at hsum
    obtain ⟨s, hJw, hs⟩ := hJK w (hmul ▸ smul_ne_zero hlam hw) lam hmul hlam hPw
    have hfw : Polynomial.aeval s f • w = 0 := by
      calc Polynomial.aeval s f • w
          = (Polynomial.aeval J f).map (algebraMap ℝ ℂ) *ᵥ (Pℂ *ᵥ w) := by
              rw [hPw, aeval_mulVec_of_mulVec_eq_smul hJw f]
        _ = ((Polynomial.aeval J f * P).map (algebraMap ℝ ℂ)) *ᵥ w := by
            rw [Matrix.mulVec_mulVec, matrix_map_mul]
        _ = 0 := by rw [hfP, matrix_map_zero, Matrix.zero_mulVec]
    exact hs ((smul_eq_zero.mp hfw).resolve_right hw)

private lemma exists_eigenvalue_split_matrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι ℝ) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hJv : J.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) (hμ : 1 < ‖μ‖) :
    ∃ (r : ℝ) (P₁ P₂ J₁ J₂ : Matrix ι ι ℝ) (w₀ : ι → ℝ),
      1 < r ∧ P₁ + P₂ = 1 ∧ J * P₁ = P₁ * J ∧ J * P₂ = P₂ * J ∧
      J₁.IsSchurStable ∧ J₂.IsSchurStable ∧
      J * P₁ = r • (J₁ * P₁) ∧ J₂ * (J * P₂) = r • P₂ ∧
      w₀ ≠ 0 ∧ P₁ *ᵥ w₀ = 0 ∧ P₂ *ᵥ w₀ = w₀ := by
  classical
  let p : ℝ[X] := J.charpoly
  have hp_monic : p.Monic := J.charpoly_monic
  have hμ_root : Polynomial.aeval μ p = 0 :=
    (exists_mulVec_eq_smul_iff_aeval_charpoly J μ).mp ⟨v, hv, hJv⟩
  let S : Finset ℂ := (p.map (algebraMap ℝ ℂ)).roots.toFinset
  have hS_iff : ∀ z : ℂ, z ∈ S ↔ Polynomial.aeval z p = 0 := fun z ↦ by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero
      hp_monic.ne_zero), Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  let Sgt : Finset ℝ := (S.image fun z ↦ ‖z‖).filter fun t ↦ 1 < t
  have hSgt_ne : Sgt.Nonempty :=
    ⟨‖μ‖, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨μ, (hS_iff μ).mpr hμ_root, rfl⟩, hμ⟩⟩
  let m : ℝ := Sgt.min' hSgt_ne
  have hm_gt : 1 < m := (Finset.mem_filter.mp (Finset.min'_mem Sgt hSgt_ne)).2
  let r : ℝ := (1 + m) / 2
  have hr_gt_one : 1 < r := by dsimp [r]; linarith
  have hr_lt_m : r < m := by dsimp [r]; linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  have havoid : ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≠ r := fun z hz ↦ by
    by_cases h1 : 1 < ‖z‖
    · have hm_le : m ≤ ‖z‖ := Finset.min'_le Sgt ‖z‖
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, (hS_iff z).mpr hz, rfl⟩, h1⟩)
      linarith
    · linarith
  obtain ⟨f₁, f₂, _, _, hp12, hcop, hf₁_lt, hf₂_gt⟩ :=
    exists_monic_coprime_split_of_radius p r hp_monic havoid
  obtain ⟨u₁, u₂, hbez⟩ := hcop
  let P₁ : Matrix ι ι ℝ := Polynomial.aeval J (u₂ * f₂)
  let P₂ : Matrix ι ι ℝ := Polynomial.aeval J (u₁ * f₁)
  have hJp : Polynomial.aeval J p = 0 := J.aeval_self_charpoly
  have hP_add : P₁ + P₂ = 1 := by dsimp [P₁, P₂]; rw [← map_add, add_comm, hbez, map_one]
  have hP₁₂ : P₁ * P₂ = 0 := by
    dsimp [P₁, P₂]
    rw [← map_mul, show u₂ * f₂ * (u₁ * f₁) = (u₂ * u₁) * p by rw [hp12]; ring, map_mul, hJp,
      mul_zero]
  have hP₂₁ : P₂ * P₁ = 0 := by
    dsimp [P₁, P₂]
    rw [← map_mul, show u₁ * f₁ * (u₂ * f₂) = (u₁ * u₂) * p by rw [hp12]; ring, map_mul, hJp,
      mul_zero]
  have hP₁₁ : P₁ * P₁ = P₁ := by
    calc P₁ * P₁ = P₁ * (1 - P₂) := by rw [← hP_add, add_sub_cancel_right]
      _ = P₁ := by rw [Matrix.mul_sub, Matrix.mul_one, hP₁₂, sub_zero]
  have hP₂₂ : P₂ * P₂ = P₂ := by
    calc P₂ * P₂ = P₂ * (1 - P₁) := by rw [← hP_add, add_sub_cancel_left]
      _ = P₂ := by rw [Matrix.mul_sub, Matrix.mul_one, hP₂₁, sub_zero]
  have hJP₁ : J * P₁ = P₁ * J := by
    rw [show J * P₁ = Polynomial.aeval J (X * (u₂ * f₂)) from by rw [map_mul, Polynomial.aeval_X],
      show P₁ * J = Polynomial.aeval J ((u₂ * f₂) * X) from by rw [map_mul, Polynomial.aeval_X],
      mul_comm]
  have hJP₂ : J * P₂ = P₂ * J := by
    rw [show J * P₂ = Polynomial.aeval J (X * (u₁ * f₁)) from by rw [map_mul, Polynomial.aeval_X],
      show P₂ * J = Polynomial.aeval J ((u₁ * f₁) * X) from by rw [map_mul, Polynomial.aeval_X],
      mul_comm]
  have hf₁P₁ : Polynomial.aeval J f₁ * P₁ = 0 := by
    dsimp [P₁]
    rw [← map_mul, show f₁ * (u₂ * f₂) = u₂ * p by rw [hp12]; ring, map_mul, hJp, mul_zero]
  have hf₂P₂ : Polynomial.aeval J f₂ * P₂ = 0 := by
    dsimp [P₂]
    rw [← map_mul, show f₂ * (u₁ * f₁) = u₁ * p by rw [hp12]; ring, map_mul, hJp, mul_zero]
  let c₀ : ℝ := f₂.coeff 0
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have hgt0 := hf₂_gt 0 (by rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]; simp [c₀, h0])
    rw [norm_zero] at hgt0; linarith
  let g : ℝ[X] := -C c₀⁻¹ * f₂.divX
  let G : Matrix ι ι ℝ := Polynomial.aeval J g
  have hgX : g * X + C c₀⁻¹ * f₂ = 1 := by
    have hd := Polynomial.divX_mul_X_add f₂; rw [add_comm] at hd
    calc g * X + C c₀⁻¹ * f₂ = C c₀⁻¹ * (f₂ - f₂.divX * X) := by dsimp [g]; ring
      _ = C c₀⁻¹ * C c₀ := by rw [sub_eq_of_eq_add hd.symm]
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hc₀_ne, C_1]
  let J₁ : Matrix ι ι ℝ := r⁻¹ • (J * P₁)
  let J₂ : Matrix ι ι ℝ := r • (G * P₂)
  have hGJ : G * J = J * G := by
    rw [show G * J = Polynomial.aeval J (g * X) from by rw [map_mul, Polynomial.aeval_X],
      show J * G = Polynomial.aeval J (X * g) from by rw [map_mul, Polynomial.aeval_X], mul_comm]
  have hGP₂ : G * P₂ = P₂ * G := by dsimp [G, P₂]; rw [← map_mul, mul_comm g, map_mul]
  have hP₁_J₂ : P₁ * J₂ = 0 := by
    calc P₁ * (r • (G * P₂)) = r • (P₁ * (P₂ * G)) := by rw [Matrix.mul_smul, hGP₂]
      _ = 0 := by rw [← Matrix.mul_assoc, hP₁₂, Matrix.zero_mul, smul_zero]
  have hP₂_J₁ : P₂ * J₁ = 0 := by
    calc P₂ * (r⁻¹ • (J * P₁)) = r⁻¹ • (P₂ * (P₁ * J)) := by rw [Matrix.mul_smul, hJP₁]
      _ = 0 := by rw [← Matrix.mul_assoc, hP₂₁, Matrix.zero_mul, smul_zero]
  have hJ₁_stab : J₁.IsSchurStable := by
    refine isSchurStable_of_proj_annihilator hP_add hP₂_J₁ (fun w _ lam hmul _ hPw ↦ ?_) hf₁P₁
    let P₁ℂ : Matrix ι ι ℂ := P₁.map (algebraMap ℝ ℂ)
    have hJ₁_eq : J₁.map (algebraMap ℝ ℂ) = (r⁻¹ : ℂ) • (J.map (algebraMap ℝ ℂ) * P₁ℂ) := by
      change (r⁻¹ • (J * P₁)).map (algebraMap ℝ ℂ) = _
      rw [matrix_map_smul, matrix_map_mul, Complex.ofReal_inv]
    have h1 : (r⁻¹ : ℂ) • (J.map (algebraMap ℝ ℂ) *ᵥ w) = lam • w := by
      calc (r⁻¹ : ℂ) • (J.map (algebraMap ℝ ℂ) *ᵥ w)
          = (r⁻¹ : ℂ) • (J.map (algebraMap ℝ ℂ) *ᵥ (P₁ℂ *ᵥ w)) := by rw [hPw]
        _ = lam • w := by rw [← hmul, hJ₁_eq, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    refine ⟨(r : ℂ) * lam, ?_, fun hroot ↦ ?_⟩
    · calc J.map (algebraMap ℝ ℂ) *ᵥ w
          = (r : ℂ) • ((r⁻¹ : ℂ) • (J.map (algebraMap ℝ ℂ) *ᵥ w)) := by
              rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_smul]
        _ = ((r : ℂ) * lam) • w := by rw [h1, smul_smul]
    · have hlt := hf₁_lt ((r : ℂ) * lam) hroot
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hlt; nlinarith
  have hJ₂_inv : J * J₂ = r • P₂ := by
    have hgJ_eq : G * J + Polynomial.aeval J (C c₀⁻¹) * Polynomial.aeval J f₂ = 1 := by
      change Polynomial.aeval J g * J + _ = 1
      simpa only [map_add, map_mul, Polynomial.aeval_X, map_one] using
        congrArg (Polynomial.aeval J) hgX
    have hmul : (G * J) * P₂ + Polynomial.aeval J (C c₀⁻¹) * (Polynomial.aeval J f₂ * P₂) = P₂ :=
      by have h := congrArg (· * P₂) hgJ_eq; simpa [Matrix.add_mul, Matrix.mul_assoc] using h
    rw [hf₂P₂, Matrix.mul_zero, add_zero] at hmul
    calc J * J₂ = r • (G * J * P₂) := by rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hGJ]
      _ = r • P₂ := by rw [hmul]
  have hJ₂_stab : J₂.IsSchurStable := by
    refine isSchurStable_of_proj_annihilator (add_comm P₁ P₂ ▸ hP_add) hP₁_J₂
      (fun w _ lam hmul hlam hPw ↦ ?_) hf₂P₂
    let P₂ℂ : Matrix ι ι ℂ := P₂.map (algebraMap ℝ ℂ)
    have hJ_J₂ : J.map (algebraMap ℝ ℂ) * J₂.map (algebraMap ℝ ℂ) = (r : ℂ) • P₂ℂ := by
      rw [← matrix_map_mul, hJ₂_inv, matrix_map_smul]
    have h1 : lam • (J.map (algebraMap ℝ ℂ) *ᵥ w) = (r : ℂ) • w := by
      calc lam • (J.map (algebraMap ℝ ℂ) *ᵥ w)
          = J.map (algebraMap ℝ ℂ) *ᵥ (lam • w) := (Matrix.mulVec_smul _ lam w).symm
        _ = J.map (algebraMap ℝ ℂ) *ᵥ (J₂.map (algebraMap ℝ ℂ) *ᵥ w) := by rw [hmul]
        _ = (r : ℂ) • (P₂ℂ *ᵥ w) := by rw [Matrix.mulVec_mulVec, hJ_J₂, Matrix.smul_mulVec]
        _ = (r : ℂ) • w := by rw [hPw]
    refine ⟨(r : ℂ) / lam, ?_, fun hroot ↦ ?_⟩
    · calc J.map (algebraMap ℝ ℂ) *ᵥ w
          = lam⁻¹ • (lam • (J.map (algebraMap ℝ ℂ) *ᵥ w)) := by
              rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
        _ = ((r : ℂ) / lam) • w := by rw [h1, smul_smul, div_eq_mul_inv, mul_comm]
    · have hgt := hf₂_gt ((r : ℂ) / lam) hroot
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hgt
      have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
      have hmul_lt : ‖lam‖ * r < r := by rw [mul_comm]; exact (lt_div_iff₀ hlam_pos).mp hgt
      nlinarith
  have hJ₁_rel : J * P₁ = r • (J₁ * P₁) := by
    dsimp [J₁]
    rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, Matrix.mul_assoc, hP₁₁]
  have hJ₂_rel : J₂ * (J * P₂) = r • P₂ := by
    have hcomm : J₂ * J = J * J₂ := by
      calc (r • (G * P₂)) * J = r • ((G * P₂) * J) := Matrix.smul_mul r (G * P₂) J
        _ = r • (G * (P₂ * J)) := by rw [Matrix.mul_assoc]
        _ = r • (J * (G * P₂)) := by rw [← hJP₂, ← Matrix.mul_assoc, hGJ, Matrix.mul_assoc]
        _ = J * (r • (G * P₂)) := (Matrix.mul_smul _ _ _).symm
    rw [← Matrix.mul_assoc, hcomm, hJ₂_inv, Matrix.smul_mul, hP₂₂]
  have hμ_f₂ : Polynomial.aeval μ f₂ = 0 := by
    have hmul : Polynomial.aeval μ f₁ * Polynomial.aeval μ f₂ = 0 := by
      rw [← map_mul, ← hp12]; exact hμ_root
    exact (mul_eq_zero.mp hmul).resolve_left fun h1 ↦
      (lt_trans (hf₁_lt μ h1) hr_lt_m |>.trans_le (Finset.min'_le Sgt ‖μ‖
        (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨μ, (hS_iff μ).mpr hμ_root, rfl⟩, hμ⟩)))
        |>.false
  have hP₂v : P₂.map (algebraMap ℝ ℂ) *ᵥ v = v := by
    have h1 : Polynomial.aeval μ (u₁ * f₁) = 1 := by
      have hbez_eval := congrArg (Polynomial.aeval μ) hbez
      rw [map_add, map_mul, map_mul, hμ_f₂, mul_zero, add_zero, map_one] at hbez_eval
      rwa [map_mul]
    calc P₂.map (algebraMap ℝ ℂ) *ᵥ v
        = Polynomial.aeval μ (u₁ * f₁) • v := aeval_mulVec_of_mulVec_eq_smul hJv (u₁ * f₁)
      _ = v := by rw [h1, one_smul]
  let vre : ι → ℝ := fun i ↦ (v i).re
  let vim : ι → ℝ := fun i ↦ (v i).im
  have hv_re_or_im : P₂ *ᵥ vre ≠ 0 ∨ P₂ *ᵥ vim ≠ 0 := by
    by_contra! hboth; apply hv; ext i
    have hi := congrFun hP₂v i; rw [← hi, Matrix.mulVec, dotProduct]
    have hsum_eq : ∑ j : ι, (P₂.map (algebraMap ℝ ℂ)) i j * v j =
        (((P₂ *ᵥ vre) i : ℝ) : ℂ) + Complex.I * (((P₂ *ᵥ vim) i : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, vre, vim, Matrix.map_apply, Complex.coe_algebraMap]
      push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by apply Complex.ext <;> simp
    rw [hsum_eq, hboth.1, hboth.2]; simp
  obtain ⟨w₀, hw₀_ne, hw₀_P₁, hw₀_P₂⟩ :
      ∃ w₀ : ι → ℝ, w₀ ≠ 0 ∧ P₁ *ᵥ w₀ = 0 ∧ P₂ *ᵥ w₀ = w₀ := by
    rcases hv_re_or_im with hne | hne
    · exact ⟨P₂ *ᵥ vre, hne, by rw [Matrix.mulVec_mulVec, hP₁₂, Matrix.zero_mulVec],
        by rw [Matrix.mulVec_mulVec, hP₂₂]⟩
    · exact ⟨P₂ *ᵥ vim, hne, by rw [Matrix.mulVec_mulVec, hP₁₂, Matrix.zero_mulVec],
        by rw [Matrix.mulVec_mulVec, hP₂₂]⟩
  exact ⟨r, P₁, P₂, J₁, J₂, w₀, hr_gt_one, hP_add, hJP₁, hJP₂, hJ₁_stab, hJ₂_stab,
    hJ₁_rel, hJ₂_rel, hw₀_ne, hw₀_P₁, hw₀_P₂⟩

private lemma pi_norm_sq_le_dotProduct {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by
  have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (z j)
  have hle : ‖z‖ ≤ √(z ⬝ᵥ z) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i)
  exact (sq_le_sq' (by linarith [norm_nonneg z]) hle).trans_eq (Real.sq_sqrt hz_nn)

private lemma dotProduct_mulVec_le_sum_abs_mul_norm_sq {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (u : ι → ℝ) :
    u ⬝ᵥ (Q *ᵥ u) ≤ (1 + ∑ i : ι, ∑ j : ι, |Q i j|) * ‖u‖ ^ 2 := by
  have h1 : u ⬝ᵥ (Q *ᵥ u) ≤ (∑ i : ι, ∑ j : ι, |Q i j|) * ‖u‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc ∑ i : ι, ∑ j : ι, u i * (Q i j * u j)
        ≤ ∑ i : ι, ∑ j : ι, |Q i j| * ‖u‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hui : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
            have huj : |u j| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u j
            calc u i * (Q i j * u j) ≤ |u i * (Q i j * u j)| := le_abs_self _
              _ = |Q i j| * (|u i| * |u j|) := by rw [abs_mul, abs_mul]; ring
              _ ≤ |Q i j| * (‖u‖ * ‖u‖) := mul_le_mul_of_nonneg_left
                    (mul_le_mul hui huj (abs_nonneg _) (norm_nonneg u)) (abs_nonneg _)
              _ = |Q i j| * ‖u‖ ^ 2 := by ring
      _ = (∑ i : ι, ∑ j : ι, |Q i j|) * ‖u‖ ^ 2 := by simp_rw [← Finset.sum_mul]
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

private lemma mulVec_norm_le_sum_abs {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (z : ι → ℝ) :
    ‖P *ᵥ z‖ ≤ (1 + ∑ i : ι, ∑ j : ι, |P i j|) * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have hrow : |∑ j : ι, P i j * z j| ≤ (∑ j : ι, |P i j|) * ‖z‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j) (abs_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm)
  have hrow_le : ∑ j : ι, |P i j| ≤ 1 + ∑ a : ι, ∑ j : ι, |P a j| :=
    (Finset.single_le_sum (f := fun a : ι ↦ ∑ j : ι, |P a j|)
      (fun a _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact hrow.trans (mul_le_mul_of_nonneg_right hrow_le (norm_nonneg z))

private lemma sqrt_quad_add_le {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}
    (hQs : Q.IsSymm) (hQ : Q.PosDef) (u w : ι → ℝ) :
    √((u + w) ⬝ᵥ (Q *ᵥ (u + w))) ≤ √(u ⬝ᵥ (Q *ᵥ u)) + √(w ⬝ᵥ (Q *ᵥ w)) := by
  have hsymm : w ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQs.eq, dotProduct_comm]
  have hVu_nn : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg u
  have hVw_nn : 0 ≤ w ⬝ᵥ (Q *ᵥ w) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg w
  have hcs : u ⬝ᵥ (Q *ᵥ w) ≤ √(u ⬝ᵥ (Q *ᵥ u)) * √(w ⬝ᵥ (Q *ᵥ w)) := by
    by_cases hu : u = 0
    · subst hu; simp
    · by_cases hw : w = 0
      · subst hw; simp
      · let a : ℝ := √(w ⬝ᵥ (Q *ᵥ w)); let b : ℝ := √(u ⬝ᵥ (Q *ᵥ u))
        have hab_pos : 0 < 2 * (a * b) := mul_pos zero_lt_two
          (mul_pos (Real.sqrt_pos.mpr (by simpa using hQ.dotProduct_mulVec_pos hw))
            (Real.sqrt_pos.mpr (by simpa using hQ.dotProduct_mulVec_pos hu)))
        have hnn : 0 ≤ (a • u - b • w) ⬝ᵥ (Q *ᵥ (a • u - b • w)) := by
          simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (a • u - b • w)
        have hexp : (a • u - b • w) ⬝ᵥ (Q *ᵥ (a • u - b • w)) =
            a ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) - 2 * a * b * (u ⬝ᵥ (Q *ᵥ w)) + b ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) := by
          simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
            dotProduct_sub, dotProduct_smul, smul_eq_mul]; rw [hsymm]; ring
        rw [hexp, Real.sq_sqrt hVw_nn, Real.sq_sqrt hVu_nn] at hnn
        have hdiff : 0 ≤ 2 * (a * b) * (b * a - u ⬝ᵥ (Q *ᵥ w)) := by
          nlinarith [Real.sq_sqrt hVw_nn, Real.sq_sqrt hVu_nn, mul_comm a b]
        linarith [nonneg_of_mul_nonneg_right hdiff hab_pos, mul_comm a b]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
  have hsq : (√(u ⬝ᵥ (Q *ᵥ u)) + √(w ⬝ᵥ (Q *ᵥ w))) ^ 2 =
      u ⬝ᵥ (Q *ᵥ u) + 2 * (√(u ⬝ᵥ (Q *ᵥ u)) * √(w ⬝ᵥ (Q *ᵥ w))) + w ⬝ᵥ (Q *ᵥ w) := by
    rw [add_sq, Real.sq_sqrt hVu_nn, Real.sq_sqrt hVw_nn]; ring
  linarith

private lemma stein_quad_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {K : Matrix ι ι ℝ} (hK : K.IsSchurStable) :
    let Q := Matrix.steinSeries K 1; let c := 1 + ∑ i : ι, ∑ j : ι, |Q i j|
    Q.PosDef ∧ Q.IsSymm ∧ Matrix.steinLinearMap K Q = 1 ∧ 1 < c ∧
      (∀ u : ι → ℝ, ‖u‖ ^ 2 ≤ u ⬝ᵥ (Q *ᵥ u)) ∧
      (∀ u : ι → ℝ, u ⬝ᵥ (Q *ᵥ u) ≤ c * ‖u‖ ^ 2) ∧
      (∀ u : ι → ℝ, u ⬝ᵥ (Q *ᵥ u) ≤ c * (u ⬝ᵥ u)) := by
  intro Q c
  have hsub := hK.posSemidef_steinSeries_sub_self Matrix.PosDef.one.posSemidef
  have hc : 1 < c := by
    have hd := hsub.diag_nonneg (i := i₀); simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hd
    have hsum_ge : 1 ≤ ∑ i : ι, ∑ j : ι, |Q i j| :=
      ((show (1 : ℝ) ≤ Q i₀ i₀ by linarith).trans (le_abs_self _)).trans
        ((Finset.single_le_sum (f := fun j : ι ↦ |Q i₀ j|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)).trans
          (Finset.single_le_sum (f := fun i : ι ↦ ∑ j : ι, |Q i j|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)))
    dsimp [c]; linarith
  have hlo : ∀ u : ι → ℝ, ‖u‖ ^ 2 ≤ u ⬝ᵥ (Q *ᵥ u) := fun u ↦ by
    have hnn : 0 ≤ u ⬝ᵥ ((Q - 1) *ᵥ u) := by simpa using hsub.dotProduct_mulVec_nonneg u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hnn
    exact (pi_norm_sq_le_dotProduct u).trans (sub_nonneg.mp hnn)
  have hhi_norm := dotProduct_mulVec_le_sum_abs_mul_norm_sq Q
  exact ⟨hK.posDef_steinSeries Matrix.PosDef.one, hK.isSymm_steinSeries Matrix.isSymm_one,
    hK.steinLinearMap_steinSeries 1, hc, hlo, hhi_norm,
    fun u ↦ (hhi_norm u).trans (mul_le_mul_of_nonneg_left
      (pi_norm_sq_le_dotProduct u) (by linarith))⟩

private lemma proj_stein_norm_bounds {ι : Type*} [Fintype ι] (P Q : Matrix ι ι ℝ) {c : ℝ}
    (hQs : Q.IsSymm) (hQ : Q.PosDef) (hc : 0 < c)
    (hhi : ∀ u : ι → ℝ, u ⬝ᵥ (Q *ᵥ u) ≤ c * ‖u‖ ^ 2) :
    let N : (ι → ℝ) → ℝ := fun z ↦ √((P *ᵥ z) ⬝ᵥ (Q *ᵥ (P *ᵥ z)))
    let M : ℝ := 1 + ∑ i : ι, ∑ j : ι, |P i j|; let C : ℝ := √c * M
    0 < C ∧ (∀ w : ι → ℝ, N w ≤ C * ‖w‖) ∧
      (∀ a b : ι → ℝ, N (a + b) ≤ N a + N b) ∧ (∀ a b : ι → ℝ, N a - N b ≤ N (a + b)) := by
  intro N M C
  have hP_nn : 0 ≤ ∑ i : ι, ∑ j : ι, |P i j| := by positivity
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hC_pos : 0 < C := mul_pos (Real.sqrt_pos.mpr hc) hM_pos
  have hle : ∀ w : ι → ℝ, N w ≤ C * ‖w‖ := fun w ↦ by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hC_pos.le (norm_nonneg w), ?_⟩
    calc (P *ᵥ w) ⬝ᵥ (Q *ᵥ (P *ᵥ w)) ≤ c * ‖P *ᵥ w‖ ^ 2 := hhi (P *ᵥ w)
      _ ≤ c * (M * ‖w‖) ^ 2 := by gcongr; exact mulVec_norm_le_sum_abs P w
      _ = (C * ‖w‖) ^ 2 := by
          rw [show (C * ‖w‖) ^ 2 = (√c) ^ 2 * (M * ‖w‖) ^ 2 by dsimp only [C]; ring,
            Real.sq_sqrt hc.le]
  have htri : ∀ a b : ι → ℝ, N (a + b) ≤ N a + N b := fun a b ↦ by
    dsimp only [N]; rw [Matrix.mulVec_add]; exact sqrt_quad_add_le hQs hQ (P *ᵥ a) (P *ᵥ b)
  have hneg : ∀ b : ι → ℝ, N (-b) = N b := fun b ↦ by
    dsimp only [N]
    rw [Matrix.mulVec_neg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have hrev : ∀ a b : ι → ℝ, N a - N b ≤ N (a + b) := fun a b ↦ by
    have h1 := htri (a + b) (-b); rw [add_neg_cancel_right, hneg] at h1; linarith
  exact ⟨hC_pos, hle, htri, hrev⟩

end SpectralInstabilityHelpers

namespace Dynamics

section SpectralInstability

/-- **General nonlinear spectral instability** (matrix Fr\'echet derivative form): if `xstar` is
a fixed point of `f : (ι → ℝ) → (ι → ℝ)`, `HasFDerivAt f L xstar` with `L v = J *ᵥ v` for all
`v`, and `J` admits a complex eigenvalue `μ : ℂ` with `1 < ‖μ‖`, then `xstar` is not
discrete-time Lyapunov stable under `f`. -/
theorem not_isDiscreteLyapunovStable_of_exists_eigenvalue_norm_gt_one
    {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ v, L v = J *ᵥ v)
    (heig : ∃ (μ : ℂ) (v : ι → ℂ), v ≠ 0 ∧ J.map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) :
    ¬ IsDiscreteLyapunovStable f xstar := by
  classical
  obtain ⟨μ, v, hv, hJv, hμ⟩ := heig; obtain ⟨i₀, _⟩ := Function.ne_iff.mp hv
  obtain ⟨r, P₁, P₂, J₁, J₂, w₀, hr_gt_one, hP_add, hJP₁, hJP₂, hJ₁_stab, hJ₂_stab,
      hJ₁_rel, hJ₂_rel, hw₀_ne, hw₀_P₁, hw₀_P₂⟩ :=
    exists_eigenvalue_split_matrices J hv hJv hμ
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let Q₁ := Matrix.steinSeries J₁ 1; let Q₂ := Matrix.steinSeries J₂ 1
  let c₁ := 1 + ∑ i : ι, ∑ j : ι, |Q₁ i j|; let c₂ := 1 + ∑ i : ι, ∑ j : ι, |Q₂ i j|
  obtain ⟨hQ₁_pd, hQ₁_symm, hQ₁_stein, hc₁_gt_one, hV₁_lo, hV₁_hi_norm, hV₁_hi⟩ :=
    stein_quad_bounds i₀ hJ₁_stab
  obtain ⟨hQ₂_pd, hQ₂_symm, hQ₂_stein, hc₂_gt_one, hV₂_lo, hV₂_hi_norm, hV₂_hi⟩ :=
    stein_quad_bounds i₀ hJ₂_stab
  let V₁ : (ι → ℝ) → ℝ := fun u ↦ u ⬝ᵥ (Q₁ *ᵥ u); let V₂ : (ι → ℝ) → ℝ := fun u ↦ u ⬝ᵥ (Q₂ *ᵥ u)
  let N₁ : (ι → ℝ) → ℝ := fun z ↦ √(V₁ (P₁ *ᵥ z)); let N₂ : (ι → ℝ) → ℝ := fun z ↦ √(V₂ (P₂ *ᵥ z))
  let C₁ : ℝ := √c₁ * (1 + ∑ i : ι, ∑ j : ι, |P₁ i j|)
  let C₂ : ℝ := √c₂ * (1 + ∑ i : ι, ∑ j : ι, |P₂ i j|)
  obtain ⟨hC₁_pos, hN₁_le, hN₁_tri, _⟩ :=
    proj_stein_norm_bounds P₁ Q₁ hQ₁_symm hQ₁_pd (zero_lt_one.trans hc₁_gt_one) hV₁_hi_norm
  obtain ⟨hC₂_pos, hN₂_le, _, hN₂_rev⟩ :=
    proj_stein_norm_bounds P₂ Q₂ hQ₂_symm hQ₂_pd (zero_lt_one.trans hc₂_gt_one) hV₂_hi_norm
  have hnorm_le_cone : ∀ z : ι → ℝ, N₁ z ≤ N₂ z → ‖z‖ ≤ 2 * N₂ z := fun z hz ↦ by
    have hz_split : z = P₁ *ᵥ z + P₂ *ᵥ z := by rw [← Matrix.add_mulVec, hP_add, Matrix.one_mulVec]
    calc ‖z‖ = ‖P₁ *ᵥ z + P₂ *ᵥ z‖ := by rw [← hz_split]
      _ ≤ ‖P₁ *ᵥ z‖ + ‖P₂ *ᵥ z‖ := norm_add_le _ _
      _ ≤ N₁ z + N₂ z := add_le_add (Real.le_sqrt_of_sq_le (hV₁_lo (P₁ *ᵥ z)))
          (Real.le_sqrt_of_sq_le (hV₂_lo (P₂ *ᵥ z)))
      _ ≤ 2 * N₂ z := by linarith
  let q₁ : ℝ := 1 - c₁⁻¹; let θ₁ : ℝ := √q₁; let d₂ : ℝ := 1 - c₂⁻¹; let θ₂ : ℝ := √(d₂⁻¹)
  have hq₁_nonneg : 0 ≤ q₁ := by have := inv_lt_one_of_one_lt₀ hc₁_gt_one; dsimp [q₁]; linarith
  have hq₁_lt_one : q₁ < 1 := by
    have := inv_pos.mpr (zero_lt_one.trans hc₁_gt_one); dsimp [q₁]; linarith
  have hθ₁_lt_one : θ₁ < 1 := (Real.sqrt_lt_sqrt hq₁_nonneg hq₁_lt_one).trans_eq Real.sqrt_one
  have hd₂_pos : 0 < d₂ := by have := inv_lt_one_of_one_lt₀ hc₂_gt_one; dsimp [d₂]; linarith
  have hd₂_lt_one : d₂ < 1 := by
    have := inv_pos.mpr (zero_lt_one.trans hc₂_gt_one); dsimp [d₂]; linarith
  have hθ₂_gt_one : 1 < θ₂ := Real.sqrt_one.symm.trans_lt
    (Real.sqrt_lt_sqrt zero_le_one ((one_lt_inv₀ hd₂_pos).mpr hd₂_lt_one))
  have hN₁_lin : ∀ z : ι → ℝ, N₁ (J *ᵥ z) ≤ r * θ₁ * N₁ z := fun z ↦ by
    let u₁ : ι → ℝ := P₁ *ᵥ z
    have hPu : P₁ *ᵥ (J *ᵥ z) = r • (J₁ *ᵥ u₁) := by
      calc P₁ *ᵥ (J *ᵥ z) = (P₁ * J) *ᵥ z := Matrix.mulVec_mulVec _ _ _
        _ = (r • (J₁ * P₁)) *ᵥ z := by rw [← hJP₁, hJ₁_rel]
        _ = r • (J₁ *ᵥ u₁) := by rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    have hstein : V₁ (J₁ *ᵥ u₁) = V₁ u₁ - u₁ ⬝ᵥ u₁ := by
      have hst := Matrix.dotProduct_steinLinearMap_mulVec J₁ Q₁ u₁
      rw [hQ₁_stein, Matrix.one_mulVec] at hst; dsimp only [V₁]; linarith
    have hdot_ge : c₁⁻¹ * V₁ u₁ ≤ u₁ ⬝ᵥ u₁ := by
      have hmul := mul_le_mul_of_nonneg_left (hV₁_hi u₁) (inv_nonneg.mpr (by linarith : 0 ≤ c₁))
      rwa [← mul_assoc, inv_mul_cancel₀ (by linarith : c₁ ≠ 0), one_mul] at hmul
    have hVu_nn : 0 ≤ V₁ u₁ := by simpa [V₁] using hQ₁_pd.posSemidef.dotProduct_mulVec_nonneg u₁
    have hsq : V₁ (P₁ *ᵥ (J *ᵥ z)) ≤ (r * θ₁ * N₁ z) ^ 2 := by
      rw [hPu]
      have hsm : V₁ (r • (J₁ *ᵥ u₁)) = r ^ 2 * V₁ (J₁ *ᵥ u₁) := by
        dsimp only [V₁]; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]; ring
      calc V₁ (r • (J₁ *ᵥ u₁)) = r ^ 2 * V₁ (J₁ *ᵥ u₁) := hsm
        _ ≤ r ^ 2 * (q₁ * V₁ u₁) :=
            mul_le_mul_of_nonneg_left (by dsimp [q₁]; linarith) (sq_nonneg r)
        _ = (r * θ₁ * N₁ z) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hq₁_nonneg, Real.sq_sqrt hVu_nn]; ring
    exact Real.sqrt_le_iff.mpr ⟨by have := Real.sqrt_nonneg (V₁ u₁); positivity, hsq⟩
  have hN₂_lin : ∀ z : ι → ℝ, r * θ₂ * N₂ z ≤ N₂ (J *ᵥ z) := fun z ↦ by
    let u₂ : ι → ℝ := P₂ *ᵥ z; let u₂' : ι → ℝ := P₂ *ᵥ (J *ᵥ z)
    have hJu₂' : J₂ *ᵥ u₂' = r • u₂ := by
      calc J₂ *ᵥ u₂' = J₂ *ᵥ ((P₂ * J) *ᵥ z) := congrArg (J₂ *ᵥ ·) (Matrix.mulVec_mulVec z P₂ J)
        _ = (J₂ * (J * P₂)) *ᵥ z := by rw [← hJP₂, Matrix.mulVec_mulVec]
        _ = r • u₂ := by rw [hJ₂_rel, Matrix.smul_mulVec]
    have hstein : V₂ (J₂ *ᵥ u₂') = V₂ u₂' - u₂' ⬝ᵥ u₂' := by
      have hst := Matrix.dotProduct_steinLinearMap_mulVec J₂ Q₂ u₂'
      rw [hQ₂_stein, Matrix.one_mulVec] at hst; dsimp only [V₂]; linarith
    have hdot_ge : c₂⁻¹ * V₂ u₂' ≤ u₂' ⬝ᵥ u₂' := by
      have hmul := mul_le_mul_of_nonneg_left (hV₂_hi u₂') (inv_nonneg.mpr (by linarith : 0 ≤ c₂))
      rwa [← mul_assoc, inv_mul_cancel₀ (by linarith : c₂ ≠ 0), one_mul] at hmul
    have hsm : V₂ (r • u₂) = r ^ 2 * V₂ u₂ := by
      dsimp only [V₂]; rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]; ring
    have hVu_nn : 0 ≤ V₂ u₂ := by simpa [V₂] using hQ₂_pd.posSemidef.dotProduct_mulVec_nonneg u₂
    have hmul_inv := mul_le_mul_of_nonneg_left
      (show r ^ 2 * V₂ u₂ ≤ d₂ * V₂ u₂' by rw [← hsm, ← hJu₂']; dsimp [d₂]; linarith)
      (inv_nonneg.mpr hd₂_pos.le)
    rw [← mul_assoc, ← mul_assoc d₂⁻¹ d₂, inv_mul_cancel₀ hd₂_pos.ne', one_mul] at hmul_inv
    refine Real.le_sqrt_of_sq_le ?_
    calc (r * θ₂ * N₂ z) ^ 2 = d₂⁻¹ * r ^ 2 * V₂ u₂ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hd₂_pos.le), Real.sq_sqrt hVu_nn]; ring
      _ ≤ V₂ u₂' := hmul_inv
  let γ : ℝ := (1 + r * θ₂) / 2; have hrt_gt_one : 1 < r * θ₂ := by nlinarith
  have hγ_gt_one : 1 < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < r * θ₂ := by dsimp [γ]; linarith
  let ε_r : ℝ := min (r * (θ₂ - θ₁) / (2 * (C₁ + C₂))) ((r * θ₂ - γ) / (2 * C₂))
  have hε_r_pos : 0 < ε_r := lt_min
    (div_pos (mul_pos hr_pos (by linarith)) (by positivity)) (div_pos (by linarith) (by positivity))
  have hε_cone : 2 * (C₁ + C₂) * ε_r ≤ r * (θ₂ - θ₁) := by
    have h := mul_le_mul_of_nonneg_left (min_le_left _ _ : ε_r ≤ _)
      (by positivity : 0 ≤ 2 * (C₁ + C₂)); rwa [mul_div_cancel₀ _ (by positivity)] at h
  have hε_exp : 2 * C₂ * ε_r ≤ r * θ₂ - γ := by
    have h := mul_le_mul_of_nonneg_left (min_le_right _ _ : ε_r ≤ _) (by positivity : 0 ≤ 2 * C₂)
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  obtain ⟨δ₀, hδ₀_pos, hrem⟩ := Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hε_r_pos)
  have hcone_step : ∀ x : ι → ℝ, ‖x - xstar‖ < δ₀ → N₁ (x - xstar) ≤ N₂ (x - xstar) →
      N₁ (f x - xstar) ≤ N₂ (f x - xstar) ∧ γ * N₂ (x - xstar) ≤ N₂ (f x - xstar) := by
    intro x hx_lt hx_cone; let z : ι → ℝ := x - xstar; let rem : ι → ℝ := f x - xstar - J *ᵥ z
    have hfz : f x - xstar = J *ᵥ z + rem := by dsimp only [rem]; abel
    have hrem_norm : ‖rem‖ ≤ ε_r * ‖z‖ := by
      simpa [rem, z, hfix, hLJ] using hrem (by rwa [dist_eq_norm] : dist x xstar < δ₀)
    have hrem_N₂ : ‖rem‖ ≤ 2 * ε_r * N₂ z := (hrem_norm.trans
      (mul_le_mul_of_nonneg_left (hnorm_le_cone z hx_cone) hε_r_pos.le)).trans_eq (by ring)
    have hN₁_step : N₁ (f x - xstar) ≤ (r * θ₁ + 2 * C₁ * ε_r) * N₂ z := by
      rw [hfz]
      calc N₁ (J *ᵥ z + rem) ≤ N₁ (J *ᵥ z) + N₁ rem := hN₁_tri (J *ᵥ z) rem
        _ ≤ r * θ₁ * N₁ z + C₁ * ‖rem‖ := add_le_add (hN₁_lin z) (hN₁_le rem)
        _ ≤ r * θ₁ * N₂ z + C₁ * (2 * ε_r * N₂ z) := add_le_add
            (mul_le_mul_of_nonneg_left hx_cone (by positivity))
            (mul_le_mul_of_nonneg_left hrem_N₂ hC₁_pos.le)
        _ = (r * θ₁ + 2 * C₁ * ε_r) * N₂ z := by ring
    have hN₂_step : (r * θ₂ - 2 * C₂ * ε_r) * N₂ z ≤ N₂ (f x - xstar) := by
      rw [hfz]
      calc (r * θ₂ - 2 * C₂ * ε_r) * N₂ z = r * θ₂ * N₂ z - C₂ * (2 * ε_r * N₂ z) := by ring
        _ ≤ N₂ (J *ᵥ z) - C₂ * ‖rem‖ := sub_le_sub (hN₂_lin z)
            (mul_le_mul_of_nonneg_left hrem_N₂ hC₂_pos.le)
        _ ≤ N₂ (J *ᵥ z) - N₂ rem := sub_le_sub_left (hN₂_le rem) _
        _ ≤ N₂ (J *ᵥ z + rem) := hN₂_rev (J *ᵥ z) rem
    have hN₂_nn : 0 ≤ N₂ z := Real.sqrt_nonneg _
    exact ⟨hN₁_step.trans ((mul_le_mul_of_nonneg_right (by linarith) hN₂_nn).trans hN₂_step),
      (mul_le_mul_of_nonneg_right (by linarith) hN₂_nn).trans hN₂_step⟩
  intro hstab
  obtain ⟨δ, hδ_pos, hδ⟩ := (isDiscreteLyapunovStable_iff_norm.mp hstab) δ₀ hδ₀_pos
  have hw₀_norm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let t : ℝ := min δ δ₀ / (2 * ‖w₀‖); have ht_pos : 0 < t := div_pos (lt_min hδ_pos hδ₀_pos)
    (by positivity)
  let x₀ : ι → ℝ := xstar + t • w₀
  have hx₀_norm : ‖x₀ - xstar‖ < δ := by
    rw [show x₀ - xstar = t • w₀ by dsimp [x₀]; abel, norm_smul, Real.norm_of_nonneg ht_pos.le,
      show t * ‖w₀‖ = min δ δ₀ / 2 by dsimp only [t]; field_simp [hw₀_norm_pos.ne']]
    linarith [min_le_left δ δ₀]
  have horbit_lt : ∀ n : ℕ, ‖f^[n] x₀ - xstar‖ < δ₀ := fun n ↦ hδ x₀ hx₀_norm n
  have hN₁_z₀ : N₁ (x₀ - xstar) = 0 := by
    have hP₁z₀ : P₁ *ᵥ (x₀ - xstar) = 0 := by
      rw [show x₀ - xstar = t • w₀ by dsimp [x₀]; abel, Matrix.mulVec_smul, hw₀_P₁, smul_zero]
    simp [N₁, V₁, hP₁z₀]
  have hN₂_z₀_pos : 0 < N₂ (x₀ - xstar) := by
    have hP₂z₀ : P₂ *ᵥ (x₀ - xstar) = t • w₀ := by
      rw [show x₀ - xstar = t • w₀ by dsimp [x₀]; abel, Matrix.mulVec_smul, hw₀_P₂]
    have hne : P₂ *ᵥ (x₀ - xstar) ≠ 0 := hP₂z₀ ▸ smul_ne_zero ht_pos.ne' hw₀_ne
    exact Real.sqrt_pos.mpr (by simpa [V₂] using hQ₂_pd.dotProduct_mulVec_pos hne)
  have horbit_cone : ∀ n : ℕ, N₁ (f^[n] x₀ - xstar) ≤ N₂ (f^[n] x₀ - xstar) ∧
      γ ^ n * N₂ (x₀ - xstar) ≤ N₂ (f^[n] x₀ - xstar) := fun n ↦ by
    induction n with
    | zero => simpa [hN₁_z₀] using hN₂_z₀_pos.le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hcone_s, hgrow_s⟩ := hcone_step (f^[n] x₀) (horbit_lt n) ih.1
      refine ⟨hcone_s, ?_⟩
      calc γ ^ (n + 1) * N₂ (x₀ - xstar) = γ * (γ ^ n * N₂ (x₀ - xstar)) := by rw [pow_succ']; ring
        _ ≤ γ * N₂ (f^[n] x₀ - xstar) := mul_le_mul_of_nonneg_left ih.2 (by linarith)
        _ ≤ N₂ (f (f^[n] x₀) - xstar) := hgrow_s
  obtain ⟨N, hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt_one).eventually_gt_atTop
    ((C₂ * δ₀) / N₂ (x₀ - xstar))).exists
  have hgt : C₂ * δ₀ < γ ^ N * N₂ (x₀ - xstar) := (div_lt_iff₀ hN₂_z₀_pos).mp hN
  have hle : N₂ (f^[N] x₀ - xstar) < C₂ * δ₀ :=
    (hN₂_le (f^[N] x₀ - xstar)).trans_lt (mul_lt_mul_of_pos_left (horbit_lt N) hC₂_pos)
  linarith [(horbit_cone N).2]

/-- `Matrix.mulVecLin J` specialization of
`not_isDiscreteLyapunovStable_of_exists_eigenvalue_norm_gt_one`. -/
theorem not_isDiscreteLyapunovStable_of_mulVecLin_eigenvalue_norm_gt_one
    {ι : Type*} [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar)
    (hf : HasFDerivAt f (Matrix.mulVecLin J).toContinuousLinearMap xstar)
    (heig : ∃ (μ : ℂ) (v : ι → ℂ), v ≠ 0 ∧ J.map (algebraMap ℝ ℂ) *ᵥ v = μ • v ∧ 1 < ‖μ‖) :
    ¬ IsDiscreteLyapunovStable f xstar :=
  not_isDiscreteLyapunovStable_of_exists_eigenvalue_norm_gt_one hfix hf (fun _ ↦ rfl) heig

/-- Characteristic-polynomial root form of nonlinear spectral instability: if `xstar` is a fixed
point of `f`, `HasFDerivAt f L xstar` with `L v = J *ᵥ v`, and `J.charpoly` has a complex root
`μ` with `1 < ‖μ‖`, then `xstar` is not discrete-time Lyapunov stable under `f`. -/
theorem not_isDiscreteLyapunovStable_of_charpoly_root_norm_gt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {J : Matrix ι ι ℝ}
    (hfix : f xstar = xstar) (hf : HasFDerivAt f L xstar) (hLJ : ∀ v, L v = J *ᵥ v)
    (hroot : ∃ μ : ℂ, Polynomial.aeval μ J.charpoly = 0 ∧ 1 < ‖μ‖) :
    ¬ IsDiscreteLyapunovStable f xstar := by
  obtain ⟨μ, hμ_root, hμ⟩ := hroot
  obtain ⟨v, hv, hJv⟩ := (exists_mulVec_eq_smul_iff_aeval_charpoly J μ).mpr hμ_root
  exact not_isDiscreteLyapunovStable_of_exists_eigenvalue_norm_gt_one hfix hf hLJ
    ⟨μ, v, hv, hJv, hμ⟩

/-- **Coordinate-free `fderiv` nonlinear spectral instability**: on any finite-dimensional real
normed vector space `E`, if `f xstar = xstar`, `DifferentiableAt ℝ f xstar`, and
`(fderiv ℝ f xstar).toLinearMap.charpoly` has a complex root `μ` with `1 < ‖μ‖`, then `xstar`
is not discrete-time Lyapunov stable under `f`. -/
theorem not_isDiscreteLyapunovStable_of_fderiv_eigenvalue_norm_gt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {xstar : E}
    (hfix : f xstar = xstar) (hdiff : DifferentiableAt ℝ f xstar)
    (heig : ∃ μ : ℂ, Polynomial.aeval μ (fderiv ℝ f xstar).toLinearMap.charpoly = 0 ∧ 1 < ‖μ‖) :
    ¬ IsDiscreteLyapunovStable f xstar := by
  classical
  let d : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ e (f (e.symm y))
  let ystar : Fin d → ℝ := e xstar
  have hg_fix : g ystar = ystar := by simp [g, ystar, hfix]
  have hconj_stab : IsDiscreteLyapunovStable g ystar ↔ IsDiscreteLyapunovStable f xstar :=
    isDiscreteLyapunovStable_homeomorph_iff e.toHomeomorph (fun x ↦ by simp [g])
  let Lg : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    e.toContinuousLinearMap.comp ((fderiv ℝ f xstar).comp e.symm.toContinuousLinearMap)
  have hf_at : HasFDerivAt f (fderiv ℝ f xstar) (e.symm ystar) := by
    simpa [ystar] using hdiff.hasFDerivAt
  have hg_fderiv : HasFDerivAt g Lg ystar :=
    (e.toContinuousLinearMap.hasFDerivAt.comp (e.symm ystar) hf_at).comp ystar
      e.symm.toContinuousLinearMap.hasFDerivAt
  let J : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' Lg.toLinearMap
  have hLJ : ∀ w : Fin d → ℝ, Lg w = J *ᵥ w := fun w ↦ by simp [J]
  have hchar_eq : J.charpoly = (fderiv ℝ f xstar).toLinearMap.charpoly := by
    have hconj : e.toLinearEquiv.conj (fderiv ℝ f xstar).toLinearMap = Lg.toLinearMap := by
      ext w; simp [Lg, LinearEquiv.conj_apply]
    calc J.charpoly = (Matrix.mulVecLin J).charpoly := (Matrix.charpoly_mulVecLin J).symm
      _ = Lg.toLinearMap.charpoly := by rw [LinearMap.mulVecLin_toMatrix']
      _ = (e.toLinearEquiv.conj (fderiv ℝ f xstar).toLinearMap).charpoly := by rw [hconj]
      _ = (fderiv ℝ f xstar).toLinearMap.charpoly := LinearEquiv.charpoly_conj _ _
  obtain ⟨μ, hμ_root, hμ⟩ := heig
  intro hstab
  exact not_isDiscreteLyapunovStable_of_charpoly_root_norm_gt_one hg_fix hg_fderiv hLJ
    ⟨μ, hchar_eq.symm ▸ hμ_root, hμ⟩ (hconj_stab.mpr hstab)

/-- **Delay-equation spectral instability**: if `F (fun _ ↦ xstar) = xstar`,
`HasFDerivAt F L (fun _ ↦ xstar)`, and the delay characteristic polynomial
`X ^ (τ + 1) - ∑ i, C (L (Pi.single i 1)) * X ^ i.1` admits a complex root `μ` with `1 < ‖μ‖`,
then `fun _ ↦ xstar` is not discrete-time Lyapunov stable under `delayStateMap F`. -/
theorem not_isDiscreteLyapunovStable_delayStateMap_of_charpoly_root_norm_gt_one {τ : ℕ}
    {F : (Fin (τ + 1) → ℝ) → ℝ} {xstar : ℝ} {L : (Fin (τ + 1) → ℝ) →L[ℝ] ℝ}
    (hfix : F (fun _ ↦ xstar) = xstar) (hF : HasFDerivAt F L (fun _ ↦ xstar))
    (hroot : ∃ μ : ℂ, Polynomial.aeval μ
      (X ^ (τ + 1) - ∑ i : Fin (τ + 1), C (L (Pi.single i 1)) * X ^ i.val) = 0 ∧ 1 < ‖μ‖) :
    ¬ IsDiscreteLyapunovStable (delayStateMap F) (fun _ ↦ xstar) := by
  let c : Fin (τ + 1) → ℝ := fun i ↦ L (Pi.single i 1)
  obtain ⟨μ, hμ_root, hμ⟩ := hroot
  exact not_isDiscreteLyapunovStable_of_charpoly_root_norm_gt_one
    ((delayStateMap_const_eq_iff F xstar).mpr hfix) (hasFDerivAt_delayStateMap hF) (fun _ ↦ rfl)
    ⟨μ, by rwa [Matrix.delayRowCompanionMatrix_charpoly c], hμ⟩

end SpectralInstability

/-! ### 4. Nontrivial stability, instability, and sharpness witnesses -/

section Witnesses

private lemma hasFDerivAt_proj_mul (i j : Fin 2) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ x i * x j) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero' (Eventually.of_forall fun x ↦ by positivity)
    (Eventually.of_forall fun x ↦ ?_) tendsto_norm_zero
  simp only [sub_zero, zero_apply, Pi.zero_apply, zero_mul]
  by_cases hx : ‖x‖ = 0
  · simp [norm_eq_zero.mp hx]
  · have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    have hj : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
    calc ‖x‖⁻¹ * ‖x i * x j‖ = ‖x‖⁻¹ * (|x i| * |x j|) := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ‖x‖⁻¹ * (‖x‖ * ‖x‖) := by gcongr
      _ = ‖x‖ := by field_simp [hx]

private lemma hasFDerivAt_proj_sq (i : Fin 2) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦ x i ^ 2) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
  simpa only [pow_two] using hasFDerivAt_proj_mul i i

private lemma hasFDerivAt_linear_comb (a b : ℝ) :
    HasFDerivAt (fun u : Fin 2 → ℝ ↦ a * u 0 + b * u 1)
      (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) 0 := by
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  convert ((p₀.hasFDerivAt (x := (0 : Fin 2 → ℝ))).const_smul a).add
    ((p₁.hasFDerivAt (x := (0 : Fin 2 → ℝ))).const_smul b) using 1
  ext u; simp [p₀, p₁, smul_eq_mul]

/-- Signed nonlinear two-step delay step operator
`F(u₀, u₁) = (1 / 4) * u₀ - (1 / 2) * u₁ + (1 / 4) * u₀ ^ 2` satisfying Clark's criterion. -/
noncomputable def signedTwoStepDelay (u : Fin 2 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * u 0 - (1 / 2 : ℝ) * u 1 + (1 / 4 : ℝ) * u 0 ^ 2

/-- Definitional characterization of `Dynamics.signedTwoStepDelay`. -/
theorem signedTwoStepDelay_def (u : Fin 2 → ℝ) :
    signedTwoStepDelay u = (1 / 4 : ℝ) * u 0 - (1 / 2 : ℝ) * u 1 + (1 / 4 : ℝ) * u 0 ^ 2 := rfl

/-- Evaluation formula for `Dynamics.signedTwoStepDelay`. -/
@[simp, grind =]
theorem signedTwoStepDelay_apply (u : Fin 2 → ℝ) :
    signedTwoStepDelay u = (1 / 4 : ℝ) * u 0 - (1 / 2 : ℝ) * u 1 + (1 / 4 : ℝ) * u 0 ^ 2 := rfl

/-- Clark's criterion witness: `(0, 0)` is discrete-time locally asymptotically stable under
`delayStateMap signedTwoStepDelay`. -/
theorem isDiscreteLocallyAsymptoticallyStable_signedTwoStepDelay :
    IsDiscreteLocallyAsymptoticallyStable (delayStateMap signedTwoStepDelay) 0 := by
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := (1 / 4 : ℝ) • p₀ + (-1 / 2 : ℝ) • p₁
  have hF : HasFDerivAt signedTwoStepDelay L (fun _ : Fin (1 + 1) ↦ (0 : ℝ)) := by
    convert ((hasFDerivAt_linear_comb (1 / 4) (-1 / 2)).add
      ((hasFDerivAt_proj_sq 0).const_smul (1 / 4 : ℝ))) using 1
    · ext u; simp [signedTwoStepDelay]; ring
    · simp [L, p₀, p₁]
  have hsum : ∑ i : Fin 2, |L (Pi.single i 1)| < 1 := by
    rw [Fin.sum_univ_two, show L (Pi.single 0 1) = 1 / 4 by simp [L, p₀, p₁],
      show L (Pi.single 1 1) = -1 / 2 by simp [L, p₀, p₁]]; norm_num
  simpa [show (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 from rfl] using
    isDiscreteLocallyAsymptoticallyStable_delayStateMap_of_sum_abs_lt_one (τ := 1) (xstar := 0)
      (by simp [signedTwoStepDelay]) hF hsum

/-- Nonnegative nonlinear two-step delay step operator `F(u₀, u₁) = u₀ / (4 * (1 + u₀ ^ 2)) +
(1 / 2) * u₁` bounded above by `(1 / 4) * u₀ + (1 / 2) * u₁` on `{x | ∀ i, 0 ≤ x i}`. -/
noncomputable def nonnegTwoStepDelay (u : Fin 2 → ℝ) : ℝ :=
  u 0 / (4 * (1 + u 0 ^ 2)) + (1 / 2 : ℝ) * u 1

/-- Definitional characterization of `Dynamics.nonnegTwoStepDelay`. -/
theorem nonnegTwoStepDelay_def (u : Fin 2 → ℝ) :
    nonnegTwoStepDelay u = u 0 / (4 * (1 + u 0 ^ 2)) + (1 / 2 : ℝ) * u 1 := rfl

/-- Evaluation formula for `Dynamics.nonnegTwoStepDelay`. -/
@[simp, grind =]
theorem nonnegTwoStepDelay_apply (u : Fin 2 → ℝ) :
    nonnegTwoStepDelay u = u 0 / (4 * (1 + u 0 ^ 2)) + (1 / 2 : ℝ) * u 1 := rfl

/-- Nonnegative global delay witness: `0` is discrete-time globally asymptotically stable in
`{x : Fin 2 → ℝ | ∀ i, 0 ≤ x i}` under `delayStateMap nonnegTwoStepDelay`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_nonnegTwoStepDelay :
    IsDiscreteGloballyAsymptoticallyStableIn (delayStateMap nonnegTwoStepDelay)
      {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} 0 := by
  let c : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  refine isDiscreteGloballyAsymptoticallyStableIn_nonneg_delayStateMap_of_sum_lt_one (c := c)
    (fun i ↦ by fin_cases i <;> norm_num [c]) (by rw [Fin.sum_univ_two]; norm_num [c])
    (fun x hx ↦ add_nonneg (div_nonneg (hx 0) (by positivity)) (mul_nonneg (by norm_num) (hx 1)))
    (fun x hx ↦ ?_)
  rw [Fin.sum_univ_two]
  simp only [nonnegTwoStepDelay_apply, Matrix.cons_val_zero, Matrix.cons_val_one, c]
  have hfrac : x 0 / (4 * (1 + x 0 ^ 2)) ≤ (1 / 4 : ℝ) * x 0 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hx 0, sq_nonneg (x 0)]
  linarith

/-- Nonlinear expanding complex-conjugate spiral map `(x₀, x₁) ↦ (x₀ - 2 x₁ + x₁², 2 x₀ + x₁ -
x₀²)` on `Fin 2 → ℝ`, whose Jacobian at `0` has eigenvalues `1 ± 2i` (modulus `√5 > 1`). -/
noncomputable def spiralMap (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x 0 - 2 * x 1 + x 1 ^ 2 else 2 * x 0 + x 1 - x 0 ^ 2

/-- Definitional characterization of `Dynamics.spiralMap`. -/
theorem spiralMap_def (x : Fin 2 → ℝ) :
    spiralMap x = fun i ↦ if i = 0 then x 0 - 2 * x 1 + x 1 ^ 2 else 2 * x 0 + x 1 - x 0 ^ 2 := rfl

/-- Coordinate evaluation formula for `Dynamics.spiralMap`. -/
@[simp, grind =]
theorem spiralMap_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    spiralMap x i = if i = 0 then x 0 - 2 * x 1 + x 1 ^ 2 else 2 * x 0 + x 1 - x 0 ^ 2 := rfl

/-- Complex-conjugate spiral instability witness: `0` is not discrete-time Lyapunov stable under
`spiralMap`. -/
theorem not_isDiscreteLyapunovStable_spiralMap : ¬ IsDiscreteLyapunovStable spiralMap 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => -2 | 1, 0 => 2 | 1, 1 => 1
  have hf : HasFDerivAt spiralMap (Matrix.mulVecLin J).toContinuousLinearMap 0 := by
    refine hasFDerivAt_pi'.mpr fun i ↦ ?_; fin_cases i
    · convert (hasFDerivAt_linear_comb 1 (-2)).add (hasFDerivAt_proj_sq 1) using 1
      · ext x; simp [spiralMap]; ring
      · ext v; simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · convert (hasFDerivAt_linear_comb 2 1).sub (hasFDerivAt_proj_sq 0) using 1
      · ext x; simp [spiralMap]
      · ext v; simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let μ : ℂ := 1 + 2 * Complex.I
  let v : Fin 2 → ℂ := ![1, -Complex.I]
  have hJv : J.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := by
    ext i; fin_cases i <;>
      (simp only [J, μ, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.of_apply, Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; apply Complex.ext <;> simp)
  have hμ_gt : 1 < ‖μ‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg μ)
    (by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [μ])
  exact not_isDiscreteLyapunovStable_of_mulVecLin_eigenvalue_norm_gt_one
    (by ext i; fin_cases i <;> simp [spiralMap]) hf
    ⟨μ, v, fun h0 ↦ by simpa [v] using congrFun h0 0, hJv, hμ_gt⟩

/-- Nonhyperbolic center-plus-unstable nonlinear map `(x₀, x₁) ↦ (x₀ + x₁², -(3 / 2) x₁ + x₀ x₁)`
whose linearization at `0` has eigenvalues `1` and `-3 / 2`. -/
noncomputable def centerUnstableMap (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then x 0 + x 1 ^ 2 else -(3 / 2 : ℝ) * x 1 + x 0 * x 1

/-- Definitional characterization of `Dynamics.centerUnstableMap`. -/
theorem centerUnstableMap_def (x : Fin 2 → ℝ) :
    centerUnstableMap x =
      fun i ↦ if i = 0 then x 0 + x 1 ^ 2 else -(3 / 2 : ℝ) * x 1 + x 0 * x 1 := rfl

/-- Coordinate evaluation formula for `Dynamics.centerUnstableMap`. -/
@[simp, grind =]
theorem centerUnstableMap_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    centerUnstableMap x i = if i = 0 then x 0 + x 1 ^ 2 else -(3 / 2 : ℝ) * x 1 + x 0 * x 1 := rfl

/-- Nonhyperbolic center-plus-unstable instability witness via coordinate-free `fderiv`: `0` is not
discrete-time Lyapunov stable under `centerUnstableMap`. -/
theorem not_isDiscreteLyapunovStable_centerUnstableMap :
    ¬ IsDiscreteLyapunovStable centerUnstableMap 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -3 / 2
  have hf : HasFDerivAt centerUnstableMap (Matrix.mulVecLin J).toContinuousLinearMap 0 := by
    refine hasFDerivAt_pi'.mpr fun i ↦ ?_; fin_cases i
    · convert (hasFDerivAt_linear_comb 1 0).add (hasFDerivAt_proj_sq 1) using 1
      · ext x; simp [centerUnstableMap]
      · ext v; simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · convert (hasFDerivAt_linear_comb 0 (-3 / 2)).add (hasFDerivAt_proj_mul 0 1) using 1
      · ext x; simp [centerUnstableMap]; ring
      · ext v; simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hroot : Polynomial.aeval ((-3 / 2 : ℝ) : ℂ)
      (fderiv ℝ centerUnstableMap 0).toLinearMap.charpoly = 0 := by
    have hdiag : J = Matrix.diagonal ![1, (-3 / 2 : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J]
    have hfd : (fderiv ℝ centerUnstableMap 0).toLinearMap = Matrix.mulVecLin J := by
      rw [hf.fderiv]; rfl
    rw [hfd, Matrix.charpoly_mulVecLin, hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_two]; simp
  refine not_isDiscreteLyapunovStable_of_fderiv_eigenvalue_norm_gt_one
    (by ext i; fin_cases i <;> simp [centerUnstableMap]) hf.differentiableAt
    ⟨((-3 / 2 : ℝ) : ℂ), hroot, by rw [Complex.norm_real, Real.norm_eq_abs]; norm_num⟩

/-- Unstable nonlinear two-step delay operator `F(u₀, u₁) = -2 u₀ + u₁ + u₀²` at `0`, with delay
characteristic polynomial `X² - X + 2` having roots `(1 ± i√7) / 2` of modulus `√2 > 1`. -/
noncomputable def unstableTwoStepDelay (u : Fin 2 → ℝ) : ℝ := -2 * u 0 + u 1 + u 0 ^ 2

/-- Definitional characterization of `Dynamics.unstableTwoStepDelay`. -/
theorem unstableTwoStepDelay_def (u : Fin 2 → ℝ) :
    unstableTwoStepDelay u = -2 * u 0 + u 1 + u 0 ^ 2 := rfl

/-- Evaluation formula for `Dynamics.unstableTwoStepDelay`. -/
@[simp, grind =]
theorem unstableTwoStepDelay_apply (u : Fin 2 → ℝ) :
    unstableTwoStepDelay u = -2 * u 0 + u 1 + u 0 ^ 2 := rfl

/-- Two-step delay spectral instability witness: `0` is not discrete-time Lyapunov stable under
`delayStateMap unstableTwoStepDelay`. -/
theorem not_isDiscreteLyapunovStable_unstableTwoStepDelay :
    ¬ IsDiscreteLyapunovStable (delayStateMap unstableTwoStepDelay) 0 := by
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := (-2 : ℝ) • p₀ + (1 : ℝ) • p₁
  have hF : HasFDerivAt unstableTwoStepDelay L (fun _ : Fin (1 + 1) ↦ (0 : ℝ)) := by
    convert (hasFDerivAt_linear_comb (-2) 1).add (hasFDerivAt_proj_sq 0) using 1
    · ext x; simp [unstableTwoStepDelay]
    · simp [L, p₀, p₁]
  let μ : ℂ := (1 + Complex.I * √7) / 2
  have h7 : (√7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7c : (√7 : ℂ) ^ 2 = 7 := by exact_mod_cast h7
  have hμ_root : Polynomial.aeval μ
      (X ^ (1 + 1) - ∑ i : Fin (1 + 1), C (L (Pi.single i 1)) * X ^ i.val) = 0 := by
    rw [Fin.sum_univ_two, show L (Pi.single 0 1) = -2 by simp [L, p₀, p₁],
      show L (Pi.single 1 1) = 1 by simp [L, p₀, p₁]]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, C_1, one_mul, map_sub,
      map_add, map_pow, map_neg, map_ofNat, aeval_X, μ]
    calc ((1 + Complex.I * ↑√7) / 2) ^ (1 + 1) - (-2 + (1 + Complex.I * ↑√7) / 2)
        = (1 + 2 * Complex.I * ↑√7 + Complex.I ^ 2 * (↑√7) ^ 2) / 4 -
            (-2 + (1 + Complex.I * ↑√7) / 2) := by ring
      _ = 0 := by rw [Complex.I_sq, h7c]; ring
  have hμ_gt : 1 < ‖μ‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg μ) (by
    have hre : μ.re = 1 / 2 := by simp [μ, Complex.add_re, Complex.div_ofNat_re, Complex.mul_re]
    have him : μ.im = √7 / 2 := by simp [μ, Complex.add_im, Complex.div_ofNat_im, Complex.mul_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; nlinarith)
  simpa [show (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 from rfl] using
    not_isDiscreteLyapunovStable_delayStateMap_of_charpoly_root_norm_gt_one
      (τ := 1) (xstar := 0) (by simp [unstableTwoStepDelay]) hF ⟨μ, hμ_root, hμ_gt⟩

/-- Planar quarter-turn rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `Fin 2 → ℝ`. -/
def quarterTurnMap (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then -x 1 else x 0

/-- Definitional characterization of `Dynamics.quarterTurnMap`. -/
theorem quarterTurnMap_def (x : Fin 2 → ℝ) :
    quarterTurnMap x = fun i ↦ if i = 0 then -x 1 else x 0 := rfl

/-- Coordinate evaluation formula for `Dynamics.quarterTurnMap`. -/
@[simp, grind =]
theorem quarterTurnMap_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    quarterTurnMap x i = if i = 0 then -x 1 else x 0 := rfl

/-- **Sharpness of `1 < ‖μ‖`**: `quarterTurnMap` fixes `0` and its linearization has eigenvalue
`Complex.I` of modulus `1`, yet `0` is discrete-time Lyapunov stable under `quarterTurnMap`. -/
theorem isDiscreteLyapunovStable_quarterTurnMap_sharp :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
    quarterTurnMap 0 = 0 ∧ HasFDerivAt quarterTurnMap (Matrix.mulVecLin J).toContinuousLinearMap 0 ∧
      J.map (algebraMap ℝ ℂ) *ᵥ ![1, -Complex.I] = Complex.I • ![1, -Complex.I] ∧
      ‖Complex.I‖ = 1 ∧ IsDiscreteLyapunovStable quarterTurnMap 0 := by
  intro J
  have hnorm_step : ∀ x : Fin 2 → ℝ, ‖quarterTurnMap x‖ = ‖x‖ := fun x ↦ by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun i ↦ ?_))
      ((pi_norm_le_iff_of_nonneg (norm_nonneg (quarterTurnMap x))).mpr (fun i ↦ ?_))
    · fin_cases i
      · simpa [quarterTurnMap_apply, Real.norm_eq_abs, abs_neg] using norm_le_pi_norm x 1
      · simpa [quarterTurnMap_apply, Real.norm_eq_abs] using norm_le_pi_norm x 0
    · fin_cases i
      · simpa [quarterTurnMap_apply, Real.norm_eq_abs] using norm_le_pi_norm (quarterTurnMap x) 1
      · simpa [quarterTurnMap_apply, Real.norm_eq_abs, abs_neg] using
          norm_le_pi_norm (quarterTurnMap x) 0
  have hnorm_iter : ∀ (x : Fin 2 → ℝ) (n : ℕ), ‖quarterTurnMap^[n] x‖ = ‖x‖ := fun x n ↦ by
    induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', hnorm_step, ih]
  have hf : HasFDerivAt quarterTurnMap (Matrix.mulVecLin J).toContinuousLinearMap 0 := by
    rw [show quarterTurnMap = (Matrix.mulVecLin J).toContinuousLinearMap by
      ext x i; fin_cases i <;> simp [J, quarterTurnMap_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]]
    exact (Matrix.mulVecLin J).toContinuousLinearMap.hasFDerivAt
  refine ⟨by ext i; fin_cases i <;> simp [quarterTurnMap_apply], hf,
    by ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    Complex.norm_I, ?_⟩
  rw [isDiscreteLyapunovStable_iff_norm]
  exact fun ε hε ↦ ⟨ε, hε, fun x hx n ↦ by simpa [sub_zero, hnorm_iter x n] using hx⟩

end Witnesses

end Dynamics

namespace Matrix

/-- **Sharpness of Clark's criterion `∑ i, |c i| < 1`**: for `c = ![-1, 0]`, `∑ i, |c i| = 1`
and `(delayRowCompanionMatrix c)` has unit-circle roots `±i`, so it is not Schur stable. -/
theorem not_isSchurStable_delayRowCompanionMatrix_unitCircle :
    let c : Fin 2 → ℝ := ![-1, 0]
    (∑ i : Fin 2, |c i| = 1) ∧ ¬ (delayRowCompanionMatrix c).IsSchurStable := by
  intro c
  refine ⟨by rw [Fin.sum_univ_two]; norm_num [c], ?_⟩
  rw [isSchurStable_iff_charpoly_hasRootsInUnitDisk, Polynomial.hasRootsInUnitDisk_iff]
  intro h
  have hlt := h Complex.I (by rw [delayRowCompanionMatrix_charpoly, Fin.sum_univ_two]; simp [c,
    Complex.I_sq])
  rw [Complex.norm_I] at hlt; exact lt_irrefl 1 hlt

end Matrix
