/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Column-Scaled Vandermonde Matrices, Observability, and Luenberger Observers

This module develops the finite-dimensional linear-systems theory linking Vandermonde nondegeneracy,
canonical Kalman algebraic observability (`Matrix.IsObservable`, `Matrix.observabilityMatrix` from
`PaperLib.LinearAlgebra.KalmanObservability.Decomposition`) and continuous-time trajectory
observability, Hurwitz spectral stability with exponential decay, and Luenberger state-observer
convergence under Lyapunov dissipation:

1. **Column-scaled Vandermonde matrices** over commutative rings and integral domains:
   `Matrix.scaledVandermonde`, its factorization as `(Matrix.vandermonde lam)ᵀ * Matrix.diagonal c`,
   its exact determinant formula `Matrix.det_scaledVandermonde`, nonvanishing determinant and
   column-selection criteria (`Matrix.det_scaledVandermonde_ne_zero`,
   `Matrix.det_scaledVandermonde_neg_ne_zero`,
   `Matrix.exists_det_columnSelected_scaledVandermonde_ne_zero`,
   `Matrix.exists_linearIndependent_of_scaledVandermonde`).
2. **Observability bridge and trajectory observability** over commutative rings and `ℝ`:
   the finite-horizon elementwise characterization of canonical `Matrix.IsObservable`
   (`Matrix.isObservable_iff_forall_fin`), continuous-time trajectory observability
   (`Matrix.IsTrajectoryObservable`), and the implication from algebraic observability to
   trajectory observability (`Matrix.IsObservable.isTrajectoryObservable`).
3. **Hurwitz stability and exponential decay** over `ℝ`:
   `Matrix.IsHurwitzStable`, its equivalence with complex eigenvector eigenvalues
   (`Matrix.isHurwitzStable_iff_forall_eigenvector`), exponential norm decay for solutions of
   `e' = M *ᵥ e` obtained via `ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero`
   (`Matrix.IsHurwitzStable.exists_exp_decay`), and asymptotic decay to `0`
   (`Matrix.IsHurwitzStable.tendsto_atTop_zero`).
4. **Controlled linear trajectories, Luenberger observers, and Barbashin–Krasovskii dissipation**:
   `Matrix.IsControlledLinearTrajectory`, `Matrix.IsLuenbergerObserverTrajectory`, classical and
   Carathéodory integral error ODE derivations
   (`Matrix.hasDerivAt_sub_of_isLuenbergerObserverTrajectory`,
   `Matrix.hasDerivAt_sub_of_integral_luenbergerObserver`), Lyapunov quadratic energy
   differentiation and monotone nonincrease
   (`Matrix.hasDerivAt_half_dotProduct_mulVec`,
   `Matrix.antitone_half_dotProduct_mulVec_of_dissipation`), zero-dissipation invariance
   (`Matrix.zeroDissipationSet`, `Matrix.eq_zero_of_mem_zeroDissipationSet_of_isObservable`),
   the Lyapunov-dissipation-plus-observability Hurwitz criterion
   (`Matrix.isHurwitzStable_sub_mul_of_dissipation_of_isObservable`), and exponential observer
   convergence for both classical and integral trajectories
   (`Matrix.exists_exp_decay_luenbergerObserver_of_dissipation`,
   `Matrix.tendsto_sub_luenbergerObserver_atTop_zero`,
   `Matrix.exists_exp_decay_integral_luenbergerObserver_of_dissipation`,
   `Matrix.tendsto_sub_integral_luenbergerObserver_atTop_zero`).
5. **Nontrivial `2 × 2` harmonic-oscillator witnesses**:
   explicit observable/Hurwitz and unobservable/non-Hurwitz witnesses on `Fin 2`.

## Main declarations

* `Matrix.scaledVandermonde`, `Matrix.scaledVandermonde_def`, `Matrix.scaledVandermonde_apply`,
  `Matrix.scaledVandermonde_eq_transpose_vandermonde_mul_diagonal`, `Matrix.det_scaledVandermonde`,
  `Matrix.det_scaledVandermonde_ne_zero`, `Matrix.det_scaledVandermonde_neg_ne_zero`,
  `Matrix.eq_zero_of_scaledVandermonde_mulVec_eq_zero`,
  `Matrix.exists_det_columnSelected_scaledVandermonde_ne_zero`,
  `Matrix.exists_linearIndependent_of_scaledVandermonde`.
* `Matrix.isObservable_iff_forall_fin`, `Matrix.IsTrajectoryObservable`,
  `Matrix.isTrajectoryObservable_def`, `Matrix.isTrajectoryObservable_iff`,
  `Matrix.IsObservable.isTrajectoryObservable`.
* `Matrix.IsHurwitzStable`, `Matrix.isHurwitzStable_def`, `Matrix.isHurwitzStable_iff`,
  `Matrix.isHurwitzStable_iff_forall_eigenvector`, `Matrix.IsHurwitzStable.exists_exp_decay`,
  `Matrix.IsHurwitzStable.tendsto_atTop_zero`.
* `Matrix.IsControlledLinearTrajectory`, `Matrix.isControlledLinearTrajectory_def`,
  `Matrix.isControlledLinearTrajectory_iff`, `Matrix.IsLuenbergerObserverTrajectory`,
  `Matrix.isLuenbergerObserverTrajectory_def`, `Matrix.isLuenbergerObserverTrajectory_iff`,
  `Matrix.hasDerivAt_sub_of_isLuenbergerObserverTrajectory`,
  `Matrix.hasDerivAt_sub_of_integral_luenbergerObserver`, `Matrix.zeroDissipationSet`,
  `Matrix.zeroDissipationSet_def`, `Matrix.mem_zeroDissipationSet_iff`,
  `Matrix.hasDerivAt_half_dotProduct_mulVec`,
  `Matrix.antitone_half_dotProduct_mulVec_of_dissipation`,
  `Matrix.eq_zero_of_mem_zeroDissipationSet_of_isObservable`,
  `Matrix.isHurwitzStable_sub_mul_of_dissipation_of_isObservable`,
  `Matrix.exists_exp_decay_luenbergerObserver_of_dissipation`,
  `Matrix.tendsto_sub_luenbergerObserver_atTop_zero`,
  `Matrix.exists_exp_decay_integral_luenbergerObserver_of_dissipation`,
  `Matrix.tendsto_sub_integral_luenbergerObserver_atTop_zero`.
* `Matrix.harmonicOscillatorMatrix`, `Matrix.firstCoordOutputMatrix`,
  `Matrix.firstCoordObserverGain`, `Matrix.isObservable_harmonicOscillator`,
  `Matrix.isHurwitzStable_dampedHarmonicOscillator`,
  `Matrix.not_isObservable_harmonicOscillator_zero`,
  `Matrix.not_isHurwitzStable_harmonicOscillator`,
  `Matrix.exists_fin_two_observable_hurwitz_and_unobservable_witnesses`.

## References

* Alexander Zuyev, Julia Kalosha, *Observer Design for a Flexible Structure with Distributed and
  Point Sensors*, arXiv:2112.08737 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Polynomial
open scoped Matrix Topology

namespace Matrix

/-! ### Column-Scaled Vandermonde Matrices -/

section ScaledVandermonde

variable {R : Type*} [CommRing R]

/-- The **column-scaled Vandermonde matrix** associated to column weights `c : Fin N → R` and
distinctness nodes `lam : Fin N → R`, whose `(i, j)`-entry is `c j * lam j ^ (i : ℕ)`. -/
def scaledVandermonde {N : ℕ} (c lam : Fin N → R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ c j * lam j ^ (i : ℕ)

/-- Definitional unfolding of `Matrix.scaledVandermonde`. -/
theorem scaledVandermonde_def {N : ℕ} (c lam : Fin N → R) :
    scaledVandermonde c lam = Matrix.of fun i j : Fin N ↦ c j * lam j ^ (i : ℕ) := by rfl

/-- Entrywise evaluation of `Matrix.scaledVandermonde`. -/
@[simp, grind =]
theorem scaledVandermonde_apply {N : ℕ} (c lam : Fin N → R) (i j : Fin N) :
    scaledVandermonde c lam i j = c j * lam j ^ (i : ℕ) := by rfl

/-- Factorization of `Matrix.scaledVandermonde c lam` as the transposed Vandermonde matrix
`(Matrix.vandermonde lam)ᵀ` right-multiplied by `Matrix.diagonal c`. -/
theorem scaledVandermonde_eq_transpose_vandermonde_mul_diagonal {N : ℕ} (c lam : Fin N → R) :
    scaledVandermonde c lam = (Matrix.vandermonde lam)ᵀ * Matrix.diagonal c := by
  ext i j
  simp [Matrix.mul_diagonal, mul_comm]

/-- **Determinant formula for column-scaled Vandermonde matrices.** Over any commutative ring `R`,
`(scaledVandermonde c lam).det` factors as `(∏ j, c j) * ∏ j, ∏ i ∈ Finset.Ioi j, (lam i - lam j)`.
-/
theorem det_scaledVandermonde {N : ℕ} (c lam : Fin N → R) :
    (scaledVandermonde c lam).det =
      (∏ j : Fin N, c j) * ∏ j : Fin N, ∏ i ∈ Finset.Ioi j, (lam i - lam j) := by
  rw [scaledVandermonde_eq_transpose_vandermonde_mul_diagonal, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal, Matrix.det_vandermonde, mul_comm]

/-- **Nondegeneracy of column-scaled Vandermonde matrices.** Over an integral domain `R`, if `lam`
is injective and every column weight `c j` is nonzero, then `(scaledVandermonde c lam).det ≠ 0`. -/
theorem det_scaledVandermonde_ne_zero [IsDomain R] {N : ℕ} {c lam : Fin N → R}
    (hlam : Function.Injective lam) (hc : ∀ j, c j ≠ 0) :
    (scaledVandermonde c lam).det ≠ 0 := by
  rw [scaledVandermonde_eq_transpose_vandermonde_mul_diagonal, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2 hlam)
    (Finset.prod_ne_zero_iff.2 fun j _ ↦ hc j)

/-- Sign-negated specialization of `Matrix.det_scaledVandermonde_ne_zero`: replacing `lam` by
`-lam` preserves nonvanishing of the column-scaled Vandermonde determinant over an integral domain.
-/
theorem det_scaledVandermonde_neg_ne_zero [IsDomain R] {N : ℕ} {c lam : Fin N → R}
    (hlam : Function.Injective lam) (hc : ∀ j, c j ≠ 0) :
    (scaledVandermonde c (-lam)).det ≠ 0 :=
  det_scaledVandermonde_ne_zero (neg_injective.comp hlam) hc

/-- Over an integral domain `R`, a column-scaled Vandermonde matrix with injective nodes `lam` and
nowhere-vanishing weights `c` has trivial right kernel `mulVec`. -/
theorem eq_zero_of_scaledVandermonde_mulVec_eq_zero [IsDomain R] {N : ℕ} {c lam v : Fin N → R}
    (hlam : Function.Injective lam) (hc : ∀ j, c j ≠ 0)
    (hv : (scaledVandermonde c lam) *ᵥ v = 0) : v = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (det_scaledVandermonde_ne_zero hlam hc) hv

/-- **Column-selected scaled Vandermonde nondegeneracy.** Given a family of weight rows
`c : κ → Fin N → R` over an integral domain `R` such that each mode `j : Fin N` is sensed by at
least one channel `s : κ` (`c s j ≠ 0`) and the nodes `lam : Fin N → R` are injective, there exists
a channel selection `sel : Fin N → κ` making `scaledVandermonde (fun j ↦ c (sel j) j) lam`
nonsingular (with nonzero determinant). -/
theorem exists_det_columnSelected_scaledVandermonde_ne_zero [IsDomain R] {N : ℕ} {κ : Type*}
    {c : κ → Fin N → R} {lam : Fin N → R} (hlam : Function.Injective lam)
    (hc : ∀ j, ∃ s : κ, c s j ≠ 0) :
    ∃ sel : Fin N → κ, (scaledVandermonde (fun j ↦ c (sel j) j) lam).det ≠ 0 := by
  classical
  choose sel hsel using hc
  exact ⟨sel, det_scaledVandermonde_ne_zero hlam hsel⟩

/-- Column-selection linear independence corollary: under the hypotheses of
`Matrix.exists_det_columnSelected_scaledVandermonde_ne_zero`, there exists a selection
`sel : Fin N → κ` whose selected scaled Vandermonde matrix has `R`-linearly independent columns. -/
theorem exists_linearIndependent_of_scaledVandermonde [IsDomain R] {N : ℕ} {κ : Type*}
    {c : κ → Fin N → R} {lam : Fin N → R} (hlam : Function.Injective lam)
    (hc : ∀ j, ∃ s : κ, c s j ≠ 0) :
    ∃ sel : Fin N → κ, LinearIndependent R (scaledVandermonde (fun j ↦ c (sel j) j) lam).col := by
  obtain ⟨sel, hdet⟩ := exists_det_columnSelected_scaledVandermonde_ne_zero hlam hc
  exact ⟨sel, Matrix.linearIndependent_cols_of_det_ne_zero hdet⟩

end ScaledVandermonde

/-! ### Observability Bridge and Continuous-Time Trajectory Observability -/

section ObservabilityBridge

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Finite-horizon elementwise characterization of canonical Kalman observability.**
A matrix pair `(A, C)` is observable (`Matrix.IsObservable A C`) if and only if the only state
vector `v : ι → R` annihilated by `C * A ^ k` for all `k : Fin (Fintype.card ι)` is `v = 0`. -/
theorem isObservable_iff_forall_fin {A : Matrix ι ι R} {C : Matrix κ ι R} :
    IsObservable A C ↔
      ∀ v : ι → R, (∀ k : Fin (Fintype.card ι), (C * A ^ (k : ℕ)) *ᵥ v = 0) → v = 0 := by
  rw [isObservable_iff_unobservableSubmoduleUpTo_card, Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ h v (mem_unobservableSubmoduleUpTo_iff.2 fun k hk ↦ hv ⟨k, hk⟩),
    fun h v hv ↦ h v fun k ↦ mem_unobservableSubmoduleUpTo_iff.1 hv k.val k.isLt⟩

end ObservabilityBridge

section TrajectoryObservability

variable {ι κ : Type*} [Fintype ι]

/-- A real linear matrix system `(A, C)` is **trajectory observable** if every global solution
`x : ℝ → ι → ℝ` of `x'(t) = A *ᵥ x(t)` with identically zero output `C *ᵥ x(t) = 0` vanishes
identically on `ℝ`. -/
def IsTrajectoryObservable (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) : Prop :=
  ∀ x : ℝ → ι → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → (∀ t, C *ᵥ x t = 0) → ∀ t, x t = 0

/-- Definitional unfolding of `Matrix.IsTrajectoryObservable`. -/
theorem isTrajectoryObservable_def (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) :
    IsTrajectoryObservable A C =
      (∀ x : ℝ → ι → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → (∀ t, C *ᵥ x t = 0) →
        ∀ t, x t = 0) := by rfl

/-- Characterization of `Matrix.IsTrajectoryObservable`. -/
@[grind =]
theorem isTrajectoryObservable_iff {A : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} :
    IsTrajectoryObservable A C ↔
      ∀ x : ℝ → ι → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → (∀ t, C *ᵥ x t = 0) →
        ∀ t, x t = 0 := by rfl

private theorem hasDerivAt_mulVec_coord {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) (i : m) :
    HasDerivAt (fun s ↦ (M *ᵥ x s) i) ((M *ᵥ x') i) t := by
  have hcoord : ∀ j, HasDerivAt (fun s ↦ x s j) (x' j) t := hasDerivAt_pi.1 hx
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (M i j)

/-- **Kalman observability implies trajectory observability.** Repeatedly differentiating the zero
output `t ↦ C *ᵥ x t = 0` along a solution of `x'(t) = A *ᵥ x(t)` gives `(C * A ^ k) *ᵥ x t = 0`
for all `k : ℕ`, forcing `x t = 0` everywhere. -/
theorem IsObservable.isTrajectoryObservable [DecidableEq ι] {A : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} (hobs : IsObservable A C) : IsTrajectoryObservable A C := by
  intro x hx hCx t
  have hpow : ∀ k : ℕ, ∀ s : ℝ, (C * A ^ k) *ᵥ x s = 0 := by
    intro k
    induction k with
    | zero =>
      intro s
      simpa [Matrix.mul_one] using hCx s
    | succ k ih =>
      intro s
      ext r
      have hconst : (fun τ ↦ ((C * A ^ k) *ᵥ x τ) r) = fun _ ↦ (0 : ℝ) :=
        funext fun τ ↦ congrFun (ih τ) r
      have hderiv := hasDerivAt_mulVec_coord (C * A ^ k) (hx s) r
      rw [hconst] at hderiv
      have hzero : ((C * A ^ k) *ᵥ (A *ᵥ x s)) r = 0 :=
        hderiv.unique (hasDerivAt_const s (0 : ℝ))
      simpa [pow_succ, Matrix.mul_assoc, Matrix.mulVec_mulVec] using hzero
  exact isObservable_iff_forall_eq_zero.1 hobs (x t) fun k ↦ hpow k t

end TrajectoryObservability

/-! ### Hurwitz Stability and Exponential Decay via `TauCeti` -/

section HurwitzStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M : Matrix ι ι ℝ` is **Hurwitz stable** if every complex root of its
characteristic polynomial has strictly negative real part. -/
def IsHurwitzStable (M : Matrix ι ι ℝ) : Prop :=
  ∀ z : ℂ, aeval z M.charpoly = 0 → z.re < 0

/-- Definitional unfolding of `Matrix.IsHurwitzStable`. -/
theorem isHurwitzStable_def (M : Matrix ι ι ℝ) :
    IsHurwitzStable M = (∀ z : ℂ, aeval z M.charpoly = 0 → z.re < 0) := by rfl

/-- Characterization of `Matrix.IsHurwitzStable`. -/
@[grind =]
theorem isHurwitzStable_iff {M : Matrix ι ι ℝ} :
    IsHurwitzStable M ↔ ∀ z : ℂ, aeval z M.charpoly = 0 → z.re < 0 := by rfl

/-- **Eigenvector characterization of Hurwitz stability.** A real square matrix `M` is Hurwitz
stable if and only if every complex eigenpair `(z, v)` with `v ≠ 0` and
`(M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v` satisfies `z.re < 0`. -/
theorem isHurwitzStable_iff_forall_eigenvector (M : Matrix ι ι ℝ) :
    IsHurwitzStable M ↔
      ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v → z.re < 0 := by
  have hroot_iff (z : ℂ) :
      aeval z M.charpoly = 0 ↔
        ∃ v : ι → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    have haeval : aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
    simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]
  constructor
  · intro hM z v hv hmv
    exact hM z ((hroot_iff z).2 ⟨v, hv, hmv⟩)
  · intro heig z hz
    obtain ⟨v, hv, hmv⟩ := (hroot_iff z).1 hz
    exact heig z v hv hmv

private lemma mulVecLin_toContinuousLinearMap_aeval (M : Matrix ι ι ℝ) (p : ℝ[X]) :
    aeval (LinearMap.toContinuousLinearMap M.mulVecLin) p =
      LinearMap.toContinuousLinearMap (aeval M p).mulVecLin := by
  let φ : Matrix ι ι ℝ →ₐ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    (Module.End.toContinuousLinearMap (ι → ℝ)).toAlgHom.comp Matrix.toLinAlgEquiv'.toAlgHom
  have hφ : ∀ N : Matrix ι ι ℝ, φ N = LinearMap.toContinuousLinearMap N.mulVecLin := fun _ ↦ rfl
  rw [← hφ M, ← hφ (aeval M p), Polynomial.aeval_algHom_apply]

/-- **Exponential decay for Hurwitz-stable linear matrix ODEs.** If `M : Matrix ι ι ℝ` is Hurwitz
stable, then there exist uniform constants `K > 0` and `α > 0` such that every global solution
`e : ℝ → ι → ℝ` of `e'(t) = M *ᵥ e(t)` satisfies `‖e t‖ ≤ K * Real.exp (-α * t) * ‖e 0‖` for all
`t ≥ 0`. -/
theorem IsHurwitzStable.exists_exp_decay {M : Matrix ι ι ℝ} (hM : IsHurwitzStable M) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ e : ℝ → ι → ℝ,
      (∀ s, HasDerivAt e (M *ᵥ e s) s) → ‖e t‖ ≤ K * Real.exp (-α * t) * ‖e 0‖ := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  have hchar : aeval L M.charpoly = 0 := by
    rw [mulVecLin_toContinuousLinearMap_aeval, Matrix.aeval_self_charpoly,
      Matrix.mulVecLin_zero, map_zero]
  obtain ⟨K, α, hK, hα, hbound⟩ := L.exists_norm_exp_smul_le_of_aeval_eq_zero hchar hM
  refine ⟨K, α, hK, hα, fun t ht e he ↦ ?_⟩
  have he_eq : e t = NormedSpace.exp (t • L) (e 0) := by
    have hsol := TauCeti.eq_dysonSeriesLeft_apply (M := fun _ ↦ L) continuous_const he t
    rwa [TauCeti.dysonSeriesLeft_const] at hsol
  rw [he_eq]
  calc
    ‖NormedSpace.exp (t • L) (e 0)‖ ≤ ‖NormedSpace.exp (t • L)‖ * ‖e 0‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (K * Real.exp (-α * t)) * ‖e 0‖ :=
      mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

/-- Every global solution of `e'(t) = M *ᵥ e(t)` for a Hurwitz-stable real matrix `M` converges to
`0` as `t → +∞`. -/
theorem IsHurwitzStable.tendsto_atTop_zero {M : Matrix ι ι ℝ} (hM : IsHurwitzStable M)
    {e : ℝ → ι → ℝ} (he : ∀ s, HasDerivAt e (M *ᵥ e s) s) :
    Tendsto e atTop (𝓝 0) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hM.exists_exp_decay
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖e 0‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdecay t ht e he
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖e 0‖

end HurwitzStability

/-! ### Controlled Linear Systems, Luenberger Observers, and Lyapunov-Dissipation Convergence -/

section LuenbergerObserverDefs

variable {ι κ m : Type*} [Fintype ι]

/-- A curve `z : ℝ → ι → ℝ` is a **controlled linear trajectory** of `(A, B)` under input
`u : ℝ → m → ℝ` if `HasDerivAt z (A *ᵥ z t + B *ᵥ u t) t` holds for all `t : ℝ`. -/
def IsControlledLinearTrajectory [Fintype m] (A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (u : ℝ → m → ℝ) (z : ℝ → ι → ℝ) : Prop :=
  ∀ t, HasDerivAt z (A *ᵥ z t + B *ᵥ u t) t

/-- Definitional unfolding of `Matrix.IsControlledLinearTrajectory`. -/
theorem isControlledLinearTrajectory_def [Fintype m] (A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (u : ℝ → m → ℝ) (z : ℝ → ι → ℝ) :
    IsControlledLinearTrajectory A B u z =
      (∀ t, HasDerivAt z (A *ᵥ z t + B *ᵥ u t) t) := by rfl

/-- Characterization of `Matrix.IsControlledLinearTrajectory`. -/
@[grind =]
theorem isControlledLinearTrajectory_iff [Fintype m] {A : Matrix ι ι ℝ} {B : Matrix ι m ℝ}
    {u : ℝ → m → ℝ} {z : ℝ → ι → ℝ} :
    IsControlledLinearTrajectory A B u z ↔
      ∀ t, HasDerivAt z (A *ᵥ z t + B *ᵥ u t) t := by rfl

/-- A curve `zBar : ℝ → ι → ℝ` is a **Luenberger observer trajectory** for `(A, B, C)` with observer
gain `L`, input `u`, and measured output `y` if
`HasDerivAt zBar (A *ᵥ zBar t + B *ᵥ u t + L *ᵥ (y t - C *ᵥ zBar t)) t` holds for all `t : ℝ`. -/
def IsLuenbergerObserverTrajectory [Fintype κ] [Fintype m] (A : Matrix ι ι ℝ) (B : Matrix ι m ℝ)
    (C : Matrix κ ι ℝ) (L : Matrix ι κ ℝ) (u : ℝ → m → ℝ) (y : ℝ → κ → ℝ)
    (zBar : ℝ → ι → ℝ) : Prop :=
  ∀ t, HasDerivAt zBar (A *ᵥ zBar t + B *ᵥ u t + L *ᵥ (y t - C *ᵥ zBar t)) t

/-- Definitional unfolding of `Matrix.IsLuenbergerObserverTrajectory`. -/
theorem isLuenbergerObserverTrajectory_def [Fintype κ] [Fintype m] (A : Matrix ι ι ℝ)
    (B : Matrix ι m ℝ) (C : Matrix κ ι ℝ) (L : Matrix ι κ ℝ) (u : ℝ → m → ℝ) (y : ℝ → κ → ℝ)
    (zBar : ℝ → ι → ℝ) :
    IsLuenbergerObserverTrajectory A B C L u y zBar =
      (∀ t, HasDerivAt zBar (A *ᵥ zBar t + B *ᵥ u t + L *ᵥ (y t - C *ᵥ zBar t)) t) := by rfl

/-- Characterization of `Matrix.IsLuenbergerObserverTrajectory`. -/
@[grind =]
theorem isLuenbergerObserverTrajectory_iff [Fintype κ] [Fintype m] {A : Matrix ι ι ℝ}
    {B : Matrix ι m ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ} {u : ℝ → m → ℝ} {y : ℝ → κ → ℝ}
    {zBar : ℝ → ι → ℝ} :
    IsLuenbergerObserverTrajectory A B C L u y zBar ↔
      ∀ t, HasDerivAt zBar (A *ᵥ zBar t + B *ᵥ u t + L *ᵥ (y t - C *ᵥ zBar t)) t := by rfl

/-- **Luenberger estimation error ODE.** When a controlled trajectory `z` and a Luenberger observer
trajectory `zBar` share the same control input `u` and the observer receives the exact output
`y t = C *ᵥ z t`, the estimation error `e := z - zBar` satisfies the autonomous homogeneous system
`e'(t) = (A - L * C) *ᵥ e(t)`. -/
theorem hasDerivAt_sub_of_isLuenbergerObserverTrajectory [Fintype κ] [Fintype m]
    {A : Matrix ι ι ℝ} {B : Matrix ι m ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ}
    {u : ℝ → m → ℝ} {y : ℝ → κ → ℝ} {z zBar : ℝ → ι → ℝ}
    (hz : IsControlledLinearTrajectory A B u z)
    (hzBar : IsLuenbergerObserverTrajectory A B C L u y zBar)
    (hy : ∀ t, y t = C *ᵥ z t) (t : ℝ) :
    HasDerivAt (fun s ↦ z s - zBar s) ((A - L * C) *ᵥ (z t - zBar t)) t := by
  refine ((hz t).sub (hzBar t)).congr_deriv ?_
  rw [hy t, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  abel

/-- **Carathéodory / integral Luenberger estimation error ODE.** If continuous curves
`z, zBar : ℝ → ι → ℝ` satisfy the integral equations
`z t - z 0 = ∫ s in 0..t, (A *ᵥ z s + B *ᵥ u s)` and
`zBar t - zBar 0 = ∫ s in 0..t, (A *ᵥ zBar s + B *ᵥ u s + L *ᵥ (C *ᵥ z s - C *ᵥ zBar s))`
with `s ↦ B *ᵥ u s` interval-integrable on every `0..t`, then the forcing term `B *ᵥ u` cancels
inside the integral and `e := z - zBar` is classically differentiable everywhere on `ℝ` with
`HasDerivAt e ((A - L * C) *ᵥ e t) t`. -/
theorem hasDerivAt_sub_of_integral_luenbergerObserver [Fintype κ] [Fintype m]
    {A : Matrix ι ι ℝ} {B : Matrix ι m ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ}
    {u : ℝ → m → ℝ} {z zBar : ℝ → ι → ℝ} (hz_cont : Continuous z) (hzBar_cont : Continuous zBar)
    (hu_int : ∀ t : ℝ, IntervalIntegrable (fun s ↦ B *ᵥ u s) volume 0 t)
    (hz : ∀ t : ℝ, z t - z 0 = ∫ s in (0 : ℝ)..t, (A *ᵥ z s + B *ᵥ u s))
    (hzBar : ∀ t : ℝ, zBar t - zBar 0 =
      ∫ s in (0 : ℝ)..t, (A *ᵥ zBar s + B *ᵥ u s + L *ᵥ (C *ᵥ z s - C *ᵥ zBar s)))
    (t : ℝ) :
    HasDerivAt (fun s ↦ z s - zBar s) ((A - L * C) *ᵥ (z t - zBar t)) t := by
  have hAz_cont : Continuous fun s ↦ A *ᵥ z s :=
    (LinearMap.toContinuousLinearMap A.mulVecLin).continuous.comp hz_cont
  have hAzBar_cont : Continuous fun s ↦ A *ᵥ zBar s :=
    (LinearMap.toContinuousLinearMap A.mulVecLin).continuous.comp hzBar_cont
  have hLC_cont : Continuous fun s ↦ L *ᵥ (C *ᵥ z s - C *ᵥ zBar s) :=
    (LinearMap.toContinuousLinearMap L.mulVecLin).continuous.comp
      (((LinearMap.toContinuousLinearMap C.mulVecLin).continuous.comp hz_cont).sub
        ((LinearMap.toContinuousLinearMap C.mulVecLin).continuous.comp hzBar_cont))
  let g : ℝ → ι → ℝ := fun s ↦ (A - L * C) *ᵥ (z s - zBar s)
  have hg_cont : Continuous g :=
    (LinearMap.toContinuousLinearMap (A - L * C).mulVecLin).continuous.comp
      (hz_cont.sub hzBar_cont)
  have he_eq : (fun s ↦ z s - zBar s) = fun s ↦ (z 0 - zBar 0) + ∫ τ in (0 : ℝ)..s, g τ := by
    funext s
    have h1 : IntervalIntegrable (fun τ ↦ A *ᵥ z τ + B *ᵥ u τ) volume 0 s :=
      (hAz_cont.intervalIntegrable 0 s).add (hu_int s)
    have h2 : IntervalIntegrable
        (fun τ ↦ A *ᵥ zBar τ + B *ᵥ u τ + L *ᵥ (C *ᵥ z τ - C *ᵥ zBar τ)) volume 0 s :=
      ((hAzBar_cont.intervalIntegrable 0 s).add (hu_int s)).add (hLC_cont.intervalIntegrable 0 s)
    have hsub : (z s - zBar s) - (z 0 - zBar 0) = ∫ τ in (0 : ℝ)..s, g τ := by
      calc
        (z s - zBar s) - (z 0 - zBar 0) = (z s - z 0) - (zBar s - zBar 0) := by abel
        _ = (∫ τ in (0 : ℝ)..s, (A *ᵥ z τ + B *ᵥ u τ)) -
              ∫ τ in (0 : ℝ)..s,
                (A *ᵥ zBar τ + B *ᵥ u τ + L *ᵥ (C *ᵥ z τ - C *ᵥ zBar τ)) := by
          rw [hz s, hzBar s]
        _ = ∫ τ in (0 : ℝ)..s,
              ((A *ᵥ z τ + B *ᵥ u τ) -
                (A *ᵥ zBar τ + B *ᵥ u τ + L *ᵥ (C *ᵥ z τ - C *ᵥ zBar τ))) :=
          (intervalIntegral.integral_sub h1 h2).symm
        _ = ∫ τ in (0 : ℝ)..s, g τ := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          dsimp only [g]
          rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_sub]
          abel
    exact eq_add_of_sub_eq' hsub
  rw [he_eq]
  have hderiv := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
    hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  exact hderiv.const_add (z 0 - zBar 0)

/-- The **zero-dissipation set** `{v : ι → ℝ | C *ᵥ v = 0}` where the output dissipation of a
linear system vanishes. -/
def zeroDissipationSet (C : Matrix κ ι ℝ) : Set (ι → ℝ) :=
  {v | C *ᵥ v = 0}

/-- Definitional unfolding of `Matrix.zeroDissipationSet`. -/
theorem zeroDissipationSet_def (C : Matrix κ ι ℝ) :
    zeroDissipationSet C = {v | C *ᵥ v = 0} := by rfl

/-- Membership characterization for `Matrix.zeroDissipationSet`. -/
@[simp, grind =]
theorem mem_zeroDissipationSet_iff {C : Matrix κ ι ℝ} {v : ι → ℝ} :
    v ∈ zeroDissipationSet C ↔ C *ᵥ v = 0 := by rfl

end LuenbergerObserverDefs

section RealHermitianHelpers

private lemma transpose_eq_of_isHermitian_real {ι : Type*} {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) : Pᵀ = P := by
  ext i j
  have hij := congrFun (congrFun hP i) j
  simpa [Matrix.conjTranspose_apply] using hij

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u := by
  calc
    u ⬝ᵥ P *ᵥ v = (u ᵥ* P) ⬝ᵥ v := Matrix.dotProduct_mulVec u P v
    _ = (Pᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = (P *ᵥ u) ⬝ᵥ v := by rw [transpose_eq_of_isHermitian_real hP]
    _ = v ⬝ᵥ P *ᵥ u := dotProduct_comm _ _

end RealHermitianHelpers

section LyapunovDissipation

variable {ι κ : Type*} [Fintype ι]

/-- **Derivative of a symmetric quadratic Lyapunov energy.** If `P : Matrix ι ι ℝ` is Hermitian
(symmetric) and `e : ℝ → ι → ℝ` has derivative `e'` at `t`, then the quadratic energy
`t ↦ (1 / 2) * (e t ⬝ᵥ P *ᵥ e t)` has derivative `e t ⬝ᵥ P *ᵥ e'` at `t`. -/
theorem hasDerivAt_half_dotProduct_mulVec {P : Matrix ι ι ℝ} (hP : P.IsHermitian)
    {e : ℝ → ι → ℝ} {e' : ι → ℝ} {t : ℝ} (he : HasDerivAt e e' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (e s ⬝ᵥ P *ᵥ e s)) (e t ⬝ᵥ P *ᵥ e') t := by
  have he_i : ∀ i, HasDerivAt (fun s ↦ e s i) (e' i) t := hasDerivAt_pi.1 he
  have hPe_i : ∀ i, HasDerivAt (fun s ↦ (P *ᵥ e s) i) ((P *ᵥ e') i) t :=
    fun i ↦ hasDerivAt_mulVec_coord P he i
  have hdot : HasDerivAt (fun s ↦ e s ⬝ᵥ P *ᵥ e s) (e' ⬝ᵥ P *ᵥ e t + e t ⬝ᵥ P *ᵥ e') t := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : ι, e s i * (P *ᵥ e s) i)
        (∑ i : ι, (e' i * (P *ᵥ e t) i + e t i * (P *ᵥ e') i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (he_i i).mul (hPe_i i)
    simpa only [dotProduct, Finset.sum_add_distrib] using hsum
  refine (hdot.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [dotProduct_mulVec_symm hP e' (e t)]
  ring

/-- **Monotone nonincrease of the quadratic Lyapunov energy under output dissipation.** If `P` is
symmetric and `v ⬝ᵥ P *ᵥ M *ᵥ v ≤ - ∑ s, γ s * ((C *ᵥ v) s) ^ 2` with `γ s ≥ 0`, then along every
global solution `e` of `e' = M *ᵥ e`, the energy `t ↦ (1 / 2) * (e t ⬝ᵥ P *ᵥ e t)` is antitone on
`ℝ`. -/
theorem antitone_half_dotProduct_mulVec_of_dissipation [Fintype κ] {M P : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {γ : κ → ℝ} (hP : P.IsHermitian) (hγ : ∀ s, 0 ≤ γ s)
    (hdiss : ∀ v : ι → ℝ, v ⬝ᵥ P *ᵥ (M *ᵥ v) ≤ -∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2)
    {e : ℝ → ι → ℝ} (he : ∀ t, HasDerivAt e (M *ᵥ e t) t) :
    Antitone (fun t ↦ (1 / 2 : ℝ) * (e t ⬝ᵥ P *ᵥ e t)) := by
  refine antitone_of_hasDerivAt_nonpos
    (f' := fun t ↦ e t ⬝ᵥ P *ᵥ (M *ᵥ e t))
    (fun t ↦ hasDerivAt_half_dotProduct_mulVec hP (he t)) ?_
  intro t
  have hsum : 0 ≤ ∑ s : κ, γ s * ((C *ᵥ e t) s) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hγ s) (sq_nonneg _)
  exact (hdiss (e t)).trans (neg_nonpos.2 hsum)

private lemma real_imag_eigen_split {M : Matrix ι ι ℝ} {z : ℂ} {w : ι → ℂ}
    (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    M *ᵥ (fun i ↦ (w i).re) = z.re • (fun i ↦ (w i).re) - z.im • (fun i ↦ (w i).im) ∧
      M *ᵥ (fun i ↦ (w i).im) = z.im • (fun i ↦ (w i).re) + z.re • (fun i ↦ (w i).im) := by
  constructor <;> ext i
  · have hre := congrArg Complex.re (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.sub_apply] at hre ⊢
    exact hre
  · have him := congrArg Complex.im (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢
    linarith

end LyapunovDissipation

section LuenbergerObserverConvergence

variable {ι κ m : Type*} [Fintype ι] [DecidableEq ι]

/-- **Barbashin–Krasovskii zero-dissipation invariance.** If `(A, C)` is observable
(`Matrix.IsObservable A C`), then the only global trajectory of the error system
`e'(t) = (A - L * C) *ᵥ e(t)` that remains inside the zero-dissipation set `zeroDissipationSet C`
for all `t : ℝ` is the identically zero trajectory. -/
theorem eq_zero_of_mem_zeroDissipationSet_of_isObservable [Fintype κ]
    {A : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ} (hobs : IsObservable A C)
    {e : ℝ → ι → ℝ} (he : ∀ t, HasDerivAt e ((A - L * C) *ᵥ e t) t)
    (hzero : ∀ t, e t ∈ zeroDissipationSet C) :
    ∀ t, e t = 0 := by
  have hAe : ∀ t, HasDerivAt e (A *ᵥ e t) t := by
    intro t
    refine (he t).congr_deriv ?_
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, mem_zeroDissipationSet_iff.1 (hzero t),
      Matrix.mulVec_zero, sub_zero]
  exact hobs.isTrajectoryObservable e hAe fun t ↦ mem_zeroDissipationSet_iff.1 (hzero t)

/-- **Lyapunov dissipation + observability implies Hurwitz stability.** Suppose `P` is real
symmetric positive definite (`P.PosDef`), `γ : κ → ℝ` has strictly positive weights
(`∀ s, 0 < γ s`), `(A, C)` is observable (`Matrix.IsObservable A C`), and `M = A - L * C` obeys the
output-dissipation inequality `v ⬝ᵥ P *ᵥ (M *ᵥ v) ≤ - ∑ s, γ s * ((C *ᵥ v) s) ^ 2` for every real
vector `v : ι → ℝ`. Then `A - L * C` is Hurwitz stable. -/
theorem isHurwitzStable_sub_mul_of_dissipation_of_isObservable [Fintype κ]
    {A P : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ} {γ : κ → ℝ}
    (hP : P.PosDef) (hγ : ∀ s, 0 < γ s) (hobs : IsObservable A C)
    (hdiss : ∀ v : ι → ℝ, v ⬝ᵥ P *ᵥ ((A - L * C) *ᵥ v) ≤ -∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2) :
    IsHurwitzStable (A - L * C) := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z w hw hMw
  set u : ι → ℝ := fun i ↦ (w i).re
  set v : ι → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hw
    ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hsplit : (A - L * C) *ᵥ u = z.re • u - z.im • v ∧
      (A - L * C) *ᵥ v = z.im • u + z.re • v := real_imag_eigen_split hMw
  have hu_pos_nonneg : 0 ≤ u ⬝ᵥ P *ᵥ u := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg u
  have hv_pos_nonneg : 0 ≤ v ⬝ᵥ P *ᵥ v := by
    simpa [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg v
  have hE_pos : 0 < u ⬝ᵥ P *ᵥ u + v ⬝ᵥ P *ᵥ v := by
    rcases huv_ne with hu | hv
    · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hP.dotProduct_mulVec_pos hu)
        hv_pos_nonneg
    · exact add_pos_of_nonneg_of_pos hu_pos_nonneg
        (by simpa [star_trivial] using hP.dotProduct_mulVec_pos hv)
  have hcross : u ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u := dotProduct_mulVec_symm hP.isHermitian u v
  have hrate :
      u ⬝ᵥ P *ᵥ ((A - L * C) *ᵥ u) + v ⬝ᵥ P *ᵥ ((A - L * C) *ᵥ v) =
        z.re * (u ⬝ᵥ P *ᵥ u + v ⬝ᵥ P *ᵥ v) := by
    rw [hsplit.1, hsplit.2, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hcross]
    ring
  have hsum_u : 0 ≤ ∑ s : κ, γ s * ((C *ᵥ u) s) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hγ s).le (sq_nonneg _)
  have hsum_v : 0 ≤ ∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hγ s).le (sq_nonneg _)
  have hle_diss :
      z.re * (u ⬝ᵥ P *ᵥ u + v ⬝ᵥ P *ᵥ v) ≤
        -(∑ s : κ, γ s * ((C *ᵥ u) s) ^ 2 + ∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2) := by
    linarith [hdiss u, hdiss v, hrate]
  have hzre_le : z.re ≤ 0 := by nlinarith
  refine lt_of_le_of_ne hzre_le fun hzre0 ↦ ?_
  have hsum_eq0 :
      ∑ s : κ, γ s * ((C *ᵥ u) s) ^ 2 + ∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2 = 0 := by
    rw [hzre0, zero_mul] at hle_diss
    linarith
  have hCu : C *ᵥ u = 0 := by
    have hsu : ∑ s : κ, γ s * ((C *ᵥ u) s) ^ 2 = 0 := by linarith
    ext s
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (hγ r).le (sq_nonneg _)).1 hsu s (Finset.mem_univ s)
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hs).resolve_left (hγ s).ne')
  have hCv : C *ᵥ v = 0 := by
    have hsv : ∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2 = 0 := by linarith
    ext s
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (hγ r).le (sq_nonneg _)).1 hsv s (Finset.mem_univ s)
    exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hs).resolve_left (hγ s).ne')
  have hCw : (C.map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
    ext s
    have hre : (((C.map (algebraMap ℝ ℂ)) *ᵥ w) s).re = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using congrFun hCu s
    have him : (((C.map (algebraMap ℝ ℂ)) *ᵥ w) s).im = 0 := by
      simpa [v, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using congrFun hCv s
    exact Complex.ext hre him
  have hAw : (A.map (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
    have hmap : (A - L * C).map (algebraMap ℝ ℂ) =
        A.map (algebraMap ℝ ℂ) - L.map (algebraMap ℝ ℂ) * C.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmap, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hCw, Matrix.mulVec_zero, sub_zero] at hMw
    exact hMw
  have hpow_w : ∀ k : ℕ, ((C * A ^ k).map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
    intro k
    induction k with
    | zero => simpa [Matrix.mul_one] using hCw
    | succ k ih =>
      have hmap_k : (C * A ^ (k + 1)).map (algebraMap ℝ ℂ) =
          (C * A ^ k).map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ) := by
        ext i j
        simp [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply]
      rw [hmap_k, ← Matrix.mulVec_mulVec, hAw, Matrix.mulVec_smul, ih, smul_zero]
  have hpow_u : ∀ k : ℕ, (C * A ^ k) *ᵥ u = 0 := by
    intro k
    ext s
    have hre := congrArg Complex.re (congrFun (hpow_w k) s)
    simpa [u, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using hre
  have hpow_v : ∀ k : ℕ, (C * A ^ k) *ᵥ v = 0 := by
    intro k
    ext s
    have him := congrArg Complex.im (congrFun (hpow_w k) s)
    simpa [v, Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using him
  have hu0 : u = 0 := isObservable_iff_forall_eq_zero.1 hobs u hpow_u
  have hv0 : v = 0 := isObservable_iff_forall_eq_zero.1 hobs v hpow_v
  exact huv_ne.elim (fun h ↦ h hu0) (fun h ↦ h hv0)

/-- **Exponential convergence of Luenberger observers under Lyapunov dissipation.**
Under the hypotheses of `Matrix.isHurwitzStable_sub_mul_of_dissipation_of_isObservable`,
there exist uniform constants `K > 0` and `α > 0` such that for any control input `u`, any
controlled trajectory `z` of `(A, B)`, and any Luenberger observer trajectory `zBar` receiving
`y t = C *ᵥ z t`, the estimation error satisfies
`‖z t - zBar t‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zBar 0‖` for all `t ≥ 0`. -/
theorem exists_exp_decay_luenbergerObserver_of_dissipation [Fintype κ] [Fintype m]
    {A P : Matrix ι ι ℝ} {B : Matrix ι m ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ} {γ : κ → ℝ}
    (hP : P.PosDef) (hγ : ∀ s, 0 < γ s) (hobs : IsObservable A C)
    (hdiss : ∀ v : ι → ℝ, v ⬝ᵥ P *ᵥ ((A - L * C) *ᵥ v) ≤ -∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (u : ℝ → m → ℝ) (y : ℝ → κ → ℝ) (z zBar : ℝ → ι → ℝ),
        IsControlledLinearTrajectory A B u z →
        IsLuenbergerObserverTrajectory A B C L u y zBar →
        (∀ s, y s = C *ᵥ z s) →
        ‖z t - zBar t‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zBar 0‖ := by
  have hH : IsHurwitzStable (A - L * C) :=
    isHurwitzStable_sub_mul_of_dissipation_of_isObservable hP hγ hobs hdiss
  obtain ⟨K, α, hK, hα, hdecay⟩ := hH.exists_exp_decay
  exact ⟨K, α, hK, hα, fun t ht u y z zBar hz hzBar hy ↦
    hdecay t ht (fun s ↦ z s - zBar s)
      (hasDerivAt_sub_of_isLuenbergerObserverTrajectory hz hzBar hy)⟩

/-- Asymptotic Luenberger observer convergence: under the hypotheses of
`Matrix.exists_exp_decay_luenbergerObserver_of_dissipation`, the estimation error `t ↦ z t - zBar t`
converges to `0` as `t → +∞`. -/
theorem tendsto_sub_luenbergerObserver_atTop_zero [Fintype κ] [Fintype m]
    {A P : Matrix ι ι ℝ} {B : Matrix ι m ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ} {γ : κ → ℝ}
    (hP : P.PosDef) (hγ : ∀ s, 0 < γ s) (hobs : IsObservable A C)
    (hdiss : ∀ v : ι → ℝ, v ⬝ᵥ P *ᵥ ((A - L * C) *ᵥ v) ≤ -∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2)
    {u : ℝ → m → ℝ} {y : ℝ → κ → ℝ} {z zBar : ℝ → ι → ℝ}
    (hz : IsControlledLinearTrajectory A B u z)
    (hzBar : IsLuenbergerObserverTrajectory A B C L u y zBar)
    (hy : ∀ s, y s = C *ᵥ z s) :
    Tendsto (fun t ↦ z t - zBar t) atTop (𝓝 0) :=
  (isHurwitzStable_sub_mul_of_dissipation_of_isObservable hP hγ hobs hdiss).tendsto_atTop_zero
    (hasDerivAt_sub_of_isLuenbergerObserverTrajectory hz hzBar hy)

/-- **Uniform exponential convergence for Carathéodory / integral Luenberger observers.**
Under the hypotheses of `Matrix.isHurwitzStable_sub_mul_of_dissipation_of_isObservable`, there exist
uniform constants `K > 0` and `α > 0` such that any continuous integral solutions `z, zBar` sharing
an interval-integrable forcing `s ↦ B *ᵥ u s` obey
`‖z t - zBar t‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zBar 0‖` for all `t ≥ 0`. -/
theorem exists_exp_decay_integral_luenbergerObserver_of_dissipation [Fintype κ] [Fintype m]
    {A P : Matrix ι ι ℝ} {B : Matrix ι m ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ} {γ : κ → ℝ}
    (hP : P.PosDef) (hγ : ∀ s, 0 < γ s) (hobs : IsObservable A C)
    (hdiss : ∀ v : ι → ℝ, v ⬝ᵥ P *ᵥ ((A - L * C) *ᵥ v) ≤ -∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (u : ℝ → m → ℝ) (z zBar : ℝ → ι → ℝ),
        Continuous z → Continuous zBar →
        (∀ s : ℝ, IntervalIntegrable (fun τ ↦ B *ᵥ u τ) volume 0 s) →
        (∀ s : ℝ, z s - z 0 = ∫ τ in (0 : ℝ)..s, (A *ᵥ z τ + B *ᵥ u τ)) →
        (∀ s : ℝ, zBar s - zBar 0 =
          ∫ τ in (0 : ℝ)..s, (A *ᵥ zBar τ + B *ᵥ u τ + L *ᵥ (C *ᵥ z τ - C *ᵥ zBar τ))) →
        ‖z t - zBar t‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zBar 0‖ := by
  have hH : IsHurwitzStable (A - L * C) :=
    isHurwitzStable_sub_mul_of_dissipation_of_isObservable hP hγ hobs hdiss
  obtain ⟨K, α, hK, hα, hdecay⟩ := hH.exists_exp_decay
  exact ⟨K, α, hK, hα, fun t ht u z zBar hz_cont hzBar_cont hu_int hz hzBar ↦
    hdecay t ht (fun s ↦ z s - zBar s)
      (hasDerivAt_sub_of_integral_luenbergerObserver hz_cont hzBar_cont hu_int hz hzBar)⟩

/-- Asymptotic convergence to `0` for Carathéodory / integral Luenberger observers sharing an
interval-integrable forcing `s ↦ B *ᵥ u s`. -/
theorem tendsto_sub_integral_luenbergerObserver_atTop_zero [Fintype κ] [Fintype m]
    {A P : Matrix ι ι ℝ} {B : Matrix ι m ℝ} {C : Matrix κ ι ℝ} {L : Matrix ι κ ℝ} {γ : κ → ℝ}
    (hP : P.PosDef) (hγ : ∀ s, 0 < γ s) (hobs : IsObservable A C)
    (hdiss : ∀ v : ι → ℝ, v ⬝ᵥ P *ᵥ ((A - L * C) *ᵥ v) ≤ -∑ s : κ, γ s * ((C *ᵥ v) s) ^ 2)
    {u : ℝ → m → ℝ} {z zBar : ℝ → ι → ℝ} (hz_cont : Continuous z) (hzBar_cont : Continuous zBar)
    (hu_int : ∀ s : ℝ, IntervalIntegrable (fun τ ↦ B *ᵥ u τ) volume 0 s)
    (hz : ∀ s : ℝ, z s - z 0 = ∫ τ in (0 : ℝ)..s, (A *ᵥ z τ + B *ᵥ u τ))
    (hzBar : ∀ s : ℝ, zBar s - zBar 0 =
      ∫ τ in (0 : ℝ)..s, (A *ᵥ zBar τ + B *ᵥ u τ + L *ᵥ (C *ᵥ z τ - C *ᵥ zBar τ))) :
    Tendsto (fun t ↦ z t - zBar t) atTop (𝓝 0) :=
  (isHurwitzStable_sub_mul_of_dissipation_of_isObservable hP hγ hobs hdiss).tendsto_atTop_zero
    (hasDerivAt_sub_of_integral_luenbergerObserver hz_cont hzBar_cont hu_int hz hzBar)

end LuenbergerObserverConvergence

/-! ### Nontrivial `2 × 2` Harmonic-Oscillator Witnesses -/

section Witnesses

/-- Standard `2 × 2` harmonic-oscillator matrix `[[0, 1], [-1, 0]]`, defined via `Matrix.of`. -/
def harmonicOscillatorMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1 else 0

/-- Definitional unfolding of `Matrix.harmonicOscillatorMatrix`. -/
theorem harmonicOscillatorMatrix_def :
    harmonicOscillatorMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.harmonicOscillatorMatrix`. -/
@[simp, grind =]
theorem harmonicOscillatorMatrix_apply (i j : Fin 2) :
    harmonicOscillatorMatrix i j =
      if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

/-- Row measurement matrix `[[1, 0]]` observing the first coordinate `x 0` of a `Fin 2` state. -/
def firstCoordOutputMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0

/-- Definitional unfolding of `Matrix.firstCoordOutputMatrix`. -/
theorem firstCoordOutputMatrix_def :
    firstCoordOutputMatrix = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 :=
  by rfl

/-- Entrywise evaluation of `Matrix.firstCoordOutputMatrix`. -/
@[simp, grind =]
theorem firstCoordOutputMatrix_apply (s : Fin 1) (j : Fin 2) :
    firstCoordOutputMatrix s j = if j = 0 then (1 : ℝ) else 0 := by rfl

/-- Column observer gain `[[γ], [0]]` injecting proportional damping into the first coordinate of
a `Fin 2` state. -/
def firstCoordObserverGain (γ : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then γ else 0

/-- Definitional unfolding of `Matrix.firstCoordObserverGain`. -/
theorem firstCoordObserverGain_def (γ : ℝ) :
    firstCoordObserverGain γ = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then γ else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.firstCoordObserverGain`. -/
@[simp, grind =]
theorem firstCoordObserverGain_apply (γ : ℝ) (i : Fin 2) (s : Fin 1) :
    firstCoordObserverGain γ i s = if i = 0 then γ else 0 := by rfl

/-- The harmonic oscillator with first-coordinate measurement is observable. -/
theorem isObservable_harmonicOscillator :
    IsObservable harmonicOscillatorMatrix firstCoordOutputMatrix := by
  rw [isObservable_iff_forall_fin]
  intro v hv
  have h0 := congrFun (hv ⟨0, by decide⟩) 0
  have h1 := congrFun (hv ⟨1, by decide⟩) 0
  simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    firstCoordOutputMatrix_apply, ite_true, one_mul, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    ite_false, zero_mul, add_zero, Pi.zero_apply] at h0
  simp only [pow_one, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
    firstCoordOutputMatrix_apply, harmonicOscillatorMatrix_apply, Fin.isValue, ite_true,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, zero_mul, add_zero, one_mul,
    Pi.zero_apply] at h1
  have h1' : v 1 = 0 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simpa [h01] using h1
  ext i
  fin_cases i
  · exact h0
  · exact h1'

/-- Adding strictly positive first-coordinate observer damping `γ > 0` to the harmonic oscillator
produces a Hurwitz-stable matrix
`harmonicOscillatorMatrix - firstCoordObserverGain γ * firstCoordOutputMatrix`. -/
theorem isHurwitzStable_dampedHarmonicOscillator {γ : ℝ} (hγ : 0 < γ) :
    IsHurwitzStable
      (harmonicOscillatorMatrix - firstCoordObserverGain γ * firstCoordOutputMatrix) := by
  have hP1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    rw [Matrix.one_mulVec]
    have hne : ∃ i : Fin 2, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hne
    simpa only [dotProduct, star_trivial] using
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
        ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  refine isHurwitzStable_sub_mul_of_dissipation_of_isObservable
    (P := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (γ := fun _ ↦ γ)
    hP1 (fun _ ↦ hγ) isObservable_harmonicOscillator ?_
  intro v
  rw [Matrix.one_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine le_of_eq ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    harmonicOscillatorMatrix_apply, firstCoordOutputMatrix_apply, firstCoordObserverGain_apply,
    Fin.isValue, ite_true, h01, h10, ite_false, and_false, and_true, zero_mul, one_mul,
    zero_add, add_zero, Pi.sub_apply]
  ring

/-- Sharpness counterexample: the harmonic oscillator with zero measurement matrix `C = 0` is not
observable. -/
theorem not_isObservable_harmonicOscillator_zero :
    ¬IsObservable harmonicOscillatorMatrix (0 : Matrix (Fin 1) (Fin 2) ℝ) := by
  intro hobs
  have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 :=
    isObservable_iff_forall_eq_zero.1 hobs (fun _ ↦ 1) fun k ↦ by simp
  have h0 := congrFun h1 0
  norm_num at h0

/-- Sharpness counterexample: the undamped harmonic oscillator `harmonicOscillatorMatrix` has purely
imaginary eigenvalues `±i` and is therefore not Hurwitz stable. -/
theorem not_isHurwitzStable_harmonicOscillator :
    ¬IsHurwitzStable harmonicOscillatorMatrix := by
  intro hH
  have hre := (isHurwitzStable_iff_forall_eigenvector harmonicOscillatorMatrix).1 hH
    Complex.I (fun j : Fin 2 ↦ if j = 0 then (1 : ℂ) else Complex.I) ?_ ?_
  · simp at hre
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, harmonicOscillatorMatrix_apply]

/-- Combined `[Nontrivial]` non-vacuity and sharpness witness on `Fin 2`: the damped harmonic
oscillator is simultaneously observable and Hurwitz stable, whereas the zero-output pair is not
observable and the undamped oscillator is not Hurwitz stable. -/
theorem exists_fin_two_observable_hurwitz_and_unobservable_witnesses :
    IsObservable harmonicOscillatorMatrix firstCoordOutputMatrix ∧
      IsHurwitzStable
        (harmonicOscillatorMatrix - firstCoordObserverGain 1 * firstCoordOutputMatrix) ∧
      ¬IsObservable harmonicOscillatorMatrix (0 : Matrix (Fin 1) (Fin 2) ℝ) ∧
      ¬IsHurwitzStable harmonicOscillatorMatrix :=
  ⟨isObservable_harmonicOscillator, isHurwitzStable_dampedHarmonicOscillator one_pos,
    not_isObservable_harmonicOscillator_zero, not_isHurwitzStable_harmonicOscillator⟩

end Witnesses

end Matrix
