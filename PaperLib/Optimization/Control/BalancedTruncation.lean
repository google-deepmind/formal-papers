/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.GeneralizedSpectrum
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Data.Matrix.DotProduct

/-!
# Balanced Truncation, Time-Limited Gramians, and Modified Lyapunov Equations

Continuous- and discrete-time finite-horizon, two-endpoint window, and infinite-horizon
observability and reachability Gramians, modified Lyapunov equations, minimum reachability and
output observability energy identities, square-root balanced truncation, matrix pencil
eigendirections, Pernebo–Silverman stability preservation, and hypothesis-sharpness witnesses
under standard Lean axioms.

## Main declarations

- **Continuous-time Gramians & modified Lyapunov**: `Matrix.continuousObservabilityGramian`,
  `Matrix.infiniteObservabilityGramian`,
  `Matrix.transpose_mul_continuousObservabilityGramian_add_mul`,
  `Matrix.IsHurwitzStable.eq_continuousControllabilityGramian_of_modified_lyapunov`,
  `Matrix.IsHurwitzStable.eq_continuousObservabilityGramian_of_modified_lyapunov`,
  `Matrix.isCoprime_charpoly_neg_iff_forall_aeval_ne_zero`,
  `Matrix.eq_continuousControllabilityGramian_of_isCoprime_charpoly_neg`,
  `Matrix.eq_continuousObservabilityGramian_of_isCoprime_charpoly_neg`.
- **Discrete-time window & infinite Gramians**: `Matrix.discreteWindowControllabilityGramian`,
  `Matrix.discreteWindowObservabilityGramian`, `Matrix.discreteInfiniteControllabilityGramian`,
  `Matrix.discreteInfiniteObservabilityGramian`,
  `Matrix.discreteWindowControllabilityGramian_eq_modified_lyapunov`,
  `Matrix.discreteWindowObservabilityGramian_eq_modified_lyapunov`,
  `Matrix.IsSchurStable.eq_discreteWindowControllabilityGramian_of_modified_lyapunov`,
  `Matrix.IsSchurStable.eq_discreteWindowObservabilityGramian_of_modified_lyapunov`.
- **Reachability & observability energies**: `Matrix.continuousSteeringInput`,
  `Matrix.linearVariationOfConstants_continuousSteeringInput`,
  `Matrix.integral_dotProduct_eq_add_sub_continuousSteeringInput`,
  `Matrix.le_integral_dotProduct_of_linearVariationOfConstants_eq`,
  `Matrix.integral_dotProduct_mulVec_exp_eq_observability_energy`.
- **Square-root balanced truncation, pencil & Pernebo–Silverman**: `Matrix.btRightProj`,
  `Matrix.btLeftProj`, `Matrix.btReducedA`, `Matrix.btReducedB`, `Matrix.btReducedC`,
  `Matrix.btHankelSingularValues`, `Matrix.btLeftProj_mul_btRightProj`,
  `Matrix.mul_self_proj_of_mul_eq_one`, `Matrix.isUnit_and_inv_btRightProj_full`,
  `Matrix.isPencilEigenbasis_bt_factors`, `Matrix.rayleigh_quotient_le_sq_of_isPencilEigenbasis`,
  `Matrix.btReducedA_mul_diagonal_add_mul_transpose`,
  `Matrix.transpose_btReducedA_mul_diagonal_add_mul`,
  `Matrix.re_nonpos_of_aeval_charpoly_btReducedA`,
  `Matrix.IsHurwitzStable.btReducedA_of_spectral_gap`.
- **Sharpness witnesses**: `Matrix.exists_not_isHurwitzStable_btRepeatedHsv_fin_two`,
  `Matrix.exists_not_isHurwitzStable_tlbt_fin_two`.

## References

* Josie König, Melina A. Freitag, *Time-limited Balanced Truncation for Data Assimilation
  Problems*, arXiv:2212.07719 (2022) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter MeasureTheory Polynomial Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

open PaperLib.Matrix (IsPencilEigenbasis isPencilEigenbasis_iff)

/-! ### 1. Continuous-Time Observability Gramians and Modified Lyapunov Equations -/

section ContinuousObservabilityGramian
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
/-- Finite-horizon continuous-time observability Gramian
`∫ v in 0..t, exp (v • Aᵀ) * (Cᵀ * C) * exp (v • A)`. -/
def continuousObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) (t : ℝ) : Matrix n n ℝ :=
  ∫ v in (0 : ℝ)..t, NormedSpace.exp (v • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (v • A)
theorem continuousObservabilityGramian_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) (t : ℝ) :
    continuousObservabilityGramian A C t =
      ∫ v in (0 : ℝ)..t, NormedSpace.exp (v • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (v • A) := by rfl
@[simp, grind =] theorem continuousObservabilityGramian_zero (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) : continuousObservabilityGramian A C 0 = 0 := by
  simp [continuousObservabilityGramian_def]
/-- Exact transpose duality `continuousObservabilityGramian A C t =
continuousControllabilityGramian Aᵀ Cᵀ t`. -/
theorem continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) (t : ℝ) :
    continuousObservabilityGramian A C t = continuousControllabilityGramian Aᵀ Cᵀ t := by
  rw [continuousObservabilityGramian_def, continuousControllabilityGramian_def]
  simp only [transpose_transpose]
/-- Infinite-horizon continuous-time observability Gramian
`∫ v in Set.Ici 0, exp (v • Aᵀ) * (Cᵀ * C) * exp (v • A)`. -/
def infiniteObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Matrix n n ℝ :=
  ∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (v • A)
theorem infiniteObservabilityGramian_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    infiniteObservabilityGramian A C =
      ∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (v • A) := by
  rfl
/-- Exact transpose duality for infinite-horizon continuous-time Gramians. -/
theorem infiniteObservabilityGramian_eq_infiniteControllabilityGramian_transpose
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    infiniteObservabilityGramian A C = infiniteControllabilityGramian Aᵀ Cᵀ := by
  rw [infiniteObservabilityGramian_def, infiniteControllabilityGramian_def]
  simp only [transpose_transpose]
theorem continuousObservabilityGramian_apply (A : Matrix n n ℝ) (C : Matrix p n ℝ) (t : ℝ)
    (i j : n) : continuousObservabilityGramian A C t i j =
      ∫ v in (0 : ℝ)..t, (NormedSpace.exp (v • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (v • A)) i j := by
  rw [continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose,
    continuousControllabilityGramian_apply]; simp only [transpose_transpose]
/-- Derivative of `t ↦ continuousObservabilityGramian A C t` with respect to horizon `t`. -/
theorem hasDerivAt_continuousObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) (t : ℝ) :
    HasDerivAt (continuousObservabilityGramian A C)
      (NormedSpace.exp (t • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (t • A)) t := by
  rw [funext (continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose A C)]
  simpa only [transpose_transpose] using hasDerivAt_continuousControllabilityGramian Aᵀ Cᵀ t
/-- Semigroup addition identity for `Matrix.continuousObservabilityGramian`. -/
theorem continuousObservabilityGramian_add (A : Matrix n n ℝ) (C : Matrix p n ℝ) (s t : ℝ) :
    continuousObservabilityGramian A C (s + t) = continuousObservabilityGramian A C s +
      NormedSpace.exp (s • Aᵀ) * continuousObservabilityGramian A C t *
        NormedSpace.exp (s • A) := by
  simpa only [continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose,
    transpose_transpose] using continuousControllabilityGramian_add Aᵀ Cᵀ s t
@[simp] theorem transpose_continuousObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (t : ℝ) : (continuousObservabilityGramian A C t)ᵀ = continuousObservabilityGramian A C t := by
  rw [continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose,
    transpose_continuousControllabilityGramian]
/-- Symmetry of `Matrix.continuousObservabilityGramian`. -/
theorem isSymm_continuousObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) (t : ℝ) :
    (continuousObservabilityGramian A C t).IsSymm := transpose_continuousObservabilityGramian A C t
/-- Quadratic-form integral identity for `Matrix.continuousObservabilityGramian`. -/
theorem dotProduct_continuousObservabilityGramian_mulVec (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (t : ℝ) (v : n → ℝ) : v ⬝ᵥ (continuousObservabilityGramian A C t *ᵥ v) =
      ∫ s in (0 : ℝ)..t,
        (C *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) ⬝ᵥ (C *ᵥ (NormedSpace.exp (s • A) *ᵥ v)) := by
  simpa only [continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose,
    transpose_transpose] using dotProduct_continuousControllabilityGramian_mulVec Aᵀ Cᵀ t v
/-- Positive semidefiniteness of `Matrix.continuousObservabilityGramian` for `0 ≤ t`. -/
theorem posSemidef_continuousObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) {t : ℝ}
    (ht : 0 ≤ t) : (continuousObservabilityGramian A C t).PosSemidef := by
  rw [continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose]
  exact posSemidef_continuousControllabilityGramian Aᵀ Cᵀ ht
/-- Loewner monotonicity of `Matrix.continuousObservabilityGramian` for `s ≤ t`. -/
theorem posSemidef_continuousObservabilityGramian_sub_of_le (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    {s t : ℝ} (hst : s ≤ t) :
    (continuousObservabilityGramian A C t - continuousObservabilityGramian A C s).PosSemidef := by
  rw [continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose,
    continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose]
  exact posSemidef_continuousControllabilityGramian_sub_of_le Aᵀ Cᵀ hst
/-- For `0 < t`, `continuousObservabilityGramian A C t` is positive definite iff `(A, C)` is
Kalman observable. -/
theorem posDef_continuousObservabilityGramian_iff (A : Matrix n n ℝ) (C : Matrix p n ℝ) {t : ℝ}
    (ht : 0 < t) : (continuousObservabilityGramian A C t).PosDef ↔ A.IsObservable C := by
  rw [continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose,
    posDef_continuousControllabilityGramian_iff Aᵀ Cᵀ ht, isObservable_iff_isControllable_transpose]
/-- Under Hurwitz stability, `continuousObservabilityGramian A C t` converges to
`infiniteObservabilityGramian A C` as `t → +∞`. -/
theorem IsHurwitzStable.tendsto_continuousObservabilityGramian {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) :
    Tendsto (continuousObservabilityGramian A C) atTop (𝓝 (infiniteObservabilityGramian A C)) := by
  rw [funext (continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose A C),
    infiniteObservabilityGramian_eq_infiniteControllabilityGramian_transpose]
  exact hA.transpose.tendsto_continuousControllabilityGramian Cᵀ
@[simp] theorem transpose_infiniteObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (infiniteObservabilityGramian A C)ᵀ = infiniteObservabilityGramian A C := by
  rw [infiniteObservabilityGramian_eq_infiniteControllabilityGramian_transpose,
    transpose_infiniteControllabilityGramian]
/-- Symmetry of `Matrix.infiniteObservabilityGramian`. -/
theorem isSymm_infiniteObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (infiniteObservabilityGramian A C).IsSymm := transpose_infiniteObservabilityGramian A C
/-- Positive semidefiniteness of `Matrix.infiniteObservabilityGramian`. -/
theorem posSemidef_infiniteObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (infiniteObservabilityGramian A C).PosSemidef := by
  rw [infiniteObservabilityGramian_eq_infiniteControllabilityGramian_transpose]
  exact posSemidef_infiniteControllabilityGramian Aᵀ Cᵀ
/-- Under Hurwitz stability, `infiniteObservabilityGramian A C` is positive definite iff `(A, C)`
is Kalman observable. -/
theorem IsHurwitzStable.posDef_infiniteObservabilityGramian_iff {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) :
    (infiniteObservabilityGramian A C).PosDef ↔ A.IsObservable C := by
  rw [infiniteObservabilityGramian_eq_infiniteControllabilityGramian_transpose,
    hA.transpose.posDef_infiniteControllabilityGramian_iff Cᵀ,
    isObservable_iff_isControllable_transpose]
/-- Standard continuous-time observability Lyapunov equation `Aᵀ * Q_∞ + Q_∞ * A = -(Cᵀ * C)`. -/
theorem IsHurwitzStable.transpose_mul_infiniteObservabilityGramian_add_mul {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) :
    Aᵀ * infiniteObservabilityGramian A C + infiniteObservabilityGramian A C * A = -(Cᵀ * C) := by
  simpa only [← infiniteObservabilityGramian_eq_infiniteControllabilityGramian_transpose,
    transpose_transpose] using hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose Cᵀ
/-- Uniqueness of the continuous-time observability Lyapunov solution under Hurwitz stability. -/
theorem IsHurwitzStable.eq_infiniteObservabilityGramian_of_transpose_mul_add_mul_eq
    {A X : Matrix n n ℝ} {C : Matrix p n ℝ} (hA : A.IsHurwitzStable)
    (hX : Aᵀ * X + X * A = -(Cᵀ * C)) : X = infiniteObservabilityGramian A C := by
  rw [infiniteObservabilityGramian_eq_infiniteControllabilityGramian_transpose]
  exact hA.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
    (by simpa only [transpose_transpose] using hX)
/-- **Modified continuous-time observability Lyapunov identity**:
`Aᵀ * Q(t) + Q(t) * A = exp (t • Aᵀ) * (Cᵀ * C) * exp (t • A) - Cᵀ * C`. -/
theorem transpose_mul_continuousObservabilityGramian_add_mul (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (t : ℝ) : Aᵀ * continuousObservabilityGramian A C t + continuousObservabilityGramian A C t * A =
      NormedSpace.exp (t • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (t • A) - Cᵀ * C := by
  simpa only [← continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose,
    transpose_transpose] using mul_continuousControllabilityGramian_add_mul_transpose Aᵀ Cᵀ t
private lemma exp_smul_mul_mul_transpose_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ) :
    (NormedSpace.exp (t • A) * B) * (NormedSpace.exp (t • A) * B)ᵀ =
      NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ) := by
  rw [transpose_mul, ← exp_transpose, transpose_smul]; simp only [Matrix.mul_assoc]
private lemma transpose_mul_exp_smul_mul_eq (A : Matrix n n ℝ) (C : Matrix p n ℝ) (t : ℝ) :
    (C * NormedSpace.exp (t • A))ᵀ * (C * NormedSpace.exp (t • A)) =
      NormedSpace.exp (t • Aᵀ) * (Cᵀ * C) * NormedSpace.exp (t • A) := by
  rw [transpose_mul, ← exp_transpose, transpose_smul]; simp only [Matrix.mul_assoc]
/-- Under Hurwitz stability, `continuousControllabilityGramian A B t` uniquely solves the modified
continuous-time reachability Lyapunov equation. -/
theorem IsHurwitzStable.eq_continuousControllabilityGramian_of_modified_lyapunov
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {t : ℝ} (hA : A.IsHurwitzStable)
    (hP : A * P + P * Aᵀ =
      -(B * Bᵀ) + (NormedSpace.exp (t • A) * B) * (NormedSpace.exp (t • A) * B)ᵀ) :
    P = continuousControllabilityGramian A B t :=
  hA.eq_of_mul_add_mul_transpose_eq (by
    rw [hP, exp_smul_mul_mul_transpose_eq, mul_continuousControllabilityGramian_add_mul_transpose]
    abel)
/-- Under Hurwitz stability, `continuousObservabilityGramian A C t` uniquely solves the modified
continuous-time observability Lyapunov equation. -/
theorem IsHurwitzStable.eq_continuousObservabilityGramian_of_modified_lyapunov
    {A Q : Matrix n n ℝ} {C : Matrix p n ℝ} {t : ℝ} (hA : A.IsHurwitzStable)
    (hQ : Aᵀ * Q + Q * A =
      -(Cᵀ * C) + (C * NormedSpace.exp (t • A))ᵀ * (C * NormedSpace.exp (t • A))) :
    Q = continuousObservabilityGramian A C t :=
  hA.transpose.eq_of_mul_add_mul_transpose_eq (by
    rw [transpose_transpose, hQ, transpose_mul_exp_smul_mul_eq,
      transpose_mul_continuousObservabilityGramian_add_mul]; abel)
/-- **Spectral-disjointness characterization**: `A.charpoly` and `(-A).charpoly` are coprime in
`ℝ[X]` iff `A` and `-A` share no complex characteristic root (`Λ(A) ∩ Λ(-A) = ∅`). -/
theorem isCoprime_charpoly_neg_iff_forall_aeval_ne_zero (A : Matrix n n ℝ) :
    IsCoprime A.charpoly (-A).charpoly ↔
      ∀ z : ℂ, aeval z A.charpoly = 0 → aeval z (-A).charpoly ≠ 0 := by
  refine ⟨fun ⟨u, v, huv⟩ z hz₁ hz₂ ↦ ?_, fun hdisj ↦ ?_⟩
  · have h1 : aeval z (u * A.charpoly + v * (-A).charpoly) = aeval z (1 : ℝ[X]) := by rw [huv]
    simp [map_add, map_mul, hz₁, hz₂] at h1
  · by_contra hncop
    let g : ℝ[X] := EuclideanDomain.gcd A.charpoly (-A).charpoly
    have hg_dvd₁ : g ∣ A.charpoly := EuclideanDomain.gcd_dvd_left _ _
    have hg_dvd₂ : g ∣ (-A).charpoly := EuclideanDomain.gcd_dvd_right _ _
    have hg_ne : g ≠ 0 := fun hg0 ↦
      (Matrix.charpoly_monic A).ne_zero (zero_dvd_iff.mp (hg0 ▸ hg_dvd₁))
    have hdeg : 0 < (g.map (algebraMap ℝ ℂ)).degree := by
      rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      exact Polynomial.degree_pos_of_ne_zero_of_nonunit hg_ne
        fun hu ↦ hncop (EuclideanDomain.gcd_isUnit_iff.mp hu)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (g.map (algebraMap ℝ ℂ)) hdeg.ne'
    have hgz : aeval z g = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hz
    obtain ⟨q₁, hq₁⟩ := hg_dvd₁; obtain ⟨q₂, hq₂⟩ := hg_dvd₂
    exact hdisj z (by rw [hq₁, map_mul, hgz, zero_mul]) (by rw [hq₂, map_mul, hgz, zero_mul])
/-- **Redmann–Kürschner uniqueness for the modified continuous-time reachability Lyapunov
equation** without stability under `IsCoprime A.charpoly (-A).charpoly`. -/
theorem eq_continuousControllabilityGramian_of_isCoprime_charpoly_neg
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {t : ℝ} (hcop : IsCoprime A.charpoly (-A).charpoly)
    (hP : A * P + P * Aᵀ =
      -(B * Bᵀ) + (NormedSpace.exp (t • A) * B) * (NormedSpace.exp (t • A) * B)ᵀ) :
    P = continuousControllabilityGramian A B t := by
  have hcopT : IsCoprime A.charpoly (-Aᵀ).charpoly := by rwa [← transpose_neg, charpoly_transpose]
  obtain ⟨_, _, hunique⟩ := existsUnique_sylvester_of_isCoprime_charpoly A (-Aᵀ) hcopT
    (-(B * Bᵀ) + (NormedSpace.exp (t • A) * B) * (NormedSpace.exp (t • A) * B)ᵀ)
  exact (hunique P (by simpa [Matrix.mul_neg, sub_neg_eq_add] using hP)).trans
    (hunique (continuousControllabilityGramian A B t) (by
      dsimp only; rw [Matrix.mul_neg, sub_neg_eq_add, exp_smul_mul_mul_transpose_eq,
        mul_continuousControllabilityGramian_add_mul_transpose]; abel)).symm
/-- **Redmann–Kürschner uniqueness for the modified continuous-time observability Lyapunov
equation** without stability under `IsCoprime A.charpoly (-A).charpoly`. -/
theorem eq_continuousObservabilityGramian_of_isCoprime_charpoly_neg
    {A Q : Matrix n n ℝ} {C : Matrix p n ℝ} {t : ℝ} (hcop : IsCoprime A.charpoly (-A).charpoly)
    (hQ : Aᵀ * Q + Q * A =
      -(Cᵀ * C) + (C * NormedSpace.exp (t • A))ᵀ * (C * NormedSpace.exp (t • A))) :
    Q = continuousObservabilityGramian A C t := by
  rw [continuousObservabilityGramian_eq_continuousControllabilityGramian_transpose]
  refine eq_continuousControllabilityGramian_of_isCoprime_charpoly_neg
    (by rwa [charpoly_transpose, ← transpose_neg, charpoly_transpose]) ?_
  simpa only [transpose_transpose, exp_smul_mul_mul_transpose_eq,
    ← transpose_mul_exp_smul_mul_eq] using hQ
end ContinuousObservabilityGramian

/-! ### 2. Discrete-Time Window Gramians and Modified Discrete Lyapunov Equations -/

section DiscreteWindowGramians
variable {n m p R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [CommRing R]
/-- Two-endpoint discrete-time window reachability Gramian
`∑ k ∈ Finset.Ico t_s t_e, A ^ k * (B * Bᵀ) * (Aᵀ ^ k)`. -/
def discreteWindowControllabilityGramian (A : Matrix n n R) (B : Matrix n m R) (t_s t_e : ℕ) :
    Matrix n n R := ∑ k ∈ Finset.Ico t_s t_e, A ^ k * (B * Bᵀ) * (Aᵀ ^ k)
theorem discreteWindowControllabilityGramian_def (A : Matrix n n R) (B : Matrix n m R)
    (t_s t_e : ℕ) : discreteWindowControllabilityGramian A B t_s t_e =
      ∑ k ∈ Finset.Ico t_s t_e, A ^ k * (B * Bᵀ) * (Aᵀ ^ k) := by rfl
/-- Two-endpoint discrete-time window observability Gramian
`∑ k ∈ Finset.Ico t_s t_e, (Aᵀ ^ k) * (Cᵀ * C) * (A ^ k)`. -/
def discreteWindowObservabilityGramian (A : Matrix n n R) (C : Matrix p n R) (t_s t_e : ℕ) :
    Matrix n n R := ∑ k ∈ Finset.Ico t_s t_e, (Aᵀ ^ k) * (Cᵀ * C) * (A ^ k)
theorem discreteWindowObservabilityGramian_def (A : Matrix n n R) (C : Matrix p n R) (t_s t_e : ℕ) :
    discreteWindowObservabilityGramian A C t_s t_e =
      ∑ k ∈ Finset.Ico t_s t_e, (Aᵀ ^ k) * (Cᵀ * C) * (A ^ k) := by rfl
@[simp, grind =] theorem discreteWindowControllabilityGramian_self (A : Matrix n n R)
    (B : Matrix n m R) (t : ℕ) : discreteWindowControllabilityGramian A B t t = 0 := by
  simp [discreteWindowControllabilityGramian_def]
@[simp, grind =] theorem discreteWindowObservabilityGramian_self (A : Matrix n n R)
    (C : Matrix p n R) (t : ℕ) : discreteWindowObservabilityGramian A C t t = 0 := by
  simp [discreteWindowObservabilityGramian_def]
@[simp] theorem discreteWindowControllabilityGramian_zero_left (A : Matrix n n R) (B : Matrix n m R)
    (N : ℕ) : discreteWindowControllabilityGramian A B 0 N = controllabilityGramian A B N := by
  rw [discreteWindowControllabilityGramian_def, controllabilityGramian_eq_sum_mul_transpose_pow,
    Nat.Ico_zero_eq_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.mul_assoc]
@[simp] theorem discreteWindowObservabilityGramian_zero_left (A : Matrix n n R) (C : Matrix p n R)
    (N : ℕ) : discreteWindowObservabilityGramian A C 0 N = observabilityGramian A C N := by
  rw [discreteWindowObservabilityGramian_def, observabilityGramian_eq_sum_transpose_pow_mul,
    Nat.Ico_zero_eq_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.mul_assoc]
/-- Transpose duality between discrete-time window observability and reachability Gramians. -/
theorem discreteWindowObservabilityGramian_eq_transpose (A : Matrix n n R) (C : Matrix p n R)
    (t_s t_e : ℕ) : discreteWindowObservabilityGramian A C t_s t_e =
      discreteWindowControllabilityGramian Aᵀ Cᵀ t_s t_e := by
  rw [discreteWindowObservabilityGramian_def, discreteWindowControllabilityGramian_def]
  simp only [transpose_transpose]
private lemma discreteWindowControllabilityGramian_eq_transpose (A : Matrix n n R)
    (B : Matrix n m R) (t_s t_e : ℕ) : discreteWindowControllabilityGramian A B t_s t_e =
      discreteWindowObservabilityGramian Aᵀ Bᵀ t_s t_e := by
  rw [discreteWindowObservabilityGramian_eq_transpose]; simp only [transpose_transpose]
@[simp] theorem transpose_discreteWindowObservabilityGramian (A : Matrix n n R) (C : Matrix p n R)
    (t_s t_e : ℕ) : (discreteWindowObservabilityGramian A C t_s t_e)ᵀ =
      discreteWindowObservabilityGramian A C t_s t_e := by
  rw [discreteWindowObservabilityGramian_def, transpose_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [transpose_mul, transpose_pow, transpose_transpose, Matrix.mul_assoc]
@[simp] theorem transpose_discreteWindowControllabilityGramian (A : Matrix n n R) (B : Matrix n m R)
    (t_s t_e : ℕ) : (discreteWindowControllabilityGramian A B t_s t_e)ᵀ =
      discreteWindowControllabilityGramian A B t_s t_e := by
  rw [discreteWindowControllabilityGramian_eq_transpose,
    transpose_discreteWindowObservabilityGramian]
/-- Symmetry of `Matrix.discreteWindowControllabilityGramian`. -/
theorem isSymm_discreteWindowControllabilityGramian (A : Matrix n n R) (B : Matrix n m R)
    (t_s t_e : ℕ) : (discreteWindowControllabilityGramian A B t_s t_e).IsSymm :=
  transpose_discreteWindowControllabilityGramian A B t_s t_e
/-- Symmetry of `Matrix.discreteWindowObservabilityGramian`. -/
theorem isSymm_discreteWindowObservabilityGramian (A : Matrix n n R) (C : Matrix p n R)
    (t_s t_e : ℕ) : (discreteWindowObservabilityGramian A C t_s t_e).IsSymm :=
  transpose_discreteWindowObservabilityGramian A C t_s t_e
/-- **Modified discrete-time observability Lyapunov identity** for `t_s ≤ t_e`. -/
theorem discreteWindowObservabilityGramian_eq_modified_lyapunov (A : Matrix n n R)
    (C : Matrix p n R) {t_s t_e : ℕ} (hts : t_s ≤ t_e) :
    discreteWindowObservabilityGramian A C t_s t_e =
      Aᵀ * discreteWindowObservabilityGramian A C t_s t_e * A +
        (Aᵀ ^ t_s) * (Cᵀ * C) * (A ^ t_s) - (Aᵀ ^ t_e) * (Cᵀ * C) * (A ^ t_e) := by
  induction t_e, hts using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : discreteWindowObservabilityGramian A C t_s (k + 1) =
        discreteWindowObservabilityGramian A C t_s k + (Aᵀ ^ k) * (Cᵀ * C) * (A ^ k) := by
      rw [discreteWindowObservabilityGramian_def, discreteWindowObservabilityGramian_def,
        Finset.sum_Ico_succ_top hk]
    have hconj : Aᵀ * ((Aᵀ ^ k) * (Cᵀ * C) * (A ^ k)) * A =
        (Aᵀ ^ (k + 1)) * (Cᵀ * C) * (A ^ (k + 1)) := by
      rw [pow_succ' Aᵀ k, pow_succ A k]; simp only [Matrix.mul_assoc]
    rw [hstep, Matrix.mul_add, Matrix.add_mul, hconj]; nth_rw 1 [ih]; abel
/-- **Modified discrete-time reachability Lyapunov identity** for `t_s ≤ t_e`. -/
theorem discreteWindowControllabilityGramian_eq_modified_lyapunov (A : Matrix n n R)
    (B : Matrix n m R) {t_s t_e : ℕ} (hts : t_s ≤ t_e) :
    discreteWindowControllabilityGramian A B t_s t_e =
      A * discreteWindowControllabilityGramian A B t_s t_e * Aᵀ +
        (A ^ t_s) * (B * Bᵀ) * (Aᵀ ^ t_s) - (A ^ t_e) * (B * Bᵀ) * (Aᵀ ^ t_e) := by
  simpa only [← discreteWindowControllabilityGramian_eq_transpose, transpose_transpose] using
    discreteWindowObservabilityGramian_eq_modified_lyapunov Aᵀ Bᵀ hts
end DiscreteWindowGramians

section DiscreteRealGramians
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
/-- Positive semidefiniteness of `Matrix.discreteWindowObservabilityGramian` over `ℝ`. -/
theorem posSemidef_discreteWindowObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (t_s t_e : ℕ) : (discreteWindowObservabilityGramian A C t_s t_e).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v ↦ ?_⟩
  rw [star_trivial, discreteWindowObservabilityGramian_def, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [show v ⬝ᵥ (((Aᵀ ^ k) * (Cᵀ * C) * (A ^ k)) *ᵥ v) =
      ((C * A ^ k) *ᵥ v) ⬝ᵥ ((C * A ^ k) *ᵥ v) by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← transpose_pow, Matrix.vecMul_transpose,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]]
  exact dotProduct_self_nonneg _
/-- Positive semidefiniteness of `Matrix.discreteWindowControllabilityGramian` over `ℝ`. -/
theorem posSemidef_discreteWindowControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t_s t_e : ℕ) : (discreteWindowControllabilityGramian A B t_s t_e).PosSemidef := by
  rw [discreteWindowControllabilityGramian_eq_transpose]
  exact posSemidef_discreteWindowObservabilityGramian Aᵀ Bᵀ t_s t_e
/-- Under Schur stability and `t_s ≤ t_e`, `discreteWindowObservabilityGramian A C t_s t_e` is the
unique matrix solution `Q` of the modified discrete-time observability Lyapunov equation. -/
theorem IsSchurStable.eq_discreteWindowObservabilityGramian_of_modified_lyapunov
    {A Q : Matrix n n ℝ} {C : Matrix p n ℝ} {t_s t_e : ℕ} (hA : A.IsSchurStable) (hts : t_s ≤ t_e)
    (hQ : Q = Aᵀ * Q * A + (Aᵀ ^ t_s) * (Cᵀ * C) * (A ^ t_s) -
      (Aᵀ ^ t_e) * (Cᵀ * C) * (A ^ t_e)) :
    Q = discreteWindowObservabilityGramian A C t_s t_e := by
  refine (hA.eq_steinSeries_of_steinLinearMap_eq (Q := (Aᵀ ^ t_s) * (Cᵀ * C) * (A ^ t_s) -
      (Aᵀ ^ t_e) * (Cᵀ * C) * (A ^ t_e)) ?_).trans
    (hA.eq_steinSeries_of_steinLinearMap_eq ?_).symm
  · rw [steinLinearMap_apply]; nth_rw 1 [hQ]; abel
  · rw [steinLinearMap_apply]
    nth_rw 1 [discreteWindowObservabilityGramian_eq_modified_lyapunov A C hts]; abel
/-- Under Schur stability and `t_s ≤ t_e`, `discreteWindowControllabilityGramian A B t_s t_e` is
the unique matrix solution `P` of the modified discrete-time reachability Lyapunov equation. -/
theorem IsSchurStable.eq_discreteWindowControllabilityGramian_of_modified_lyapunov
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {t_s t_e : ℕ} (hA : A.IsSchurStable) (hts : t_s ≤ t_e)
    (hP : P = A * P * Aᵀ + (A ^ t_s) * (B * Bᵀ) * (Aᵀ ^ t_s) -
      (A ^ t_e) * (B * Bᵀ) * (Aᵀ ^ t_e)) :
    P = discreteWindowControllabilityGramian A B t_s t_e := by
  rw [discreteWindowControllabilityGramian_eq_transpose]
  exact hA.transpose.eq_discreteWindowObservabilityGramian_of_modified_lyapunov hts
    (by simpa only [transpose_transpose] using hP)
/-- Infinite-horizon discrete-time observability Gramian `steinSeries A (Cᵀ * C)`. -/
def discreteInfiniteObservabilityGramian (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Matrix n n ℝ :=
  steinSeries A (Cᵀ * C)
theorem discreteInfiniteObservabilityGramian_def (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    discreteInfiniteObservabilityGramian A C = steinSeries A (Cᵀ * C) := by rfl
/-- Infinite-horizon discrete-time controllability Gramian `steinSeries Aᵀ (B * Bᵀ)`. -/
def discreteInfiniteControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Matrix n n ℝ :=
  steinSeries Aᵀ (B * Bᵀ)
theorem discreteInfiniteControllabilityGramian_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    discreteInfiniteControllabilityGramian A B = steinSeries Aᵀ (B * Bᵀ) := by rfl
/-- Under Schur stability, `observabilityGramian A C N` converges to
`discreteInfiniteObservabilityGramian A C`, solving `Aᵀ * Q_∞ * A + Cᵀ * C = Q_∞`. -/
theorem IsSchurStable.tendsto_observabilityGramian_and_stein_eq {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (C : Matrix p n ℝ) :
    Tendsto (observabilityGramian A C) atTop (𝓝 (discreteInfiniteObservabilityGramian A C)) ∧
      Aᵀ * discreteInfiniteObservabilityGramian A C * A + Cᵀ * C =
        discreteInfiniteObservabilityGramian A C := by
  refine ⟨(hA.hasSum_steinSeries (Cᵀ * C)).tendsto_sum_nat.congr fun N ↦ ?_, ?_⟩
  · rw [observabilityGramian_eq_sum_transpose_pow_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.mul_assoc]
  · have h := hA.steinLinearMap_steinSeries (Cᵀ * C)
    rw [steinLinearMap_apply, ← discreteInfiniteObservabilityGramian_def] at h
    exact eq_of_sub_eq_zero (by rw [← h]; abel)
/-- Under Schur stability, `controllabilityGramian A B N` converges to
`discreteInfiniteControllabilityGramian A B`, solving `A * P_∞ * Aᵀ + B * Bᵀ = P_∞`. -/
theorem IsSchurStable.tendsto_controllabilityGramian_and_stein_eq {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) :
    Tendsto (controllabilityGramian A B) atTop (𝓝 (discreteInfiniteControllabilityGramian A B)) ∧
      A * discreteInfiniteControllabilityGramian A B * Aᵀ + B * Bᵀ =
        discreteInfiniteControllabilityGramian A B := by
  have ⟨htend, heq⟩ := hA.transpose.tendsto_observabilityGramian_and_stein_eq Bᵀ
  refine ⟨htend.congr fun N ↦ (controllabilityGramian_eq_observabilityGramian_transpose A B N).symm,
    ?_⟩
  simpa only [discreteInfiniteObservabilityGramian_def, discreteInfiniteControllabilityGramian_def,
    transpose_transpose] using heq
/-- Under Schur stability, `discreteInfiniteObservabilityGramian A C` is symmetric and positive
semidefinite. -/
theorem IsSchurStable.isSymm_and_posSemidef_discreteInfiniteObservabilityGramian
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (C : Matrix p n ℝ) :
    (discreteInfiniteObservabilityGramian A C).IsSymm ∧
      (discreteInfiniteObservabilityGramian A C).PosSemidef :=
  ⟨hA.isSymm_steinSeries (by simp [Matrix.IsSymm]),
   hA.posSemidef_steinSeries (by
     simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C)⟩
/-- Under Schur stability, `discreteInfiniteControllabilityGramian A B` is symmetric and positive
semidefinite. -/
theorem IsSchurStable.isSymm_and_posSemidef_discreteInfiniteControllabilityGramian
    {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ) :
    (discreteInfiniteControllabilityGramian A B).IsSymm ∧
      (discreteInfiniteControllabilityGramian A B).PosSemidef :=
  ⟨hA.transpose.isSymm_steinSeries (by simp [Matrix.IsSymm]),
   hA.transpose.posSemidef_steinSeries (by
     simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B)⟩
end DiscreteRealGramians

/-! ### 3. Continuous-Time Minimum Reachability and Output Observability Energies -/

section ContinuousEnergies
variable {n m p : Type*} [Fintype n] [DecidableEq n]
/-- Continuous-time Gramian steering input `u(τ) = Bᵀ *ᵥ (exp ((t - τ) • Aᵀ) *ᵥ η)`. -/
def continuousSteeringInput (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ) (η : n → ℝ)
    (τ : ℝ) : m → ℝ := Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ η)
theorem continuousSteeringInput_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ) (η : n → ℝ) :
    continuousSteeringInput A B t η =
      fun τ ↦ Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ η) := by rfl
@[simp, grind =] theorem continuousSteeringInput_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t : ℝ) (η : n → ℝ) (τ : ℝ) :
    continuousSteeringInput A B t η τ = Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ η) := by rfl
/-- Continuity of `τ ↦ continuousSteeringInput A B t η τ`. -/
theorem continuous_continuousSteeringInput (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ)
    (η : n → ℝ) : Continuous (continuousSteeringInput A B t η) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have hexp : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • Aᵀ) :=
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  exact continuous_const.matrix_mulVec (hexp.matrix_mulVec continuous_const)
private def mulVecRightCLM (η : n → ℝ) : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  { toFun := fun M ↦ M *ᵥ η, map_add' := fun M N ↦ Matrix.add_mulVec M N η
    map_smul' := fun c M ↦ Matrix.smul_mulVec c M η
    cont := continuous_id.matrix_mulVec continuous_const }
private def dotProductLeftCLM (η : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  { toFun := fun v ↦ η ⬝ᵥ v, map_add' := fun u v ↦ dotProduct_add η u v
    map_smul' := fun c v ↦ by simp [dotProduct_smul]
    cont := continuous_const.dotProduct continuous_id }
private lemma clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun s ↦ L (f s)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

section InputIntegrals
variable [Fintype m]
/-- Driving `dx/dτ = A x + B u` from `x(0) = 0` with `continuousSteeringInput A B t η` produces
`continuousControllabilityGramian A B t *ᵥ η` at time `t`. -/
theorem linearVariationOfConstants_continuousSteeringInput (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t : ℝ) (η : n → ℝ) :
    linearVariationOfConstants A (fun τ ↦ B *ᵥ continuousSteeringInput A B t η τ) 0 0 t =
      continuousControllabilityGramian A B t *ᵥ η := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  let g : ℝ → Matrix n n ℝ := fun v ↦ NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)
  have hg_cont : Continuous g :=
    ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mul
      continuous_const).matrix_mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  rw [linearVariationOfConstants_def, Matrix.mulVec_zero, zero_add]
  have hcongr : (fun s : ℝ ↦
      NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ continuousSteeringInput A B t η s)) =
      fun s : ℝ ↦ mulVecRightCLM η (g (t - s)) := by
    funext s; simp only [continuousSteeringInput_apply, mulVecRightCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, g, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun v ↦ mulVecRightCLM η (g v)) t]
  simp only [sub_self, sub_zero]
  rw [(mulVecRightCLM η).intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 t),
    ← continuousControllabilityGramian_def]; rfl
/-- The `L²[0, t]` input energy of `continuousSteeringInput A B t η` equals
`η ⬝ᵥ (continuousControllabilityGramian A B t *ᵥ η)`. -/
theorem integral_dotProduct_continuousSteeringInput (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t : ℝ) (η : n → ℝ) :
    (∫ τ in (0 : ℝ)..t,
      continuousSteeringInput A B t η τ ⬝ᵥ continuousSteeringInput A B t η τ) =
      η ⬝ᵥ (continuousControllabilityGramian A B t *ᵥ η) := by
  let f : ℝ → ℝ := fun v ↦
    (Bᵀ *ᵥ (NormedSpace.exp (v • Aᵀ) *ᵥ η)) ⬝ᵥ (Bᵀ *ᵥ (NormedSpace.exp (v • Aᵀ) *ᵥ η))
  have hsub := intervalIntegral.integral_comp_sub_left f t (a := 0) (b := t)
  simp only [sub_self, sub_zero, f] at hsub
  simpa only [continuousSteeringInput_apply,
    ← dotProduct_continuousControllabilityGramian_mulVec] using hsub
private def coordCLM {ι : Type*} (j : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
private lemma intervalIntegrable_exp_mulVec_of_intervalIntegrable (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {u : ℝ → m → ℝ} {t : ℝ} (hu : IntervalIntegrable u volume 0 t) :
    IntervalIntegrable (fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) volume 0 t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have hM : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • A) * B :=
    (NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).matrix_mul continuous_const
  rw [show (fun τ ↦ NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) =
      ∑ i : n, ∑ j : m, fun s ↦
        (NormedSpace.exp ((t - s) • A) * B) i j • Pi.single (M := fun _ : n ↦ ℝ) i (u s j) by
    funext τ; ext i; rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  exact (clm_intervalIntegrable ((ContinuousLinearMap.single ℝ (fun _ : n ↦ ℝ) i).comp (coordCLM j))
    hu).continuousOn_smul (((coordCLM j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ m → ℝ) i)).continuous.comp
      hM).continuousOn
private lemma intervalIntegrable_dotProduct_steering (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t : ℝ) (η : n → ℝ) {u : ℝ → m → ℝ} (hu : IntervalIntegrable u volume 0 t) :
    IntervalIntegrable (fun τ ↦ continuousSteeringInput A B t η τ ⬝ᵥ u τ) volume 0 t := by
  rw [show (fun τ ↦ continuousSteeringInput A B t η τ ⬝ᵥ u τ) =
      ∑ j : m, fun τ ↦ continuousSteeringInput A B t η τ j * u τ j by
    funext τ; simp [dotProduct, Finset.sum_apply]]
  exact IntervalIntegrable.sum Finset.univ fun j _ ↦
    (clm_intervalIntegrable (coordCLM j) hu).continuousOn_mul
      ((coordCLM j).continuous.comp (continuous_continuousSteeringInput A B t η)).continuousOn
/-- **Exact Pythagorean energy decomposition for continuous-time steering**. -/
theorem integral_dotProduct_eq_add_sub_continuousSteeringInput (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {t : ℝ} {x η : n → ℝ} {u : ℝ → m → ℝ}
    (hu : IntervalIntegrable u volume 0 t)
    (hu2 : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ u τ) volume 0 t)
    (hη : continuousControllabilityGramian A B t *ᵥ η = x)
    (hsteer : linearVariationOfConstants A (fun τ ↦ B *ᵥ u τ) 0 0 t = x) :
    (∫ τ in (0 : ℝ)..t, u τ ⬝ᵥ u τ) = η ⬝ᵥ x + ∫ τ in (0 : ℝ)..t,
      (u τ - continuousSteeringInput A B t η τ) ⬝ᵥ (u τ - continuousSteeringInput A B t η τ) := by
  let uStar := continuousSteeringInput A B t η
  have huStar_cont : Continuous uStar := continuous_continuousSteeringInput A B t η
  have huStar2 : IntervalIntegrable (fun τ ↦ uStar τ ⬝ᵥ uStar τ) volume 0 t :=
    (huStar_cont.dotProduct huStar_cont).intervalIntegrable 0 t
  have hcross_int : IntervalIntegrable (fun τ ↦ uStar τ ⬝ᵥ u τ) volume 0 t :=
    intervalIntegrable_dotProduct_steering A B t η hu
  have hcross_eq : (∫ τ in (0 : ℝ)..t, uStar τ ⬝ᵥ u τ) = η ⬝ᵥ x := by
    have hpt : ∀ τ : ℝ, uStar τ ⬝ᵥ u τ =
        dotProductLeftCLM η (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) := fun τ ↦ by
      change (Bᵀ *ᵥ (NormedSpace.exp ((t - τ) • Aᵀ) *ᵥ η)) ⬝ᵥ u τ =
        η ⬝ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ))
      rw [show NormedSpace.exp ((t - τ) • Aᵀ) = (NormedSpace.exp ((t - τ) • A))ᵀ by
        rw [← exp_transpose, transpose_smul], dotProduct_comm, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [intervalIntegral.integral_congr fun τ _ ↦ hpt τ,
      (dotProductLeftCLM η).intervalIntegral_comp_comm
        (intervalIntegrable_exp_mulVec_of_intervalIntegrable A B hu),
      show (∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) = x by
        simpa only [linearVariationOfConstants_def, Matrix.mulVec_zero, zero_add] using hsteer]
    rfl
  have hdiff_int : (∫ τ in (0 : ℝ)..t, (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ)) =
      ((∫ τ in (0 : ℝ)..t, u τ ⬝ᵥ u τ) - 2 * (∫ τ in (0 : ℝ)..t, uStar τ ⬝ᵥ u τ)) +
        ∫ τ in (0 : ℝ)..t, uStar τ ⬝ᵥ uStar τ := by
    rw [intervalIntegral.integral_congr fun τ _ ↦ (by
        simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (u τ) (uStar τ)]; ring :
        (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ) =
          (u τ ⬝ᵥ u τ - 2 * (uStar τ ⬝ᵥ u τ)) + uStar τ ⬝ᵥ uStar τ),
      intervalIntegral.integral_add (hu2.sub (hcross_int.const_mul 2)) huStar2,
      intervalIntegral.integral_sub hu2 (hcross_int.const_mul 2),
      intervalIntegral.integral_const_mul]
  have huStar_energy : (∫ τ in (0 : ℝ)..t, uStar τ ⬝ᵥ uStar τ) = η ⬝ᵥ x := by
    rw [integral_dotProduct_continuousSteeringInput, hη]
  linarith
/-- **Minimum reachability energy theorem**: when `P(t) = continuousControllabilityGramian A B t`
is positive definite (`0 ≤ t`), `u* = continuousSteeringInput A B t (P(t)⁻¹ *ᵥ x)` steers `0` to
`x` at time `t` with minimal `L²[0, t]` energy `x ⬝ᵥ (P(t)⁻¹ *ᵥ x)`. -/
theorem le_integral_dotProduct_of_linearVariationOfConstants_eq {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hP : (continuousControllabilityGramian A B t).PosDef) (x : n → ℝ) :
    (linearVariationOfConstants A
        (fun τ ↦ B *ᵥ continuousSteeringInput A B t
          ((continuousControllabilityGramian A B t)⁻¹ *ᵥ x) τ) 0 0 t = x ∧
      (∫ τ in (0 : ℝ)..t,
        continuousSteeringInput A B t ((continuousControllabilityGramian A B t)⁻¹ *ᵥ x) τ ⬝ᵥ
          continuousSteeringInput A B t ((continuousControllabilityGramian A B t)⁻¹ *ᵥ x) τ) =
        x ⬝ᵥ ((continuousControllabilityGramian A B t)⁻¹ *ᵥ x)) ∧
      ∀ u : ℝ → m → ℝ, IntervalIntegrable u volume 0 t →
        IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ u τ) volume 0 t →
        linearVariationOfConstants A (fun τ ↦ B *ᵥ u τ) 0 0 t = x →
        x ⬝ᵥ ((continuousControllabilityGramian A B t)⁻¹ *ᵥ x) ≤
          ∫ τ in (0 : ℝ)..t, u τ ⬝ᵥ u τ := by
  let P := continuousControllabilityGramian A B t; let η := P⁻¹ *ᵥ x
  have hPη : P *ᵥ η = x := by
    dsimp [η]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp
      hP.isUnit), Matrix.one_mulVec]
  refine ⟨⟨by rw [linearVariationOfConstants_continuousSteeringInput, hPη],
    by rw [integral_dotProduct_continuousSteeringInput, hPη]; exact dotProduct_comm η x⟩,
    fun u hu hu2 hsteer ↦ ?_⟩
  linarith [integral_dotProduct_eq_add_sub_continuousSteeringInput A B hu hu2 hPη hsteer,
    intervalIntegral.integral_nonneg (μ := volume) ht fun τ _ ↦ dotProduct_self_nonneg
      (u τ - continuousSteeringInput A B t η τ), dotProduct_comm η x]
end InputIntegrals

/-- **Continuous-time output observability energy identity**. -/
theorem integral_dotProduct_mulVec_exp_eq_observability_energy [Fintype p] (A : Matrix n n ℝ)
    (C : Matrix p n ℝ) (t : ℝ) (x₀ : n → ℝ) :
    (∫ τ in (0 : ℝ)..t,
      (C *ᵥ (NormedSpace.exp (τ • A) *ᵥ x₀)) ⬝ᵥ (C *ᵥ (NormedSpace.exp (τ • A) *ᵥ x₀))) =
      x₀ ⬝ᵥ (continuousObservabilityGramian A C t *ᵥ x₀) :=
  (dotProduct_continuousObservabilityGramian_mulVec A C t x₀).symm
end ContinuousEnergies

/-! ### 4. Square-Root Balanced Truncation, Pencil Eigendirections, and Stability -/

section BalancedTruncationDefs
variable {n m p p_R p_L r : Type*}
/-- Right balancing projection matrix `T := R * Z_r * diagonal (fun i ↦ ((δ i)⁻¹).sqrt)`. -/
def btRightProj [Fintype p_R] [Fintype r] [DecidableEq r]
    (R : Matrix n p_R ℝ) (Z_r : Matrix p_R r ℝ) (δ : r → ℝ) : Matrix n r ℝ :=
  R * Z_r * diagonal (fun i ↦ ((δ i)⁻¹).sqrt)
theorem btRightProj_def [Fintype p_R] [Fintype r] [DecidableEq r]
    (R : Matrix n p_R ℝ) (Z_r : Matrix p_R r ℝ) (δ : r → ℝ) :
    btRightProj R Z_r δ = R * Z_r * diagonal (fun i ↦ ((δ i)⁻¹).sqrt) := by rfl
@[simp, grind =]
theorem btRightProj_apply [Fintype p_R] [Fintype r] [DecidableEq r]
    (R : Matrix n p_R ℝ) (Z_r : Matrix p_R r ℝ) (δ : r → ℝ) (i : n) (j : r) :
    btRightProj R Z_r δ i j = (R * Z_r) i j * ((δ j)⁻¹).sqrt := by
  rw [btRightProj_def, Matrix.mul_diagonal]
/-- Left balancing projection matrix `S := diagonal (fun i ↦ ((δ i)⁻¹).sqrt) * U_rᵀ * Lᵀ`. -/
def btLeftProj [Fintype p_L] [Fintype r] [DecidableEq r]
    (L : Matrix n p_L ℝ) (U_r : Matrix p_L r ℝ) (δ : r → ℝ) : Matrix r n ℝ :=
  diagonal (fun i ↦ ((δ i)⁻¹).sqrt) * U_rᵀ * Lᵀ
theorem btLeftProj_def [Fintype p_L] [Fintype r] [DecidableEq r]
    (L : Matrix n p_L ℝ) (U_r : Matrix p_L r ℝ) (δ : r → ℝ) :
    btLeftProj L U_r δ = diagonal (fun i ↦ ((δ i)⁻¹).sqrt) * U_rᵀ * Lᵀ := by rfl
@[simp, grind =]
theorem btLeftProj_apply [Fintype p_L] [Fintype r] [DecidableEq r]
    (L : Matrix n p_L ℝ) (U_r : Matrix p_L r ℝ) (δ : r → ℝ) (i : r) (j : n) :
    btLeftProj L U_r δ i j = ((δ i)⁻¹).sqrt * (U_rᵀ * Lᵀ) i j := by
  rw [btLeftProj_def, Matrix.mul_assoc, Matrix.diagonal_mul]
/-- Reduced state matrix `Â := S * A * T` under Petrov–Galerkin projection `(S, T)`. -/
def btReducedA [Fintype n] (S : Matrix r n ℝ) (A : Matrix n n ℝ) (T : Matrix n r ℝ) :
    Matrix r r ℝ := S * A * T
theorem btReducedA_def [Fintype n] (S : Matrix r n ℝ) (A : Matrix n n ℝ) (T : Matrix n r ℝ) :
    btReducedA S A T = S * A * T := by rfl
@[simp, grind =] theorem btReducedA_apply [Fintype n] (S : Matrix r n ℝ) (A : Matrix n n ℝ)
    (T : Matrix n r ℝ) (i j : r) : btReducedA S A T i j = (S * A * T) i j := by rfl
/-- Reduced input matrix `B̂ := S * B`. -/
def btReducedB [Fintype n] (S : Matrix r n ℝ) (B : Matrix n m ℝ) : Matrix r m ℝ := S * B
theorem btReducedB_def [Fintype n] (S : Matrix r n ℝ) (B : Matrix n m ℝ) :
    btReducedB S B = S * B := by rfl
@[simp, grind =] theorem btReducedB_apply [Fintype n] (S : Matrix r n ℝ) (B : Matrix n m ℝ)
    (i : r) (j : m) : btReducedB S B i j = (S * B) i j := by rfl
/-- Reduced output matrix `Ĉ := C * T`. -/
def btReducedC [Fintype n] (C : Matrix p n ℝ) (T : Matrix n r ℝ) : Matrix p r ℝ := C * T
theorem btReducedC_def [Fintype n] (C : Matrix p n ℝ) (T : Matrix n r ℝ) :
    btReducedC C T = C * T := by rfl
@[simp, grind =] theorem btReducedC_apply [Fintype n] (C : Matrix p n ℝ) (T : Matrix n r ℝ)
    (i : p) (j : r) : btReducedC C T i j = (C * T) i j := by rfl
/-- Canonical ordered Hankel singular values `(canonicalThinSVD (Lᵀ * R)).s`. -/
def btHankelSingularValues [Fintype n] {m_L m_R : ℕ}
    (L : Matrix n (Fin m_L) ℝ) (R : Matrix n (Fin m_R) ℝ) : Fin (min m_L m_R) → ℝ :=
  (canonicalThinSVD (Lᵀ * R)).s
theorem btHankelSingularValues_def [Fintype n] {m_L m_R : ℕ}
    (L : Matrix n (Fin m_L) ℝ) (R : Matrix n (Fin m_R) ℝ) :
    btHankelSingularValues L R = (canonicalThinSVD (Lᵀ * R)).s := by rfl
@[simp, grind =] theorem btHankelSingularValues_apply [Fintype n] {m_L m_R : ℕ}
    (L : Matrix n (Fin m_L) ℝ) (R : Matrix n (Fin m_R) ℝ) (k : Fin (min m_L m_R)) :
    btHankelSingularValues L R k = (canonicalThinSVD (Lᵀ * R)).s k := by rfl
end BalancedTruncationDefs

section BalancedTruncationAlgebra
variable {n m p p_R p_L r : Type*} [Fintype n] [Fintype p_R] [Fintype p_L] [Fintype r]
  [DecidableEq r]
/-- **Biorthogonality of square-root Balanced Truncation projectors**: whenever
`U_rᵀ * (Lᵀ * R) * Z_r = diagonal δ` and `∀ i, 0 < δ i`, one has `S * T = 1`. -/
theorem btLeftProj_mul_btRightProj {R : Matrix n p_R ℝ} {L : Matrix n p_L ℝ}
    {U_r : Matrix p_L r ℝ} {Z_r : Matrix p_R r ℝ} {δ : r → ℝ}
    (hsvd : U_rᵀ * (Lᵀ * R) * Z_r = diagonal δ) (hδ : ∀ i, 0 < δ i) :
    btLeftProj L U_r δ * btRightProj R Z_r δ = 1 := by
  have hmid : btLeftProj L U_r δ * btRightProj R Z_r δ = diagonal (fun i ↦ ((δ i)⁻¹).sqrt) *
      (U_rᵀ * (Lᵀ * R) * Z_r) * diagonal (fun i ↦ ((δ i)⁻¹).sqrt) := by
    rw [btLeftProj_def, btRightProj_def]; simp only [Matrix.mul_assoc]
  rw [hmid, hsvd, diagonal_mul_diagonal, diagonal_mul_diagonal]
  convert diagonal_one (n := r) (α := ℝ) with i
  rw [show ((δ i)⁻¹).sqrt * δ i * ((δ i)⁻¹).sqrt = (((δ i)⁻¹).sqrt * ((δ i)⁻¹).sqrt) * δ i by ring,
    Real.mul_self_sqrt (inv_nonneg.mpr (hδ i).le), inv_mul_cancel₀ (hδ i).ne']
/-- Biorthogonality `S * T = 1` from `(Lᵀ * R) * Z_r = U_r * diagonal δ` and `U_rᵀ * U_r = 1`. -/
theorem btLeftProj_mul_btRightProj_of_mul_eq {R : Matrix n p_R ℝ} {L : Matrix n p_L ℝ}
    {U_r : Matrix p_L r ℝ} {Z_r : Matrix p_R r ℝ} {δ : r → ℝ}
    (hU : U_rᵀ * U_r = 1) (hMZ : (Lᵀ * R) * Z_r = U_r * diagonal δ) (hδ : ∀ i, 0 < δ i) :
    btLeftProj L U_r δ * btRightProj R Z_r δ = 1 :=
  btLeftProj_mul_btRightProj
    (by rw [Matrix.mul_assoc, hMZ, ← Matrix.mul_assoc, hU, Matrix.one_mul]) hδ
/-- Oblique projector idempotence `(T * S) * (T * S) = T * S` from biorthogonality `S * T = 1`. -/
theorem mul_self_proj_of_mul_eq_one {S : Matrix r n ℝ} {T : Matrix n r ℝ} (hST : S * T = 1) :
    (T * S) * (T * S) = T * S := by
  rw [show (T * S) * (T * S) = T * (S * T) * S by simp only [Matrix.mul_assoc], hST, Matrix.mul_one]
omit [Fintype n] in
private lemma transpose_btLeftProj_eq (L : Matrix n p_L ℝ) (U_r : Matrix p_L r ℝ) (δ : r → ℝ) :
    (btLeftProj L U_r δ)ᵀ = btRightProj L U_r δ := by
  rw [btLeftProj_def, btRightProj_def, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
/-- Fundamental reachability-Gramian intertwining `(R * Rᵀ) * Sᵀ = T * diagonal δ`. -/
theorem gramian_mul_transpose_btLeftProj {R : Matrix n p_R ℝ} {L : Matrix n p_L ℝ}
    {U_r : Matrix p_L r ℝ} {Z_r : Matrix p_R r ℝ} {δ : r → ℝ}
    (hMU : (Lᵀ * R)ᵀ * U_r = Z_r * diagonal δ) :
    (R * Rᵀ) * (btLeftProj L U_r δ)ᵀ = btRightProj R Z_r δ * diagonal δ := by
  have hMU' : Rᵀ * L * U_r = Z_r * diagonal δ := by
    simpa only [transpose_mul, transpose_transpose] using hMU
  have hcomm : diagonal δ * diagonal (fun i ↦ ((δ i)⁻¹).sqrt) =
      diagonal (fun i ↦ ((δ i)⁻¹).sqrt) * diagonal δ := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
  rw [transpose_btLeftProj_eq, btRightProj_def, btRightProj_def]
  calc (R * Rᵀ) * (L * U_r * diagonal (fun i ↦ ((δ i)⁻¹).sqrt))
      = R * (Rᵀ * L * U_r) * diagonal (fun i ↦ ((δ i)⁻¹).sqrt) := by simp only [Matrix.mul_assoc]
    _ = R * Z_r * (diagonal δ * diagonal (fun i ↦ ((δ i)⁻¹).sqrt)) := by
          rw [hMU']; simp only [Matrix.mul_assoc]
    _ = R * Z_r * diagonal (fun i ↦ ((δ i)⁻¹).sqrt) * diagonal δ := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
/-- Fundamental observability-Gramian intertwining `(L * Lᵀ) * T = Sᵀ * diagonal δ`. -/
theorem gramian_mul_btRightProj {R : Matrix n p_R ℝ} {L : Matrix n p_L ℝ}
    {U_r : Matrix p_L r ℝ} {Z_r : Matrix p_R r ℝ} {δ : r → ℝ}
    (hMZ : (Lᵀ * R) * Z_r = U_r * diagonal δ) :
    (L * Lᵀ) * btRightProj R Z_r δ = (btLeftProj L U_r δ)ᵀ * diagonal δ := by
  rw [transpose_btLeftProj_eq, ← transpose_btLeftProj_eq R Z_r δ]
  exact gramian_mul_transpose_btLeftProj
    (by simpa only [transpose_mul, transpose_transpose] using hMZ)
/-- Congruence balancing `S * (R * Rᵀ) * Sᵀ = diagonal δ` on the reduced subspace. -/
theorem btLeftProj_mul_gramian_mul_transpose {R : Matrix n p_R ℝ} {L : Matrix n p_L ℝ}
    {U_r : Matrix p_L r ℝ} {Z_r : Matrix p_R r ℝ} {δ : r → ℝ} (hU : U_rᵀ * U_r = 1)
    (hMZ : (Lᵀ * R) * Z_r = U_r * diagonal δ) (hMU : (Lᵀ * R)ᵀ * U_r = Z_r * diagonal δ)
    (hδ : ∀ i, 0 < δ i) : btLeftProj L U_r δ * (R * Rᵀ) * (btLeftProj L U_r δ)ᵀ = diagonal δ := by
  rw [Matrix.mul_assoc, gramian_mul_transpose_btLeftProj hMU, ← Matrix.mul_assoc,
    btLeftProj_mul_btRightProj_of_mul_eq hU hMZ hδ, Matrix.one_mul]
/-- Congruence balancing `Tᵀ * (L * Lᵀ) * T = diagonal δ` on the reduced subspace. -/
theorem transpose_btRightProj_mul_gramian_mul {R : Matrix n p_R ℝ} {L : Matrix n p_L ℝ}
    {U_r : Matrix p_L r ℝ} {Z_r : Matrix p_R r ℝ} {δ : r → ℝ} (hU : U_rᵀ * U_r = 1)
    (hMZ : (Lᵀ * R) * Z_r = U_r * diagonal δ) (hδ : ∀ i, 0 < δ i) :
    (btRightProj R Z_r δ)ᵀ * (L * Lᵀ) * btRightProj R Z_r δ = diagonal δ := by
  rw [Matrix.mul_assoc, gramian_mul_btRightProj hMZ, ← Matrix.mul_assoc, ← transpose_mul,
    btLeftProj_mul_btRightProj_of_mul_eq hU hMZ hδ, transpose_one, Matrix.one_mul]
/-- **Full-rank exact balancing (`r = n`)**: when `r = n` and all `δ i > 0`, `T = btRightProj R Z δ`
is invertible with inverse `S = T⁻¹`, and `T⁻¹ * P * (T⁻¹)ᵀ = diagonal δ = Tᵀ * Q * T`. -/
theorem isUnit_and_inv_btRightProj_full [DecidableEq n] {P Q : Matrix n n ℝ}
    {R : Matrix n p_R ℝ} {L : Matrix n p_L ℝ} {U : Matrix p_L n ℝ} {Z : Matrix p_R n ℝ}
    {δ : n → ℝ} (hP : P = R * Rᵀ) (hQ : Q = L * Lᵀ) (hU : Uᵀ * U = 1)
    (hMZ : (Lᵀ * R) * Z = U * diagonal δ) (hMU : (Lᵀ * R)ᵀ * U = Z * diagonal δ)
    (hδ : ∀ i, 0 < δ i) :
    IsUnit (btRightProj R Z δ) ∧ btLeftProj L U δ = (btRightProj R Z δ)⁻¹ ∧
      (btRightProj R Z δ)⁻¹ * P * ((btRightProj R Z δ)⁻¹)ᵀ = diagonal δ ∧
      (btRightProj R Z δ)ᵀ * Q * btRightProj R Z δ = diagonal δ := by
  have hST := btLeftProj_mul_btRightProj_of_mul_eq hU hMZ hδ
  have hinv : btLeftProj L U δ = (btRightProj R Z δ)⁻¹ := (Matrix.inv_eq_left_inv hST).symm
  exact ⟨isUnit_iff_exists.mpr ⟨btLeftProj L U δ, mul_eq_one_comm.mp hST, hST⟩, hinv,
    by rw [← hinv, hP]; exact btLeftProj_mul_gramian_mul_transpose hU hMZ hMU hδ,
    by rw [hQ]; exact transpose_btRightProj_mul_gramian_mul hU hMZ hδ⟩
/-- **Reduced continuous-time reachability Lyapunov equation**:
`Â * diagonal δ + diagonal δ * Âᵀ = -(B̂ * B̂ᵀ)`. -/
theorem btReducedA_mul_diagonal_add_mul_transpose [Fintype m]
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {S : Matrix r n ℝ} {T : Matrix n r ℝ} {δ : r → ℝ}
    (hPsymm : P.IsSymm) (hPS : P * Sᵀ = T * diagonal δ) (hLyap : A * P + P * Aᵀ = -(B * Bᵀ)) :
    btReducedA S A T * diagonal δ + diagonal δ * (btReducedA S A T)ᵀ =
      -(btReducedB S B * (btReducedB S B)ᵀ) := by
  have hSP : S * P = diagonal δ * Tᵀ := by
    simpa only [transpose_mul, transpose_transpose, diagonal_transpose, hPsymm.eq] using
      congrArg transpose hPS
  have hlhs : S * (A * P + P * Aᵀ) * Sᵀ =
      btReducedA S A T * diagonal δ + diagonal δ * (btReducedA S A T)ᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, btReducedA_def,
      show S * (A * P) * Sᵀ = S * A * (P * Sᵀ) by simp only [Matrix.mul_assoc], hPS,
      show S * (P * Aᵀ) * Sᵀ = (S * P) * Aᵀ * Sᵀ by simp only [Matrix.mul_assoc], hSP,
      show (S * A * T)ᵀ = Tᵀ * Aᵀ * Sᵀ by simp only [transpose_mul, Matrix.mul_assoc]]
    simp only [Matrix.mul_assoc]
  rw [← hlhs, hLyap, btReducedB_def, transpose_mul, Matrix.mul_neg, Matrix.neg_mul]
  simp only [Matrix.mul_assoc]
/-- **Reduced continuous-time observability Lyapunov equation**:
`Âᵀ * diagonal δ + diagonal δ * Â = -(Ĉᵀ * Ĉ)`. -/
theorem transpose_btReducedA_mul_diagonal_add_mul [Fintype p]
    {A Q : Matrix n n ℝ} {C : Matrix p n ℝ} {S : Matrix r n ℝ} {T : Matrix n r ℝ} {δ : r → ℝ}
    (hQsymm : Q.IsSymm) (hQT : Q * T = Sᵀ * diagonal δ) (hLyap : Aᵀ * Q + Q * A = -(Cᵀ * C)) :
    (btReducedA S A T)ᵀ * diagonal δ + diagonal δ * btReducedA S A T =
      -((btReducedC C T)ᵀ * btReducedC C T) := by
  simpa only [btReducedA_def, btReducedB_def, btReducedC_def, transpose_mul, transpose_transpose,
    Matrix.mul_assoc] using btReducedA_mul_diagonal_add_mul_transpose (A := Aᵀ) (B := Cᵀ)
      (S := Tᵀ) (T := Sᵀ) hQsymm (by simpa only [transpose_transpose] using hQT)
      (by simpa only [transpose_transpose] using hLyap)
/-- When `Â = btReducedA S A T` is Hurwitz stable, its infinite-horizon Gramians both equal
`diagonal δ`. -/
theorem IsHurwitzStable.infiniteGramians_btReduced_eq_diagonal [Fintype m] [Fintype p]
    {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {S : Matrix r n ℝ} {T : Matrix n r ℝ} {δ : r → ℝ} (hPsymm : P.IsSymm) (hQsymm : Q.IsSymm)
    (hPS : P * Sᵀ = T * diagonal δ) (hQT : Q * T = Sᵀ * diagonal δ)
    (hLyapP : A * P + P * Aᵀ = -(B * Bᵀ)) (hLyapQ : Aᵀ * Q + Q * A = -(Cᵀ * C))
    (hHurwitz : (btReducedA S A T).IsHurwitzStable) :
    infiniteControllabilityGramian (btReducedA S A T) (btReducedB S B) = diagonal δ ∧
      infiniteObservabilityGramian (btReducedA S A T) (btReducedC C T) = diagonal δ :=
  ⟨(hHurwitz.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
      (btReducedA_mul_diagonal_add_mul_transpose hPsymm hPS hLyapP)).symm,
   (hHurwitz.eq_infiniteObservabilityGramian_of_transpose_mul_add_mul_eq
      (transpose_btReducedA_mul_diagonal_add_mul hQsymm hQT hLyapQ)).symm⟩
end BalancedTruncationAlgebra

section PencilAndRayleigh
variable {n p_L : Type*} [Fintype n] [DecidableEq n] [Fintype p_L]
/-- **Matrix pencil eigendirections from square-root factors**: for positive definite `P = R * Rᵀ`
and `Q = L * Lᵀ` with `(Lᵀ * R) * Z = U * diagonal δ`, `V = R * Z` is a `P⁻¹`-orthonormal
eigenbasis of `(Q, P⁻¹)` with eigenvalues `δ k ^ 2`. -/
theorem isPencilEigenbasis_bt_factors {P Q R : Matrix n n ℝ} {L : Matrix n p_L ℝ}
    {U : Matrix p_L n ℝ} {Z : Matrix n n ℝ} {δ : n → ℝ} (hP_eq : P = R * Rᵀ) (hP : P.PosDef)
    (hQ_eq : Q = L * Lᵀ) (hU : Uᵀ * U = 1) (hZ : Zᵀ * Z = 1) (hMZ : (Lᵀ * R) * Z = U * diagonal δ) :
    IsPencilEigenbasis Q P⁻¹ (R * Z) (fun k ↦ δ k ^ 2) := by
  have hPdet : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit).ne_zero
  have hR_unit : IsUnit R.det :=
    isUnit_iff_ne_zero.mpr fun h0 ↦ hPdet (by rw [hP_eq, det_mul, h0, zero_mul])
  have hRT_unit : IsUnit Rᵀ.det := by rwa [det_transpose]
  have hPinv : P⁻¹ = (Rᵀ)⁻¹ * R⁻¹ := Matrix.inv_eq_right_inv (by
    calc P * ((Rᵀ)⁻¹ * R⁻¹) = R * (Rᵀ * (Rᵀ)⁻¹) * R⁻¹ := by rw [hP_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv Rᵀ hRT_unit, Matrix.mul_one,
                    Matrix.mul_nonsing_inv R hR_unit])
  have hMZT : Zᵀ * (Rᵀ * L) = diagonal δ * Uᵀ := by
    simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc] using
      congrArg transpose hMZ
  rw [isPencilEigenbasis_iff]; refine ⟨?_, ?_⟩
  · calc (R * Z)ᵀ * P⁻¹ * (R * Z) = Zᵀ * (Rᵀ * (Rᵀ)⁻¹) * (R⁻¹ * R) * Z := by
            rw [transpose_mul, hPinv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv Rᵀ hRT_unit, Matrix.nonsing_inv_mul R hR_unit]
                  simpa only [Matrix.mul_one] using hZ
  · calc (R * Z)ᵀ * Q * (R * Z) = (Zᵀ * (Rᵀ * L)) * ((Lᵀ * R) * Z) := by
            rw [transpose_mul, hQ_eq]; simp only [Matrix.mul_assoc]
      _ = diagonal (fun k ↦ δ k ^ 2) := by
            rw [hMZT, hMZ]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, diagonal_mul_diagonal]
            congr 1; funext k; ring
/-- **Generalized Rayleigh quotient maximization** for `(Q, P⁻¹)`. -/
theorem rayleigh_quotient_le_sq_of_isPencilEigenbasis {P Q V : Matrix n n ℝ} {δ : n → ℝ} {M : ℝ}
    (h : IsPencilEigenbasis Q P⁻¹ V (fun k ↦ δ k ^ 2)) (hM : ∀ k, δ k ^ 2 ≤ M) :
    (∀ x : n → ℝ, x ≠ 0 → (x ⬝ᵥ (Q *ᵥ x)) / (x ⬝ᵥ (P⁻¹ *ᵥ x)) ≤ M) ∧
      ∀ k₀ : n, ((fun i ↦ V i k₀) ⬝ᵥ (Q *ᵥ fun i ↦ V i k₀)) /
        ((fun i ↦ V i k₀) ⬝ᵥ (P⁻¹ *ᵥ fun i ↦ V i k₀)) = δ k₀ ^ 2 := by
  have ⟨hVPV, hVQV⟩ := isPencilEigenbasis_iff.mp h
  have hV_unit : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp h.isUnit
  have hquad : ∀ W : Matrix n n ℝ, ∀ c : n → ℝ, (V *ᵥ c) ⬝ᵥ (W *ᵥ (V *ᵥ c)) =
      c ⬝ᵥ ((Vᵀ * W * V) *ᵥ c) := fun W c ↦ by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨fun x hx ↦ ?_, fun k₀ ↦ ?_⟩
  · let c : n → ℝ := V⁻¹ *ᵥ x
    have hVc : V *ᵥ c = x := by
      dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mulVec]
    have hc_ne : c ≠ 0 := fun hc0 ↦ hx (by rw [← hVc, hc0, Matrix.mulVec_zero])
    have hden : x ⬝ᵥ (P⁻¹ *ᵥ x) = c ⬝ᵥ c := by rw [← hVc, hquad P⁻¹ c, hVPV, Matrix.one_mulVec]
    have hnum : x ⬝ᵥ (Q *ᵥ x) = ∑ k : n, δ k ^ 2 * (c k * c k) := by
      rw [← hVc, hquad Q c, hVQV]; simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := Function.ne_iff.mp hc_ne
    have hcc_pos : 0 < c ⬝ᵥ c := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (c i))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
    rw [div_le_iff₀ (by rwa [hden]), hnum, hden, show M * (c ⬝ᵥ c) = ∑ k : n, M * (c k * c k) by
      rw [← Finset.mul_sum]; rfl]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hM k) (mul_self_nonneg _)
  · rw [h.mulVec_col k₀, dotProduct_smul, smul_eq_mul, h.col_dotProduct_mulVec_self k₀,
      mul_one, div_one]
end PencilAndRayleigh

section PerneboSilverman
/-- Truncating any `CompactSVD` `D` of `Lᵀ * R` to its leading `r ≤ K` singular triplets yields
orthonormal factors satisfying `(Lᵀ * R) * Z_r = U_r * diagonal δ` and
`(Lᵀ * R)ᵀ * U_r = Z_r * diagonal δ`. -/
theorem CompactSVD.IsCompactSVD.submatrix_truncation {n : Type*} [Fintype n]
    {m_L m_R K r : ℕ} {D : CompactSVD m_L m_R K}
    {L : Matrix n (Fin m_L) ℝ} {R : Matrix n (Fin m_R) ℝ}
    (hD : D.IsCompactSVD (Lᵀ * R)) (hr : r ≤ K) :
    (D.U.submatrix id (Fin.castLE hr))ᵀ * (D.U.submatrix id (Fin.castLE hr)) = 1 ∧
      (D.V.submatrix id (Fin.castLE hr))ᵀ * (D.V.submatrix id (Fin.castLE hr)) = 1 ∧
      (Lᵀ * R) * (D.V.submatrix id (Fin.castLE hr)) =
        (D.U.submatrix id (Fin.castLE hr)) * diagonal (D.s ∘ Fin.castLE hr) ∧
      (Lᵀ * R)ᵀ * (D.U.submatrix id (Fin.castLE hr)) =
        (D.V.submatrix id (Fin.castLE hr)) * diagonal (D.s ∘ Fin.castLE hr) := by
  have ⟨hU, hV, _, _⟩ := (CompactSVD.isCompactSVD_iff D (Lᵀ * R)).mp hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hU (Fin.castLE hr i)) (Fin.castLE hr j)
  · ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congr_fun (congr_fun hV (Fin.castLE hr i)) (Fin.castLE hr j)
  · ext i j; rw [Matrix.mul_diagonal]; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
      using congr_fun (hD.mulVec_col_V (Fin.castLE hr j)) i
  · ext i j; rw [Matrix.mul_diagonal]; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
      using congr_fun (hD.transpose_mulVec_col_U (Fin.castLE hr j)) i
private lemma map_diagonal_ofReal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (diagonal d).map (algebraMap ℝ ℂ) = diagonal (fun i ↦ (d i : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij]
private lemma map_obs_lyap_complex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M P : Matrix ι ι ℝ} {G : Matrix κ ι ℝ} (h : Mᵀ * P + P * M = -(Gᵀ * G)) :
    (M.map (algebraMap ℝ ℂ))ᵀ * P.map (algebraMap ℝ ℂ) +
      P.map (algebraMap ℝ ℂ) * M.map (algebraMap ℝ ℂ) =
      -((G.map (algebraMap ℝ ℂ))ᵀ * G.map (algebraMap ℝ ℂ)) := by
  have hm := congrArg (Matrix.map · (algebraMap ℝ ℂ)) h
  rwa [Matrix.map_add _ (map_add _), Matrix.map_neg _ (map_neg _), Matrix.map_mul,
    Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.transpose_map] at hm
private lemma map_ctrl_lyap_complex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {M P : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} (h : M * P + P * Mᵀ = -(B * Bᵀ)) :
    M.map (algebraMap ℝ ℂ) * P.map (algebraMap ℝ ℂ) +
      P.map (algebraMap ℝ ℂ) * (M.map (algebraMap ℝ ℂ))ᵀ =
      -(B.map (algebraMap ℝ ℂ) * (B.map (algebraMap ℝ ℂ))ᵀ) := by
  simpa only [Matrix.transpose_map, transpose_transpose] using
    map_obs_lyap_complex (M := Mᵀ) (G := Bᵀ) (by simpa only [transpose_transpose] using h)
private lemma weighted_hermitian_dissipation {r m : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    {M : Matrix r r ℝ} {G : Matrix m r ℝ} {δ : r → ℝ}
    (hLyap : Mᵀ * diagonal δ + diagonal δ * M = -(Gᵀ * G))
    {z : ℂ} {v : r → ℂ} (heig : M.map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    2 * z.re * (∑ i : r, δ i * Complex.normSq (v i)) =
      -∑ k : m, Complex.normSq ((G.map (algebraMap ℝ ℂ) *ᵥ v) k) := by
  set M_c := M.map (algebraMap ℝ ℂ); set G_c := G.map (algebraMap ℝ ℂ)
  let D_c : Matrix r r ℂ := diagonal (fun i ↦ (δ i : ℂ))
  have hquad : star v ⬝ᵥ ((M_cᵀ * D_c + D_c * M_c) *ᵥ v) = star v ⬝ᵥ (-(G_cᵀ * G_c) *ᵥ v) := by
    rw [show M_cᵀ * D_c + D_c * M_c = -(G_cᵀ * G_c) by
      simpa only [D_c, map_diagonal_ofReal] using map_obs_lyap_complex hLyap]
  have hlhs : star v ⬝ᵥ ((M_cᵀ * D_c + D_c * M_c) *ᵥ v) =
      (z + star z) * (∑ i : r, (δ i : ℂ) * (v i * star (v i))) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hvT : star v ᵥ* M_cᵀ = star z • star v := by
      rw [Matrix.vecMul_transpose, show M_c *ᵥ star v = star (M_c *ᵥ v) by
        ext i; simp [M_c, Matrix.mulVec, dotProduct], heig, star_smul]
    have hD : star v ⬝ᵥ (D_c *ᵥ v) = ∑ i : r, (δ i : ℂ) * (v i * star (v i)) := by
      simp only [D_c, dotProduct, mulVec_diagonal, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Matrix.dotProduct_mulVec, hvT, smul_dotProduct, smul_eq_mul, heig, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, hD]; ring
  have hrhs : star v ⬝ᵥ (-(G_cᵀ * G_c) *ᵥ v) = -∑ k : m, (G_c *ᵥ v) k * star ((G_c *ᵥ v) k) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show star v ᵥ* G_cᵀ = star (G_c *ᵥ v) by
        ext k; simp [G_c, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]]
    simp only [dotProduct, Pi.star_apply, mul_comm]
  rw [hlhs, hrhs] at hquad
  have hnv : ∀ i : r, (δ i : ℂ) * (v i * star (v i)) = ↑(δ i * Complex.normSq (v i)) :=
    fun i ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_mul]
  have hnG : ∀ k : m, (G_c *ᵥ v) k * star ((G_c *ᵥ v) k) = ↑(Complex.normSq ((G_c *ᵥ v) k)) :=
    fun k ↦ by rw [Complex.star_def, Complex.mul_conj]
  have hzz : z + star z = ↑(2 * z.re) := by rw [Complex.star_def, Complex.add_conj]
  simpa only [hnv, hnG, hzz, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    Complex.ofReal_re] using congrArg Complex.re hquad
/-- **Unconditional dissipativity of standard Balanced Truncation**: whenever
`Âᵀ * diagonal δ + diagonal δ * Â = -(Ĉᵀ * Ĉ)` with `∀ i, 0 < δ i`, every complex root `z` of
`Â.charpoly` satisfies `z.re ≤ 0`. -/
theorem re_nonpos_of_aeval_charpoly_btReducedA {r p : Type*} [Fintype r] [DecidableEq r]
    [Fintype p] {A_red : Matrix r r ℝ} {C_red : Matrix p r ℝ} {δ : r → ℝ} (hδ : ∀ i, 0 < δ i)
    (hLyap : A_redᵀ * diagonal δ + diagonal δ * A_red = -(C_redᵀ * C_red))
    {z : ℂ} (hz : aeval z A_red.charpoly = 0) : z.re ≤ 0 := by
  have haeval : aeval z A_red.charpoly = (A_red.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v, hv, hsub⟩ := hz
  have hdiss := weighted_hermitian_dissipation hLyap
    (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hsub)).symm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv
  have hpos_sum : 0 < ∑ i : r, δ i * Complex.normSq (v i) :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hδ i).le (Complex.normSq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hδ i₀) (Complex.normSq_pos.mpr hi₀)⟩
  have hrhs_le : -∑ k : p, Complex.normSq ((C_red.map (algebraMap ℝ ℂ) *ᵥ v) k) ≤ 0 :=
    neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  nlinarith
private lemma exists_joint_im_eigenvector {m p : Type*} [Fintype m] [Fintype p] {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℝ} {B_r : Matrix (Fin r) m ℝ} {C_r : Matrix p (Fin r) ℝ}
    {δ : Fin r → ℝ} (hpos : ∀ i, 0 < δ i)
    (hRedP : M * diagonal δ + diagonal δ * Mᵀ = -(B_r * B_rᵀ))
    (hRedQ : Mᵀ * diagonal δ + diagonal δ * M = -(C_rᵀ * C_r))
    {z : ℂ} (hre : z.re = 0) {v₀ : Fin r → ℂ} (hv₀ : v₀ ≠ 0)
    (heig₀ : M.map (algebraMap ℝ ℂ) *ᵥ v₀ = z • v₀) :
    ∃ (v : Fin r → ℂ) (i₀ : Fin r), v ≠ 0 ∧ M.map (algebraMap ℝ ℂ) *ᵥ v = z • v ∧
      diagonal (fun i ↦ (δ i : ℂ)) *ᵥ v = (δ i₀ : ℂ) • v ∧
      C_r.map (algebraMap ℝ ℂ) *ᵥ v = 0 ∧ (B_r.map (algebraMap ℝ ℂ))ᵀ *ᵥ v = 0 := by
  set M_c := M.map (algebraMap ℝ ℂ); set B_c := B_r.map (algebraMap ℝ ℂ)
  set C_c := C_r.map (algebraMap ℝ ℂ)
  let D_r : Matrix (Fin r) (Fin r) ℂ := diagonal (fun i ↦ (δ i : ℂ))
  have hRedP_c : M_c * D_r + D_r * M_cᵀ = -(B_c * B_cᵀ) := by
    simpa only [D_r, map_diagonal_ofReal] using map_ctrl_lyap_complex hRedP
  have hRedQ_c : M_cᵀ * D_r + D_r * M_c = -(C_cᵀ * C_c) := by
    simpa only [D_r, map_diagonal_ofReal] using map_obs_lyap_complex hRedQ
  have hstep : ∀ u : Fin r → ℂ, M_c *ᵥ u = z • u →
      C_c *ᵥ u = 0 ∧ B_cᵀ *ᵥ (D_r *ᵥ u) = 0 ∧ M_c *ᵥ ((D_r * D_r) *ᵥ u) = z • ((D_r * D_r) *ᵥ u) :=
    fun u hu ↦ by
      have hd₁ := weighted_hermitian_dissipation hRedQ hu
      rw [hre, mul_zero, zero_mul, eq_comm, neg_eq_zero] at hd₁
      have hCu : C_c *ᵥ u = 0 := by
        ext k; simp only [Pi.zero_apply]; exact Complex.normSq_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hd₁ k
            (Finset.mem_univ k))
      have hMTu : M_cᵀ *ᵥ (D_r *ᵥ u) = (-z) • (D_r *ᵥ u) := by
        have hq := congrArg (· *ᵥ u) hRedQ_c
        rw [Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hCu, Matrix.mulVec_zero, neg_zero, hu, Matrix.mulVec_smul] at hq
        simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hq
      have hd₂ := weighted_hermitian_dissipation
        (show (Mᵀ)ᵀ * diagonal δ + diagonal δ * Mᵀ = -((B_rᵀ)ᵀ * B_rᵀ) by
          simpa only [transpose_transpose] using hRedP)
        (by simpa only [M_c, Matrix.transpose_map] using hMTu)
      rw [Complex.neg_re, hre, neg_zero, mul_zero, zero_mul, eq_comm, neg_eq_zero] at hd₂
      have hBTu : B_cᵀ *ᵥ (D_r *ᵥ u) = 0 := by
        ext k; simp only [Pi.zero_apply]
        simpa only [B_c, Matrix.transpose_map] using Complex.normSq_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hd₂ k
            (Finset.mem_univ k))
      have hp := congrArg (· *ᵥ (D_r *ᵥ u)) hRedP_c
      rw [Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hBTu, Matrix.mulVec_zero, neg_zero, hMTu, Matrix.mulVec_smul,
        neg_smul] at hp
      exact ⟨hCu, hBTu, by
        rw [← Matrix.mulVec_mulVec]; exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hp)⟩
  classical
  let suppCard : (Fin r → ℂ) → ℕ := fun u ↦ (Finset.univ.filter fun i ↦ u i ≠ 0).card
  have hex_card : ∃ c : ℕ, ∃ u : Fin r → ℂ, u ≠ 0 ∧ M_c *ᵥ u = z • u ∧ suppCard u = c :=
    ⟨suppCard v₀, v₀, hv₀, heig₀, rfl⟩
  obtain ⟨v, hv_ne, hv_eig, hv_card⟩ := Nat.find_spec hex_card
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
  let v' : Fin r → ℂ := (D_r * D_r) *ᵥ v - ((δ i₀ : ℂ) ^ 2) • v
  have hv'_eig : M_c *ᵥ v' = z • v' := by
    dsimp [v']; rw [Matrix.mulVec_sub, (hstep v hv_eig).2.2, Matrix.mulVec_smul, hv_eig, smul_sub,
      smul_comm z ((δ i₀ : ℂ) ^ 2) v]
  have hv'_apply : ∀ i : Fin r, v' i = ((δ i : ℂ) ^ 2 - (δ i₀ : ℂ) ^ 2) * v i := fun i ↦ by
    dsimp [v', D_r]; rw [diagonal_mul_diagonal, mulVec_diagonal]; ring
  have hv'_zero : v' = 0 := by
    by_contra hv'_ne
    have hsub : (Finset.univ.filter fun i ↦ v' i ≠ 0) ⊂ (Finset.univ.filter fun i ↦ v i ≠ 0) := by
      rw [Finset.ssubset_iff_subset_ne]; refine ⟨fun i hi ↦ ?_, fun h_eq ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact fun hvi ↦ hi (by rw [hv'_apply, hvi, mul_zero])
      · have hi₀_in : i₀ ∈ Finset.univ.filter (fun i ↦ v i ≠ 0) := by simp [hi₀]
        rw [← h_eq] at hi₀_in; simp [hv'_apply] at hi₀_in
    exact Nat.find_min hex_card (hv_card ▸ Finset.card_lt_card hsub) ⟨v', hv'_ne, hv'_eig, rfl⟩
  have hv_D : D_r *ᵥ v = (δ i₀ : ℂ) • v := by
    ext i; simp only [D_r, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hvi : v i = 0
    · simp [hvi]
    · have hz_i : ((δ i : ℂ) ^ 2 - (δ i₀ : ℂ) ^ 2) * v i = 0 := by rw [← hv'_apply i, hv'_zero]; rfl
      have hsq : δ i ^ 2 = δ i₀ ^ 2 := by
        exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz_i).resolve_right hvi)
      rw [(sq_eq_sq₀ (hpos i).le (hpos i₀).le).mp hsq]
  have ⟨hCv, hBT_Dv, _⟩ := hstep v hv_eig; rw [hv_D, Matrix.mulVec_smul] at hBT_Dv
  exact ⟨v, i₀, hv_ne, hv_eig, hv_D, hCv,
    (smul_eq_zero.mp hBT_Dv).resolve_left (Complex.ofReal_ne_zero.mpr (hpos i₀).ne')⟩
private lemma lyap_shift_vec {n p : Type*} [Fintype n] [Fintype p]
    {M Q : Matrix n n ℂ} {C : Matrix p n ℂ} {x y : n → ℂ} {z s : ℂ}
    (hLyap : Mᵀ * Q + Q * M = -(Cᵀ * C)) (hCx : C *ᵥ x = 0) (hQx : Q *ᵥ x = s • y) :
    Q *ᵥ (M *ᵥ x - z • x) = -s • (Mᵀ *ᵥ y + z • y) := by
  have hm := congrArg (· *ᵥ x) hLyap
  rw [Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hCx, Matrix.mulVec_zero, neg_zero, hQx, Matrix.mulVec_smul] at hm
  rw [Matrix.mulVec_sub, show Q *ᵥ (M *ᵥ x) = -s • (Mᵀ *ᵥ y) by
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_right hm, Matrix.mulVec_smul, hQx]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- **Pernebo–Silverman Stability Theorem (1982)**: under a Hankel spectral gap at truncation rank
`r ≤ K`, `Â` is Hurwitz stable and its infinite-horizon Gramians equal
`diagonal (D.s ∘ Fin.castLE hr)`. -/
theorem IsHurwitzStable.btReducedA_of_spectral_gap
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {m_L m_R K r : ℕ} {A P Q : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix n (Fin m_R) ℝ} {L : Matrix n (Fin m_L) ℝ} {D : CompactSVD m_L m_R K}
    (hA : A.IsHurwitzStable) (hP_eq : P = R * Rᵀ) (hQ_eq : Q = L * Lᵀ)
    (hLyapP : A * P + P * Aᵀ = -(B * Bᵀ)) (hLyapQ : Aᵀ * Q + Q * A = -(Cᵀ * C))
    (hD : D.IsCompactSVD (Lᵀ * R)) (hr : r ≤ K)
    (hpos : ∀ i : Fin r, 0 < D.s (Fin.castLE hr i))
    (hgap : ∀ (i : Fin r) (j : Fin K), r ≤ (j : ℕ) → D.s (Fin.castLE hr i) ≠ D.s j) :
    let U_r := D.U.submatrix id (Fin.castLE hr)
    let Z_r := D.V.submatrix id (Fin.castLE hr)
    let δ := D.s ∘ Fin.castLE hr
    let S := btLeftProj L U_r δ
    let T := btRightProj R Z_r δ
    (btReducedA S A T).IsHurwitzStable ∧
      infiniteControllabilityGramian (btReducedA S A T) (btReducedB S B) = diagonal δ ∧
      infiniteObservabilityGramian (btReducedA S A T) (btReducedC C T) = diagonal δ := by
  intro U_r Z_r δ S T
  have ⟨hUr, _, hMZ, hMU⟩ := hD.submatrix_truncation hr
  have ⟨hDU, hDV, hDs_nn, hDeval⟩ := (CompactSVD.isCompactSVD_iff D (Lᵀ * R)).mp hD
  have hPsymm : P.IsSymm := by rw [hP_eq]; simp [Matrix.IsSymm]
  have hQsymm : Q.IsSymm := by rw [hQ_eq]; simp [Matrix.IsSymm]
  have hST : S * T = 1 := btLeftProj_mul_btRightProj_of_mul_eq hUr hMZ hpos
  have hPS : P * Sᵀ = T * diagonal δ := hP_eq ▸ gramian_mul_transpose_btLeftProj hMU
  have hQT : Q * T = Sᵀ * diagonal δ := hQ_eq ▸ gramian_mul_btRightProj hMZ
  have hRedP := btReducedA_mul_diagonal_add_mul_transpose hPsymm hPS hLyapP
  have hRedQ := transpose_btReducedA_mul_diagonal_add_mul hQsymm hQT hLyapQ
  have hHurwitz : (btReducedA S A T).IsHurwitzStable := by
    rw [isHurwitzStable_iff]; intro z hz
    rcases lt_or_eq_of_le (re_nonpos_of_aeval_charpoly_btReducedA hpos hRedQ hz) with hlt | hre0
    · exact hlt
    · exfalso
      have haeval : aeval z (btReducedA S A T).charpoly =
          ((btReducedA S A T).map (algebraMap ℝ ℂ)).charpoly.eval z := by
        rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
      obtain ⟨v₀, hv₀, hsub₀⟩ := hz
      obtain ⟨v, i₀, hv_ne, hv_eig, hv_D, hCv, hBT_v⟩ :=
        exists_joint_im_eigenvector hpos hRedP hRedQ hre0 hv₀
          (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hsub₀)).symm
      set σ : ℝ := δ i₀; have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos i₀).ne'
      set A_c := A.map (algebraMap ℝ ℂ); set B_c := B.map (algebraMap ℝ ℂ)
      set C_c := C.map (algebraMap ℝ ℂ); set P_c := P.map (algebraMap ℝ ℂ)
      set Q_c := Q.map (algebraMap ℝ ℂ); set S_c := S.map (algebraMap ℝ ℂ)
      set T_c := T.map (algebraMap ℝ ℂ); set L_c := L.map (algebraMap ℝ ℂ)
      set R_c := R.map (algebraMap ℝ ℂ); set x : n → ℂ := T_c *ᵥ v; set y : n → ℂ := S_cᵀ *ᵥ v
      have hST_c : S_c * T_c = 1 := by
        simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using
          congrArg (Matrix.map · (algebraMap ℝ ℂ)) hST
      have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne (by
        rw [show v = S_c *ᵥ x by rw [Matrix.mulVec_mulVec, hST_c, Matrix.one_mulVec], hx0,
          Matrix.mulVec_zero])
      have hv_D' : diagonal (fun i ↦ (δ i : ℂ)) *ᵥ v = (σ : ℂ) • v := hv_D
      have hPy : P_c *ᵥ y = (σ : ℂ) • x := by
        change P_c *ᵥ (S_cᵀ *ᵥ v) = (σ : ℂ) • (T_c *ᵥ v)
        rw [Matrix.mulVec_mulVec, show P_c * S_cᵀ = T_c * diagonal (fun i ↦ (δ i : ℂ)) by
          simpa only [Matrix.map_mul, Matrix.transpose_map, map_diagonal_ofReal] using
            congrArg (Matrix.map · (algebraMap ℝ ℂ)) hPS, ← Matrix.mulVec_mulVec, hv_D',
          Matrix.mulVec_smul]
      have hQx : Q_c *ᵥ x = (σ : ℂ) • y := by
        change Q_c *ᵥ (T_c *ᵥ v) = (σ : ℂ) • (S_cᵀ *ᵥ v)
        rw [Matrix.mulVec_mulVec, show Q_c * T_c = S_cᵀ * diagonal (fun i ↦ (δ i : ℂ)) by
          simpa only [Matrix.map_mul, Matrix.transpose_map, map_diagonal_ofReal] using
            congrArg (Matrix.map · (algebraMap ℝ ℂ)) hQT, ← Matrix.mulVec_mulVec, hv_D',
          Matrix.mulVec_smul]
      have hCx : C_c *ᵥ x = 0 := by
        change C_c *ᵥ (T_c *ᵥ v) = 0; rw [Matrix.mulVec_mulVec]
        simpa only [btReducedC_def, Matrix.map_mul] using hCv
      have hBTy : B_cᵀ *ᵥ y = 0 := by
        change B_cᵀ *ᵥ (S_cᵀ *ᵥ v) = 0; rw [Matrix.mulVec_mulVec]
        simpa only [btReducedB_def, Matrix.map_mul, transpose_mul] using hBT_v
      set e : n → ℂ := A_c *ᵥ x - z • x; set f : n → ℂ := A_cᵀ *ᵥ y + z • y
      have hQe : Q_c *ᵥ e = -(σ : ℂ) • f := lyap_shift_vec (map_obs_lyap_complex hLyapQ) hCx hQx
      have hPf : P_c *ᵥ f = -(σ : ℂ) • e := by
        simpa only [transpose_transpose, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] using
          lyap_shift_vec (M := A_cᵀ) (Q := P_c) (C := B_cᵀ) (z := -z)
            (by simpa only [transpose_transpose] using map_ctrl_lyap_complex hLyapP) hBTy hPy
      have hPQe : P_c *ᵥ (Q_c *ᵥ e) = ((σ : ℂ) ^ 2) • e := by
        rw [hQe, Matrix.mulVec_smul, hPf, smul_smul]; ring_nf
      have hSe : S_c *ᵥ e = 0 := by
        change S_c *ᵥ (A_c *ᵥ (T_c *ᵥ v) - z • (T_c *ᵥ v)) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          show S_c * A_c * T_c = (btReducedA S A T).map (algebraMap ℝ ℂ) by
            simp only [S_c, A_c, T_c, btReducedA_def, Matrix.map_mul],
          hv_eig, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hST_c, Matrix.one_mulVec, sub_self]
      set w : Fin m_L → ℂ := L_cᵀ *ᵥ e; set DU_c := D.U.map (algebraMap ℝ ℂ)
      have hDU_ortho : DU_cᵀ * DU_c = 1 := by
        simpa only [Matrix.map_mul, Matrix.transpose_map,
          Matrix.map_one _ (map_zero _) (map_one _)] using
          congrArg (Matrix.map · (algebraMap ℝ ℂ)) hDU
      have hMMT : (Lᵀ * R) * (Lᵀ * R)ᵀ = D.U * diagonal (fun j ↦ D.s j ^ 2) * D.Uᵀ := by
        rw [hDeval, CompactSVD.eval_def, transpose_mul, transpose_mul, transpose_transpose,
          diagonal_transpose, show D.U * diagonal D.s * D.Vᵀ * (D.V * (diagonal D.s * D.Uᵀ)) =
            D.U * diagonal D.s * (D.Vᵀ * D.V) * diagonal D.s * D.Uᵀ by simp only [Matrix.mul_assoc],
          hDV, Matrix.mul_one, Matrix.mul_assoc D.U, diagonal_mul_diagonal]
        simp only [Matrix.mul_assoc, sq]
      have hw_eig : (DU_c * diagonal (fun j ↦ (D.s j : ℂ) ^ 2) * DU_cᵀ) *ᵥ w =
          ((σ : ℂ) ^ 2) • w := by
        have hMMT_c : (L_cᵀ * R_c) * (L_cᵀ * R_c)ᵀ =
            DU_c * diagonal (fun j ↦ (D.s j : ℂ) ^ 2) * DU_cᵀ := by
          simpa only [Matrix.map_mul, Matrix.transpose_map, map_diagonal_ofReal,
            Complex.ofReal_pow] using congrArg (Matrix.map · (algebraMap ℝ ℂ)) hMMT
        calc (DU_c * diagonal (fun j ↦ (D.s j : ℂ) ^ 2) * DU_cᵀ) *ᵥ w
            = L_cᵀ *ᵥ (P_c *ᵥ (Q_c *ᵥ e)) := by
                rw [← hMMT_c, show P_c = R_c * R_cᵀ by
                    simp only [P_c, R_c, hP_eq, Matrix.map_mul, transpose_map],
                  show Q_c = L_c * L_cᵀ by
                    simp only [Q_c, L_c, hQ_eq, Matrix.map_mul, transpose_map],
                  transpose_mul, transpose_transpose]
                simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = ((σ : ℂ) ^ 2) • w := by rw [hPQe, Matrix.mulVec_smul]
      set α : Fin K → ℂ := DU_cᵀ *ᵥ w
      have hα_eig : diagonal (fun j ↦ (D.s j : ℂ) ^ 2) *ᵥ α = ((σ : ℂ) ^ 2) • α := by
        have hmul := congrArg (DU_cᵀ *ᵥ ·) hw_eig; rw [Matrix.mulVec_smul] at hmul
        simpa only [α, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDU_ortho, Matrix.one_mul] using
          hmul
      have hα_zero : α = 0 := by
        ext j; simp only [Pi.zero_apply]
        by_cases hj : (j : ℕ) < r
        · let i_j : Fin r := ⟨j.val, hj⟩
          have hSe_i := congr_fun hSe i_j
          have hS_def : S_c = diagonal (fun i : Fin r ↦ ((((δ i)⁻¹).sqrt : ℝ) : ℂ)) *
              (U_r.map (algebraMap ℝ ℂ))ᵀ * L_cᵀ := by
            simpa only [S_c, L_c, Matrix.map_mul, Matrix.transpose_map, map_diagonal_ofReal] using
              congrArg (Matrix.map · (algebraMap ℝ ℂ)) (btLeftProj_def L U_r δ)
          have hαj : ((U_r.map (algebraMap ℝ ℂ))ᵀ *ᵥ w) i_j = α j := by
            rw [← (Fin.ext rfl : Fin.castLE hr i_j = j)]
            simp [α, DU_c, U_r, Matrix.mulVec, dotProduct]
          rw [hS_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, mulVec_diagonal,
            ← Matrix.mulVec_mulVec, show L_cᵀ *ᵥ e = w from rfl, hαj, Pi.zero_apply] at hSe_i
          exact (mul_eq_zero.mp hSe_i).resolve_left
            (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (inv_pos.mpr (hpos i_j))).ne')
        · have hrow := congr_fun hα_eig j
          simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
          have hsub : ((D.s j : ℂ) ^ 2 - (σ : ℂ) ^ 2) * α j = 0 := by linear_combination hrow
          exact (mul_eq_zero.mp hsub).resolve_left fun h0 ↦ (hgap i₀ j (le_of_not_gt hj)).symm
            ((sq_eq_sq₀ (hDs_nn j) (hpos i₀).le).mp (by exact_mod_cast sub_eq_zero.mp h0))
      have hw_zero : w = 0 := (smul_eq_zero.mp (by
        rw [← hw_eig, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          show DU_cᵀ *ᵥ w = α from rfl, hα_zero, Matrix.mulVec_zero, Matrix.mulVec_zero] :
        ((σ : ℂ) ^ 2) • w = 0)).resolve_left (pow_ne_zero 2 hσ_ne)
      have hQe_zero : Q_c *ᵥ e = 0 := by
        rw [show Q_c = L_c * L_cᵀ by simp only [Q_c, L_c, hQ_eq, Matrix.map_mul, transpose_map],
          ← Matrix.mulVec_mulVec, show L_cᵀ *ᵥ e = w from rfl, hw_zero, Matrix.mulVec_zero]
      have hf_zero : f = 0 :=
        (smul_eq_zero.mp (hQe ▸ hQe_zero)).resolve_left (neg_ne_zero.mpr hσ_ne)
      have he_zero : e = 0 :=
        (smul_eq_zero.mp (hPf ▸ (by rw [hf_zero, Matrix.mulVec_zero] : P_c *ᵥ f = 0))).resolve_left
          (neg_ne_zero.mpr hσ_ne)
      linarith [(isHurwitzStable_iff_forall_eigenvector A).mp hA z x hx_ne (sub_eq_zero.mp he_zero)]
  exact ⟨hHurwitz,
    hHurwitz.infiniteGramians_btReduced_eq_diagonal hPsymm hQsymm hPS hQT hLyapP hLyapQ⟩

end PerneboSilverman

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses on `Fin 2` -/

section FinTwoWitnesses
/-- **Sharpness of the Pernebo–Silverman spectral-gap condition**: there exists a Hurwitz-stable
`Fin 2` system `(A, B, C)` with balanced infinite Gramians `P_∞ = Q_∞ = 1` and repeated positive
Hankel singular values `σ₀ = σ₁ = 1` whose rank-`1` Balanced Truncation yields `Â = 0`, which is
not Hurwitz stable. -/
theorem exists_not_isHurwitzStable_btRepeatedHsv_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ),
      let D : CompactSVD 2 2 2 := ⟨1, fun _ ↦ 1, 1⟩
      let U_1 := D.U.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
      let Z_1 := D.V.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
      let δ := D.s ∘ Fin.castLE (by decide : 1 ≤ 2)
      let S := btLeftProj (1 : Matrix (Fin 2) (Fin 2) ℝ) U_1 δ
      let T := btRightProj (1 : Matrix (Fin 2) (Fin 2) ℝ) Z_1 δ
      A.IsHurwitzStable ∧ infiniteControllabilityGramian A B = 1 ∧
        infiniteObservabilityGramian A C = 1 ∧
        D.IsCompactSVD ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) ∧
        btReducedA S A T = 0 ∧ ¬ (btReducedA S A T).IsHurwitzStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then -1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then Real.sqrt 2 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then Real.sqrt 2 else 0
  refine ⟨A, B, C, ?_⟩; dsimp only
  let D : CompactSVD 2 2 2 := ⟨1, fun _ ↦ 1, 1⟩; let δ := D.s ∘ Fin.castLE (by decide : 1 ≤ 2)
  let U_1 := D.U.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
  let Z_1 := D.V.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
  let S := btLeftProj (1 : Matrix (Fin 2) (Fin 2) ℝ) U_1 δ
  let T := btRightProj (1 : Matrix (Fin 2) (Fin 2) ℝ) Z_1 δ
  have hHurwitz : A.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff]
    constructor <;> norm_num [A, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hm2 : (-1 : ℝ) + -1 = -2 := by norm_num
  have hRedZero : btReducedA S A T = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp [S, T, U_1, Z_1, δ, D, A, btReducedA_apply, btLeftProj_apply, btRightProj_apply,
      Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hHurwitz,
    (hHurwitz.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_).symm,
    (hHurwitz.eq_infiniteObservabilityGramian_of_transpose_mul_add_mul_eq ?_).symm, ?_, hRedZero,
    hRedZero ▸ not_isHurwitzStable_zero⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Function.swap, hsq2, hm2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, Matrix.mul_apply, Function.swap, hsq2, hm2]
  · rw [CompactSVD.isCompactSVD_iff]
    exact ⟨by simp, by simp, fun _ ↦ by norm_num [D], by simp [CompactSVD.eval_def]⟩
private def tlbtM : ℝ := Real.sqrt (8 * (1 - Real.exp (-2)) / (1 - 5 * Real.exp (-2)))
private lemma exp_neg_two_bounds : (1 / 9 : ℝ) < Real.exp (-2) ∧ Real.exp (-2) < 1 / 6 := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have h1_pow : (5 / 6 : ℝ) ^ 12 < Real.exp (-2) := by
    have hp := pow_lt_pow_left₀ h1 (by norm_num) (by decide : 12 ≠ 0)
    rwa [← Real.exp_natCast_mul, show (12 : ℕ) * (-1 / 6 : ℝ) = -2 by norm_num] at hp
  have h2 : (6 / 5 : ℝ) < Real.exp (1 / 5) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 5 : ℝ) ≠ 0)]
  have h2_pow : (6 : ℝ) < Real.exp 2 := by
    have hp := pow_lt_pow_left₀ h2 (by norm_num) (by decide : 10 ≠ 0)
    rw [← Real.exp_natCast_mul, show (10 : ℕ) * (1 / 5 : ℝ) = 2 by norm_num] at hp
    linarith [show (6 : ℝ) < (6 / 5 : ℝ) ^ 10 by norm_num]
  exact ⟨lt_trans (by norm_num : (1 / 9 : ℝ) < (5 / 6 : ℝ) ^ 12) h1_pow,
    by rw [Real.exp_neg 2, one_div]; exact inv_strictAnti₀ (by norm_num) h2_pow⟩
private lemma exp_one_smul_upperTriangular (M : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then M else if i = j then -1 else 0
    NormedSpace.exp ((1 : ℝ) • A) = Real.exp (-1) •
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then M else if i = j then 1 else 0) := by
  intro A; let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then M else 0
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Real.exp (-t) • (1 + t • N)
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ E t * NormedSpace.exp (t • (-A))
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E t * A) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg_one] using (hasDerivAt_neg t).exp
    have hpoly : HasDerivAt (fun s : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • N) N t := by
      simpa using (hasDerivAt_id t).smul_const N |>.const_add 1
    refine (hexp.smul hpoly).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [E, N, A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one,
        one_ne_zero, and_self, and_false, false_and, ↓reduceIte, smul_eq_mul] <;> ring
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦
    ((hE_deriv t).mul (hasDerivAt_exp_smul_const' (-A) t)).congr_deriv
      (by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel])
  have hF10 : F 1 = F 0 := is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
    (fun s ↦ (hF_deriv s).deriv) 1 0
  have hinv : NormedSpace.exp ((1 : ℝ) • (-A)) * NormedSpace.exp ((1 : ℝ) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy])]; simp
  have hmul := congrArg (· * NormedSpace.exp ((1 : ℝ) • A)) (hF10.trans (by simp [F, E] : F 0 = 1))
  simp only [F, Matrix.mul_assoc, hinv, Matrix.mul_one, Matrix.one_mul] at hmul
  rw [← hmul]; ext i j; fin_cases i <;> fin_cases j <;> simp [E, N]
private lemma mul_diag_sqrt_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix n n ℝ) {s : n → ℝ} (hs : ∀ k, 0 ≤ s k) :
    (W * diagonal fun k ↦ (s k).sqrt) * (W * diagonal fun k ↦ (s k).sqrt)ᵀ =
      W * diagonal s * Wᵀ := by
  rw [transpose_mul, diagonal_transpose, show W * diagonal (fun k ↦ (s k).sqrt) *
      (diagonal (fun k ↦ (s k).sqrt) * Wᵀ) =
      W * (diagonal (fun k ↦ (s k).sqrt) * diagonal (fun k ↦ (s k).sqrt)) * Wᵀ by
    simp only [Matrix.mul_assoc], diagonal_mul_diagonal,
    show (fun k ↦ (s k).sqrt * (s k).sqrt) = s from funext fun k ↦ Real.mul_self_sqrt (hs k)]
/-- **Failure of stability preservation in Time-Limited Balanced Truncation**: there exists a
Hurwitz-stable `Fin 2` system `(A, B, C)` whose finite-horizon Gramians `P(1) = R * Rᵀ` and
`Q(1) = L * Lᵀ` admit an ordered thin SVD `D` of `Lᵀ * R` with strictly separated positive
time-limited Hankel singular values `δ₀ > δ₁ > 0`, yet whose rank-`1` Time-Limited Balanced
Truncation state matrix `Â` satisfies `0 < Â 0 0` and is therefore not Hurwitz stable. -/
theorem exists_not_isHurwitzStable_tlbt_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (R L : Matrix (Fin 2) (Fin 2) ℝ) (D : CompactSVD 2 2 2),
      A.IsHurwitzStable ∧ continuousControllabilityGramian A B 1 = R * Rᵀ ∧
        continuousObservabilityGramian A C 1 = L * Lᵀ ∧ D.IsOrderedThinSVD (Lᵀ * R) ∧
        0 < D.s ⟨1, by decide⟩ ∧ D.s ⟨1, by decide⟩ < D.s ⟨0, by decide⟩ ∧
        let U_1 := D.U.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
        let Z_1 := D.V.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
        let δ := D.s ∘ Fin.castLE (by decide : 1 ≤ 2)
        let A_red := btReducedA (btLeftProj L U_1 δ) A (btRightProj R Z_1 δ)
        0 < A_red 0 0 ∧ ¬ A_red.IsHurwitzStable := by
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_neg_two_bounds
  have hden_pos : 0 < 1 - 5 * Real.exp (-2) := by linarith
  have hM4 : 4 < tlbtM := by
    rw [tlbtM, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by rw [lt_div_iff₀ hden_pos]; linarith)
  have hMc : 8 * (1 - Real.exp (-2)) = tlbtM ^ 2 * (1 - 5 * Real.exp (-2)) :=
    (div_eq_iff hden_pos.ne').mp (Real.sq_sqrt (div_nonneg (by linarith) hden_pos.le)).symm
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then tlbtM else if i = j then -1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hHurwitz : A.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff]
    constructor <;> norm_num [A, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  let c : ℝ := (1 - Real.exp (-2)) / 2; let b : ℝ := tlbtM * (1 - 3 * Real.exp (-2)) / 4
  let δ₁ : ℝ := 2 * c + b; let δ₂ : ℝ := 2 * c - b
  have hb_pos : 0 < b := div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hδ₂_pos : 0 < δ₂ := by
    have hprod : ((2 * c) ^ 2 - b ^ 2) * (16 * (1 - 5 * Real.exp (-2))) =
        8 * (1 - Real.exp (-2)) * (1 - 6 * Real.exp (-2) + Real.exp (-2) ^ 2) := by
      dsimp only [c, b]; linear_combination (1 - 3 * Real.exp (-2)) ^ 2 * hMc
    have hdiff_pos : 0 < (2 * c) ^ 2 - b ^ 2 := pos_of_mul_pos_left
      (hprod.symm ▸ mul_pos (by linarith) (by nlinarith)) (by linarith)
    have hc2_pos : 0 < 2 * c := by dsimp [c]; linarith
    nlinarith
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁, δ₂] at hδ₂_pos ⊢; linarith
  have hδ_lt : δ₂ < δ₁ := by dsimp [δ₁, δ₂]; linarith
  let T_full : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 1 / 2
  let S_full : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 0 then -1 / 2 else 1
  let s_vec := fun k : Fin 2 ↦ if k = 0 then δ₁ else δ₂; let D : CompactSVD 2 2 2 := ⟨1, s_vec, 1⟩
  let R : Matrix (Fin 2) (Fin 2) ℝ := T_full * diagonal (fun k ↦ (s_vec k).sqrt)
  let L : Matrix (Fin 2) (Fin 2) ℝ := S_fullᵀ * diagonal (fun k ↦ (s_vec k).sqrt)
  have hs_nn : ∀ k : Fin 2, 0 ≤ s_vec k := fun k ↦ by
    fin_cases k <;> simp [s_vec, hδ₁_pos.le, hδ₂_pos.le]
  have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  have hP_lyap : A * (R * Rᵀ) + (R * Rᵀ) * Aᵀ =
      -(B * Bᵀ) + (NormedSpace.exp ((1 : ℝ) • A) * B) * (NormedSpace.exp ((1 : ℝ) • A) * B)ᵀ := by
    rw [show NormedSpace.exp ((1 : ℝ) • A) = Real.exp (-1) • Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then tlbtM else if i = j then 1 else 0) from
        exp_one_smul_upperTriangular tlbtM, mul_diag_sqrt_mul_transpose T_full hs_nn]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, B, T_full, s_vec, δ₁, δ₂, c, b, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply,
        diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, smul_eq_mul] <;>
      first | linear_combination -(1 / 2) * hMc - tlbtM ^ 2 * hexp2
            | linear_combination -tlbtM * hexp2 | linear_combination -hexp2
  have hQ_lyap : Aᵀ * (L * Lᵀ) + (L * Lᵀ) * A =
      -(Cᵀ * C) + (C * NormedSpace.exp ((1 : ℝ) • A))ᵀ * (C * NormedSpace.exp ((1 : ℝ) • A)) := by
    rw [show NormedSpace.exp ((1 : ℝ) • A) = Real.exp (-1) • Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then tlbtM else if i = j then 1 else 0) from
        exp_one_smul_upperTriangular tlbtM, mul_diag_sqrt_mul_transpose S_fullᵀ hs_nn,
      transpose_transpose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, C, S_full, s_vec, δ₁, δ₂, c, b, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply,
        diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte, smul_eq_mul] <;>
      first | linear_combination -(1 / 2) * hMc - tlbtM ^ 2 * hexp2
            | linear_combination -tlbtM * hexp2 | linear_combination -hexp2
  refine ⟨A, B, C, R, L, D, hHurwitz,
    (hHurwitz.eq_continuousControllabilityGramian_of_modified_lyapunov hP_lyap).symm,
    (hHurwitz.eq_continuousObservabilityGramian_of_modified_lyapunov hQ_lyap).symm,
    ?_, by simpa [D, s_vec] using hδ₂_pos, by simpa [D, s_vec] using hδ_lt, ?_⟩
  · have hST_full : S_full * T_full = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [S_full, T_full, Matrix.one_apply, Matrix.of_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          and_self, and_false, false_and, ↓reduceIte] <;> norm_num
    have hLR : Lᵀ * R = diagonal s_vec := by
      dsimp [L, R]; rw [transpose_mul, transpose_transpose, diagonal_transpose,
        show diagonal (fun k ↦ (s_vec k).sqrt) * S_full *
          (T_full * diagonal (fun k ↦ (s_vec k).sqrt)) = diagonal (fun k ↦ (s_vec k).sqrt) *
          (S_full * T_full) * diagonal (fun k ↦ (s_vec k).sqrt) by simp only [Matrix.mul_assoc],
        hST_full, Matrix.mul_one, diagonal_mul_diagonal,
        show (fun k ↦ (s_vec k).sqrt * (s_vec k).sqrt) = s_vec from
          funext fun k ↦ Real.mul_self_sqrt (hs_nn k)]
    rw [CompactSVD.isOrderedThinSVD_iff, CompactSVD.isCompactSVD_iff, hLR]
    refine ⟨⟨by simp [D], by simp [D], hs_nn, by simp [D, CompactSVD.eval_def]⟩, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hδ_lt.le
    · exact absurd hij (by decide)
    · exact le_rfl
  · dsimp only
    let U_1 := D.U.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
    let Z_1 := D.V.submatrix id (Fin.castLE (by decide : 1 ≤ 2))
    let δ := D.s ∘ Fin.castLE (by decide : 1 ≤ 2)
    let A_red := btReducedA (btLeftProj L U_1 δ) A (btRightProj R Z_1 δ)
    have hsq1 : δ₁.sqrt * (δ₁.sqrt)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ₁_pos).ne'
    have hZ00 : Z_1 0 0 = 1 ∧ Z_1 1 0 = 0 := ⟨rfl, rfl⟩
    have hU00 : U_1 0 0 = 1 ∧ U_1 1 0 = 0 := ⟨rfl, rfl⟩
    have hR1 : ∀ i : Fin 2, btRightProj R Z_1 δ i 0 = T_full i 0 := fun i ↦ by
      simp [btRightProj_apply, R, δ, D, s_vec, Matrix.mul_apply, Fin.sum_univ_two, hZ00,
        mul_assoc, hsq1]
    have hL1 : ∀ j : Fin 2, btLeftProj L U_1 δ 0 j = S_full 0 j := fun j ↦ by
      have hsimp : btLeftProj L U_1 δ 0 j = (δ₁.sqrt)⁻¹ * (δ₁.sqrt * S_full 0 j) := by
        simp [btLeftProj_apply, L, δ, D, s_vec, Matrix.mul_apply, Fin.sum_univ_two, hU00]
      rw [hsimp, ← mul_assoc, mul_comm (δ₁.sqrt)⁻¹ δ₁.sqrt, hsq1, one_mul]
    have hAred00 : A_red 0 0 = tlbtM / 4 - 1 := by
      simp only [A_red, btReducedA_apply, Matrix.mul_apply, Fin.sum_univ_two, hR1, hL1,
        A, S_full, T_full, Matrix.of_apply, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
        and_false, false_and, ↓reduceIte]; ring
    have hpos_entry : 0 < A_red 0 0 := by rw [hAred00]; linarith
    refine ⟨hpos_entry, fun hst ↦ ?_⟩
    have htr_eq : A_red.trace = A_red 0 0 := by simp [Matrix.trace]
    linarith [hst.trace_neg]
end FinTwoWitnesses
end Matrix
