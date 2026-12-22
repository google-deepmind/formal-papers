module

public import PaperLib.Analysis.OrthogonalPolynomials.UnitBall.Basic
public import TauCeti.Analysis.MvPolynomial.Laplacian

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Differential Equation, Reproducing Kernel, and Addition Formula on the Unit Ball

This module develops the second-order eigenfunction partial differential equation, reproducing
kernels, zonal slice integral identities, and the classical unit-ball addition formula (for both
$\mu > 0$ and the boundary Chebyshev-type limit $\mu = 0$) for orthogonal polynomials on the
$d$-dimensional Euclidean unit ball $\mathbb{B}^d \subset \mathbb{R}^d$ under standard Lean
axioms, re-exporting the foundational unit-ball weight, measure, Fubini slice, submodule, parity,
and paraboloid lift theory from `PaperLib.Analysis.OrthogonalPolynomials.UnitBall.Basic`.

## Main declarations

* `UnitBallJacobi.eulerDeriv`, `UnitBallJacobi.ballJacobiPolyDiffOp`,
  `UnitBallJacobi.ballJacobiSmoothDiffOp`, `UnitBallJacobi.eval_ballJacobiPolyDiffOp_eq_smooth`,
  `UnitBallJacobi.integral_eval_ballJacobiPolyDiffOp_mul`,
  `UnitBallJacobi.ballJacobiPolyDiffOp_eq_neg_eig`,
  `UnitBallJacobi.ballJacobiSmoothDiffOp_eval_eq_neg_eig`.
* `UnitBallJacobi.ballReprodKernelPoly`, `UnitBallJacobi.ballReprodKernel`,
  `UnitBallJacobi.ballReprodKernel_eq_sum_orthonormalBasis`,
  `UnitBallJacobi.ballJacobi_zonal_integral_pos`, `UnitBallJacobi.ballJacobi_zonal_integral_zero`,
  `UnitBallJacobi.ballReprodKernel_eq_integral`, `UnitBallJacobi.ballReprodKernel_zero_eq`.

## References

* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

namespace UnitBallJacobi

/-! ### Section 3: Second-order differential operator and eigenfunction PDE -/

section DifferentialEquation
private lemma totalDegree_homogeneousComponent_le_self {d : ℕ} (m : ℕ)
    (p : MvPolynomial (Fin d) ℝ) : (MvPolynomial.homogeneousComponent m p).totalDegree ≤ m := by
  by_cases h0 : MvPolynomial.homogeneousComponent m p = 0 <;>
    [simp [h0]; exact ((MvPolynomial.homogeneousComponent_isHomogeneous m p).totalDegree h0).le]

private lemma eq_sum_homogeneousComponent_of_le {d m : ℕ} {u : MvPolynomial (Fin d) ℝ}
    (hu : u.totalDegree ≤ m) :
    u = ∑ k ∈ Finset.range (m + 1), MvPolynomial.homogeneousComponent k u := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent u]
  exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hu 1)) fun k _ hk ↦
    MvPolynomial.homogeneousComponent_eq_zero k u
      (by simp only [Finset.mem_range, not_lt] at hk; omega)

/-- Algebraic Euler radial derivative `∑ i, X i * pderiv i u` on `MvPolynomial (Fin d) ℝ`. -/
def eulerDeriv (d : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, LinearMap.mulLeft ℝ (MvPolynomial.X i) ∘ₗ (MvPolynomial.pderiv i :
      Derivation ℝ (MvPolynomial (Fin d) ℝ) (MvPolynomial (Fin d) ℝ)).toLinearMap

/-- Definitional unfolding of `eulerDeriv`. -/
theorem eulerDeriv_def (d : ℕ) :
    eulerDeriv d = ∑ i : Fin d, LinearMap.mulLeft ℝ (MvPolynomial.X i) ∘ₗ (MvPolynomial.pderiv i :
        Derivation ℝ (MvPolynomial (Fin d) ℝ) (MvPolynomial (Fin d) ℝ)).toLinearMap := by rfl

@[simp, grind =] theorem eulerDeriv_apply (d : ℕ) (u : MvPolynomial (Fin d) ℝ) :
    eulerDeriv d u = ∑ i : Fin d, MvPolynomial.X i * MvPolynomial.pderiv i u := by
  rw [eulerDeriv_def]; simp

/-- Euler's homogeneous polynomial identity `eulerDeriv d q = (k : ℝ) • q`. -/
theorem eulerDeriv_of_isHomogeneous {d k : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.IsHomogeneous k) : eulerDeriv d q = (k : ℝ) • q := by
  rw [eulerDeriv_apply, hq.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

/-- Smooth directional derivative `⟨x, ∇u(x)⟩` of polynomial evaluation matches `eulerDeriv`. -/
theorem fderiv_eval_euclidean_self_eq_eulerDeriv {d : ℕ} (u : MvPolynomial (Fin d) ℝ) (x :
    EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y
    u) x x = MvPolynomial.eval x (eulerDeriv d u) := by
  rw [MvPolynomial.fderiv_eval_euclidean_apply, eulerDeriv_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, MvPolynomial.eval_X, mul_comm]

/-- Algebraic unit-ball Jacobi differential operator
`Δ - ⟨x, ∇⟩² - (2μ + d - 1) ⟨x, ∇⟩` on `MvPolynomial (Fin d) ℝ`. -/
def ballJacobiPolyDiffOp (d : ℕ) (μ : ℝ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.laplacian - eulerDeriv d ∘ₗ eulerDeriv d - (2 * μ + (d : ℝ) - 1) • eulerDeriv d

/-- Definitional unfolding of `ballJacobiPolyDiffOp`. -/
theorem ballJacobiPolyDiffOp_def (d : ℕ) (μ : ℝ) :
    ballJacobiPolyDiffOp d μ = MvPolynomial.laplacian - eulerDeriv d ∘ₗ eulerDeriv d -
      (2 * μ + (d : ℝ) - 1) • eulerDeriv d := by rfl

@[simp, grind =] theorem ballJacobiPolyDiffOp_apply (d : ℕ) (μ : ℝ) (u : MvPolynomial (Fin d) ℝ) :
    ballJacobiPolyDiffOp d μ u = MvPolynomial.laplacian u - eulerDeriv d (eulerDeriv d u) -
      (2 * μ + (d : ℝ) - 1) • eulerDeriv d u := by rw [ballJacobiPolyDiffOp_def]; simp

/-- Smooth second-order differential operator
`Δf(x) - D(y ↦ Df(y)(y))(x)(x) - (2μ + d - 1) Df(x)(x)` on `EuclideanSpace ℝ (Fin d)`. -/
def ballJacobiSmoothDiffOp (d : ℕ) (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Laplacian.laplacian f x - fderiv ℝ (fun y ↦ fderiv ℝ f y y) x x -
    (2 * μ + (d : ℝ) - 1) * fderiv ℝ f x x

/-- Unapplied definitional unfolding of `ballJacobiSmoothDiffOp`. -/
theorem ballJacobiSmoothDiffOp_def (d : ℕ) (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ballJacobiSmoothDiffOp d μ f = fun x ↦ Laplacian.laplacian f x -
      fderiv ℝ (fun y ↦ fderiv ℝ f y y) x x - (2 * μ + (d : ℝ) - 1) * fderiv ℝ f x x := by rfl

@[simp, grind =] theorem ballJacobiSmoothDiffOp_apply (d : ℕ) (μ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballJacobiSmoothDiffOp d μ f x = Laplacian.laplacian f x -
      fderiv ℝ (fun y ↦ fderiv ℝ f y y) x x - (2 * μ + (d : ℝ) - 1) * fderiv ℝ f x x := by rfl

/-- Bridge between the algebraic polynomial operator `ballJacobiPolyDiffOp` and the smooth
Fréchet-Laplacian operator `ballJacobiSmoothDiffOp` on `EuclideanSpace ℝ (Fin d)`. -/
theorem eval_ballJacobiPolyDiffOp_eq_smooth (d : ℕ) (μ : ℝ) (u : MvPolynomial (Fin d) ℝ) (x :
    EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval x (ballJacobiPolyDiffOp d μ u) =
    ballJacobiSmoothDiffOp d μ (fun y ↦ MvPolynomial.eval y u) x := by
  have hlap := congrFun (MvPolynomial.laplacian_eval_euclidean u) x
  have he1 := fun y ↦ fderiv_eval_euclidean_self_eq_eulerDeriv u y
  have he2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval z u) y y) x x =
      MvPolynomial.eval x (eulerDeriv d (eulerDeriv d u)) := by
    rw [funext he1]; exact fderiv_eval_euclidean_self_eq_eulerDeriv (eulerDeriv d u) x
  rw [ballJacobiPolyDiffOp_apply, ballJacobiSmoothDiffOp_apply, map_sub, map_sub,
    MvPolynomial.smul_eval, ← hlap, he2, he1 x]

private lemma ballJacobiPolyDiffOp_of_isHomogeneous {d k : ℕ} (μ : ℝ) {q : MvPolynomial (Fin d) ℝ}
    (hq : q.IsHomogeneous k) : ballJacobiPolyDiffOp d μ q = MvPolynomial.laplacian q - ((k : ℝ) *
    ((k : ℝ) + 2 * μ + (d : ℝ) - 1)) • q := by
  rw [ballJacobiPolyDiffOp_apply, eulerDeriv_of_isHomogeneous hq, map_smul,
    eulerDeriv_of_isHomogeneous hq, smul_smul]; module

private lemma totalDegree_laplacian_of_isHomogeneous {d k : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.IsHomogeneous k) : (MvPolynomial.laplacian q).totalDegree ≤ k - 2 := by
  by_cases h0 : MvPolynomial.laplacian q = 0 <;>
    [simp [h0]; exact (hq.laplacian.totalDegree h0).le]

/-- `ballJacobiPolyDiffOp d μ` preserves `polyLeSubmodule d m` for every degree bound `m`. -/
theorem ballJacobiPolyDiffOp_mem_polyLeSubmodule {d m : ℕ} (μ : ℝ) {u : MvPolynomial (Fin d) ℝ}
    (hu : u ∈ polyLeSubmodule d m) : ballJacobiPolyDiffOp d μ u ∈ polyLeSubmodule d m := by
  rw [eq_sum_homogeneousComponent_of_le (mem_polyLeSubmodule.mp hu), map_sum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hhom := MvPolynomial.homogeneousComponent_isHomogeneous k u
  rw [ballJacobiPolyDiffOp_of_isHomogeneous μ hhom]
  exact sub_mem (mem_polyLeSubmodule.mpr ((totalDegree_laplacian_of_isHomogeneous hhom).trans
    (by omega))) (Submodule.smul_mem _ _ (mem_polyLeSubmodule.mpr
      ((totalDegree_homogeneousComponent_le_self k u).trans (by omega))))

private lemma ballJacobiPolyDiffOp_add_eig_mem_polyLeSubmodule {d n : ℕ} (μ : ℝ) {u : MvPolynomial
    (Fin d) ℝ} (hu : u ∈ polyLeSubmodule d n) : ballJacobiPolyDiffOp d μ u + ((n : ℝ) * ((n : ℝ) +
    2 * μ + (d : ℝ) - 1)) • u ∈ polyLeSubmodule d (n - 1) := by
  have hdec := eq_sum_homogeneousComponent_of_le (mem_polyLeSubmodule.mp hu)
  have heq : ballJacobiPolyDiffOp d μ u + ((n : ℝ) * ((n : ℝ) + 2 * μ + (d : ℝ) - 1)) • u =
      (∑ k ∈ Finset.range n, (ballJacobiPolyDiffOp d μ (MvPolynomial.homogeneousComponent k u) +
        ((n : ℝ) * ((n : ℝ) + 2 * μ + (d : ℝ) - 1)) • MvPolynomial.homogeneousComponent k u)) +
      MvPolynomial.laplacian (MvPolynomial.homogeneousComponent n u) := by
    nth_rw 1 [hdec]; nth_rw 2 [hdec]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.sum_range_succ,
      ballJacobiPolyDiffOp_of_isHomogeneous μ
        (MvPolynomial.homogeneousComponent_isHomogeneous n u), sub_add_cancel]
  rw [heq]; refine add_mem (Submodule.sum_mem _ fun k hk ↦ ?_)
    (mem_polyLeSubmodule.mpr ((totalDegree_laplacian_of_isHomogeneous
      (MvPolynomial.homogeneousComponent_isHomogeneous n u)).trans (by omega)))
  rw [Finset.mem_range] at hk
  have hk_mem : MvPolynomial.homogeneousComponent k u ∈ polyLeSubmodule d (n - 1) :=
    mem_polyLeSubmodule.mpr ((totalDegree_homogeneousComponent_le_self k u).trans (by omega))
  exact add_mem (ballJacobiPolyDiffOp_mem_polyLeSubmodule μ hk_mem)
    (Submodule.smul_mem _ _ hk_mem)

private lemma radial_moment_recurrence {A : ℕ} (hA : 1 ≤ A) {μ : ℝ} (hμ : -1 / 2 < μ) : (A : ℝ) *
    (∫ r in Set.Ioo (0 : ℝ) 1, r ^ (A - 1) * (1 - r ^ 2) ^ (μ - 1 / 2)) = ((A : ℝ) + 2 * μ + 1) *
    (∫ r in Set.Ioo (0 : ℝ) 1, r ^ (A + 1) * (1 - r ^ 2) ^ (μ - 1 / 2)) := by
  set f : ℝ → ℝ := fun r ↦ r ^ A * (1 - r ^ 2) ^ (μ + 1 / 2)
  set f' : ℝ → ℝ := fun r ↦ (A : ℝ) * (r ^ (A - 1) * (1 - r ^ 2) ^ (μ - 1 / 2)) -
    ((A : ℝ) + 2 * μ + 1) * (r ^ (A + 1) * (1 - r ^ 2) ^ (μ - 1 / 2))
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    ((continuous_pow A).mul ((continuous_const.sub (continuous_pow 2)).rpow_const
      fun _ ↦ Or.inr (by linarith))).continuousOn
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' r) r := fun r hr ↦ by
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hd_in : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (0 - (2 : ℝ) * r ^ (2 - 1)) r :=
      (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
    have hd2 := hd_in.rpow_const (p := μ + 1 / 2) (Or.inl h1r.ne')
    refine ((hasDerivAt_pow A r).mul hd2).congr_deriv ?_; dsimp only [f']
    have hrpow : (1 - r ^ 2) ^ (μ + 1 / 2) = (1 - r ^ 2) ^ (μ - 1 / 2) * (1 - r ^ 2) := by
      rw [show μ + 1 / 2 = (μ - 1 / 2) + 1 by ring, Real.rpow_add_one h1r.ne']
    have hpowA : r ^ (A - 1) * r ^ 2 = r ^ (A + 1) := by
      rw [← pow_add, show A - 1 + 2 = A + 1 by omega]
    have hpowA1 : r ^ A * r = r ^ (A + 1) := by rw [← pow_succ]
    rw [show μ + 1 / 2 - 1 = μ - 1 / 2 by ring, pow_one, hrpow]
    linear_combination ((A : ℝ) * (1 - r ^ 2) ^ (μ - 1 / 2)) * (-hpowA) +
      ((2 * μ + 1) * (1 - r ^ 2) ^ (μ - 1 / 2)) * (-hpowA1)
  have hint1 := (integrableOn_Ioo_pow_mul_one_sub_sq_rpow (A - 1) hμ).const_mul (A : ℝ)
  have hint2 := (integrableOn_Ioo_pow_mul_one_sub_sq_rpow (A + 1) hμ).const_mul
    ((A : ℝ) + 2 * μ + 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf_cont hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hint1.sub hint2))
  have hf0 : f 0 = 0 := by dsimp [f]; rw [zero_pow (by omega), zero_mul]
  have hf1 : f 1 = 0 := by
    dsimp [f]; rw [one_pow, one_mul, one_pow, sub_self, Real.zero_rpow (by linarith)]
  rw [hf1, hf0, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hftc
  dsimp only [f'] at hftc
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul] at hftc; linarith

private lemma inner_normSq_pow_mul_harmonic {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : -1 / 2 < μ)
    (k₁ k₂ : ℕ) {l₁ l₂ : ℕ} {h₁ h₂ : MvPolynomial (Fin d) ℝ}
    (hh₁ : h₁ ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l₁)
    (hh₂ : h₂ ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l₂) :
    ⟪toBallLp d μ (MvPolynomial.normSq (Fin d) ℝ ^ k₁ * h₁),
      toBallLp d μ (MvPolynomial.normSq (Fin d) ℝ ^ k₂ * h₂)⟫ =
      ballJacobiNormConst d μ * (∫ r in Set.Ioo (0 : ℝ) 1,
          r ^ (d - 1 + 2 * k₁ + 2 * k₂ + l₁ + l₂) * (1 - r ^ 2) ^ (μ - 1 / 2)) *
        (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.sphereEval h₁ θ * MvPolynomial.sphereEval h₂ θ ∂volume.toSphere) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h; simp at this⟩
  set P₁ := MvPolynomial.normSq (Fin d) ℝ ^ k₁ * h₁
  set P₂ := MvPolynomial.normSq (Fin d) ℝ ^ k₂ * h₂
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
    1).exists_bound_of_continuousOn (continuous_eval_euclidean (P₁ * P₂)).continuousOn
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x P₁ *
      MvPolynomial.eval x P₂ * ballJacobiWeight d μ x) (Metric.ball 0 1) volume :=
    Integrable.bdd_mul (c := C) (integrableOn_ballJacobiWeight d hμ)
      ((continuous_eval_euclidean (P₁ * P₂)).aestronglyMeasurable.congr
        (ae_of_all _ fun x ↦ map_mul _ _ _))
      ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x hx ↦ by
        simpa only [map_mul] using hC x (ball_subset_closedBall hx)))
  rw [inner_toBallLp_eq_integral hμ, integral_ballJacobiMeasure hμ,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hhom_ev {l : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h ∈ MvPolynomial.harmonicSubmodule (Fin
      d) ℝ l) (r : ℝ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : MvPolynomial.eval (r
      • (θ : EuclideanSpace ℝ (Fin d))) h = r ^ l * MvPolynomial.sphereEval h θ := by
    rw [show ⇑(r • (θ : EuclideanSpace ℝ (Fin d))) = r • ⇑(θ : EuclideanSpace ℝ (Fin d)) from rfl,
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hh).1.eval_smul,
      MvPolynomial.sphereEval_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hpolar (r : ℝ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : MvPolynomial.eval (r
      • (θ : EuclideanSpace ℝ (Fin d))) P₁ * MvPolynomial.eval (r • (θ : EuclideanSpace ℝ (Fin
      d))) P₂ * ballJacobiWeight d μ (r • (θ : EuclideanSpace ℝ (Fin d))) = (r ^ (2 * k₁ + 2 * k₂
      + l₁ + l₂) * (1 - r ^ 2) ^ (μ - 1 / 2)) * (MvPolynomial.sphereEval h₁ θ *
      MvPolynomial.sphereEval h₂ θ) := by
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hnsq : MvPolynomial.eval (r • (θ : EuclideanSpace ℝ (Fin d)))
        (MvPolynomial.normSq (Fin d) ℝ) = r ^ 2 := by
      rw [MvPolynomial.eval_normSq, show (∑ i : Fin d,
        ((r • (θ : EuclideanSpace ℝ (Fin d))).ofLp i) ^ 2) =
        ‖r • (θ : EuclideanSpace ℝ (Fin d))‖ ^ 2 by
        rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Real.norm_eq_abs, sq_abs], norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
    dsimp only [P₁, P₂]
    rw [map_mul, map_mul, map_pow, map_pow, hnsq, hhom_ev hh₁ r θ, hhom_ev hh₂ r θ,
      ballJacobiWeight_apply, norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
    simp only [pow_add, pow_mul]; ring
  simp_rw [hpolar, integral_const_mul, smul_eq_mul]
  have hcombine (r : ℝ) : r ^ (d - 1) * ((r ^ (2 * k₁ + 2 * k₂ + l₁ + l₂) * (1 - r ^ 2) ^ (μ - 1 /
      2)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, MvPolynomial.sphereEval h₁ θ *
      MvPolynomial.sphereEval h₂ θ ∂volume.toSphere) = (r ^ (d - 1 + 2 * k₁ + 2 * k₂ + l₁ + l₂) *
      (1 - r ^ 2) ^ (μ - 1 / 2)) * ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      MvPolynomial.sphereEval h₁ θ * MvPolynomial.sphereEval h₂ θ ∂volume.toSphere := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add]; congr 3; omega
  simp_rw [hcombine, integral_mul_const]; ring

private lemma ballJacobiPolyDiffOp_normSq_pow_mul {d k l : ℕ} (μ : ℝ) {h : MvPolynomial (Fin d) ℝ}
    (hh : h ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l) : ballJacobiPolyDiffOp d μ
    (MvPolynomial.normSq (Fin d) ℝ ^ k * h) = (2 * (k : ℝ) * (2 * (l : ℝ) + (d : ℝ) + 2 * (k : ℝ)
    - 2)) • (MvPolynomial.normSq (Fin d) ℝ ^ (k - 1) * h) - ((2 * (k : ℝ) + (l : ℝ)) * (2 * (k :
    ℝ) + (l : ℝ) + 2 * μ + (d : ℝ) - 1)) • (MvPolynomial.normSq (Fin d) ℝ ^ k * h) := by
  obtain ⟨hh_hom, hh_lap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hh
  cases k with
  | zero => rw [pow_zero, one_mul, ballJacobiPolyDiffOp_of_isHomogeneous μ hh_hom, hh_lap]; simp
  | succ k' =>
    have hhom_k : (MvPolynomial.normSq (Fin d) ℝ ^ (k' + 1) * h).IsHomogeneous
        (2 * (k' + 1) + l) := by
      simpa [two_mul] using ((MvPolynomial.isHomogeneous_normSq (σ := Fin d) (R := ℝ)).pow
        (k' + 1)).mul hh_hom
    have hlap_k := MvPolynomial.laplacian_normSq_pow_mul hh_hom hh_lap k'
    rw [Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at hlap_k
    rw [ballJacobiPolyDiffOp_of_isHomogeneous μ hhom_k, hlap_k, Nat.add_sub_cancel]
    congr 1 <;> (congr 1; push_cast; ring)

/-- Formal symmetry of `ballJacobiPolyDiffOp d μ` with respect to `ballJacobiMeasure d μ`
for `1 ≤ d` and `-1 / 2 < μ`. -/
theorem integral_eval_ballJacobiPolyDiffOp_mul {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : -1 / 2 < μ) (u v
    : MvPolynomial (Fin d) ℝ) : ∫ x, MvPolynomial.eval x (ballJacobiPolyDiffOp d μ u) *
    MvPolynomial.eval x v ∂(ballJacobiMeasure d μ) = ∫ x, MvPolynomial.eval x u *
    MvPolynomial.eval x (ballJacobiPolyDiffOp d μ v) ∂(ballJacobiMeasure d μ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [← inner_toBallLp_eq_integral hμ, ← inner_toBallLp_eq_integral hμ]
  let pairSymm (p q : MvPolynomial (Fin d) ℝ) : Prop :=
    ⟪toBallLp d μ (ballJacobiPolyDiffOp d μ p), toBallLp d μ q⟫ =
      ⟪toBallLp d μ p, toBallLp d μ (ballJacobiPolyDiffOp d μ q)⟫
  have hsymm_swap {p q} (h : pairSymm p q) : pairSymm q p := by
    dsimp only [pairSymm] at h ⊢; rw [real_inner_comm, ← h, real_inner_comm]
  have hspan_all {q : MvPolynomial (Fin d) ℝ} (hbasis : ∀ (k l : ℕ) (h : MvPolynomial (Fin d) ℝ),
      h ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l → pairSymm (MvPolynomial.normSq (Fin d) ℝ ^ k
      * h) q) (p : MvPolynomial (Fin d) ℝ) : pairSymm p q := by
    let S : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
      { carrier := {p | pairSymm p q}
        zero_mem' := by simp [pairSymm]
        add_mem' := fun h₁ h₂ ↦ by
          dsimp only [Set.mem_ofPred_eq, pairSymm] at h₁ h₂ ⊢
          rw [map_add, map_add, map_add, inner_add_left, inner_add_left, h₁, h₂]
        smul_mem' := fun c _ hp ↦ by
          dsimp only [Set.mem_ofPred_eq, pairSymm] at hp ⊢
          rw [map_smul, map_smul, map_smul, real_inner_smul_left, real_inner_smul_left, hp] }
    have hhom_le (m : ℕ) : MvPolynomial.homogeneousSubmodule (Fin d) ℝ m ≤ S := by
      rw [MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow]
      refine iSup₂_le fun k _ ↦ ?_; rintro _ ⟨h, hh, rfl⟩; exact hbasis k (m - 2 * k) h hh
    change p ∈ S; rw [← MvPolynomial.sum_homogeneousComponent p]
    exact Submodule.sum_mem S fun m _ ↦
      hhom_le m (MvPolynomial.homogeneousComponent_isHomogeneous m p)
  have hbasis_pair (k₁ l₁ : ℕ) (h₁ : MvPolynomial (Fin d) ℝ) (hh₁ : h₁ ∈
      MvPolynomial.harmonicSubmodule (Fin d) ℝ l₁) (k₂ l₂ : ℕ) (h₂ : MvPolynomial (Fin d) ℝ) (hh₂
      : h₂ ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l₂) : pairSymm (MvPolynomial.normSq (Fin d)
      ℝ ^ k₁ * h₁) (MvPolynomial.normSq (Fin d) ℝ ^ k₂ * h₂) := by
    dsimp only [pairSymm]
    rw [ballJacobiPolyDiffOp_normSq_pow_mul μ hh₁, ballJacobiPolyDiffOp_normSq_pow_mul μ hh₂]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, inner_normSq_pow_mul_harmonic hd hμ _ _ hh₁ hh₂]
    by_cases hl : l₁ = l₂
    · subst hl
      by_cases hk0 : k₁ + k₂ = 0
      · obtain ⟨rfl, rfl⟩ : k₁ = 0 ∧ k₂ = 0 := ⟨by omega, by omega⟩; ring
      · set A : ℕ := d + 2 * l₁ + 2 * (k₁ + k₂) - 2
        have hrec := radial_moment_recurrence (A := A) (by omega) hμ
        rw [show (A : ℝ) = (d : ℝ) + 2 * (l₁ : ℝ) + 2 * ((k₁ : ℝ) + (k₂ : ℝ)) - 2 by
          dsimp only [A]; rw [Nat.cast_sub (by omega)]; push_cast; ring] at hrec
        rw [show d - 1 + 2 * k₁ + 2 * k₂ + l₁ + l₁ = A + 1 by omega]
        set S := ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.sphereEval h₁ θ * MvPolynomial.sphereEval h₂ θ ∂volume.toSphere
        rcases eq_or_ne k₁ 0 with rfl | hk₁
        · rw [show d - 1 + 2 * 0 + 2 * (k₂ - 1) + l₁ + l₁ = A - 1 by omega]; push_cast
          linear_combination ballJacobiNormConst d μ * S * (-2 * (k₂ : ℝ)) * hrec
        · rcases eq_or_ne k₂ 0 with rfl | hk₂
          · rw [show d - 1 + 2 * (k₁ - 1) + 2 * 0 + l₁ + l₁ = A - 1 by omega]; push_cast
            linear_combination ballJacobiNormConst d μ * S * (2 * (k₁ : ℝ)) * hrec
          · rw [show d - 1 + 2 * (k₁ - 1) + 2 * k₂ + l₁ + l₁ = A - 1 by omega,
              show d - 1 + 2 * k₁ + 2 * (k₂ - 1) + l₁ + l₁ = A - 1 by omega]
            linear_combination ballJacobiNormConst d μ * S * (2 * ((k₁ : ℝ) - (k₂ : ℝ))) * hrec
    · rw [MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hh₁ hh₂ hl]; ring
  exact hsymm_swap (hspan_all (fun k₂ l₂ h₂ hh₂ ↦
    hsymm_swap (hspan_all (fun k₁ l₁ h₁ hh₁ ↦ hbasis_pair k₁ l₁ h₁ hh₁ k₂ l₂ h₂ hh₂) u)) v)

/-- **Eigenfunction differential equation** on the unit ball: every orthogonal polynomial
`u ∈ ballOrthogonalSubmodule d μ n` (`1 ≤ d`, `-1 / 2 < μ`) is an eigenfunction of
`ballJacobiPolyDiffOp d μ` with eigenvalue `-n(n + 2μ + d - 1)`. -/
theorem ballJacobiPolyDiffOp_eq_neg_eig {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : -1 / 2 < μ)
    {n : ℕ} {u : MvPolynomial (Fin d) ℝ} (hu : u ∈ ballOrthogonalSubmodule d μ n) :
    ballJacobiPolyDiffOp d μ u = -((n : ℝ) * ((n : ℝ) + 2 * μ + (d : ℝ) - 1)) • u := by
  have hu_le : u ∈ polyLeSubmodule d n := ballOrthogonalSubmodule_le_polyLeSubmodule d μ n hu
  rcases eq_or_ne n 0 with rfl | hn
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (Nat.eq_zero_of_le_zero (mem_polyLeSubmodule.mp hu_le)),
      ballJacobiPolyDiffOp_of_isHomogeneous μ (MvPolynomial.isHomogeneous_C (Fin d) (u.coeff 0)),
      MvPolynomial.laplacian_C]; simp
  · set eig : ℝ := (n : ℝ) * ((n : ℝ) + 2 * μ + (d : ℝ) - 1)
    set w : MvPolynomial (Fin d) ℝ := ballJacobiPolyDiffOp d μ u + eig • u
    have hw_le : w ∈ polyLeSubmodule d (n - 1) :=
      ballJacobiPolyDiffOp_add_eig_mem_polyLeSubmodule μ hu_le
    have horth_uw : ⟪toBallLp d μ u, toBallLp d μ w⟫ = 0 := by
      rw [inner_toBallLp_eq_integral hμ]
      exact (mem_ballOrthogonalSubmodule_iff hμ).mp hu |>.2 w hw_le hn
    have horth_duw : ⟪toBallLp d μ (ballJacobiPolyDiffOp d μ u), toBallLp d μ w⟫ = 0 := by
      rw [inner_toBallLp_eq_integral hμ, integral_eval_ballJacobiPolyDiffOp_mul hd hμ u w]
      exact (mem_ballOrthogonalSubmodule_iff hμ).mp hu |>.2
        (ballJacobiPolyDiffOp d μ w) (ballJacobiPolyDiffOp_mem_polyLeSubmodule μ hw_le) hn
    have hTw : ⟪toBallLp d μ w, toBallLp d μ w⟫ = 0 := by
      have h1 : ⟪toBallLp d μ (ballJacobiPolyDiffOp d μ u) + eig • toBallLp d μ u,
          toBallLp d μ w⟫ = 0 := by
        rw [inner_add_left, real_inner_smul_left, horth_duw, horth_uw, mul_zero, add_zero]
      rwa [← map_smul, ← map_add] at h1
    have hw0 : w = 0 := toBallLp_injective hμ (by simpa using inner_self_eq_zero.mp hTw)
    rw [eq_neg_of_add_eq_zero_left hw0, ← neg_smul]

/-- Smooth formulation of the unit-ball eigenfunction differential equation for every
`u ∈ ballOrthogonalSubmodule d μ n` (`1 ≤ d`, `-1 / 2 < μ`). -/
theorem ballJacobiSmoothDiffOp_eval_eq_neg_eig {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : -1 / 2 < μ) {n :
    ℕ} {u : MvPolynomial (Fin d) ℝ} (hu : u ∈ ballOrthogonalSubmodule d μ n) (x : EuclideanSpace ℝ
    (Fin d)) : ballJacobiSmoothDiffOp d μ (fun y ↦ MvPolynomial.eval y u) x = -((n : ℝ) * ((n : ℝ)
    + 2 * μ + (d : ℝ) - 1)) * MvPolynomial.eval x u := by
  rw [← eval_ballJacobiPolyDiffOp_eq_smooth, ballJacobiPolyDiffOp_eq_neg_eig hd hμ hu,
    neg_smul, map_neg, MvPolynomial.smul_eval]; ring
end DifferentialEquation

/-! ### Section 4: Reproducing kernel, zonal slice identity, and addition formula -/

section ReproducingKernelAndAddition
private lemma exists_linearIsometryEquiv_single_zero {d : ℕ}
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : ‖v‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      U v = EuclideanSpace.single 0 1 := by
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_cases hsum : v + e₀ = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -v = e₀; rw [eq_neg_of_add_eq_zero_left hsum, neg_neg]
  · refine ⟨Submodule.reflection (ℝ ∙ (v + e₀)), ?_⟩; rw [Submodule.reflection_singleton_apply]
    have h2 : (2 : ℝ) * (⟪v + e₀, v⟫ / ‖v + e₀‖ ^ 2) = 1 := by
      rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.mpr hsum)),
        norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, hv, he₀,
        real_inner_comm e₀ v]; ring
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [two_smul ℕ, ← add_smul, ← two_mul, h2, one_smul, add_sub_cancel_left]

private def reprodSubOfBasis {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) {J : Type*} [Fintype J]
    (b : OrthonormalBasis J ℝ (ballOrthogonalLpSubmodule d μ n))
    (y : EuclideanSpace ℝ (Fin d)) : ballOrthogonalSubmodule d μ n :=
  ∑ j : J, MvPolynomial.eval y
    (((ballOrthogonalEquivLp hμ n).symm (b j) : ballOrthogonalSubmodule d μ n) :
      MvPolynomial (Fin d) ℝ) • (ballOrthogonalEquivLp hμ n).symm (b j)

private lemma integral_reprodSubOfBasis {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) {J : Type*}
    [Fintype J] (b : OrthonormalBasis J ℝ (ballOrthogonalLpSubmodule d μ n)) {p : MvPolynomial
    (Fin d) ℝ} (hp : p ∈ ballOrthogonalSubmodule d μ n) (y : EuclideanSpace ℝ (Fin d)) : ∫ x,
    MvPolynomial.eval x p * MvPolynomial.eval x (reprodSubOfBasis hμ n b y : MvPolynomial (Fin d)
    ℝ) ∂(ballJacobiMeasure d μ) = MvPolynomial.eval y p := by
  set u : ballOrthogonalLpSubmodule d μ n := ballOrthogonalEquivLp hμ n ⟨p, hp⟩
  rw [← inner_ballOrthogonalEquivLp_eq_integral hμ n ⟨p, hp⟩ (reprodSubOfBasis hμ n b y)]
  change ⟪u, ballOrthogonalEquivLp hμ n (reprodSubOfBasis hμ n b y)⟫ = MvPolynomial.eval y p
  dsimp only [reprodSubOfBasis]; rw [map_sum, inner_sum]
  simp_rw [map_smul, LinearEquiv.apply_symm_apply, real_inner_smul_right, real_inner_comm _ u]
  have hrepr : (⟨p, hp⟩ : ballOrthogonalSubmodule d μ n) =
      ∑ j : J, ⟪b j, u⟫ • (ballOrthogonalEquivLp hμ n).symm (b j) := by
    simpa [u, map_sum, map_smul] using
      congrArg (ballOrthogonalEquivLp hμ n).symm (b.sum_repr' u).symm
  have hval := congrArg (fun q : ballOrthogonalSubmodule d μ n ↦
    MvPolynomial.eval y (q : MvPolynomial (Fin d) ℝ)) hrepr
  rw [Submodule.coe_sum, map_sum] at hval; rw [hval]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Submodule.coe_smul_of_tower, MvPolynomial.smul_eval, mul_comm]

/-- Reproducing-kernel polynomial `x ↦ P_n^μ(x, y)` in `ballOrthogonalSubmodule d μ n`
at base point `y` for `-1 / 2 < μ` (and `0` outside that parameter range). -/
def ballReprodKernelPoly (d : ℕ) (μ : ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial (Fin d) ℝ := by
  classical exact if hμ : -1 / 2 < μ then
    (reprodSubOfBasis hμ n (stdOrthonormalBasis ℝ (ballOrthogonalLpSubmodule d μ n)) y :
      MvPolynomial (Fin d) ℝ) else 0

/-- Definitional unfolding of `ballReprodKernelPoly` in terms of `stdOrthonormalBasis`. -/
theorem ballReprodKernelPoly_def (d : ℕ) (μ : ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ballReprodKernelPoly d μ n y = by
      classical
      exact if hμ : -1 / 2 < μ then
        ∑ j : Fin (Module.finrank ℝ (ballOrthogonalLpSubmodule d μ n)), MvPolynomial.eval y
          (((ballOrthogonalEquivLp hμ n).symm
            (stdOrthonormalBasis ℝ (ballOrthogonalLpSubmodule d μ n) j) :
              ballOrthogonalSubmodule d μ n) : MvPolynomial (Fin d) ℝ) •
          (((ballOrthogonalEquivLp hμ n).symm
            (stdOrthonormalBasis ℝ (ballOrthogonalLpSubmodule d μ n) j) :
              ballOrthogonalSubmodule d μ n) : MvPolynomial (Fin d) ℝ) else 0 := by
  classical dsimp only [ballReprodKernelPoly, reprodSubOfBasis]; split_ifs with hμ <;> simp

/-- Membership `ballReprodKernelPoly d μ n y ∈ ballOrthogonalSubmodule d μ n`. -/
theorem ballReprodKernelPoly_mem (d : ℕ) (μ : ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    ballReprodKernelPoly d μ n y ∈ ballOrthogonalSubmodule d μ n := by
  classical dsimp only [ballReprodKernelPoly]; split_ifs with hμ
  · exact (reprodSubOfBasis hμ n _ y).property
  · exact Submodule.zero_mem _

/-- Exact-degree reproducing kernel $P_n^\mu(x, y)$ of `ballOrthogonalSubmodule d μ n` on
`EuclideanSpace ℝ (Fin d)`. -/
def ballReprodKernel (d : ℕ) (μ : ℝ) (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval x (ballReprodKernelPoly d μ n y)

/-- Unapplied definitional unfolding of `ballReprodKernel`. -/
theorem ballReprodKernel_def (d : ℕ) (μ : ℝ) (n : ℕ) :
    ballReprodKernel d μ n = fun (x y : EuclideanSpace ℝ (Fin d)) ↦
      MvPolynomial.eval x (ballReprodKernelPoly d μ n y) := by rfl

@[simp, grind =] theorem ballReprodKernel_apply (d : ℕ) (μ : ℝ) (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ballReprodKernel d μ n x y = MvPolynomial.eval x (ballReprodKernelPoly d μ n y) := by rfl

/-- Reproducing property of `ballReprodKernel d μ n` on `ballOrthogonalSubmodule d μ n`
for `-1 / 2 < μ`. -/
theorem integral_eval_mul_ballReprodKernel_eq_eval {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} {p :
    MvPolynomial (Fin d) ℝ} (hp : p ∈ ballOrthogonalSubmodule d μ n) (y : EuclideanSpace ℝ (Fin
    d)) : ∫ x, MvPolynomial.eval x p * ballReprodKernel d μ n x y ∂(ballJacobiMeasure d μ) =
    MvPolynomial.eval y p := by
  classical
  have hpoly : ballReprodKernelPoly d μ n y = (reprodSubOfBasis hμ n (stdOrthonormalBasis ℝ
      (ballOrthogonalLpSubmodule d μ n)) y : MvPolynomial (Fin d) ℝ) := by
    dsimp only [ballReprodKernelPoly]; split_ifs with hμ' <;> [rfl; exact absurd hμ hμ']
  simp_rw [ballReprodKernel_apply, hpoly]; exact integral_reprodSubOfBasis hμ n _ hp y

/-- Uniqueness of `ballReprodKernelPoly d μ n y` in `ballOrthogonalSubmodule d μ n` from its
reproducing integrals against `ballOrthogonalSubmodule d μ n`. -/
theorem eq_ballReprodKernelPoly_of_forall_integral {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} {y :
    EuclideanSpace ℝ (Fin d)} {Q : MvPolynomial (Fin d) ℝ} (hQ_mem : Q ∈ ballOrthogonalSubmodule d
    μ n) (hQ_int : ∀ p ∈ ballOrthogonalSubmodule d μ n, ∫ x, MvPolynomial.eval x p *
    MvPolynomial.eval x Q ∂(ballJacobiMeasure d μ) = MvPolynomial.eval y p) : Q =
    ballReprodKernelPoly d μ n y := by
  set D := Q - ballReprodKernelPoly d μ n y
  have hD_mem : D ∈ ballOrthogonalSubmodule d μ n :=
    sub_mem hQ_mem (ballReprodKernelPoly_mem d μ n y)
  have h1 := hQ_int D hD_mem; have h2 := integral_eval_mul_ballReprodKernel_eq_eval hμ hD_mem y
  simp_rw [ballReprodKernel_apply, ← inner_toBallLp_eq_integral hμ] at h1 h2
  have h0 : ⟪toBallLp d μ D, toBallLp d μ Q - toBallLp d μ (ballReprodKernelPoly d μ n y)⟫ = 0 :=
    by rw [inner_sub_right, h1, h2, sub_self]
  rw [← map_sub] at h0
  exact sub_eq_zero.mp (toBallLp_injective hμ (by simpa [D] using inner_self_eq_zero.mp h0))

/-- Basis-independent expansion of `ballReprodKernel d μ n` over any orthonormal basis `b` of
`ballOrthogonalLpSubmodule d μ n`. -/
theorem ballReprodKernel_eq_sum_orthonormalBasis {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ)
    {J : Type*} [Fintype J] (b : OrthonormalBasis J ℝ (ballOrthogonalLpSubmodule d μ n))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ballReprodKernel d μ n x y = ∑ j : J, MvPolynomial.eval x
          (((ballOrthogonalEquivLp hμ n).symm (b j) : ballOrthogonalSubmodule d μ n) :
            MvPolynomial (Fin d) ℝ) *
        MvPolynomial.eval y
          (((ballOrthogonalEquivLp hμ n).symm (b j) : ballOrthogonalSubmodule d μ n) :
            MvPolynomial (Fin d) ℝ) := by
  have hQ : (reprodSubOfBasis hμ n b y : MvPolynomial (Fin d) ℝ) = ballReprodKernelPoly d μ n y :=
    eq_ballReprodKernelPoly_of_forall_integral hμ (reprodSubOfBasis hμ n b y).property
      fun p hp ↦ integral_reprodSubOfBasis hμ n b hp y
  rw [ballReprodKernel_apply, ← hQ]; dsimp only [reprodSubOfBasis]
  rw [Submodule.coe_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Submodule.coe_smul_of_tower, MvPolynomial.smul_eval, mul_comm]

/-- Symmetry `ballReprodKernel d μ n x y = ballReprodKernel d μ n y x`. -/
theorem ballReprodKernel_symm (d : ℕ) (μ : ℝ) (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ballReprodKernel d μ n x y = ballReprodKernel d μ n y x := by
  by_cases hμ : -1 / 2 < μ
  · rw [ballReprodKernel_eq_sum_orthonormalBasis hμ n
      (stdOrthonormalBasis ℝ (ballOrthogonalLpSubmodule d μ n)),
      ballReprodKernel_eq_sum_orthonormalBasis hμ n
      (stdOrthonormalBasis ℝ (ballOrthogonalLpSubmodule d μ n))]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · classical simp [ballReprodKernel_apply, ballReprodKernelPoly, hμ]

/-- Degree-zero reproducing kernel `ballReprodKernel d μ 0 x y = 1` for `-1 / 2 < μ`. -/
theorem ballReprodKernel_zero {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ)
    (x y : EuclideanSpace ℝ (Fin d)) : ballReprodKernel d μ 0 x y = 1 := by
  have := isProbabilityMeasure_ballJacobiMeasure d hμ
  have h1_mem : (1 : MvPolynomial (Fin d) ℝ) ∈ ballOrthogonalSubmodule d μ 0 := by
    rw [ballOrthogonalSubmodule_zero, mem_polyLeSubmodule]; simp
  have h1_eq : (1 : MvPolynomial (Fin d) ℝ) = ballReprodKernelPoly d μ 0 y := by
    refine eq_ballReprodKernelPoly_of_forall_integral hμ h1_mem fun p hp ↦ ?_
    rw [ballOrthogonalSubmodule_zero, mem_polyLeSubmodule] at hp
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)]
    simp [measureReal_def]
  rw [ballReprodKernel_apply, ← h1_eq, map_one]

/-- Orthogonality of `ballReprodKernel d μ n · y` against polynomials of total degree `< n`. -/
theorem integral_eval_mul_ballReprodKernel_eq_zero_of_lt {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ}
    {q : MvPolynomial (Fin d) ℝ} (hq : q.totalDegree < n) (y : EuclideanSpace ℝ (Fin d)) : ∫ x,
    MvPolynomial.eval x q * ballReprodKernel d μ n x y ∂(ballJacobiMeasure d μ) = 0 := by
  simpa only [ballReprodKernel_apply, mul_comm] using
    integral_eval_mul_eq_zero_of_mem_ballOrthogonalSubmodule_of_lt hμ
      (ballReprodKernelPoly_mem d μ n y) hq

/-- Partial-sum reproducing property: summing `ballReprodKernel d μ m` for `m ≤ n` reproduces
every polynomial of total degree `≤ n`. -/
theorem sum_integral_eval_mul_ballReprodKernel_eq_eval {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ)
    {q : MvPolynomial (Fin d) ℝ} (hq : q.totalDegree ≤ n) (y : EuclideanSpace ℝ (Fin d)) : ∑ m ∈
    Finset.range (n + 1), (∫ x, MvPolynomial.eval x q * ballReprodKernel d μ m x y
    ∂(ballJacobiMeasure d μ)) = MvPolynomial.eval y q := by
  let S : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
    { carrier := {p | ∑ m ∈ Finset.range (n + 1),
          ⟪toBallLp d μ p, toBallLp d μ (ballReprodKernelPoly d μ m y)⟫ = MvPolynomial.eval y p}
      zero_mem' := by simp
      add_mem' := fun hp₁ hp₂ ↦ by
        dsimp only [Set.mem_ofPred_eq] at hp₁ hp₂ ⊢
        simp_rw [map_add, inner_add_left]; rw [Finset.sum_add_distrib, hp₁, hp₂]
      smul_mem' := fun c _ hp ↦ by
        dsimp only [Set.mem_ofPred_eq] at hp ⊢
        simp_rw [map_smul, real_inner_smul_left, ← Finset.mul_sum, hp, MvPolynomial.smul_eval] }
  have hle : polyLeSubmodule d n ≤ S := by
    rw [polyLeSubmodule_eq_biSup_ballOrthogonalSubmodule hμ n]
    refine iSup₂_le fun k hk p hp ↦ ?_
    change ∑ m ∈ Finset.range (n + 1),
      ⟪toBallLp d μ p, toBallLp d μ (ballReprodKernelPoly d μ m y)⟫ = MvPolynomial.eval y p
    simp_rw [inner_toBallLp_eq_integral hμ]; rw [Finset.sum_eq_single k]
    · simpa only [ballReprodKernel_apply] using integral_eval_mul_ballReprodKernel_eq_eval hμ hp y
    · intro m _ hmk
      exact integral_eval_mul_eq_zero_of_ne hμ hmk.symm hp (ballReprodKernelPoly_mem d μ m y)
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  have hmem : ∑ m ∈ Finset.range (n + 1),
      ⟪toBallLp d μ q, toBallLp d μ (ballReprodKernelPoly d μ m y)⟫ = MvPolynomial.eval y q :=
    hle (mem_polyLeSubmodule.mpr hq)
  simpa only [ballReprodKernel_apply, inner_toBallLp_eq_integral hμ] using hmem

/-- Zonal slice integral identity on the unit ball (`0 < μ`) for functions integrable with respect
to `Polynomial.jacobiMeasure (μ + (d - 2)/2) (μ + (d - 2)/2)`. -/
theorem ballJacobi_zonal_integral_pos_of_integrable {d : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.closedBall 0 1) {h : ℝ → ℝ}
    (hh : Integrable h
      (Polynomial.jacobiMeasure (μ + ((d : ℝ) - 2) / 2) (μ + ((d : ℝ) - 2) / 2))) :
    Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u, (∫ r in (-1 : ℝ)..1,
          h (⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) * r) *
            (1 - r ^ 2) ^ (μ - 1)) ∂(ballJacobiMeasure d μ) =
      Polynomial.gegenbauerWeightConst (μ + ((d : ℝ) - 1) / 2) *
        ∫ t in (-1 : ℝ)..1, h t * (1 - t ^ 2) ^ (μ + ((d : ℝ) - 2) / 2) := by
  have hν : -1 / 2 < μ - 1 / 2 := by linarith
  have hv_le : ‖v‖ ^ 2 ≤ 1 := by have := mem_closedBall_zero_iff.mp hv; nlinarith [norm_nonneg v]
  set vLift : EuclideanSpace ℝ (Fin (d + 1)) := ballCons d (Real.sqrt (1 - ‖v‖ ^ 2), v)
  have hvLift_norm : ‖vLift‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_ballCons,
      Real.sq_sqrt (by linarith)]; ring
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero hvLift_norm
  have hα_eq : (μ - 1 / 2) + ((d : ℝ) - 1) / 2 = μ + ((d : ℝ) - 2) / 2 := by ring
  have hβ_eq : (μ - 1 / 2) + (d : ℝ) / 2 = μ + ((d : ℝ) - 1) / 2 := by ring
  let F₀ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun w ↦ h (w 0)
  let F : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun w ↦ h ⟪w, vLift⟫
  have hF₀_int : Integrable F₀ (ballJacobiMeasure (d + 1) (μ - 1 / 2)) :=
    integrable_coord_zero_ballJacobiMeasure hν (by rwa [hα_eq])
  have hF_eq_comp : F = F₀ ∘ U := by
    ext w; dsimp only [F, F₀, Function.comp_apply]
    rw [← U.inner_map_map w vLift, hU, PiLp.inner_apply]; simp [PiLp.single_apply]
  have hmp := measurePreserving_linearIsometryEquiv_ballJacobiMeasure (μ - 1 / 2) U
  have hemb := U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hF_int : Integrable F (ballJacobiMeasure (d + 1) (μ - 1 / 2)) := by
    rw [hF_eq_comp]; exact (hmp.integrable_comp_emb hemb).mpr hF₀_int
  have heq_int : ∫ w, F w ∂(ballJacobiMeasure (d + 1) (μ - 1 / 2)) =
      ∫ w, F₀ w ∂(ballJacobiMeasure (d + 1) (μ - 1 / 2)) := by
    rw [hF_eq_comp]; exact hmp.integral_comp hemb F₀
  have hL := integral_ballJacobiMeasure_slice_lift hμ hF_int
  have hR := integral_ballJacobiMeasure_slice_marginal hν hF₀_int
  have hL_congr : (∫ u, (∫ r in (-1 : ℝ)..1, F (ballCons d (Real.sqrt (1 - ‖u‖ ^ 2) * r, u)) * (1
      - r ^ 2) ^ (μ - 1)) ∂(ballJacobiMeasure d μ)) = ∫ u, (∫ r in (-1 : ℝ)..1, h (⟪u, v⟫ +
      Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) * r) * (1 - r ^ 2) ^ (μ - 1))
      ∂(ballJacobiMeasure d μ) :=
    integral_congr_ae (ae_of_all _ fun _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [F, vLift]; rw [inner_ballCons]; congr 2; ring)
  have : IsProbabilityMeasure (ballJacobiMeasure d (μ - 1 / 2)) :=
    isProbabilityMeasure_ballJacobiMeasure d hν
  have hR_congr : (∫ t in (-1 : ℝ)..1, (∫ u, F₀ (ballCons d (t, Real.sqrt (1 - t ^ 2) • u))
      ∂(ballJacobiMeasure d (μ - 1 / 2))) * (1 - t ^ 2) ^ ((μ - 1 / 2) + ((d : ℝ) - 1) / 2)) = ∫ t
      in (-1 : ℝ)..1, h t * (1 - t ^ 2) ^ (μ + ((d : ℝ) - 2) / 2) := by
    rw [hα_eq]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1
    simp_rw [show ∀ u, F₀ (ballCons d (t, Real.sqrt (1 - t ^ 2) • u)) = h t from
      fun _ ↦ by dsimp only [F₀]; rw [ballCons_zero]]
    rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hL_congr] at hL; rw [hR_congr, hβ_eq] at hR; exact hL.symm.trans (heq_int.trans hR)

/-- **Zonal integral identity** on the unit ball for `1 ≤ d`, `0 < μ`, and continuous `h`. -/
theorem ballJacobi_zonal_integral_pos {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ) {v :
    EuclideanSpace ℝ (Fin d)} (hv : v ∈ Metric.closedBall 0 1) {h : ℝ → ℝ} (hh : ContinuousOn h
    (Set.Icc (-1 : ℝ) 1)) : Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u, (∫ r in (-1 :
    ℝ)..1, h (⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) * r) * (1 - r ^ 2) ^ (μ -
    1)) ∂(ballJacobiMeasure d μ) = Polynomial.gegenbauerWeightConst (μ + ((d : ℝ) - 1) / 2) * ∫ t
    in (-1 : ℝ)..1, h t * (1 - t ^ 2) ^ (μ + ((d : ℝ) - 2) / 2) := by
  have hd_cast : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact ballJacobi_zonal_integral_pos_of_integrable hμ hv
    (Polynomial.integrable_of_continuousOn_jacobiMeasure (by linarith) (by linarith) hh)

private lemma inner_add_sqrt_mem_Icc {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈
    Metric.closedBall 0 1) (hv : v ∈ Metric.closedBall 0 1) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    : ⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2) * r ∈ Set.Icc (-1 : ℝ) 1 := by
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by have := mem_closedBall_zero_iff.mp hu; nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by have := mem_closedBall_zero_iff.mp hv; nlinarith [norm_nonneg v]
  set su := Real.sqrt (1 - ‖u‖ ^ 2); set sv := Real.sqrt (1 - ‖v‖ ^ 2)
  have hprod_le : ‖u‖ * ‖v‖ + su * sv ≤ 1 := by
    refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
    have hlag : 1 - (‖u‖ * ‖v‖ + su * sv) ^ 2 = (‖u‖ * sv - su * ‖v‖) ^ 2 := by
      calc 1 - (‖u‖ * ‖v‖ + su * sv) ^ 2
        _ = (‖u‖ ^ 2 + su ^ 2) * (‖v‖ ^ 2 + sv ^ 2) - (‖u‖ * ‖v‖ + su * sv) ^ 2 := by
            rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
        _ = (‖u‖ * sv - su * ‖v‖) ^ 2 := by ring
    nlinarith [sq_nonneg (‖u‖ * sv - su * ‖v‖)]
  rw [Set.mem_Icc, ← abs_le]
  calc |⟪u, v⟫ + su * sv * r|
    _ ≤ |⟪u, v⟫| + |su * sv * r| := abs_add_le _ _
    _ = |⟪u, v⟫| + su * sv * |r| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    _ ≤ ‖u‖ * ‖v‖ + su * sv * 1 := add_le_add (abs_real_inner_le_norm u v)
        (mul_le_mul_of_nonneg_left (abs_le.mpr hr) (by positivity))
    _ ≤ 1 := by linarith

private lemma continuousAt_gamma_add {c x₀ : ℝ} (hpos : 0 < x₀ + c) :
    ContinuousAt (fun x : ℝ ↦ Real.Gamma (x + c)) x₀ :=
  (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
    (continuous_id.add continuous_const).continuousAt

private lemma continuousAt_ballJacobiNormConst (d : ℕ) {μ₀ : ℝ} (hμ₀ : -1 / 2 < μ₀) :
    ContinuousAt (ballJacobiNormConst d) μ₀ := by
  rw [funext (ballJacobiNormConst_def d)]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact (continuousAt_gamma_add (by linarith)).div
    (continuousAt_const.mul (continuousAt_gamma_add (by linarith)))
    (mul_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne')

private lemma continuousAt_gegenbauerWeightConst {b₀ : ℝ} (hb₀ : -1 / 2 < b₀) :
    ContinuousAt Polynomial.gegenbauerWeightConst b₀ := by
  rw [funext Polynomial.gegenbauerWeightConst_def]
  exact (continuousAt_gamma_add (by linarith)).div
    (continuousAt_const.mul (continuousAt_gamma_add (by linarith)))
    (mul_ne_zero (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne')

private lemma tendsto_ballJacobiMeasure_zero {d : ℕ} {K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {K₀ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM_nn : 0 ≤ M)
    (haesm : ∀ᶠ μ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (K μ) (volume.restrict (Metric.ball 0 1)))
    (hbdd : ∀ᶠ μ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖K μ u‖ ≤ M)
    (hlim : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      Filter.Tendsto (fun μ ↦ K μ u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (K₀ u))) :
    Filter.Tendsto (fun μ ↦ ∫ u, K μ u ∂(ballJacobiMeasure d μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u, K₀ u ∂(ballJacobiMeasure d 0))) := by
  have hev : (fun μ : ℝ ↦ ∫ u, K μ u ∂(ballJacobiMeasure d μ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun μ
      ↦ ballJacobiNormConst d μ * ∫ u in Metric.ball 0 1, K μ u * ballJacobiWeight d μ u := by
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    exact integral_ballJacobiMeasure (by linarith) _
  rw [Filter.tendsto_congr' hev, integral_ballJacobiMeasure (by norm_num : (-1 / 2 : ℝ) < 0)]
  refine Filter.Tendsto.mul
    ((continuousAt_ballJacobiNormConst d (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_integral_filter_of_dominated_convergence (fun u ↦ M * ballJacobiWeight d 0 u) ?_ ?_
      ((integrableOn_ballJacobiWeight d (by norm_num : (-1 / 2 : ℝ) < 0)).const_mul M) ?_)
  · filter_upwards [haesm] with μ hμ_m
    rw [funext (ballJacobiWeight_apply d μ)]
    exact hμ_m.mul (((continuous_const.sub
      (continuous_norm.pow 2)).measurable.pow_const _).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin, hbdd] with μ (hμ : 0 < μ) hμ_b
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    have hu2 : 0 < 1 - ‖u‖ ^ 2 := by have := mem_ball_zero_iff.mp hu; nlinarith [norm_nonneg u]
    rw [norm_mul, Real.norm_of_nonneg (ballJacobiWeight_pos hu).le]
    exact mul_le_mul (hμ_b u hu) (by
      rw [ballJacobiWeight_apply, ballJacobiWeight_apply]
      exact Real.rpow_le_rpow_of_exponent_ge hu2 (by nlinarith [sq_nonneg ‖u‖]) (by linarith))
      (ballJacobiWeight_pos hu).le hM_nn
  · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    have hu2 : 0 < 1 - ‖u‖ ^ 2 := by have := mem_ball_zero_iff.mp hu; nlinarith [norm_nonneg u]
    have hca : ContinuousAt (fun μ : ℝ ↦ (1 - ‖u‖ ^ 2) ^ (μ - 1 / 2)) 0 :=
      ContinuousAt.comp (g := fun z : ℝ ↦ (1 - ‖u‖ ^ 2) ^ z) (f := fun μ : ℝ ↦ μ - 1 / 2)
        (Real.continuousAt_const_rpow hu2.ne') (continuous_id.sub continuous_const).continuousAt
    simp_rw [ballJacobiWeight_apply]
    exact (hlim u hu).mul (hca.tendsto.mono_left nhdsWithin_le_nhds)

private lemma intervalIntegrable_one_sub_sq_rpow {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ α) volume (-1) 1 := by
  refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := α) (β := α) hα hα
    (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const).congr fun r hr ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
  rw [mul_one, ← Real.mul_rpow (by linarith [hr.2]) (by linarith [hr.1])]; congr 1; ring

/-- **Boundary zonal integral identity** (`μ = 0`, `1 ≤ d`) obtained as the `μ → 0⁺` limit of
`ballJacobi_zonal_integral_pos`. -/
theorem ballJacobi_zonal_integral_zero {d : ℕ} (hd : 1 ≤ d) {v : EuclideanSpace ℝ (Fin d)} (hv : v
    ∈ Metric.closedBall 0 1) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (-1 : ℝ) 1)) : ∫ u, ((h
    (⟪u, v⟫ + Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2)) + h (⟪u, v⟫ - Real.sqrt (1 - ‖u‖
    ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2))) / 2) ∂(ballJacobiMeasure d 0) =
    Polynomial.gegenbauerWeightConst (((d : ℝ) - 1) / 2) * ∫ t in (-1 : ℝ)..1, h t * (1 - t ^ 2) ^
    (((d : ℝ) - 2) / 2) := by
  have hd_cast : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hM_nn : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  let hExt (x : ℝ) : ℝ := h (max (-1) (min 1 x))
  have hhExt_cont : Continuous hExt :=
    hh.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun x ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left 1 x)⟩
  have hhExt_eq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : hExt x = h x := by
    dsimp only [hExt]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let a (u : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪u, v⟫
  let b (u : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sqrt (1 - ‖u‖ ^ 2) * Real.sqrt (1 - ‖v‖ ^ 2)
  let J (μ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
    Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
      ∫ r in (-1 : ℝ)..1, h (a u + b u * r) * (1 - r ^ 2) ^ (μ - 1)
  have hJ_bdd {μ : ℝ} (hμ : 0 < μ) {u : EuclideanSpace ℝ (Fin d)}
      (hu : u ∈ Metric.closedBall 0 1) : ‖J μ u‖ ≤ M := by
    have hc_pos := Polynomial.gegenbauerWeightConst_pos (lam := μ - 1 / 2) (by linarith)
    dsimp only [J]
    rw [norm_mul, Real.norm_of_nonneg hc_pos.le,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hle : ‖∫ r in Set.Ioc (-1 : ℝ) 1, h (a u + b u * r) * (1 - r ^ 2) ^ (μ - 1)‖ ≤
        ∫ r in Set.Ioc (-1 : ℝ) 1, M * (1 - r ^ 2) ^ (μ - 1) := by
      refine norm_integral_le_of_norm_le ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by norm_num : (-1 : ℝ) ≤ 1)).mp
        ((intervalIntegrable_one_sub_sq_rpow (by linarith)).const_mul M)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_Icc := Set.Ioc_subset_Icc_self hr
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith [hr_Icc.1, hr_Icc.2]) _)]
      exact mul_le_mul_of_nonneg_right (hM _ (inner_add_sqrt_mem_Icc hu hv hr_Icc))
        (Real.rpow_nonneg (by nlinarith [hr_Icc.1, hr_Icc.2]) _)
    have hw_val : ∫ r in Set.Ioc (-1 : ℝ) 1, M * (1 - r ^ 2) ^ (μ - 1) =
        M * (Polynomial.gegenbauerWeightConst (μ - 1 / 2))⁻¹ := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul, show μ - 1 = (μ - 1 / 2) - 1 / 2 by ring,
        Polynomial.intervalIntegral_one_sub_sq_rpow (by linarith)]
    calc Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          ‖∫ r in Set.Ioc (-1 : ℝ) 1, h (a u + b u * r) * (1 - r ^ 2) ^ (μ - 1)‖
      _ ≤ Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          (M * (Polynomial.gegenbauerWeightConst (μ - 1 / 2))⁻¹) :=
          mul_le_mul_of_nonneg_left (hle.trans_eq hw_val) hc_pos.le
      _ = M := by rw [← mul_assoc, mul_comm _ M, mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
  have hLHS : Filter.Tendsto (fun μ ↦ ∫ u, J μ u ∂(ballJacobiMeasure d μ)) (nhdsWithin 0 (Set.Ioi
      0)) (nhds (∫ u, ((h (a u + b u) + h (a u - b u)) / 2) ∂(ballJacobiMeasure d 0))) := by
    refine tendsto_ballJacobiMeasure_zero hM_nn ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with μ _
      let Jext (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
        Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
          ∫ r in Set.Ioc (-1 : ℝ) 1, hExt (a u + b u * r) * (1 - r ^ 2) ^ (μ - 1)
      have hcont_p : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          hExt (a p.1 + b p.1 * p.2)) :=
        hhExt_cont.comp ((continuous_fst.inner continuous_const).add
          ((((continuous_const.sub (continuous_fst.norm.pow 2)).sqrt).mul continuous_const).mul
            continuous_snd))
      have hm_prod : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
            hExt (a p.1 + b p.1 * p.2) * (1 - p.2 ^ 2) ^ (μ - 1))
          ((volume.restrict (Metric.ball 0 1)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) :=
        hcont_p.aestronglyMeasurable.mul
          (((continuous_const.sub (continuous_snd.pow 2)).measurable.pow_const
            _).aestronglyMeasurable)
      have hm_Jext : AEStronglyMeasurable Jext (volume.restrict (Metric.ball 0 1)) :=
        hm_prod.integral_prod_right'.const_mul _
      refine hm_Jext.congr ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun u hu ↦ ?_))
      dsimp only [J, Jext]; rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        rw [hhExt_eq (inner_add_sqrt_mem_Icc (ball_subset_closedBall hu) hv
          (Set.Ioc_subset_Icc_self hr))]
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ) u hu
      exact hJ_bdd hμ (ball_subset_closedBall hu)
    · intro u hu
      have hcont_r : ContinuousOn (fun r : ℝ ↦ h (a u + b u * r)) (Set.Icc (-1) 1) :=
        hh.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
          fun r hr ↦ inner_add_sqrt_mem_Icc (ball_subset_closedBall hu) hv hr
      simpa [J, sub_eq_add_neg] using
        Polynomial.tendsto_gegenbauerWeightConst_integral_zero hcont_r
  have hRHS : Filter.Tendsto (fun μ : ℝ ↦ Polynomial.gegenbauerWeightConst (μ + ((d : ℝ) - 1) / 2)
      * ∫ t in (-1 : ℝ)..1, h t * (1 - t ^ 2) ^ (μ + ((d : ℝ) - 2) / 2)) (nhdsWithin 0 (Set.Ioi
      0)) (nhds (Polynomial.gegenbauerWeightConst (((d : ℝ) - 1) / 2) * ∫ t in (-1 : ℝ)..1, h t *
      (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2))) := by
    have hca_c : ContinuousAt
        (fun μ : ℝ ↦ Polynomial.gegenbauerWeightConst (μ + ((d : ℝ) - 1) / 2)) 0 :=
      ContinuousAt.comp (g := Polynomial.gegenbauerWeightConst)
        (f := fun μ : ℝ ↦ μ + ((d : ℝ) - 1) / 2)
        (by rw [zero_add]; exact continuousAt_gegenbauerWeightConst (by linarith))
        (continuous_id.add continuous_const).continuousAt
    have hc_lim : Filter.Tendsto (fun μ : ℝ ↦ Polynomial.gegenbauerWeightConst (μ + ((d : ℝ) - 1)
        / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Polynomial.gegenbauerWeightConst (((d : ℝ) - 1) /
        2))) := by
      simpa [zero_add] using hca_c.tendsto.mono_left nhdsWithin_le_nhds
    refine hc_lim.mul ?_
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ M * (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)) ?_ ?_
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (intervalIntegrable_one_sub_sq_rpow (by linarith))).const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with μ _
      exact ((hh.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        (((continuous_const.sub (continuous_pow 2)).measurable.pow_const _).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht2 _).le]
      exact mul_le_mul (hM t (Set.Ioo_subset_Icc_self ht))
        (Real.rpow_le_rpow_of_exponent_ge ht2 (by nlinarith [sq_nonneg t]) (by linarith))
        (Real.rpow_pos_of_pos ht2 _).le hM_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hca : ContinuousAt (fun μ : ℝ ↦ (1 - t ^ 2) ^ (μ + ((d : ℝ) - 2) / 2)) 0 :=
        ContinuousAt.comp (g := fun z : ℝ ↦ (1 - t ^ 2) ^ z)
          (f := fun μ : ℝ ↦ μ + ((d : ℝ) - 2) / 2)
          (Real.continuousAt_const_rpow ht2.ne') (continuous_id.add continuous_const).continuousAt
      have hrp : Filter.Tendsto (fun μ : ℝ ↦ (1 - t ^ 2) ^ (μ + ((d : ℝ) - 2) / 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - t ^ 2) ^ (((d : ℝ) - 2) / 2))) := by
        simpa [zero_add] using hca.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul hrp
  have heq_ev : (fun μ : ℝ ↦ ∫ u, J μ u ∂(ballJacobiMeasure d μ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun μ ↦ Polynomial.gegenbauerWeightConst (μ + ((d : ℝ) - 1) / 2) *
        ∫ t in (-1 : ℝ)..1, h t * (1 - t ^ 2) ^ (μ + ((d : ℝ) - 2) / 2) := by
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    dsimp only [J]; rw [integral_const_mul]; exact ballJacobi_zonal_integral_pos hd hμ hv hh
  exact tendsto_nhds_unique hLHS (hRHS.congr' heq_ev.symm)

/-! ### Subsection 4D: Unit-ball addition formula for `0 < μ` and `μ = 0` -/
private lemma finset_sum_continuous {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_tendsto {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_sum_range {m : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k ∈ Finset.range m, IntervalIntegrable (f k) volume a b) :
    IntervalIntegrable (fun r ↦ ∑ k ∈ Finset.range m, f k r) volume a b := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hk)))).add (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private lemma intervalIntegral_sum_range {m : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ k ∈ Finset.range m, IntervalIntegrable (f k) volume a b) :
    (∫ r in a..b, ∑ k ∈ Finset.range m, f k r) = ∑ k ∈ Finset.range m, ∫ r in a..b, f k r := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : ∀ k ∈ Finset.range m, IntervalIntegrable (f k) volume a b := fun k hk ↦
      hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add (intervalIntegrable_sum_range hm)
      (hf m (Finset.mem_range.mpr (Nat.lt_succ_self m))), ih hm]

private def innerMvPoly {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin d, MvPolynomial.C (y i) * MvPolynomial.X i

private lemma eval_innerMvPoly {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x (innerMvPoly y) = ⟪x, y⟫ := by
  simp [innerMvPoly, PiLp.inner_apply, mul_comm]

private lemma totalDegree_innerMvPoly_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    (innerMvPoly y).totalDegree ≤ 1 :=
  MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private lemma totalDegree_one_sub_normSq_le (d : ℕ) :
    (1 - MvPolynomial.normSq (Fin d) ℝ).totalDegree ≤ 2 := by
  have hnsq : (MvPolynomial.normSq (Fin d) ℝ).totalDegree ≤ 2 := by
    by_cases h0 : MvPolynomial.normSq (Fin d) ℝ = 0
    · simp [h0]
    · exact ((MvPolynomial.isHomogeneous_normSq (σ := Fin d) (R := ℝ)).totalDegree h0).le
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hnsq)

private lemma eval_one_sub_normSq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x (1 - MvPolynomial.normSq (Fin d) ℝ) = 1 - ‖x‖ ^ 2 := by
  rw [map_sub, map_one, MvPolynomial.eval_normSq, PiLp.norm_sq_eq_of_L2]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private def evenBasisMvPoly {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (j l : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  innerMvPoly y ^ (j - 2 * l) * (1 - MvPolynomial.normSq (Fin d) ℝ) ^ l

private lemma totalDegree_evenBasisMvPoly_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    {j l : ℕ} (hl : 2 * l ≤ j) : (evenBasisMvPoly y j l).totalDegree ≤ j := by
  have h1 : (innerMvPoly y ^ (j - 2 * l)).totalDegree ≤ j - 2 * l :=
    (MvPolynomial.totalDegree_pow _ _).trans (by have := totalDegree_innerMvPoly_le y; nlinarith)
  have h2 : ((1 - MvPolynomial.normSq (Fin d) ℝ) ^ l).totalDegree ≤ 2 * l :=
    (MvPolynomial.totalDegree_pow _ _).trans
      (by have := totalDegree_one_sub_normSq_le d; nlinarith)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private def evenMomentMvPoly {d : ℕ} (P : ℝ[X]) (n : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (mom : ℕ → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (j / 2 + 1),
    (P.coeff j * (j.choose (2 * l) : ℝ) * (1 - ‖y‖ ^ 2) ^ l * mom (2 * l)) • evenBasisMvPoly y j l

private lemma evenMomentMvPoly_mem_polyLeSubmodule {d : ℕ} (P : ℝ[X]) (n : ℕ) (y : EuclideanSpace
    ℝ (Fin d)) (mom : ℕ → ℝ) : evenMomentMvPoly P n y mom ∈ polyLeSubmodule d n := by
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.sum_mem _ fun l hl ↦
    Submodule.smul_mem _ _ (mem_polyLeSubmodule.mpr ?_)
  rw [Finset.mem_range] at hj hl
  exact (totalDegree_evenBasisMvPoly_le y (by omega)).trans (by omega)

private lemma sum_range_div_two_eq {g : ℕ → ℝ} (hg : ∀ k, Odd k → g k = 0) (j : ℕ) :
    ∑ l ∈ Finset.range (j / 2 + 1), g (2 * l) = ∑ k ∈ Finset.range (j + 1), g k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · rw [show (2 * m + 1) / 2 = (2 * m) / 2 by omega, ih]
      conv_rhs => rw [Finset.sum_range_succ, hg (2 * m + 1) ⟨m, rfl⟩, add_zero]
    · rw [show (2 * m + 1 + 1) / 2 = (2 * m + 1) / 2 + 1 by omega, Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [show 2 * ((2 * m + 1) / 2 + 1) = 2 * m + 1 + 1 by omega]

private lemma eval_evenMomentMvPoly {d : ℕ} (P : ℝ[X]) (n : ℕ) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) {mom : ℕ → ℝ} (hmom : ∀ k,
    Odd k → mom k = 0) : MvPolynomial.eval x (evenMomentMvPoly P n y mom) = ∑ j ∈ Finset.range (n
    + 1), P.coeff j * ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * ⟪x, y⟫ ^ (j - k) * (Real.sqrt
    (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)) ^ k * mom k := by
  have hx2 : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [mem_closedBall_zero_iff.mp hx, norm_nonneg x]
  have hy2 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [mem_closedBall_zero_iff.mp hy, norm_nonneg y]
  dsimp only [evenMomentMvPoly, evenBasisMvPoly]; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, ← sum_range_div_two_eq (fun k hk ↦ by rw [hmom k hk, mul_zero]) j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MvPolynomial.smul_eval, map_mul, map_pow, map_pow, eval_innerMvPoly, eval_one_sub_normSq,
    mul_pow, pow_mul, pow_mul, Real.sq_sqrt hx2, Real.sq_sqrt hy2]; ring

private def posMom (μ : ℝ) (k : ℕ) : ℝ := Polynomial.gegenbauerWeightConst (μ - 1 / 2) *
    ∫ r in (-1 : ℝ)..1, r ^ k * (1 - r ^ 2) ^ (μ - 1)

private lemma intervalIntegrable_pow_one_sub_sq {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    IntervalIntegrable (fun r : ℝ ↦ r ^ k * (1 - r ^ 2) ^ (μ - 1)) volume (-1) 1 := by
  refine (Polynomial.intervalIntegrable_jacobiWeight_mul (α := μ - 1) (β := μ - 1)
    (by linarith) (by linarith) (f := fun r : ℝ ↦ r ^ k)
    (continuous_pow k).continuousOn).congr fun r hr ↦ ?_
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
  rw [← Real.mul_rpow (by linarith [hr.2]) (by linarith [hr.1]),
    show (1 - r) * (1 + r) = 1 - r ^ 2 by ring, mul_comm]

private lemma posMom_of_odd {μ : ℝ} (k : ℕ) (hk : Odd k) : posMom μ k = 0 := by
  have hsub := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun r : ℝ ↦ r ^ k * (1 - r ^ 2) ^ (μ - 1))
  rw [neg_neg] at hsub
  have hneg : (∫ r in (-1 : ℝ)..1, (-r) ^ k * (1 - (-r) ^ 2) ^ (μ - 1)) =
      -(∫ r in (-1 : ℝ)..1, r ^ k * (1 - r ^ 2) ^ (μ - 1)) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [hk.neg_pow, neg_sq]; ring
  rw [hneg] at hsub
  have h0 : ∫ r in (-1 : ℝ)..1, r ^ k * (1 - r ^ 2) ^ (μ - 1) = 0 := by linarith
  simp [posMom, h0]

private lemma eval_evenMomentMvPoly_posMom {d : ℕ} {μ : ℝ} (hμ : 0 < μ) {P : ℝ[X]} {n : ℕ} (hP :
    P.natDegree ≤ n) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈
    Metric.closedBall 0 1) : MvPolynomial.eval x (evenMomentMvPoly P n y (posMom μ)) =
    Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ r in (-1 : ℝ)..1, P.eval (⟪x, y⟫ + r *
    Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)) * (1 - r ^ 2) ^ (μ - 1) := by
  set a := ⟪x, y⟫; set b := Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)
  have hexp (r : ℝ) : P.eval (a + r * Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)) * (1 - r
      ^ 2) ^ (μ - 1) = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (j + 1), (P.coeff j *
      ((j.choose k : ℝ) * a ^ (j - k) * b ^ k)) * (r ^ k * (1 - r ^ 2) ^ (μ - 1)) := by
    rw [show a + r * Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2) = r * b + a by
      dsimp only [b]; ring, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
  simp_rw [hexp]; rw [intervalIntegral_sum_range fun j _ ↦ intervalIntegrable_sum_range fun k _ ↦
      (intervalIntegrable_pow_one_sub_sq hμ k).const_mul _, Finset.mul_sum,
    eval_evenMomentMvPoly P n hx hy posMom_of_odd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral_sum_range fun k _ ↦
    (intervalIntegrable_pow_one_sub_sq hμ k).const_mul _, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]; dsimp only [posMom, a, b]; ring

private def zeroMom (k : ℕ) : ℝ := ((1 : ℝ) ^ k + (-1 : ℝ) ^ k) / 2

private lemma zeroMom_of_odd (k : ℕ) (hk : Odd k) : zeroMom k = 0 := by
  simp [zeroMom, hk.neg_one_pow]

private lemma eval_evenMomentMvPoly_zeroMom {d : ℕ} {P : ℝ[X]} {n : ℕ} (hP : P.natDegree ≤ n) {x y
    : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1)
    : MvPolynomial.eval x (evenMomentMvPoly P n y zeroMom) = (P.eval (⟪x, y⟫ + Real.sqrt (1 - ‖x‖
    ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)) + P.eval (⟪x, y⟫ - Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 -
    ‖y‖ ^ 2))) / 2 := by
  set a := ⟪x, y⟫; set b := Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)
  have hexp (r : ℝ) : P.eval (r * b + a) = ∑ j ∈ Finset.range (n + 1), P.coeff j *
      ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * a ^ (j - k) * b ^ k * r ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_pow]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
  rw [show a + b = (1 : ℝ) * b + a by ring, show a - b = (-1 : ℝ) * b + a by ring,
    hexp 1, hexp (-1), ← Finset.sum_add_distrib, Finset.sum_div,
    eval_evenMomentMvPoly P n hx hy zeroMom_of_odd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_add, mul_div_assoc, ← Finset.sum_add_distrib, Finset.sum_div]
  exact congrArg (P.coeff j * ·) (Finset.sum_congr rfl fun k _ ↦ by dsimp only [zeroMom]; ring)

private def compLinearMvPoly {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval (fun i : Fin d ↦
    ∑ j : Fin d, MvPolynomial.C (L (EuclideanSpace.single j 1) i) * MvPolynomial.X j) p

private lemma eval_compLinearMvPoly {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval w (compLinearMvPoly L p) = MvPolynomial.eval (L w) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [compLinearMvPoly]
  | add p q hp hq => simp only [compLinearMvPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [compLinearMvPoly, map_mul, MvPolynomial.aeval_X, map_sum,
      MvPolynomial.eval_C, MvPolynomial.eval_X] at hp ⊢
    rw [hp]; congr 1
    have hw : w = ∑ j : Fin d, w j • EuclideanSpace.single j 1 := by
      ext k; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    conv_rhs => rw [hw, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

private lemma totalDegree_compLinearMvPoly_le {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (p : MvPolynomial (Fin d) ℝ) :
    (compLinearMvPoly L p).totalDegree ≤ p.totalDegree := by
  classical
  have hlin (i : Fin d) : (∑ j : Fin d,
      MvPolynomial.C (L (EuclideanSpace.single j 1) i) * MvPolynomial.X j).totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [compLinearMvPoly, map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprod : (∏ i ∈ s.support, (∑ j : Fin d, MvPolynomial.C (L (EuclideanSpace.single j 1) i) *
      MvPolynomial.X j) ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦
      (MvPolynomial.totalDegree_pow _ _).trans (by have := hlin i; nlinarith))
  have hs_le : ∑ i ∈ s.support, s i ≤ p.totalDegree :=
    Finset.le_sup (f := fun t : Fin d →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hprod.trans hs_le])

private lemma evenMomentMvPoly_eq_ballReprodKernelPoly_pos {d : ℕ} (hd : 1 ≤ d) {μ : ℝ}
    (hμ : 0 < μ) (n : ℕ) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall 0 1) :
    evenMomentMvPoly (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) n) n y (posMom μ) =
      ballReprodKernelPoly d μ n y := by
  have hd_cast : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hν : -1 / 2 < μ - 1 / 2 := by linarith
  have hμ' : -1 / 2 < μ := by linarith
  have hb : -1 / 2 < μ + ((d : ℝ) - 1) / 2 := by linarith
  have hy_le : ‖y‖ ^ 2 ≤ 1 := by have := mem_closedBall_zero_iff.mp hy; nlinarith [norm_nonneg y]
  set yLift : EuclideanSpace ℝ (Fin (d + 1)) := ballCons d (Real.sqrt (1 - ‖y‖ ^ 2), y)
  have hyLift_norm : ‖yLift‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_ballCons,
      Real.sq_sqrt (by linarith)]; ring
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero hyLift_norm
  let Qm (m : ℕ) : MvPolynomial (Fin d) ℝ :=
    evenMomentMvPoly (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m) m y (posMom μ)
  let Rq (q : MvPolynomial (Fin d) ℝ) : ℝ[X] := sliceMarginalPoly (μ - 1 / 2)
      (compLinearMvPoly U.symm.toLinearEquiv.toLinearMap (MvPolynomial.rename Fin.succ q))
  have hRq_deg (q : MvPolynomial (Fin d) ℝ) : (Rq q).natDegree ≤ q.totalDegree :=
    (natDegree_sliceMarginalPoly_le _ _).trans ((totalDegree_compLinearMvPoly_le _ _).trans
      (MvPolynomial.totalDegree_rename_le _ _))
  have hRq_one (q : MvPolynomial (Fin d) ℝ) : (Rq q).eval 1 = MvPolynomial.eval y q := by
    dsimp only [Rq]; rw [eval_one_sliceMarginalPoly hν, eval_compLinearMvPoly]
    have hUsym : U.symm.toLinearEquiv.toLinearMap (EuclideanSpace.single 0 1) = yLift := by
      change U.symm (EuclideanSpace.single 0 1) = yLift; rw [← hU, U.symm_apply_apply]
    have hcomp : (⇑yLift ∘ Fin.succ) = ⇑y := by ext j; exact ballCons_succ d _ y j
    rw [hUsym, MvPolynomial.eval_rename, hcomp]
  have hbridge (m : ℕ) (q : MvPolynomial (Fin d) ℝ) : ∫ x, MvPolynomial.eval x q *
      MvPolynomial.eval x (Qm m) ∂(ballJacobiMeasure d μ) = Polynomial.gegenbauerWeightConst (μ +
      ((d : ℝ) - 1) / 2) * ∫ t in (-1 : ℝ)..1, (Rq q).eval t * (Polynomial.zonalGegenbauerPoly (μ
      + ((d : ℝ) - 1) / 2) m).eval t * (1 - t ^ 2) ^ ((μ + ((d : ℝ) - 1) / 2) - 1 / 2) := by
    set Z := Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m
    set qLift : MvPolynomial (Fin (d + 1)) ℝ := MvPolynomial.rename Fin.succ q
    set qRot : MvPolynomial (Fin (d + 1)) ℝ :=
      compLinearMvPoly U.symm.toLinearEquiv.toLinearMap qLift
    let F (w : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
      MvPolynomial.eval w qLift * Z.eval ⟪w, yLift⟫
    let G (w : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := MvPolynomial.eval w qRot * Z.eval (w 0)
    have hF_cont : Continuous F := (continuous_eval_euclidean qLift).mul (Z.continuous.comp
        (continuous_id.inner continuous_const))
    have hG_cont : Continuous G :=
      (continuous_eval_euclidean qRot).mul (Z.continuous.comp (PiLp.continuous_apply 2 _ 0))
    have hFG (w : EuclideanSpace ℝ (Fin (d + 1))) : F (U.symm w) = G w := by
      dsimp only [F, G, qRot]; rw [eval_compLinearMvPoly]
      have hin : ⟪U.symm w, yLift⟫ = w 0 := by
        rw [← U.inner_map_map (U.symm w) yLift, U.apply_symm_apply, hU, PiLp.inner_apply]
        simp [PiLp.single_apply]
      rw [hin]; rfl
    have hmp := measurePreserving_linearIsometryEquiv_ballJacobiMeasure (μ - 1 / 2) U.symm
    have heq_FG : ∫ w, F w ∂(ballJacobiMeasure (d + 1) (μ - 1 / 2)) =
        ∫ w, G w ∂(ballJacobiMeasure (d + 1) (μ - 1 / 2)) := by
      rw [← hmp.integral_comp U.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding F]
      exact integral_congr_ae (ae_of_all _ hFG)
    have hL := integral_ballJacobiMeasure_slice_lift hμ
      (continuous_integrable_ballJacobiMeasure hν hF_cont)
    have hR := integral_ballJacobiMeasure_slice_marginal hν
      (continuous_integrable_ballJacobiMeasure hν hG_cont)
    have hL_eq : Polynomial.gegenbauerWeightConst (μ - 1 / 2) * (∫ x, (∫ r in (-1 : ℝ)..1,
          F (ballCons d (Real.sqrt (1 - ‖x‖ ^ 2) * r, x)) * (1 - r ^ 2) ^ (μ - 1))
          ∂(ballJacobiMeasure d μ)) =
        ∫ x, MvPolynomial.eval x q * MvPolynomial.eval x (Qm m) ∂(ballJacobiMeasure d μ) := by
      rw [← integral_const_mul, integral_ballJacobiMeasure hμ', integral_ballJacobiMeasure hμ']
      congr 1; refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      congr 1
      have hpull_q : (∫ r in (-1 : ℝ)..1, F (ballCons d (Real.sqrt (1 - ‖x‖ ^ 2) * r, x)) * (1 - r
          ^ 2) ^ (μ - 1)) = MvPolynomial.eval x q * ∫ r in (-1 : ℝ)..1, Z.eval (⟪x, y⟫ + r *
          Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)) * (1 - r ^ 2) ^ (μ - 1) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        dsimp only [F, qLift, yLift]
        rw [MvPolynomial.eval_rename, show (⇑(ballCons d (Real.sqrt (1 - ‖x‖ ^ 2) * r, x)) ∘
            Fin.succ) = ⇑x by ext j; exact ballCons_succ d _ x j, inner_ballCons,
          show Real.sqrt (1 - ‖x‖ ^ 2) * r * Real.sqrt (1 - ‖y‖ ^ 2) + ⟪x, y⟫ =
            ⟪x, y⟫ + r * Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2) by ring]; ring
      rw [hpull_q, eval_evenMomentMvPoly_posMom hμ
        (Polynomial.natDegree_zonalGegenbauerPoly_le _ m) (ball_subset_closedBall hx) hy]; ring
    have hR_eq : Polynomial.gegenbauerWeightConst ((μ - 1 / 2) + (d : ℝ) / 2) * (∫ t in (-1 :
        ℝ)..1, (∫ u, G (ballCons d (t, Real.sqrt (1 - t ^ 2) • u)) ∂(ballJacobiMeasure d (μ - 1 /
        2))) * (1 - t ^ 2) ^ ((μ - 1 / 2) + ((d : ℝ) - 1) / 2)) = Polynomial.gegenbauerWeightConst
        (μ + ((d : ℝ) - 1) / 2) * ∫ t in (-1 : ℝ)..1, (Rq q).eval t * Z.eval t * (1 - t ^ 2) ^ ((μ
        + ((d : ℝ) - 1) / 2) - 1 / 2) := by
      rw [show (μ - 1 / 2) + (d : ℝ) / 2 = μ + ((d : ℝ) - 1) / 2 by ring,
        show (μ - 1 / 2) + ((d : ℝ) - 1) / 2 = (μ + ((d : ℝ) - 1) / 2) - 1 / 2 by ring]
      congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      dsimp only [G, Rq, qRot, qLift]; simp_rw [ballCons_zero, integral_mul_const]
      rw [eval_sliceMarginalPoly hν _ ht]
    rw [← hL_eq, ← hL, heq_FG, hR, hR_eq]
  have hQm_mem (m : ℕ) : Qm m ∈ ballOrthogonalSubmodule d μ m := by
    rw [mem_ballOrthogonalSubmodule_iff hμ']
    refine ⟨evenMomentMvPoly_mem_polyLeSubmodule _ m y _, fun q hq hm0 ↦ ?_⟩
    simp_rw [mul_comm (MvPolynomial.eval _ (Qm m))]; rw [hbridge m q]
    exact Polynomial.gegenbauerWeightConst_mul_integral_poly_mul_zonalGegenbauerPoly hb m
      ((hRq_deg q).trans_lt (lt_of_le_of_lt (mem_polyLeSubmodule.mp hq) (by omega)))
  refine eq_ballReprodKernelPoly_of_forall_integral hμ' (hQm_mem n) fun p hp ↦ ?_
  have hp_deg : p.totalDegree ≤ n :=
    mem_polyLeSubmodule.mp (ballOrthogonalSubmodule_le_polyLeSubmodule d μ n hp)
  have hsum := Polynomial.sum_gegenbauerWeightConst_mul_integral_zonalGegenbauerPoly hb n
    ((hRq_deg p).trans hp_deg)
  rw [hRq_one p] at hsum; simp_rw [← hbridge _ p] at hsum; rw [Finset.sum_eq_single n] at hsum
  · exact hsum
  · intro m _ hmn; exact integral_eval_mul_eq_zero_of_ne hμ' hmn.symm hp (hQm_mem m)
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- **Addition formula on the unit ball (`0 < μ`)**: for `1 ≤ d`, `0 < μ`, and
`x, y ∈ Metric.closedBall 0 1`, `ballReprodKernel d μ n x y` is the ultraspherical integral of
`Polynomial.zonalGegenbauerPoly (μ + (d - 1)/2) n`. -/
theorem ballReprodKernel_eq_integral {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ) (n : ℕ) {x y :
    EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) :
    ballReprodKernel d μ n x y = Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ r in (-1 :
    ℝ)..1, (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) n).eval (⟪x, y⟫ + r * Real.sqrt
    (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2)) * (1 - r ^ 2) ^ (μ - 1) := by
  rw [ballReprodKernel_apply, ← evenMomentMvPoly_eq_ballReprodKernelPoly_pos hd hμ n hy,
    eval_evenMomentMvPoly_posMom hμ (Polynomial.natDegree_zonalGegenbauerPoly_le _ n) hx hy]

private lemma continuous_ringChoose (k : ℕ) : Continuous (fun s : ℝ ↦ Ring.choose s k) := by
  have heq : (fun s : ℝ ↦ Ring.choose s k) =
      fun s : ℝ ↦ (ascPochhammer ℝ k).eval (s - (k : ℝ) + 1) / (k ! : ℝ) := by
    ext s
    have h : (k ! : ℝ) * Ring.multichoose (s - (k : ℝ) + 1) k =
        (ascPochhammer ℕ k).smeval (s - (k : ℝ) + 1) := by
      simpa [nsmul_eq_mul] using
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer (s - (k : ℝ) + 1) k
    rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval,
      show s - (k : ℝ) + 1 + (k : ℝ) - 1 = s by ring] at h
    rw [eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero), mul_comm, h]
  rw [heq]
  exact ((ascPochhammer ℝ k).continuous.comp
    ((continuous_id.sub continuous_const).add continuous_const)).div_const _

private lemma continuous_coeff_jacobiPoly_diag (m j : ℕ) :
    Continuous (fun b : ℝ ↦ (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m).coeff j) := by
  let Qk (k : ℕ) : ℝ[X] := (Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X - 1)) ^ (m - k) *
    (Polynomial.C (2 : ℝ)⁻¹ * (Polynomial.X + 1)) ^ k
  have heq : (fun b : ℝ ↦ (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m).coeff j) = fun b ↦ ∑
      k ∈ Finset.range (m + 1), (Ring.choose (b - 1 / 2 + (m : ℝ)) k * Ring.choose (b - 1 / 2 + (m
      : ℝ)) (m - k)) * (Qk k).coeff j := by
    ext b; change Polynomial.lcoeff ℝ j (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m) = _
    rw [Polynomial.jacobiPoly_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.lcoeff_apply, mul_assoc, Polynomial.coeff_C_mul]
  rw [heq]; refine finset_sum_continuous _ fun k _ ↦ ?_
  have hsh : Continuous (fun b : ℝ ↦ b - 1 / 2 + (m : ℝ)) :=
    (continuous_id.sub continuous_const).add continuous_const
  exact (((continuous_ringChoose k).comp hsh).mul
    ((continuous_ringChoose (m - k)).comp hsh)).mul continuous_const

private lemma continuousAt_coeff_zonalGegenbauerPoly {b₀ : ℝ} (hb₀ : -1 / 2 < b₀) (m j : ℕ) :
    ContinuousAt (fun b : ℝ ↦ (Polynomial.zonalGegenbauerPoly b m).coeff j) b₀ := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp_rw [Polynomial.zonalGegenbauerPoly_zero]; exact continuousAt_const
  · have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hev_one : Continuous (fun b : ℝ ↦
        (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m).eval 1) := by
      have h1 : (fun b : ℝ ↦ (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m).eval 1) =
          fun b ↦ ∑ i ∈ Finset.range (m + 1),
            (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m).coeff i * (1 : ℝ) ^ i := by
        ext b; exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
          (Polynomial.natDegree_jacobiPoly_le ℝ _ _ m)) 1
      rw [h1]; exact finset_sum_continuous _ fun i _ ↦
        (continuous_coeff_jacobiPoly_diag m i).mul continuous_const
    have hnorm_ca : ContinuousAt (fun b : ℝ ↦
        Polynomial.normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) m) b₀ := by
      let num (b : ℝ) : ℝ :=
        (ascPochhammer ℝ m).eval (b + 1 / 2) * (ascPochhammer ℝ m).eval (b + 1 / 2) *
          (2 * b + (m : ℝ))
      let den (b : ℝ) : ℝ :=
        (m ! : ℝ) * (ascPochhammer ℝ m).eval (2 * b + 1) * (2 * b + 2 * (m : ℝ))
      have hev : (fun b : ℝ ↦ Polynomial.normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) m) =ᶠ[
          nhds b₀] fun b ↦ num b / den b := by
        filter_upwards [Ioi_mem_nhds hb₀] with b (hb : -1 / 2 < b)
        rw [Polynomial.normalizedJacobiNormSq_eq_pochhammer (by linarith) (by linarith) m
          (Or.inl hm0), show b - 1 / 2 + 1 = b + 1 / 2 by ring,
          show b - 1 / 2 + (b - 1 / 2) + 2 = 2 * b + 1 by ring]
        dsimp only [num, den]; ring
      refine ContinuousAt.congr ?_ hev.symm
      have hp1 : Continuous (fun b : ℝ ↦ (ascPochhammer ℝ m).eval (b + 1 / 2)) :=
        (ascPochhammer ℝ m).continuous.comp (continuous_id.add continuous_const)
      have hp2 : Continuous (fun b : ℝ ↦ (ascPochhammer ℝ m).eval (2 * b + 1)) :=
        (ascPochhammer ℝ m).continuous.comp
          ((continuous_const.mul continuous_id).add continuous_const)
      exact (((hp1.mul hp1).mul
        ((continuous_const.mul continuous_id).add continuous_const)).continuousAt).div
        (((continuous_const.mul hp2).mul
          ((continuous_const.mul continuous_id).add continuous_const)).continuousAt)
        (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr m.factorial_ne_zero)
          (ascPochhammer_pos m (2 * b₀ + 1) (by linarith)).ne') (by linarith))
    have hzg : (fun b : ℝ ↦ (Polynomial.zonalGegenbauerPoly b m).coeff j) =ᶠ[nhds b₀]
        fun b ↦ ((Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m).eval 1 /
          Polynomial.normalizedJacobiNormSq (b - 1 / 2) (b - 1 / 2) m) *
          (Polynomial.jacobiPoly ℝ (b - 1 / 2) (b - 1 / 2) m).coeff j := by
      filter_upwards [Ioi_mem_nhds hb₀] with b hb
      rw [Polynomial.zonalGegenbauerPoly_eq_jacobi_div hb m, Polynomial.coeff_C_mul]
    refine ContinuousAt.congr ?_ hzg.symm
    exact (hev_one.continuousAt.div hnorm_ca
      (Polynomial.normalizedJacobiNormSq_ne_zero (by linarith) (by linarith) m)).mul
      (continuous_coeff_jacobiPoly_diag m j).continuousAt

/-- **Boundary addition formula on the unit ball (`μ = 0`)**: for `1 ≤ d` and
`x, y ∈ Metric.closedBall 0 1`, `ballReprodKernel d 0 n x y` is the symmetric endpoint average of
`Polynomial.zonalGegenbauerPoly ((d - 1)/2) n`. -/
theorem ballReprodKernel_zero_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x y : EuclideanSpace ℝ (Fin d)} (hx
    : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) : ballReprodKernel d 0 n x y =
    ((Polynomial.zonalGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval (⟪x, y⟫ + Real.sqrt (1 - ‖x‖ ^ 2)
    * Real.sqrt (1 - ‖y‖ ^ 2)) + (Polynomial.zonalGegenbauerPoly (((d : ℝ) - 1) / 2) n).eval (⟪x,
    y⟫ - Real.sqrt (1 - ‖x‖ ^ 2) * Real.sqrt (1 - ‖y‖ ^ 2))) / 2 := by
  have hd_cast : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb₀ : -1 / 2 < ((d : ℝ) - 1) / 2 := by linarith
  have h0_lt : (-1 / 2 : ℝ) < 0 := by norm_num
  have : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  let Qpos (μ : ℝ) (m : ℕ) : MvPolynomial (Fin d) ℝ :=
    evenMomentMvPoly (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m) m y (posMom μ)
  let Qzero (m : ℕ) : MvPolynomial (Fin d) ℝ :=
    evenMomentMvPoly (Polynomial.zonalGegenbauerPoly (((d : ℝ) - 1) / 2) m) m y zeroMom
  have hpoly_lim (R : MvPolynomial (Fin d) ℝ) : Filter.Tendsto (fun μ : ℝ ↦ ∫ u, MvPolynomial.eval
      u R ∂(ballJacobiMeasure d μ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u, MvPolynomial.eval u R
      ∂(ballJacobiMeasure d 0))) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      1).exists_bound_of_continuousOn (continuous_eval_euclidean R).continuousOn
    exact tendsto_ballJacobiMeasure_zero
      ((norm_nonneg _).trans (hM 0 (mem_closedBall_zero_iff.mpr (by simp))))
      (Filter.Eventually.of_forall fun _ ↦ (continuous_eval_euclidean R).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ u hu ↦ hM u (ball_subset_closedBall hu))
      (fun _ _ ↦ tendsto_const_nhds)
  have hexp_int {μ : ℝ} (hμ : -1 / 2 < μ) (m : ℕ) (q : MvPolynomial (Fin d) ℝ) (P : ℝ[X]) (mom : ℕ
      → ℝ) : (∫ u, MvPolynomial.eval u q * MvPolynomial.eval u (evenMomentMvPoly P m y mom)
      ∂(ballJacobiMeasure d μ)) = ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (j / 2 + 1),
      (P.coeff j * (j.choose (2 * l) : ℝ) * (1 - ‖y‖ ^ 2) ^ l * mom (2 * l)) * ∫ u,
      MvPolynomial.eval u (q * evenBasisMvPoly y j l) ∂(ballJacobiMeasure d μ) := by
    rw [← inner_toBallLp_eq_integral hμ]; dsimp only [evenMomentMvPoly]; rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, real_inner_smul_right, inner_toBallLp_eq_integral hμ]
    congr 1; exact integral_congr_ae (ae_of_all _ fun u ↦ (map_mul _ _ _).symm)
  have hlim_int (m : ℕ) (q : MvPolynomial (Fin d) ℝ) : Filter.Tendsto (fun μ : ℝ ↦ ∫ u,
      MvPolynomial.eval u q * MvPolynomial.eval u (Qpos μ m) ∂(ballJacobiMeasure d μ)) (nhdsWithin
      0 (Set.Ioi 0)) (nhds (∫ u, MvPolynomial.eval u q * MvPolynomial.eval u (Qzero m)
      ∂(ballJacobiMeasure d 0))) := by
    have hev : (fun μ : ℝ ↦ ∫ u, MvPolynomial.eval u q * MvPolynomial.eval u (Qpos μ m)
        ∂(ballJacobiMeasure d μ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun μ ↦ ∑ j ∈ Finset.range (m + 1),
        ∑ l ∈ Finset.range (j / 2 + 1), ((Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2)
        m).coeff j * (j.choose (2 * l) : ℝ) * (1 - ‖y‖ ^ 2) ^ l * posMom μ (2 * l)) * ∫ u,
        MvPolynomial.eval u (q * evenBasisMvPoly y j l) ∂(ballJacobiMeasure d μ) := by
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      exact hexp_int (by linarith) m q _ _
    rw [Filter.tendsto_congr' hev, hexp_int h0_lt m q _ _]
    refine finset_sum_tendsto _ fun j _ ↦ finset_sum_tendsto _ fun l _ ↦ ?_
    have hca : ContinuousAt (fun μ : ℝ ↦
        (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) / 2) m).coeff j) 0 :=
      ContinuousAt.comp (g := fun b ↦ (Polynomial.zonalGegenbauerPoly b m).coeff j)
        (f := fun μ : ℝ ↦ μ + ((d : ℝ) - 1) / 2)
        (by rw [zero_add]; exact continuousAt_coeff_zonalGegenbauerPoly hb₀ m j)
        (continuous_id.add continuous_const).continuousAt
    have hc_lim : Filter.Tendsto (fun μ : ℝ ↦ (Polynomial.zonalGegenbauerPoly (μ + ((d : ℝ) - 1) /
        2) m).coeff j) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Polynomial.zonalGegenbauerPoly (((d : ℝ)
        - 1) / 2) m).coeff j)) := by
      simpa [zero_add] using hca.tendsto.mono_left nhdsWithin_le_nhds
    have hmom_lim : Filter.Tendsto (fun μ : ℝ ↦ posMom μ (2 * l))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (zeroMom (2 * l))) :=
      Polynomial.tendsto_gegenbauerWeightConst_integral_zero (continuous_pow (2 * l)).continuousOn
    exact (((hc_lim.mul tendsto_const_nhds).mul tendsto_const_nhds).mul hmom_lim).mul
      (hpoly_lim (q * evenBasisMvPoly y j l))
  have hQzero_mem (m : ℕ) : Qzero m ∈ ballOrthogonalSubmodule d 0 m := by
    rw [mem_ballOrthogonalSubmodule_iff h0_lt]
    refine ⟨evenMomentMvPoly_mem_polyLeSubmodule _ m y _, fun q hq hm0 ↦ ?_⟩
    simp_rw [mul_comm (MvPolynomial.eval _ (Qzero m))]
    have hev0 : (fun μ : ℝ ↦ ∫ u, MvPolynomial.eval u q * MvPolynomial.eval u (Qpos μ m)
        ∂(ballJacobiMeasure d μ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      dsimp only [Qpos]; rw [evenMomentMvPoly_eq_ballReprodKernelPoly_pos hd hμ m hy]
      simpa only [ballReprodKernel_apply] using
        integral_eval_mul_ballReprodKernel_eq_zero_of_lt (by linarith)
          (lt_of_le_of_lt (mem_polyLeSubmodule.mp hq) (by omega)) y
    exact tendsto_nhds_unique (hlim_int m q) (tendsto_const_nhds.congr' hev0.symm)
  have hQzero_eq : Qzero n = ballReprodKernelPoly d 0 n y := by
    refine eq_ballReprodKernelPoly_of_forall_integral h0_lt (hQzero_mem n) fun p hp ↦ ?_
    have hp_deg : p.totalDegree ≤ n :=
      mem_polyLeSubmodule.mp (ballOrthogonalSubmodule_le_polyLeSubmodule d 0 n hp)
    have hev_sum : (fun μ : ℝ ↦ ∑ m ∈ Finset.range (n + 1), ∫ u, MvPolynomial.eval u p *
        MvPolynomial.eval u (Qpos μ m) ∂(ballJacobiMeasure d μ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun
        _ ↦ MvPolynomial.eval y p := by
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
      have h1 : ∀ m ∈ Finset.range (n + 1),
          (∫ u, MvPolynomial.eval u p * MvPolynomial.eval u (Qpos μ m) ∂(ballJacobiMeasure d μ)) =
          ∫ u, MvPolynomial.eval u p * ballReprodKernel d μ m u y ∂(ballJacobiMeasure d μ) := by
        intro m _; dsimp only [Qpos]
        rw [evenMomentMvPoly_eq_ballReprodKernelPoly_pos hd hμ m hy]
        simp_rw [ballReprodKernel_apply]
      rw [Finset.sum_congr rfl h1]
      exact sum_integral_eval_mul_ballReprodKernel_eq_eval (by linarith) n hp_deg y
    have hsum_zero : (∑ m ∈ Finset.range (n + 1), ∫ u, MvPolynomial.eval u p * MvPolynomial.eval u
        (Qzero m) ∂(ballJacobiMeasure d 0)) = MvPolynomial.eval y p :=
      tendsto_nhds_unique (finset_sum_tendsto _ fun m _ ↦ hlim_int m p)
        (tendsto_const_nhds.congr' hev_sum.symm)
    rw [Finset.sum_eq_single n] at hsum_zero
    · exact hsum_zero
    · intro m _ hmn; exact integral_eval_mul_eq_zero_of_ne h0_lt hmn.symm hp (hQzero_mem m)
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  rw [ballReprodKernel_apply, ← hQzero_eq]
  exact eval_evenMomentMvPoly_zeroMom (Polynomial.natDegree_zonalGegenbauerPoly_le _ n) hx hy
end ReproducingKernelAndAddition
end UnitBallJacobi
