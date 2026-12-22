module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.Viscosity.NormalizedPLaplacian.Jet
public import PaperLib.Analysis.Viscosity.Semijet
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Regularized Operators and Crandall–Lions Viscosity Solutions for Normalized $p(\cdot)$-Laplacians

Regularized quasilinear operators, Crandall–Lions envelopes, degenerate ellipticity, and viscosity
subsolutions, supersolutions, and solutions for normalized variable-exponent $p(\cdot)$-Laplace
equations on finite-dimensional real inner product spaces, using the canonical extremal Rayleigh
eigenvalues `TauCeti.PDE.symmMinEigenvalue` and `TauCeti.PDE.symmMaxEigenvalue`:

* Regularized normalized $p$-Laplace operator
  (`PaperLib.NormalizedPLaplace.regNormalizedPLaplaceOp`) and classical regularized solutions
  (`PaperLib.NormalizedPLaplace.IsClassicalRegNormalizedPLaplaceSolution`).
* Crandall–Lions upper and lower envelopes
  (`PaperLib.NormalizedPLaplace.negNormalizedPLaplaceUpper`,
  `PaperLib.NormalizedPLaplace.negNormalizedPLaplaceLower`) and degenerate ellipticity for $p > 1$
  (`PaperLib.NormalizedPLaplace.isDegenerateElliptic_negNormalizedPLaplaceUpper`).
* Viscosity supersolutions, subsolutions, and solutions
  (`PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySupersolution`,
  `PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySubsolution`,
  `PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySolution`), classical-to-viscosity
  consistency (`PaperLib.NormalizedPLaplace.isNormalizedPLaplaceViscositySolution_of_contDiffOn`),
  and quadratic benchmark verifications.

## Main definitions

* `PaperLib.NormalizedPLaplace.regNormalizedPLaplaceOp`,
  `PaperLib.NormalizedPLaplace.IsClassicalRegNormalizedPLaplaceSolution`.
* `PaperLib.NormalizedPLaplace.negNormalizedPLaplaceUpper`,
  `PaperLib.NormalizedPLaplace.negNormalizedPLaplaceLower`.
* `PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySupersolution`,
  `PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySubsolution`,
  `PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySolution`.

## Main results

* `PaperLib.NormalizedPLaplace.isDegenerateElliptic_negNormalizedPLaplaceUpper`.
* `PaperLib.NormalizedPLaplace.isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin`,
  `PaperLib.NormalizedPLaplace.isNormalizedPLaplaceViscositySubsolution_iff_localMax`.
* `PaperLib.NormalizedPLaplace.isNormalizedPLaplaceViscositySolution_of_contDiffOn`.
* `PaperLib.NormalizedPLaplace.isNormalizedPLaplaceViscositySolution_half_norm_sq_fin_two`,
  `PaperLib.NormalizedPLaplace.not_isNormalizedPLaplaceViscositySolution_norm_sq_fin_two`.

## References

* L. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, American Mathematical Society,
  1995.
* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. 27 (1992), 1–67.
* P. Juutinen, P. Lindqvist, and J. J. Manfredi, *On the equivalence of viscosity solutions and
  weak solutions for a quasi-linear equation*, SIAM J. Math. Anal. 33 (2001), 699–717.
* P. Lindqvist, *Notes on the Stationary $p$-Laplace Equation*, Springer, 2019.
* Yuqing Wang, Yuan Zhou, *A quantitative second order Sobolev regularity for (inhmogeneous)
  normalized $p(\cdot)$-Laplace equations*, arXiv:2403.03784 (2024) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Module Set TauCeti TauCeti.PDE
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace PaperLib.NormalizedPLaplace

/-! ### Section 1: Regularized Operator and Extremal Rayleigh Quotients -/

section RegularizedAndEigenvalues

/-- Regularized negative normalized $p$-Laplace operator
$-\Delta v - (p - 2) \frac{\langle D^2 v\, Dv, Dv \rangle}{\|Dv\|^2 + \varepsilon}$
expressed on jet coordinates `(q, X) : E × (E →L[ℝ] E)`. -/
def regNormalizedPLaplaceOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ε : ℝ) (q : E) (X : E →L[ℝ] E) : ℝ :=
  -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * (⟪X q, q⟫_ℝ / (‖q‖ ^ 2 + ε))

/-- Definitional unfolding of `PaperLib.NormalizedPLaplace.regNormalizedPLaplaceOp`. -/
theorem regNormalizedPLaplaceOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ε : ℝ) (q : E) (X : E →L[ℝ] E) :
    regNormalizedPLaplaceOp p ε q X =
      -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * (⟪X q, q⟫_ℝ / (‖q‖ ^ 2 + ε)) := by
  rw [regNormalizedPLaplaceOp]

/-- Evaluation of `regNormalizedPLaplaceOp` at zero gradient reduces to `-(tr X)`. -/
@[simp, grind =]
theorem regNormalizedPLaplaceOp_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ε : ℝ) (X : E →L[ℝ] E) :
    regNormalizedPLaplaceOp p ε (0 : E) X = -(LinearMap.trace ℝ E X.toLinearMap) := by
  simp [regNormalizedPLaplaceOp_def]

/-- Negation symmetry of `regNormalizedPLaplaceOp` in `(q, X)`. -/
theorem regNormalizedPLaplaceOp_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p ε : ℝ) (q : E) (X : E →L[ℝ] E) :
    regNormalizedPLaplaceOp p ε (-q) (-X) = -regNormalizedPLaplaceOp p ε q X := by
  simp only [regNormalizedPLaplaceOp_def, ContinuousLinearMap.toLinearMap_neg, map_neg,
    neg_apply, inner_neg_right, neg_neg, norm_neg]
  ring

/-- Classical $C^2$ solution predicate for the regularized equation
$-\Delta v - (p(x) - 2)\frac{\Delta_\infty v}{\|\nabla v\|^2 + \varepsilon} + v = g$ on $\Omega$. -/
def IsClassicalRegNormalizedPLaplaceSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : Set E) (p g : E → ℝ) (ε : ℝ) (v : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 v Ω ∧
    ∀ x ∈ Ω, regNormalizedPLaplaceOp (p x) ε (∇ v x) (TauCeti.hessianOperator v x) + v x = g x

/-- Equivalence unfolding `PaperLib.NormalizedPLaplace.IsClassicalRegNormalizedPLaplaceSolution`. -/
theorem isClassicalRegNormalizedPLaplaceSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} {p g : E → ℝ} {ε : ℝ} {v : E → ℝ} :
    IsClassicalRegNormalizedPLaplaceSolution Ω p g ε v ↔
      ContDiffOn ℝ 2 v Ω ∧
        ∀ x ∈ Ω,
          regNormalizedPLaplaceOp (p x) ε (∇ v x) (TauCeti.hessianOperator v x) + v x = g x := by
  rw [IsClassicalRegNormalizedPLaplaceSolution]

end RegularizedAndEigenvalues

/-! ### Section 2: Crandall–Lions Envelopes and Viscosity Solutions -/

section ViscositySolutions

/-- Upper semicontinuous Crandall–Lions envelope $F_p^\ast(q, X)$ of $-\Delta^N_p$, evaluated at
both nonzero gradients and critical points $q = 0$. -/
def negNormalizedPLaplaceUpper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (q : E) (X : E →L[ℝ] E) : ℝ := by
  classical
  exact if q ≠ 0 then -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * (⟪X q, q⟫_ℝ / ‖q‖ ^ 2)
  else if 2 ≤ p then -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * symmMinEigenvalue X
  else -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * symmMaxEigenvalue X

/-- Definitional unfolding of `PaperLib.NormalizedPLaplace.negNormalizedPLaplaceUpper` when
$q \ne 0$. -/
theorem negNormalizedPLaplaceUpper_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) {q : E} (hq : q ≠ 0) (X : E →L[ℝ] E) :
    negNormalizedPLaplaceUpper p q X = regNormalizedPLaplaceOp p 0 q X := by
  classical
  rw [negNormalizedPLaplaceUpper, regNormalizedPLaplaceOp_def, add_zero]
  split_ifs
  rfl

/-- Definitional unfolding of `PaperLib.NormalizedPLaplace.negNormalizedPLaplaceUpper` for
$q = 0$, $p \ge 2$. -/
theorem negNormalizedPLaplaceUpper_zero_of_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) (X : E →L[ℝ] E) :
    negNormalizedPLaplaceUpper p (0 : E) X =
      -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * symmMinEigenvalue X := by
  classical
  rw [negNormalizedPLaplaceUpper]
  simp [hp]

/-- Definitional unfolding of `PaperLib.NormalizedPLaplace.negNormalizedPLaplaceUpper` for
$q = 0$, $p < 2$. -/
theorem negNormalizedPLaplaceUpper_zero_of_lt_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : p < 2) (X : E →L[ℝ] E) :
    negNormalizedPLaplaceUpper p (0 : E) X =
      -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * symmMaxEigenvalue X := by
  classical
  rw [negNormalizedPLaplaceUpper]
  simp [not_le.mpr hp]

/-- Lower semicontinuous Crandall–Lions envelope $(F_p)_\ast(q, X) = -F_p^\ast(-q, -X)$ of
$-\Delta^N_p$. -/
def negNormalizedPLaplaceLower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (q : E) (X : E →L[ℝ] E) : ℝ :=
  -negNormalizedPLaplaceUpper p (-q) (-X)

/-- Explicit formula for `negNormalizedPLaplaceLower` when $q \ne 0$. -/
theorem negNormalizedPLaplaceLower_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) {q : E} (hq : q ≠ 0) (X : E →L[ℝ] E) :
    negNormalizedPLaplaceLower p q X = regNormalizedPLaplaceOp p 0 q X := by
  rw [negNormalizedPLaplaceLower, negNormalizedPLaplaceUpper_of_ne_zero p (neg_ne_zero.mpr hq),
    regNormalizedPLaplaceOp_neg, neg_neg]

/-- Explicit formula for `negNormalizedPLaplaceLower` when $q = 0$ and $p \ge 2$. -/
theorem negNormalizedPLaplaceLower_zero_of_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) (X : E →L[ℝ] E) :
    negNormalizedPLaplaceLower p (0 : E) X =
      -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * symmMaxEigenvalue X := by
  rw [negNormalizedPLaplaceLower, neg_zero, negNormalizedPLaplaceUpper_zero_of_two_le hp,
    ContinuousLinearMap.toLinearMap_neg, map_neg, symmMinEigenvalue_neg]
  ring

/-- Explicit formula for `negNormalizedPLaplaceLower` when $q = 0$ and $p < 2$. -/
theorem negNormalizedPLaplaceLower_zero_of_lt_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : p < 2) (X : E →L[ℝ] E) :
    negNormalizedPLaplaceLower p (0 : E) X =
      -(LinearMap.trace ℝ E X.toLinearMap) - (p - 2) * symmMinEigenvalue X := by
  rw [negNormalizedPLaplaceLower, neg_zero, negNormalizedPLaplaceUpper_zero_of_lt_two hp,
    ContinuousLinearMap.toLinearMap_neg, map_neg, symmMaxEigenvalue_neg]
  ring

/-- Degenerate ellipticity of `negNormalizedPLaplaceUpper p` whenever `1 < p`. -/
theorem isDegenerateElliptic_negNormalizedPLaplaceUpper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {p : ℝ} (hp : 1 < p) :
    IsDegenerateElliptic (fun _ _ ↦ negNormalizedPLaplaceUpper (E := E) p) := by
  rw [isDegenerateElliptic_iff]
  intro _ _ q X Y _ _ hXY
  have htr_diff_bound : ∀ {v : E}, ‖v‖ = 1 →
      ⟪Y v, v⟫_ℝ - ⟪X v, v⟫_ℝ ≤
        LinearMap.trace ℝ E Y.toLinearMap - LinearMap.trace ℝ E X.toLinearMap := by
    intro v hv
    have hn0 : 0 < finrank ℝ E := Module.finrank_pos
    let s : Set (Fin (finrank ℝ E)) := {⟨0, hn0⟩}
    let w : Fin (finrank ℝ E) → E := fun i ↦ if i = ⟨0, hn0⟩ then v else 0
    have hw : Orthonormal ℝ (s.domRestrict w) := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hi : (i : Fin (finrank ℝ E)) = ⟨0, hn0⟩ := Set.mem_singleton_iff.mp i.property
        simp [w, hi, hv]
      · have hi : (i : Fin (finrank ℝ E)) = ⟨0, hn0⟩ := Set.mem_singleton_iff.mp i.property
        have hj : (j : Fin (finrank ℝ E)) = ⟨0, hn0⟩ := Set.mem_singleton_iff.mp j.property
        exact absurd (Subtype.ext (hi.trans hj.symm)) hij
    have hcard : finrank ℝ E = Fintype.card (Fin (finrank ℝ E)) := (Fintype.card_fin _).symm
    obtain ⟨b, hb0⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hcard
    have hv0 : b ⟨0, hn0⟩ = v := by
      simpa [w] using hb0 ⟨0, hn0⟩ (Set.mem_singleton _)
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, LinearMap.trace_eq_matrix_trace ℝ b.toBasis,
      Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]
    have hdiag_nn : ∀ i : Fin (finrank ℝ E),
        0 ≤ ((LinearMap.toMatrix b.toBasis b.toBasis Y.toLinearMap) i i -
          (LinearMap.toMatrix b.toBasis b.toBasis X.toLinearMap) i i) := fun i ↦ by
      simp only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
      linarith [hXY (b i), real_inner_comm (b i) (Y (b i)), real_inner_comm (b i) (X (b i))]
    have hdiag0 : ⟪Y v, v⟫_ℝ - ⟪X v, v⟫_ℝ =
        (LinearMap.toMatrix b.toBasis b.toBasis Y.toLinearMap) ⟨0, hn0⟩ ⟨0, hn0⟩ -
          (LinearMap.toMatrix b.toBasis b.toBasis X.toLinearMap) ⟨0, hn0⟩ ⟨0, hn0⟩ := by
      simp only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe, hv0]
      rw [real_inner_comm v (Y v), real_inner_comm v (X v)]
    rw [hdiag0]
    exact Finset.single_le_sum (fun i _ ↦ hdiag_nn i) (Finset.mem_univ _)
  have htr : LinearMap.trace ℝ E X.toLinearMap ≤ LinearMap.trace ℝ E Y.toLinearMap := by
    have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨v, hv⟩ := hne
    rw [Metric.mem_sphere, dist_zero_right] at hv
    linarith [hXY v, htr_diff_bound hv]
  by_cases hq : q = 0
  · subst hq
    rcases le_or_gt 2 p with hp2 | hp2
    · rw [negNormalizedPLaplaceUpper_zero_of_two_le hp2,
        negNormalizedPLaplaceUpper_zero_of_two_le hp2]
      have hmin := (symmEigenvalues_le_of_loewner hXY).1
      nlinarith
    · rw [negNormalizedPLaplaceUpper_zero_of_lt_two hp2,
        negNormalizedPLaplaceUpper_zero_of_lt_two hp2]
      have hmax_sub : symmMaxEigenvalue Y - symmMaxEigenvalue X ≤
          LinearMap.trace ℝ E Y.toLinearMap - LinearMap.trace ℝ E X.toLinearMap := by
        obtain ⟨η, hη, hη_eq⟩ := exists_mem_sphere_inner_eq_symmMaxEigenvalue Y
        have hη_norm : ‖η‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hη
        have h1 : ⟪X η, η⟫_ℝ ≤ symmMaxEigenvalue X :=
          inner_le_symmMaxEigenvalue_of_mem_sphere X hη
        have h2 := htr_diff_bound hη_norm
        linarith
      nlinarith
  · rw [negNormalizedPLaplaceUpper_of_ne_zero p hq, negNormalizedPLaplaceUpper_of_ne_zero p hq,
      regNormalizedPLaplaceOp_def, regNormalizedPLaplaceOp_def, add_zero]
    set η : E := (‖q‖⁻¹) • q
    have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hη : ‖η‖ = 1 := by
      simp [η, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
    have hquad_X : ⟪X q, q⟫_ℝ / ‖q‖ ^ 2 = ⟪X η, η⟫_ℝ := by
      simp only [η, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp [hqn.ne']
    have hquad_Y : ⟪Y q, q⟫_ℝ / ‖q‖ ^ 2 = ⟪Y η, η⟫_ℝ := by
      simp only [η, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp [hqn.ne']
    rw [hquad_X, hquad_Y]
    have hqXY := hXY η
    have hdiff := htr_diff_bound hη
    by_cases _hp2 : 2 ≤ p <;> nlinarith

/-- Viscosity supersolution to $-\Delta^N_{p(\cdot)} u = f$ in $\Omega$: lower semicontinuous $u$
on $\Omega$ satisfying $F_{p(x_0)}^\ast(\nabla \varphi(x_0), D^2\varphi(x_0)) \ge f(x_0)$ whenever
$\varphi \in C^2(\Omega)$ touches $u$ from below at $x_0 \in \Omega$. -/
def IsNormalizedPLaplaceViscositySupersolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : Set E) (p f u : E → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω →
      TouchesFromBelowOn Ω u φ x₀ →
      f x₀ ≤ negNormalizedPLaplaceUpper (p x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀)

/-- Definitional unfolding of
`PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySupersolution`. -/
theorem isNormalizedPLaplaceViscositySupersolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : Set E) (p f u : E → ℝ) :
    IsNormalizedPLaplaceViscositySupersolution Ω p f u =
      (LowerSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω →
          TouchesFromBelowOn Ω u φ x₀ →
          f x₀ ≤ negNormalizedPLaplaceUpper (p x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀)) := by
  rw [IsNormalizedPLaplaceViscositySupersolution]

/-- Viscosity subsolution to $-\Delta^N_{p(\cdot)} u = f$ in $\Omega$: upper semicontinuous $u$ on
$\Omega$ such that $-u$ is a viscosity supersolution to $-\Delta^N_{p(\cdot)} (-u) = -f$ in
$\Omega$. -/
def IsNormalizedPLaplaceViscositySubsolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : Set E) (p f u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
    IsNormalizedPLaplaceViscositySupersolution Ω p (-f) (-u)

/-- Viscosity solution to $-\Delta^N_{p(\cdot)} u = f$ in $\Omega$: continuous $u$ on $\Omega$
that is both a viscosity supersolution and a viscosity subsolution. -/
def IsNormalizedPLaplaceViscositySolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : Set E) (p f u : E → ℝ) : Prop :=
  ContinuousOn u Ω ∧
    IsNormalizedPLaplaceViscositySupersolution Ω p f u ∧
    IsNormalizedPLaplaceViscositySubsolution Ω p f u

/-- Equivalence between `TouchesFromBelowOn` and `IsLocalMin` formulations of
`IsNormalizedPLaplaceViscositySupersolution` on open sets $\Omega$. -/
theorem isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {p f u : E → ℝ} :
    IsNormalizedPLaplaceViscositySupersolution Ω p f u ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω →
          IsLocalMin (fun y ↦ u y - φ y) x₀ →
          f x₀ ≤ negNormalizedPLaplaceUpper (p x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
  rw [isNormalizedPLaplaceViscositySupersolution_def]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ φ hφ hmin ↦ ?_, fun h x₀ hx₀ φ hφ htouch ↦ ?_⟩
  · let ψ : E → ℝ := fun y ↦ φ y + (u x₀ - φ x₀)
    have hψ : ContDiffOn ℝ 2 ψ Ω := hφ.add contDiffOn_const
    have htouch : TouchesFromBelowOn Ω u ψ x₀ := by
      refine touchesFromBelowOn_iff.mpr ⟨hx₀, by ring, ?_⟩
      refine nhdsWithin_le_nhds (hmin.mono fun y hy ↦ ?_)
      change u x₀ - φ x₀ ≤ u y - φ y at hy
      dsimp [ψ]
      linarith
    have hres := h x₀ hx₀ ψ hψ htouch
    have hgrad_fun : ∇ ψ = ∇ φ :=
      funext fun _ ↦ by apply TauCeti.gradient_add_const
    have hgrad : ∇ ψ x₀ = ∇ φ x₀ := congrFun hgrad_fun x₀
    have hhess : TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_fun]
    rwa [hgrad, hhess] at hres
  · rw [touchesFromBelowOn_iff] at htouch
    refine h x₀ hx₀ φ hφ ?_
    rw [IsLocalMin, IsMinFilter, htouch.2.1]
    filter_upwards [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀) ▸ htouch.2.2] with y hy
    linarith

private lemma gradient_neg_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) : ∇ (-f) x = -∇ f x := by
  rw [TauCeti.gradient_neg]

private lemma hessianOperator_neg_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (x : E) :
    TauCeti.hessianOperator (-f) x = -TauCeti.hessianOperator f x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-f) = -∇ f from funext (gradient_neg_apply f), fderiv_neg]

/-- Equivalence between `IsNormalizedPLaplaceViscositySubsolution` and the local-maximum /
`negNormalizedPLaplaceLower` characterization on open sets $\Omega$. -/
theorem isNormalizedPLaplaceViscositySubsolution_iff_localMax {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {p f u : E → ℝ} :
    IsNormalizedPLaplaceViscositySubsolution Ω p f u ↔
      UpperSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω →
          IsLocalMax (fun y ↦ u y - φ y) x₀ →
          negNormalizedPLaplaceLower (p x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ f x₀ := by
  have hdual_lsc : LowerSemicontinuousOn (-u) Ω ↔ UpperSemicontinuousOn u Ω :=
    ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  rw [IsNormalizedPLaplaceViscositySubsolution,
    isNormalizedPLaplaceViscositySupersolution_iff_isLocalMin hΩ]
  refine ⟨fun ⟨husc, _, hsup⟩ ↦ ⟨husc, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩,
      fun ⟨husc, hsub⟩ ↦ ⟨husc, hdual_lsc.mpr husc, fun x₀ hx₀ ψ hψ hmin ↦ ?_⟩⟩
  · have hmin : IsLocalMin (fun y ↦ (-u) y - (-φ) y) x₀ := by
      refine hmax.mono fun y hy ↦ ?_
      dsimp at hy ⊢; linarith
    have hres := hsup x₀ hx₀ (-φ) hφ.neg hmin
    rw [Pi.neg_apply, gradient_neg_apply, hessianOperator_neg_apply] at hres
    have hlow : negNormalizedPLaplaceLower (p x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀) =
        -negNormalizedPLaplaceUpper (p x₀) (-∇ φ x₀) (-TauCeti.hessianOperator φ x₀) := by
      rw [negNormalizedPLaplaceLower]
    linarith
  · have hmax : IsLocalMax (fun y ↦ u y - (-ψ) y) x₀ := by
      refine hmin.mono fun y hy ↦ ?_
      dsimp at hy ⊢; linarith
    have hres := hsub x₀ hx₀ (-ψ) hψ.neg hmax
    rw [gradient_neg_apply, hessianOperator_neg_apply,
      negNormalizedPLaplaceLower, neg_neg, neg_neg] at hres
    change -f x₀ ≤ negNormalizedPLaplaceUpper (p x₀) (∇ ψ x₀) (TauCeti.hessianOperator ψ x₀)
    linarith

/-- Equivalence unfolding `PaperLib.NormalizedPLaplace.IsNormalizedPLaplaceViscositySolution`. -/
theorem isNormalizedPLaplaceViscositySolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Ω : Set E}
    {p f u : E → ℝ} :
    IsNormalizedPLaplaceViscositySolution Ω p f u ↔
      ContinuousOn u Ω ∧
        IsNormalizedPLaplaceViscositySupersolution Ω p f u ∧
        IsNormalizedPLaplaceViscositySubsolution Ω p f u := by
  rw [IsNormalizedPLaplaceViscositySolution]

/-- Every classical $C^2(\Omega)$ solution of $-\Delta^N_{p(\cdot)} u = f$ with $p > 1$ on an open
set $\Omega$ is a viscosity solution. -/
theorem isNormalizedPLaplaceViscositySolution_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {Ω : Set E} (hΩ : IsOpen Ω) {p f u : E → ℝ} (hp : ∀ x ∈ Ω, 1 < p x)
    (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω,
      negNormalizedPLaplaceUpper (p x) (∇ u x) (TauCeti.hessianOperator u x) = f x ∧
      negNormalizedPLaplaceLower (p x) (∇ u x) (TauCeti.hessianOperator u x) = f x) :
    IsNormalizedPLaplaceViscositySolution Ω p f u := by
  have hsuper : IsNormalizedPLaplaceViscositySupersolution Ω p f u := by
    rw [isNormalizedPLaplaceViscositySupersolution_def]
    refine ⟨hu.continuousOn.lowerSemicontinuousOn, fun x₀ hx₀ φ hφ htouch ↦ ?_⟩
    have hu_at : ContDiffAt ℝ 2 u x₀ := hu.contDiffAt (hΩ.mem_nhds hx₀)
    have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hΩ.mem_nhds hx₀)
    have hjet := mem_lowerSemijet_of_touchesFromBelowOn hφ_at htouch
    obtain ⟨hgrad, hhess⟩ := eq_gradient_and_hessianOperator_le_of_mem_lowerSemijet hΩ hu_at hjet
    have hdeg := isDegenerateElliptic_iff.mp
      (isDegenerateElliptic_negNormalizedPLaplaceUpper (E := E) (hp x₀ hx₀)) x₀ (u x₀)
      (∇ φ x₀) (TauCeti.hessianOperator φ x₀) (TauCeti.hessianOperator u x₀)
      hφ_at.isSelfAdjoint_hessianOperator.isSymmetric
      hu_at.isSelfAdjoint_hessianOperator.isSymmetric hhess
    have heq1 := (heq x₀ hx₀).1
    rw [← hgrad] at heq1
    linarith
  have hsub : IsNormalizedPLaplaceViscositySubsolution Ω p f u := by
    rw [isNormalizedPLaplaceViscositySubsolution_iff_localMax hΩ]
    refine ⟨hu.continuousOn.upperSemicontinuousOn, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
    have hu_at : ContDiffAt ℝ 2 u x₀ := hu.contDiffAt (hΩ.mem_nhds hx₀)
    have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hΩ.mem_nhds hx₀)
    have htouch : TouchesFromAboveOn Ω u (fun y ↦ φ y + (u x₀ - φ x₀)) x₀ := by
      refine touchesFromAboveOn_iff.mpr ⟨hx₀, by ring, nhdsWithin_le_nhds (hmax.mono fun y hy ↦ ?_)⟩
      dsimp at hy ⊢; linarith
    have hφ'_at : ContDiffAt ℝ 2 (fun y ↦ φ y + (u x₀ - φ x₀)) x₀ := hφ_at.add contDiffAt_const
    have hjet := mem_upperSemijet_of_touchesFromAboveOn hφ'_at htouch
    have hgrad_fun : ∇ (fun y ↦ φ y + (u x₀ - φ x₀)) = ∇ φ :=
      funext fun _ ↦ by apply TauCeti.gradient_add_const
    have hgrad' : ∇ (fun y ↦ φ y + (u x₀ - φ x₀)) x₀ = ∇ φ x₀ := congrFun hgrad_fun x₀
    have hhess' : TauCeti.hessianOperator (fun y ↦ φ y + (u x₀ - φ x₀)) x₀ =
        TauCeti.hessianOperator φ x₀ := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad_fun]
    rw [hgrad', hhess'] at hjet
    obtain ⟨hgrad, hhess⟩ := eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ hu_at hjet
    have hneg_symm : ∀ v : E,
        ⟪(-TauCeti.hessianOperator φ x₀) v, v⟫_ℝ ≤ ⟪(-TauCeti.hessianOperator u x₀) v, v⟫_ℝ :=
      fun v ↦ by simp only [neg_apply, inner_neg_left]; linarith [hhess v]
    have hφ_neg_symm : (-TauCeti.hessianOperator φ x₀).toLinearMap.IsSymmetric :=
      fun v w ↦ by
        simpa [neg_apply, inner_neg_left, inner_neg_right] using
          hφ_at.isSelfAdjoint_hessianOperator.isSymmetric v w
    have hu_neg_symm : (-TauCeti.hessianOperator u x₀).toLinearMap.IsSymmetric :=
      fun v w ↦ by
        simpa [neg_apply, inner_neg_left, inner_neg_right] using
          hu_at.isSelfAdjoint_hessianOperator.isSymmetric v w
    have hdeg := isDegenerateElliptic_iff.mp
      (isDegenerateElliptic_negNormalizedPLaplaceUpper (E := E) (hp x₀ hx₀)) x₀ (u x₀)
      (-∇ φ x₀) (-TauCeti.hessianOperator φ x₀) (-TauCeti.hessianOperator u x₀)
      hφ_neg_symm hu_neg_symm hneg_symm
    have hlow : negNormalizedPLaplaceLower (p x₀) (∇ φ x₀) (TauCeti.hessianOperator φ x₀) =
        -negNormalizedPLaplaceUpper (p x₀) (-∇ φ x₀) (-TauCeti.hessianOperator φ x₀) := by
      rw [negNormalizedPLaplaceLower]
    have hlow_u : negNormalizedPLaplaceLower (p x₀) (∇ u x₀) (TauCeti.hessianOperator u x₀) =
        -negNormalizedPLaplaceUpper (p x₀) (-∇ u x₀) (-TauCeti.hessianOperator u x₀) := by
      rw [negNormalizedPLaplaceLower]
    have heq2 := (heq x₀ hx₀).2
    rw [hlow_u, ← hgrad] at heq2
    rw [hlow]
    linarith
  exact ⟨hu.continuousOn, hsuper, hsub⟩

/-- Positive benchmark check on `EuclideanSpace ℝ (Fin 2)`: $u(x) = \frac{1}{2}\|x\|^2$ is a
viscosity solution to $-\Delta^N_3 u = -3$ on $\mathbb{R}^2$, exercising both the nondegenerate
locus $x \ne 0$ and the degenerate gradient point $x = 0$. -/
theorem isNormalizedPLaplaceViscositySolution_half_norm_sq_fin_two :
    IsNormalizedPLaplaceViscositySolution (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ 3) (fun _ ↦ -3) (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have hu : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := fun x ↦ by
    simpa [one_div] using TauCeti.gradient_mul_norm_sq_add (1 : ℝ) 0 x
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x =
        ContinuousLinearMap.id ℝ _ := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, show (∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ‖y‖ ^ 2)) = id from funext hgrad]
    exact fderiv_id
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap = 2 := by
    rw [ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  have hmin1 : symmMinEigenvalue (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = 1 := by
    simpa using symmMinEigenvalue_smul_id (E := EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
  have hmax1 : symmMaxEigenvalue (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = 1 := by
    simpa using symmMaxEigenvalue_smul_id (E := EuclideanSpace ℝ (Fin 2)) (1 : ℝ)
  refine isNormalizedPLaplaceViscositySolution_of_contDiffOn isOpen_univ
    (fun _ _ ↦ by norm_num) hu.contDiffOn fun x _ ↦ ?_
  rw [hgrad x, hhess x]
  by_cases hx : x = 0
  · subst hx
    rw [negNormalizedPLaplaceUpper_zero_of_two_le (by norm_num),
      negNormalizedPLaplaceLower_zero_of_two_le (by norm_num), htr, hmin1, hmax1]
    norm_num
  · have hxn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    rw [negNormalizedPLaplaceUpper_of_ne_zero _ hx, negNormalizedPLaplaceLower_of_ne_zero _ hx,
      regNormalizedPLaplaceOp_def, add_zero, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, div_self hxn, htr]
    norm_num

/-- Negative benchmark check on `EuclideanSpace ℝ (Fin 2)`: $v(x) = \|x\|^2$ is not a viscosity
solution to $-\Delta^N_3 v = 0$ on $\mathbb{R}^2$. -/
theorem not_isNormalizedPLaplaceViscositySolution_norm_sq_fin_two :
    ¬ IsNormalizedPLaplaceViscositySolution (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
      (fun _ ↦ 3) (fun _ ↦ 0) (fun x ↦ ‖x‖ ^ 2) := by
  intro ⟨_, hsuper, _⟩
  rw [isNormalizedPLaplaceViscositySupersolution_def] at hsuper
  have hv : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hres := hsuper.2 0 (mem_univ 0) (fun x ↦ ‖x‖ ^ 2) hv.contDiffOn
    (touchesFromBelowOn_iff.mpr ⟨mem_univ 0, rfl, .of_forall fun _ ↦ le_rfl⟩)
  have hg : (∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)) = fun x ↦ (2 : ℝ) • x :=
    funext fun x ↦ by
      simpa [sub_zero] using TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2)) x
  have hgrad0 : ∇ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0 = 0 := by
    rw [hg]; simp
  have hhess0 : TauCeti.hessianOperator (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) 0 =
      (2 : ℝ) • ContinuousLinearMap.id ℝ _ := by
    rw [← TauCeti.fderiv_gradient, hg]
    exact (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt).const_smul
      (2 : ℝ)).fderiv
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap = 4 := by
    rw [ContinuousLinearMap.toLinearMap_smul, map_smul, ContinuousLinearMap.coe_id,
      LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul]
    norm_num
  have hmin2 : symmMinEigenvalue ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
      2 :=
    symmMinEigenvalue_smul_id (E := EuclideanSpace ℝ (Fin 2)) (2 : ℝ)
  rw [hgrad0, hhess0, negNormalizedPLaplaceUpper_zero_of_two_le (by norm_num), htr, hmin2] at hres
  norm_num at hres

end ViscositySolutions

end PaperLib.NormalizedPLaplace
