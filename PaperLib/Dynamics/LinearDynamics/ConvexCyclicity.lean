module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Convex Cyclicity, Convex Transitivity, and Dual Point Spectrum

This module develops convex polynomials, real-polynomial functional calculus for continuous linear
operators, convex orbits, convex-cyclicity, and convex-transitivity:

- Convex polynomials (`Dynamics.IsConvexPolynomial`): real polynomials $P \in \mathbb{R}[X]$ with
  nonnegative coefficients and $P(1) = 1$, closure under multiplication and convex combinations,
  and the geometric and Cesàro families (`Dynamics.geomConvexPoly`, `Dynamics.cesaroConvexPoly`)
  with their operator telescoping identities.
- Operator evaluation (`Dynamics.evalRealPoly`): algebraic, pointwise sum, and operator-norm
  estimates for evaluating $P \in \mathbb{R}[X]$ at a continuous $\mathbb{K}$-linear operator
  $T : X \to_L[\mathbb{K}] X$.
- Convex orbits, convex-cyclicity, and convex-transitivity (`Dynamics.convexOrbit`,
  `Dynamics.IsConvexCyclicVector`, `Dynamics.IsConvexCyclic`, `Dynamics.IsConvexTransitive`):
  identification of `Dynamics.convexOrbit T x` with the convex hull of the forward orbit,
  hypercyclicity and topological transitivity implications, and the Baire category $G_\delta$ /
  residuality theorem (`Dynamics.isGδ_convexCyclicVectors`,
  `Dynamics.IsConvexTransitive.residual_convexCyclicVectors`,
  `Dynamics.IsConvexTransitive.isConvexCyclic`).
- Hahn--Banach dual characterization
  (`Dynamics.isConvexCyclicVector_iff_forall_re_clm_not_bddAbove`) and Rezaei's dense-subset
  convex-transitivity criterion (`Dynamics.isConvexTransitive_of_dense_tendsto_zero`).
- Range density (`Dynamics.IsConvexCyclicVector.denseRange`), Feldman's shifted and high-degree
  convex polynomial approximation lemmas
  (`Dynamics.IsConvexCyclicVector.exists_convexPolynomial_X_pow_mul_norm_sub_lt`,
  `Dynamics.IsConvexCyclicVector.exists_convexPolynomial_deg_gt_norm_sub_lt`), Rezaei's density
  theorem for convex-cyclic vectors when the dual point spectrum is empty
  (`Dynamics.denseRange_aeval_of_empty_dual_pointSpectrum`,
  `Dynamics.IsConvexCyclic.dense_convexCyclicVectors_of_empty_dual_pointSpectrum`), contraction
  obstructions (`Dynamics.not_isConvexCyclic_of_norm_le`), and complex scalar realizations.

## Main declarations

- `Dynamics.IsConvexPolynomial`, `Dynamics.evalRealPoly`, `Dynamics.geomConvexPoly`,
  `Dynamics.cesaroConvexPoly`: convex polynomials, real-polynomial operator evaluation, and concrete
  geometric and Cesàro convex polynomial families.
- `Dynamics.convexOrbit`, `Dynamics.convexOrbit_eq_convexHull_orbit`,
  `Dynamics.IsConvexCyclicVector`, `Dynamics.IsConvexCyclic`, `Dynamics.IsConvexTransitive`,
  `Dynamics.isGδ_convexCyclicVectors`, `Dynamics.IsConvexTransitive.isConvexCyclic`: convex orbits
  and topological/Baire theory of convex-cyclicity.
- `Dynamics.isConvexCyclicVector_iff_forall_re_clm_not_bddAbove`: Bermúdez--Bonilla--Feldman
  Hahn--Banach characterization of convex-cyclic vectors.
- `Dynamics.isConvexTransitive_of_dense_tendsto_zero`: Rezaei's convex-transitivity criterion.
- `Dynamics.IsConvexCyclicVector.denseRange`,
  `Dynamics.IsConvexCyclicVector.exists_convexPolynomial_X_pow_mul_norm_sub_lt`,
  `Dynamics.IsConvexCyclicVector.exists_convexPolynomial_deg_gt_norm_sub_lt`: range density and
  Feldman's shifted and high-degree convex approximation lemmas.
- `Dynamics.denseRange_aeval_of_empty_dual_pointSpectrum`,
  `Dynamics.IsConvexCyclic.dense_convexCyclicVectors_of_empty_dual_pointSpectrum`: Rezaei's empty
  dual point spectrum theorem.
- `Dynamics.not_isConvexCyclic_of_norm_le`, `Dynamics.not_isConvexCyclic_id_complex`,
  `Dynamics.exists_isConvexCyclic_scalar_complex`: contraction obstruction and complex scalar
  witnesses.

## References

* M. R. Azimi, I. Akbarbaglu, M. Asadipour, *Convex-Cyclic Weighted Translations On Locally
  Compact Groups*, arXiv:2211.01623 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial Topology
open scoped Pointwise

namespace Dynamics

section ConvexPolynomials

/-- A real polynomial $P \in \mathbb{R}[X]$ is a convex polynomial if all of its coefficients are
nonnegative and $P(1) = 1$. -/
def IsConvexPolynomial (P : ℝ[X]) : Prop :=
  (∀ i : ℕ, 0 ≤ P.coeff i) ∧ P.eval 1 = 1

/-- Definitional equality for `Dynamics.IsConvexPolynomial`. -/
lemma isConvexPolynomial_def (P : ℝ[X]) :
    IsConvexPolynomial P = ((∀ i : ℕ, 0 ≤ P.coeff i) ∧ P.eval 1 = 1) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsConvexPolynomial`. -/
lemma isConvexPolynomial_iff {P : ℝ[X]} :
    IsConvexPolynomial P ↔ (∀ i : ℕ, 0 ≤ P.coeff i) ∧ P.eval 1 = 1 :=
  Iff.rfl

/-- Every coefficient of a convex polynomial is nonnegative. -/
lemma IsConvexPolynomial.coeff_nonneg {P : ℝ[X]} (hP : IsConvexPolynomial P) (i : ℕ) :
    0 ≤ P.coeff i :=
  hP.1 i

/-- A convex polynomial evaluates to $1$ at $X = 1$. -/
lemma IsConvexPolynomial.eval_one {P : ℝ[X]} (hP : IsConvexPolynomial P) : P.eval 1 = 1 :=
  hP.2

/-- Every coefficient of a convex polynomial is at most $1$. -/
lemma IsConvexPolynomial.coeff_le_one {P : ℝ[X]} (hP : IsConvexPolynomial P) (i : ℕ) :
    P.coeff i ≤ 1 := by
  by_cases hi : i ∈ P.support
  · have hsum : ∑ j ∈ P.support, P.coeff j = 1 := by
      simpa [Polynomial.eval_eq_sum, Polynomial.sum_def] using hP.eval_one
    calc
      P.coeff i ≤ ∑ j ∈ P.support, P.coeff j :=
        Finset.single_le_sum (fun j _ ↦ hP.coeff_nonneg j) hi
      _ = 1 := hsum
  · rw [Polynomial.notMem_support_iff.mp hi]
    exact zero_le_one

/-- Every convex polynomial is nonzero. -/
lemma IsConvexPolynomial.ne_zero {P : ℝ[X]} (hP : IsConvexPolynomial P) : P ≠ 0 := by
  intro h0
  have h1 := hP.eval_one
  simp [h0] at h1

/-- Any convex polynomial distinct from $1$ has degree at least $1$. -/
lemma IsConvexPolynomial.one_le_natDegree_of_ne_one {P : ℝ[X]} (hP : IsConvexPolynomial P)
    (hP1 : P ≠ 1) :
    1 ≤ P.natDegree := by
  by_contra hlt
  have hdeg : P.natDegree = 0 := by omega
  have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : P.coeff 0 = 1 := by
    have h1 := hP.eval_one
    rw [hC, Polynomial.eval_C] at h1
    exact h1
  exact hP1 (by rw [hC, hc0, map_one])

/-- The constant polynomial $1$ is a convex polynomial. -/
lemma isConvexPolynomial_one : IsConvexPolynomial 1 :=
  ⟨fun i ↦ by rw [Polynomial.coeff_one]; split_ifs <;> norm_num, Polynomial.eval_one⟩

/-- The monomial $X$ is a convex polynomial. -/
lemma isConvexPolynomial_X : IsConvexPolynomial Polynomial.X :=
  ⟨fun i ↦ by rw [Polynomial.coeff_X]; split_ifs <;> norm_num, Polynomial.eval_X⟩

/-- Every monomial $X^n$ ($n \in \mathbb{N}$) is a convex polynomial. -/
lemma isConvexPolynomial_X_pow (n : ℕ) : IsConvexPolynomial (Polynomial.X ^ n) :=
  ⟨fun i ↦ by rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num, by simp⟩

/-- The product of two convex polynomials is a convex polynomial. -/
lemma IsConvexPolynomial.mul {P Q : ℝ[X]} (hP : IsConvexPolynomial P)
    (hQ : IsConvexPolynomial Q) :
    IsConvexPolynomial (P * Q) := by
  refine ⟨fun i ↦ ?_, by rw [Polynomial.eval_mul, hP.eval_one, hQ.eval_one, mul_one]⟩
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun jk _ ↦ mul_nonneg (hP.coeff_nonneg jk.1) (hQ.coeff_nonneg jk.2)

/-- A binary convex combination $a P + b Q$ ($a, b \ge 0$, $a + b = 1$) of convex polynomials is
a convex polynomial. -/
lemma IsConvexPolynomial.convexCombo {P Q : ℝ[X]} (hP : IsConvexPolynomial P)
    (hQ : IsConvexPolynomial Q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsConvexPolynomial (a • P + b • Q) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hP.coeff_nonneg i)) (mul_nonneg hb (hQ.coeff_nonneg i))
  · simp only [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul, hP.eval_one, hQ.eval_one,
      mul_one, hab]

/-- Any finite convex combination $\sum_{i \in s} w_i P_i$ ($w_i \ge 0$, $\sum_{i \in s} w_i = 1$)
of convex polynomials is a convex polynomial. -/
lemma IsConvexPolynomial.finsetSum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {P : ι → ℝ[X]}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hP : ∀ i ∈ s, IsConvexPolynomial (P i)) :
    IsConvexPolynomial (∑ i ∈ s, w i • P i) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_nonneg fun i hi ↦ by
      rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      exact mul_nonneg (hw i hi) ((hP i hi).coeff_nonneg k)
  · rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
    calc
      ∑ i ∈ s, w i * (P i).eval 1
        = ∑ i ∈ s, w i * 1 := Finset.sum_congr rfl fun i hi ↦ by rw [(hP i hi).eval_one]
      _ = 1 := by simpa using hsum

end ConvexPolynomials

section EvalRealPoly

/-- Evaluation of a real polynomial $P \in \mathbb{R}[X]$ at a continuous $\mathbb{K}$-linear
operator $T : X \to_L[\mathbb{K}] X$, where $\mathbb{K}$ is an $\mathbb{R}$-algebra. -/
noncomputable def evalRealPoly {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (P : ℝ[X]) (T : X →L[𝕜] X) : X →L[𝕜] X :=
  P.eval₂
    { toFun := fun r ↦
        { toFun := fun x ↦ algebraMap ℝ 𝕜 r • x
          map_add' := fun x y ↦ smul_add _ x y
          map_smul' := fun a x ↦ by
            rw [RingHom.id_apply, smul_smul, Algebra.commutes, ← smul_smul]
          cont := continuous_const_smul _ }
      map_one' := by ext x; simp
      map_mul' := fun r s ↦ by
        ext x
        simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [← mul_smul, ← map_mul, mul_comm r s, map_mul, mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun r s ↦ by ext x; simp [add_smul] }
    T

/-- Pointwise evaluation of `Dynamics.evalRealPoly P T` as a finite sum over `P.support`. -/
lemma evalRealPoly_apply_eq_sum {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (P : ℝ[X]) (T : X →L[𝕜] X) (x : X) :
    evalRealPoly P T x = ∑ i ∈ P.support, algebraMap ℝ 𝕜 (P.coeff i) • (T ^ i) x := by
  rw [evalRealPoly, Polynomial.eval₂_eq_sum, Polynomial.sum_def, FunLike.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_apply_eq_comp]
  rfl

/-- Definitional pointwise expansion of `Dynamics.evalRealPoly`. -/
lemma evalRealPoly_def {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (P : ℝ[X]) (T : X →L[𝕜] X) (x : X) :
    evalRealPoly P T x = P.sum fun i r ↦ algebraMap ℝ 𝕜 r • (T ^ i) x :=
  evalRealPoly_apply_eq_sum P T x

/-- Over a commutative $\mathbb{R}$-algebra $\mathbb{K}$ on a topological $\mathbb{K}$-module
with continuous negation, `Dynamics.evalRealPoly P T` equals `Polynomial.aeval T` applied to
`P.map (algebraMap ℝ 𝕜)`. -/
lemma evalRealPoly_eq_aeval {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] (P : ℝ[X]) (T : X →L[𝕜] X) :
    evalRealPoly P T = Polynomial.aeval T (P.map (algebraMap ℝ 𝕜)) := by
  rw [evalRealPoly, Polynomial.aeval_def, Polynomial.eval₂_map]
  refine Polynomial.eval₂_congr ?_ rfl rfl
  ext r x
  simp

/-- Evaluating the zero polynomial yields the zero operator. -/
@[simp]
lemma evalRealPoly_zero {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (T : X →L[𝕜] X) :
    evalRealPoly 0 T = 0 :=
  Polynomial.eval₂_zero _ T

/-- Evaluating the constant polynomial $1$ yields the identity operator $1$. -/
@[simp, grind =]
lemma evalRealPoly_one {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (T : X →L[𝕜] X) :
    evalRealPoly 1 T = 1 :=
  Polynomial.eval₂_one _ T

/-- Evaluating the indeterminate $X$ at $T$ returns $T$. -/
@[simp, grind =]
lemma evalRealPoly_X {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (T : X →L[𝕜] X) :
    evalRealPoly Polynomial.X T = T :=
  Polynomial.eval₂_X _ T

/-- Evaluating $X^n$ at $T$ returns $T^n$. -/
@[simp, grind =]
lemma evalRealPoly_X_pow {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (n : ℕ) (T : X →L[𝕜] X) :
    evalRealPoly (Polynomial.X ^ n) T = T ^ n :=
  Polynomial.eval₂_X_pow _ T

/-- `Dynamics.evalRealPoly` is additive in the polynomial argument. -/
lemma evalRealPoly_add {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (P Q : ℝ[X]) (T : X →L[𝕜] X) :
    evalRealPoly (P + Q) T = evalRealPoly P T + evalRealPoly Q T :=
  Polynomial.eval₂_add _ T

/-- `Dynamics.evalRealPoly` respects subtraction of polynomials. -/
lemma evalRealPoly_sub {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] (P Q : ℝ[X]) (T : X →L[𝕜] X) :
    evalRealPoly (P - Q) T = evalRealPoly P T - evalRealPoly Q T := by
  rw [evalRealPoly, evalRealPoly, evalRealPoly]
  exact Polynomial.eval₂_sub (p := P) (q := Q) (x := T) _

/-- `Dynamics.evalRealPoly` is multiplicative in the polynomial argument. -/
lemma evalRealPoly_mul {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (P Q : ℝ[X]) (T : X →L[𝕜] X) :
    evalRealPoly (P * Q) T = evalRealPoly P T * evalRealPoly Q T :=
  Polynomial.eval₂_mul_noncomm _ T fun k ↦
    ContinuousLinearMap.ext fun x ↦ (T.map_smul (algebraMap ℝ 𝕜 (Q.coeff k)) x).symm

/-- Pointwise scalar compatibility for `Dynamics.evalRealPoly`. -/
@[simp]
lemma evalRealPoly_smul_apply {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (r : ℝ) (P : ℝ[X]) (T : X →L[𝕜] X) (x : X) :
    evalRealPoly (r • P) T x = algebraMap ℝ 𝕜 r • evalRealPoly P T x := by
  rw [← Polynomial.C_mul', evalRealPoly_mul, mul_apply_eq_comp, evalRealPoly, Polynomial.eval₂_C]
  rfl

/-- Scalar compatibility for `Dynamics.evalRealPoly` over a commutative $\mathbb{R}$-algebra. -/
lemma evalRealPoly_smul {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (r : ℝ) (P : ℝ[X]) (T : X →L[𝕜] X) :
    evalRealPoly (r • P) T = algebraMap ℝ 𝕜 r • evalRealPoly P T := by
  ext x
  exact evalRealPoly_smul_apply r P T x

/-- Pointwise evaluation of a constant real polynomial $C(r)$ at $T$. -/
@[simp]
lemma evalRealPoly_C_apply {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (r : ℝ) (T : X →L[𝕜] X) (x : X) :
    evalRealPoly (Polynomial.C r) T x = algebraMap ℝ 𝕜 r • x := by
  rw [evalRealPoly, Polynomial.eval₂_C]
  rfl

/-- Evaluation of a constant real polynomial $C(r)$ over a commutative $\mathbb{R}$-algebra. -/
lemma evalRealPoly_C {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]
    (r : ℝ) (T : X →L[𝕜] X) :
    evalRealPoly (Polynomial.C r) T = algebraMap ℝ 𝕜 r • 1 := by
  ext x
  simp

/-- Triangle-inequality bound for `Dynamics.evalRealPoly` of a convex polynomial on a seminormed
space. -/
theorem norm_evalRealPoly_apply_le {𝕜 X : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {P : ℝ[X]} (hP : IsConvexPolynomial P)
    (T : X →L[𝕜] X) (x : X) :
    ‖evalRealPoly P T x‖ ≤ ∑ i ∈ P.support, P.coeff i * ‖(T ^ i) x‖ := by
  rw [evalRealPoly_apply_eq_sum]
  calc
    ‖∑ i ∈ P.support, algebraMap ℝ 𝕜 (P.coeff i) • (T ^ i) x‖
      ≤ ∑ i ∈ P.support, ‖algebraMap ℝ 𝕜 (P.coeff i) • (T ^ i) x‖ := norm_sum_le _ _
    _ = ∑ i ∈ P.support, P.coeff i * ‖(T ^ i) x‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (hP.coeff_nonneg i)]

private lemma clm_pow_norm_le_of_norm_le {𝕜 X : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] {T : X →L[𝕜] X} (hT : ∀ y : X, ‖T y‖ ≤ ‖y‖)
    (i : ℕ) (x : X) :
    ‖(T ^ i) x‖ ≤ ‖x‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (hT ((T ^ i) x)).trans ih

/-- Every convex polynomial of a contraction ($‖T y‖ \le ‖y‖$ for all $y$) is again a
contraction: $‖\mathrm{evalRealPoly}\ P\ T\ x‖ \le ‖x‖$. -/
theorem IsConvexPolynomial.norm_evalRealPoly_apply_le_of_norm_le {𝕜 X : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    {P : ℝ[X]} (hP : IsConvexPolynomial P) {T : X →L[𝕜] X}
    (hT : ∀ y : X, ‖T y‖ ≤ ‖y‖) (x : X) :
    ‖evalRealPoly P T x‖ ≤ ‖x‖ := by
  have hsum : ∑ i ∈ P.support, P.coeff i = 1 := by
    simpa [Polynomial.eval_eq_sum, Polynomial.sum_def] using hP.eval_one
  calc
    ‖evalRealPoly P T x‖
      ≤ ∑ i ∈ P.support, P.coeff i * ‖(T ^ i) x‖ := norm_evalRealPoly_apply_le hP T x
    _ ≤ ∑ i ∈ P.support, P.coeff i * ‖x‖ :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (clm_pow_norm_le_of_norm_le hT i x) (hP.coeff_nonneg i)
    _ = (∑ i ∈ P.support, P.coeff i) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖x‖ := by rw [hsum, one_mul]

end EvalRealPoly

section ConcreteConvexPolynomials

/-- The geometric convex polynomial
$$P_{\beta, k}(X) = \frac{\beta - 1}{\beta^k - 1} \sum_{i = 0}^{k - 1} \beta^{k - 1 - i} X^i.$$
-/
noncomputable def geomConvexPoly (β : ℝ) (k : ℕ) : ℝ[X] :=
  ((β - 1) / (β ^ k - 1)) • ∑ i ∈ Finset.range k, (β ^ (k - 1 - i)) • Polynomial.X ^ i

/-- Definitional equality for `Dynamics.geomConvexPoly`. -/
lemma geomConvexPoly_def (β : ℝ) (k : ℕ) :
    geomConvexPoly β k =
      ((β - 1) / (β ^ k - 1)) • ∑ i ∈ Finset.range k, (β ^ (k - 1 - i)) • Polynomial.X ^ i :=
  rfl

/-- For $\beta > 1$ and $k \ge 1$, `Dynamics.geomConvexPoly β k` is a convex polynomial. -/
theorem isConvexPolynomial_geomConvexPoly {β : ℝ} (hβ : 1 < β) {k : ℕ} (hk : 1 ≤ k) :
    IsConvexPolynomial (geomConvexPoly β k) := by
  have hk_ne : k ≠ 0 := by omega
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hnum : 0 < β - 1 := sub_pos.mpr hβ
  have hden : 0 < β ^ k - 1 := sub_pos.mpr (one_lt_pow₀ hβ hk_ne)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [geomConvexPoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      ← Polynomial.lcoeff_apply, map_sum]
    refine mul_nonneg (div_nonneg hnum.le hden.le) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
      smul_eq_mul]
    refine mul_nonneg (pow_nonneg hβ_pos.le _) ?_
    split_ifs <;> norm_num
  · rw [geomConvexPoly, Polynomial.eval_smul, smul_eq_mul, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one, smul_eq_mul]
    have hreflect :
        (∑ i ∈ Finset.range k, β ^ (k - 1 - i)) = ∑ i ∈ Finset.range k, β ^ i := by
      simpa using Finset.sum_range_reflect (fun i ↦ β ^ i) k
    have hgeom : (∑ i ∈ Finset.range k, β ^ i) = (β ^ k - 1) / (β - 1) :=
      eq_div_of_mul_eq hnum.ne' (geom_sum_mul β k)
    rw [hreflect, hgeom]
    field_simp [hnum.ne', hden.ne']

/-- Operator telescoping identity for `Dynamics.geomConvexPoly`:
$$\mathrm{evalRealPoly}(P_{\beta, k}, T) (\beta I - T)
  = \frac{\beta - 1}{\beta^k - 1} (\beta^k I - T^k).$$ -/
theorem evalRealPoly_geomConvexPoly_mul_sub {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [Algebra ℝ 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] (β : ℝ) (k : ℕ) (T : X →L[𝕜] X) :
    evalRealPoly (geomConvexPoly β k) T * (algebraMap ℝ 𝕜 β • 1 - T) =
      (algebraMap ℝ 𝕜 ((β - 1) / (β ^ k - 1))) • (algebraMap ℝ 𝕜 (β ^ k) • 1 - T ^ k) := by
  have hcomm : Commute Polynomial.X (Polynomial.C β) := Commute.all _ _
  have hsum_poly :
      (∑ i ∈ Finset.range k, (β ^ (k - 1 - i)) • Polynomial.X ^ i) *
          (Polynomial.C β - Polynomial.X) =
        Polynomial.C (β ^ k) - Polynomial.X ^ k := by
    have h := hcomm.geom_sum₂_mul k
    have h1 :
        (∑ i ∈ Finset.range k, Polynomial.X ^ i * Polynomial.C β ^ (k - 1 - i)) =
          ∑ i ∈ Finset.range k, (β ^ (k - 1 - i)) • Polynomial.X ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← map_pow, mul_comm, Polynomial.C_mul']
    rw [h1, ← map_pow] at h
    calc
      (∑ i ∈ Finset.range k, (β ^ (k - 1 - i)) • Polynomial.X ^ i) *
          (Polynomial.C β - Polynomial.X)
        = -((∑ i ∈ Finset.range k, (β ^ (k - 1 - i)) • Polynomial.X ^ i) *
            (Polynomial.X - Polynomial.C β)) := by ring
      _ = -(Polynomial.X ^ k - Polynomial.C (β ^ k)) := by rw [h]
      _ = Polynomial.C (β ^ k) - Polynomial.X ^ k := by ring
  have hpoly :
      geomConvexPoly β k * (Polynomial.C β - Polynomial.X) =
        ((β - 1) / (β ^ k - 1)) • (Polynomial.C (β ^ k) - Polynomial.X ^ k) := by
    rw [geomConvexPoly, smul_mul_assoc, hsum_poly]
  have heval := congrArg (fun P : ℝ[X] ↦ evalRealPoly P T) hpoly
  simpa only [evalRealPoly_mul, evalRealPoly_sub, evalRealPoly_smul, evalRealPoly_C,
    evalRealPoly_X, evalRealPoly_X_pow] using heval

/-- The Cesàro convex polynomial
$$C_k(X) = \frac{1}{k} \sum_{i = 0}^{k - 1} X^i.$$ -/
noncomputable def cesaroConvexPoly (k : ℕ) : ℝ[X] :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, Polynomial.X ^ i

/-- Definitional equality for `Dynamics.cesaroConvexPoly`. -/
lemma cesaroConvexPoly_def (k : ℕ) :
    cesaroConvexPoly k = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, Polynomial.X ^ i :=
  rfl

/-- For every $k \ge 1$, `Dynamics.cesaroConvexPoly k` is a convex polynomial. -/
theorem isConvexPolynomial_cesaroConvexPoly {k : ℕ} (hk : 1 ≤ k) :
    IsConvexPolynomial (cesaroConvexPoly k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [cesaroConvexPoly, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      ← Polynomial.lcoeff_apply, map_sum]
    refine mul_nonneg (inv_nonneg.mpr hk_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  · rw [cesaroConvexPoly, Polynomial.eval_smul, smul_eq_mul, ← Polynomial.coe_evalRingHom,
      map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hk_pos.ne']

/-- Operator telescoping identity for `Dynamics.cesaroConvexPoly`:
$$\mathrm{evalRealPoly}(C_k, T)(I - T) = \frac{1}{k}(I - T^k).$$ -/
theorem evalRealPoly_cesaroConvexPoly_mul_one_sub {𝕜 X : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [Algebra ℝ 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] (k : ℕ) (T : X →L[𝕜] X) :
    evalRealPoly (cesaroConvexPoly k) T * (1 - T) =
      (algebraMap ℝ 𝕜 (k : ℝ)⁻¹) • (1 - T ^ k) := by
  have hpoly : cesaroConvexPoly k * (1 - Polynomial.X) = (k : ℝ)⁻¹ • (1 - Polynomial.X ^ k) := by
    rw [cesaroConvexPoly, smul_mul_assoc, geom_sum_mul_neg]
  have heval := congrArg (fun P : ℝ[X] ↦ evalRealPoly P T) hpoly
  simpa only [evalRealPoly_mul, evalRealPoly_sub, evalRealPoly_smul, evalRealPoly_one,
    evalRealPoly_X, evalRealPoly_X_pow] using heval

end ConcreteConvexPolynomials

section ConvexOrbitsAndTransitivity

variable {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜] [Algebra ℝ 𝕜] [AddCommGroup X]
  [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X] [ContinuousSMul 𝕜 X]

/-- The convex orbit of $x \in X$ under a continuous linear operator $T : X \to_L[\mathbb{K}] X$,
consisting of all vectors $\mathrm{evalRealPoly}(P, T) x$ as $P$ ranges over convex polynomials. -/
def convexOrbit (T : X →L[𝕜] X) (x : X) : Set X :=
  {y : X | ∃ P : ℝ[X], IsConvexPolynomial P ∧ evalRealPoly P T x = y}

/-- Definitional equality for `Dynamics.convexOrbit`. -/
lemma convexOrbit_def (T : X →L[𝕜] X) (x : X) :
    convexOrbit T x = {y : X | ∃ P : ℝ[X], IsConvexPolynomial P ∧ evalRealPoly P T x = y} :=
  rfl

/-- Equivalence characterizing membership in `Dynamics.convexOrbit`. -/
lemma mem_convexOrbit_iff {T : X →L[𝕜] X} {x y : X} :
    y ∈ convexOrbit T x ↔ ∃ P : ℝ[X], IsConvexPolynomial P ∧ evalRealPoly P T x = y :=
  Iff.rfl

/-- Every point $x \in X$ belongs to its own convex orbit under $T$. -/
lemma self_mem_convexOrbit (T : X →L[𝕜] X) (x : X) : x ∈ convexOrbit T x :=
  ⟨1, isConvexPolynomial_one, by simp⟩

/-- Every forward iterate $(T^n) x$ ($n \in \mathbb{N}$) belongs to the convex orbit of $x$. -/
lemma pow_mem_convexOrbit (T : X →L[𝕜] X) (x : X) (n : ℕ) : (T ^ n) x ∈ convexOrbit T x :=
  ⟨Polynomial.X ^ n, isConvexPolynomial_X_pow n, by simp⟩

/-- The convex orbit of any vector $x \in X$ under $T$ is a convex subset of $X$ over
$\mathbb{R}$. -/
theorem convex_convexOrbit [Module ℝ X] [IsScalarTower ℝ 𝕜 X] (T : X →L[𝕜] X) (x : X) :
    Convex ℝ (convexOrbit T x) := by
  rintro y₁ ⟨P₁, hP₁, rfl⟩ y₂ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
  refine ⟨a • P₁ + b • P₂, hP₁.convexCombo hP₂ ha hb hab, ?_⟩
  rw [evalRealPoly_add, add_apply, evalRealPoly_smul_apply,
    evalRealPoly_smul_apply, algebraMap_smul, algebraMap_smul]

/-- The convex orbit of $x \in X$ under $T$ coincides with the real convex hull of the forward
orbit $\{(T^n) x \mid n \in \mathbb{N}\}$. -/
theorem convexOrbit_eq_convexHull_orbit [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    (T : X →L[𝕜] X) (x : X) :
    convexOrbit T x = convexHull ℝ (Set.range fun n : ℕ ↦ (T ^ n) x) := by
  refine Set.Subset.antisymm ?_
    (convexHull_min (Set.range_subset_iff.mpr (pow_mem_convexOrbit T x)) (convex_convexOrbit T x))
  rintro y ⟨P, hP, rfl⟩
  have hsum : ∑ i ∈ P.support, P.coeff i = 1 := by
    simpa [Polynomial.eval_eq_sum, Polynomial.sum_def] using hP.eval_one
  have hcm :
      P.support.centerMass (fun i ↦ P.coeff i) (fun i ↦ (T ^ i) x) = evalRealPoly P T x := by
    rw [P.support.centerMass_eq_of_sum_1 _ hsum, evalRealPoly_apply_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (algebraMap_smul 𝕜 (P.coeff i) ((T ^ i) x)).symm
  rw [← hcm]
  exact P.support.centerMass_mem_convexHull (fun i _ ↦ hP.coeff_nonneg i) (by linarith)
    fun i _ ↦ ⟨i, rfl⟩

/-- A vector $x \in X$ is a convex-cyclic vector for $T : X \to_L[\mathbb{K}] X$ if its convex
orbit `Dynamics.convexOrbit T x` is dense in $X$. -/
def IsConvexCyclicVector (T : X →L[𝕜] X) (x : X) : Prop :=
  Dense (convexOrbit T x)

/-- Definitional equality for `Dynamics.IsConvexCyclicVector`. -/
lemma isConvexCyclicVector_def (T : X →L[𝕜] X) (x : X) :
    IsConvexCyclicVector T x = Dense (convexOrbit T x) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsConvexCyclicVector`. -/
@[simp, grind =]
lemma isConvexCyclicVector_iff {T : X →L[𝕜] X} {x : X} :
    IsConvexCyclicVector T x ↔ Dense (convexOrbit T x) :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is convex-cyclic if it admits at
least one convex-cyclic vector in $X$. -/
def IsConvexCyclic (T : X →L[𝕜] X) : Prop :=
  ∃ x : X, IsConvexCyclicVector T x

/-- Definitional equality for `Dynamics.IsConvexCyclic`. -/
lemma isConvexCyclic_def (T : X →L[𝕜] X) :
    IsConvexCyclic T = (∃ x : X, IsConvexCyclicVector T x) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsConvexCyclic`. -/
lemma isConvexCyclic_iff {T : X →L[𝕜] X} :
    IsConvexCyclic T ↔ ∃ x : X, IsConvexCyclicVector T x :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ is convex-transitive if for every
pair of nonempty open subsets $U, V \subseteq X$, there exists a convex polynomial
$P \in \mathbb{R}[X]$ such that $\mathrm{evalRealPoly}(P, T)(U) \cap V \neq \emptyset$. -/
def IsConvexTransitive (T : X →L[𝕜] X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ P : ℝ[X], IsConvexPolynomial P ∧ ((evalRealPoly P T) '' U ∩ V).Nonempty

/-- Definitional equality for `Dynamics.IsConvexTransitive`. -/
lemma isConvexTransitive_def (T : X →L[𝕜] X) :
    IsConvexTransitive T =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ P : ℝ[X], IsConvexPolynomial P ∧ ((evalRealPoly P T) '' U ∩ V).Nonempty) :=
  rfl

/-- Equivalence characterizing `Dynamics.IsConvexTransitive`. -/
lemma isConvexTransitive_iff {T : X →L[𝕜] X} :
    IsConvexTransitive T ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ P : ℝ[X], IsConvexPolynomial P ∧ ((evalRealPoly P T) '' U ∩ V).Nonempty :=
  Iff.rfl

/-- Preimage characterization of `Dynamics.IsConvexTransitive`. -/
lemma isConvexTransitive_iff_preimage {T : X →L[𝕜] X} :
    IsConvexTransitive T ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ P : ℝ[X], IsConvexPolynomial P ∧ (U ∩ (evalRealPoly P T) ⁻¹' V).Nonempty := by
  simp only [isConvexTransitive_iff, Set.image_inter_nonempty_iff]

/-- Every hypercyclic vector for $T$ is a convex-cyclic vector for $T$. -/
theorem IsHypercyclicVector.isConvexCyclicVector {T : X →L[𝕜] X} {x : X}
    (hx : IsHypercyclicVector T x) :
    IsConvexCyclicVector T x :=
  (isHypercyclicVector_iff.mp hx).mono (Set.range_subset_iff.mpr (pow_mem_convexOrbit T x))

/-- Every hypercyclic operator is convex-cyclic. -/
theorem IsHypercyclic.isConvexCyclic {T : X →L[𝕜] X} (hT : IsHypercyclic T) :
    IsConvexCyclic T :=
  let ⟨x, hx⟩ := isHypercyclic_iff.mp hT
  ⟨x, hx.isConvexCyclicVector⟩

/-- Every topologically transitive continuous linear operator is convex-transitive. -/
theorem IsTopologicallyTransitive.isConvexTransitive {T : X →L[𝕜] X}
    (hT : IsTopologicallyTransitive (⇑T)) :
    IsConvexTransitive T := by
  rw [isConvexTransitive_iff]
  intro U V hU hUne hV hVne
  obtain ⟨n, hn⟩ := (isTopologicallyTransitive_clm_iff T).mp hT U V hU hUne hV hVne
  exact ⟨Polynomial.X ^ n, isConvexPolynomial_X_pow n, by simpa using hn⟩

private lemma convexCyclicVectors_eq_iInter_countableBasis [SecondCountableTopology X]
    (T : X →L[𝕜] X) :
    {x : X | IsConvexCyclicVector T x} =
      ⋂ b : {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty},
        ⋃ P : {P : ℝ[X] // IsConvexPolynomial P}, ⇑(evalRealPoly P.val T) ⁻¹' b.val := by
  ext x
  rw [Set.mem_ofPred_eq, isConvexCyclicVector_iff,
    (TopologicalSpace.isBasis_countableBasis X).dense_iff, Set.mem_iInter]
  refine ⟨fun hx ⟨U, hU, hUne⟩ ↦ ?_, fun hx U hU hUne ↦ ?_⟩
  · obtain ⟨_, huU, P, hP, rfl⟩ := hx U hU hUne
    exact Set.mem_iUnion.mpr ⟨⟨P, hP⟩, huU⟩
  · obtain ⟨⟨P, hP⟩, hmem⟩ := Set.mem_iUnion.mp (hx ⟨U, hU, hUne⟩)
    exact ⟨evalRealPoly P T x, hmem, P, hP, rfl⟩

/-- On a second-countable topological $\mathbb{K}$-module $X$, the set of convex-cyclic vectors of
$T : X \to_L[\mathbb{K}] X$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_convexCyclicVectors [SecondCountableTopology X] (T : X →L[𝕜] X) :
    IsGδ {x : X | IsConvexCyclicVector T x} := by
  let B := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  rw [convexCyclicVectors_eq_iInter_countableBasis T]
  exact IsGδ.iInter_of_isOpen fun b ↦ isOpen_iUnion fun P ↦
    ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1).preimage
      (evalRealPoly P.val T).continuous

/-- On a second-countable topological $\mathbb{K}$-module $X$, if $T : X \to_L[\mathbb{K}] X$ is
convex-transitive, then the set of convex-cyclic vectors of $T$ is residual in $X$. -/
theorem IsConvexTransitive.residual_convexCyclicVectors [SecondCountableTopology X]
    {T : X →L[𝕜] X} (hT : IsConvexTransitive T) :
    {x : X | IsConvexCyclicVector T x} ∈ residual X := by
  let B := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB.to_subtype
  rw [convexCyclicVectors_eq_iInter_countableBasis T]
  refine countable_iInter_mem.mpr fun b ↦ residual_of_dense_open
    (isOpen_iUnion fun P ↦
      ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1).preimage
        (evalRealPoly P.val T).continuous)
    ((TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun V hV hVne ↦ ?_)
  obtain ⟨P, hP, _, ⟨y, hyV, rfl⟩, hyU⟩ := (isConvexTransitive_iff).mp hT V b.val
    ((TopologicalSpace.isBasis_countableBasis X).isOpen hV) hVne
    ((TopologicalSpace.isBasis_countableBasis X).isOpen b.property.1) b.property.2
  exact ⟨y, hyV, Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hyU⟩⟩

/-- On a second-countable Baire topological $\mathbb{K}$-module $X$, if $T$ is convex-transitive,
then its set of convex-cyclic vectors is dense in $X$. -/
theorem IsConvexTransitive.dense_convexCyclicVectors [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X} (hT : IsConvexTransitive T) :
    Dense {x : X | IsConvexCyclicVector T x} :=
  dense_of_mem_residual hT.residual_convexCyclicVectors

/-- On a second-countable Baire topological $\mathbb{K}$-module $X$, every convex-transitive
operator is convex-cyclic. -/
theorem IsConvexTransitive.isConvexCyclic [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X} (hT : IsConvexTransitive T) :
    IsConvexCyclic T :=
  have : Nonempty X := ⟨0⟩
  hT.dense_convexCyclicVectors.nonempty

end ConvexOrbitsAndTransitivity

section HahnBanachAndCriteria

/-- **Bermúdez--Bonilla--Feldman Hahn--Banach characterization**: on a seminormed space $X$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a vector $x \in X$ is convex-cyclic for
$T : X \to_L[\mathbb{K}] X$ if and only if for every nonzero continuous linear functional
$\Lambda \in X^*$, the real sequence $(\mathrm{Re}\,\Lambda(T^n x))_{n \in \mathbb{N}}$ is not
bounded above. -/
theorem isConvexCyclicVector_iff_forall_re_clm_not_bddAbove {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (T : X →L[𝕜] X) (x : X) :
    IsConvexCyclicVector T x ↔
      ∀ Λ : StrongDual 𝕜 X, Λ ≠ 0 →
        ¬ BddAbove (Set.range fun n : ℕ ↦ RCLike.re (Λ ((T ^ n) x))) := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  refine ⟨fun hx Λ hΛ hbdd ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hbdd
    have hM_orb : ∀ y ∈ convexOrbit T x, RCLike.re (Λ y) ≤ M := by
      rintro y ⟨P, hP, rfl⟩
      rw [evalRealPoly_apply_eq_sum, map_sum]
      have hre :
          RCLike.re (∑ i ∈ P.support, Λ (algebraMap ℝ 𝕜 (P.coeff i) • (T ^ i) x)) =
            ∑ i ∈ P.support, P.coeff i * RCLike.re (Λ ((T ^ i) x)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
      have hsum1 : ∑ i ∈ P.support, P.coeff i = 1 := by
        simpa [Polynomial.eval_eq_sum, Polynomial.sum_def] using hP.eval_one
      calc
        RCLike.re (∑ i ∈ P.support, Λ (algebraMap ℝ 𝕜 (P.coeff i) • (T ^ i) x))
          = ∑ i ∈ P.support, P.coeff i * RCLike.re (Λ ((T ^ i) x)) := hre
        _ ≤ ∑ i ∈ P.support, P.coeff i * M :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) (hP.coeff_nonneg i)
        _ = (∑ i ∈ P.support, P.coeff i) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [hsum1, one_mul]
    have hclosed : IsClosed {y : X | RCLike.re (Λ y) ≤ M} :=
      isClosed_Iic.preimage (RCLike.continuous_re.comp Λ.continuous)
    have hall : ∀ y : X, RCLike.re (Λ y) ≤ M := by
      have hsub := hclosed.closure_subset_iff.mpr hM_orb
      rw [(isConvexCyclicVector_iff.mp hx).closure_eq] at hsub
      exact fun y ↦ hsub (Set.mem_univ y)
    obtain ⟨z, hz⟩ : ∃ z : X, Λ z ≠ 0 := by
      by_contra! hall0
      exact hΛ (ContinuousLinearMap.ext hall0)
    let t : ℝ := max M 0 + 1
    let w : X := algebraMap ℝ 𝕜 t • ((Λ z)⁻¹ • z)
    have hLw : RCLike.re (Λ w) = t := by
      rw [Λ.map_smul, Λ.map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hz, mul_one,
        RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
    linarith [hall w, le_max_left M 0]
  · rw [isConvexCyclicVector_iff]
    by_contra hnot
    have hne_univ : closure (convexOrbit T x) ≠ Set.univ :=
      fun heq ↦ hnot (dense_iff_closure_eq.mpr heq)
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : X, y₀ ∉ closure (convexOrbit T x) := by
      by_contra! hall
      exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨Λ, u, hΛ_orb, hΛ_y₀⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      (convex_convexOrbit T x).closure isClosed_closure hy₀
    have hΛ_ne : Λ ≠ 0 := by
      rintro rfl
      have h0 : (0 : ℝ) < u := by
        have h := hΛ_orb x (subset_closure (self_mem_convexOrbit T x))
        rw [zero_apply x, map_zero] at h
        exact h
      have h1 : u < 0 := by
        have h := hΛ_y₀
        rw [zero_apply y₀, map_zero] at h
        exact h
      linarith
    refine h Λ hΛ_ne ⟨u, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hΛ_orb ((T ^ n) x) (subset_closure (pow_mem_convexOrbit T x n))).le

/-- **Rezaei's convex-transitivity criterion**: if there exist dense subsets $Y, Z \subseteq X$
such that for all $y \in Y$ and $z \in Z$ there exist convex polynomials $(P_k)_{k \in \mathbb{N}}$
and maps $S_k : X \to X$ with $\mathrm{evalRealPoly}(P_k, T) y \to 0$, $S_k z \to 0$, and
$\mathrm{evalRealPoly}(P_k, T)(S_k z) \to z$ as $k \to \infty$, then $T$ is convex-transitive. -/
theorem isConvexTransitive_of_dense_tendsto_zero {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [Algebra ℝ 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {Y Z : Set X} (hY : Dense Y) (hZ : Dense Z)
    {P : ℕ → ℝ[X]} (hP : ∀ k : ℕ, IsConvexPolynomial (P k)) {S : ℕ → X → X}
    (hTy : ∀ y ∈ Y, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T y) atTop (nhds 0))
    (hSz : ∀ z ∈ Z, Tendsto (fun k : ℕ ↦ S k z) atTop (nhds 0))
    (hTS : ∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z)) :
    IsConvexTransitive T := by
  rw [isConvexTransitive_iff]
  intro U V hU hUne hV hVne
  obtain ⟨y, hyU, hyY⟩ := hY.inter_open_nonempty U hU hUne
  obtain ⟨z, hzV, hzZ⟩ := hZ.inter_open_nonempty V hV hVne
  have hlimU : Tendsto (fun k : ℕ ↦ y + S k z) atTop (nhds y) := by
    simpa only [add_zero] using tendsto_const_nhds.add (hSz z hzZ)
  have hlimV : Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (y + S k z)) atTop (nhds z) := by
    simpa only [zero_add] using ((hTy y hyY).add (hTS z hzZ)).congr
      fun k ↦ (map_add (evalRealPoly (P k) T) y (S k z)).symm
  obtain ⟨k, hkU, hkV⟩ :=
    ((hlimU.eventually (hU.mem_nhds hyU)).and (hlimV.eventually (hV.mem_nhds hzV))).exists
  exact ⟨P k, hP k, evalRealPoly (P k) T (y + S k z), ⟨y + S k z, hkU, rfl⟩, hkV⟩

/-- Under the hypotheses of `Dynamics.isConvexTransitive_of_dense_tendsto_zero` on a
second-countable Baire space $X$, the set of convex-cyclic vectors of $T$ is dense in $X$. -/
theorem dense_convexCyclicVectors_of_dense_tendsto_zero {𝕜 X : Type*} [Ring 𝕜]
    [TopologicalSpace 𝕜] [Algebra ℝ 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul 𝕜 X] [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X} {Y Z : Set X} (hY : Dense Y) (hZ : Dense Z)
    {P : ℕ → ℝ[X]} (hP : ∀ k : ℕ, IsConvexPolynomial (P k)) {S : ℕ → X → X}
    (hTy : ∀ y ∈ Y, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T y) atTop (nhds 0))
    (hSz : ∀ z ∈ Z, Tendsto (fun k : ℕ ↦ S k z) atTop (nhds 0))
    (hTS : ∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z)) :
    Dense {x : X | IsConvexCyclicVector T x} :=
  (isConvexTransitive_of_dense_tendsto_zero hY hZ hP hTy hSz hTS).dense_convexCyclicVectors

/-- Under the hypotheses of `Dynamics.isConvexTransitive_of_dense_tendsto_zero` on a
second-countable Baire space $X$, $T$ is convex-cyclic. -/
theorem isConvexCyclic_of_dense_tendsto_zero {𝕜 X : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [Algebra ℝ 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [ContinuousAdd X]
    [ContinuousSMul 𝕜 X] [SecondCountableTopology X] [BaireSpace X] {T : X →L[𝕜] X}
    {Y Z : Set X} (hY : Dense Y) (hZ : Dense Z)
    {P : ℕ → ℝ[X]} (hP : ∀ k : ℕ, IsConvexPolynomial (P k)) {S : ℕ → X → X}
    (hTy : ∀ y ∈ Y, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T y) atTop (nhds 0))
    (hSz : ∀ z ∈ Z, Tendsto (fun k : ℕ ↦ S k z) atTop (nhds 0))
    (hTS : ∀ z ∈ Z, Tendsto (fun k : ℕ ↦ evalRealPoly (P k) T (S k z)) atTop (nhds z)) :
    IsConvexCyclic T :=
  (isConvexTransitive_of_dense_tendsto_zero hY hZ hP hTy hSz hTS).isConvexCyclic

end HahnBanachAndCriteria

section RangeDensityDualSpectrumAndWitnesses

private lemma denseRange_iff_injective_precomp {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (S : X →L[𝕜] X) :
    DenseRange S ↔
      Function.Injective
        (ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) := by
  let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := .restrictScalars ℝ 𝕜 X
  refine ⟨fun hS φ₁ φ₂ hφ ↦ ?_, fun hinj ↦ ?_⟩
  · ext x
    have hcomp : ∀ y : X, φ₁ (S y) = φ₂ (S y) := fun y ↦ DFunLike.congr_fun hφ y
    have hcl : IsClosed {y : X | φ₁ y = φ₂ y} := isClosed_eq φ₁.continuous φ₂.continuous
    have hsub := hcl.closure_subset_iff.mpr (Set.forall_mem_range.mpr hcomp)
    rw [hS.closure_eq] at hsub
    exact hsub (Set.mem_univ x)
  · rw [DenseRange]
    by_contra hnot
    let W : Submodule 𝕜 X := S.range.topologicalClosure
    have hne : (W : Set X) ≠ Set.univ := by
      intro heq
      apply hnot
      rw [dense_iff_closure_eq]
      change closure (S.range : Set X) = Set.univ
      rw [← Submodule.topologicalClosure_coe]
      exact heq
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, x₀ ∉ (W : Set X) := by
      by_contra! hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨φ, u, hφ_W, hφ_x₀⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
      (W.restrictScalars ℝ).convex
      (show IsClosed ((W.restrictScalars ℝ : Submodule ℝ X) : Set X) from
        S.range.isClosed_topologicalClosure)
      hx₀
    have hφ_zero_W : ∀ w ∈ W, φ w = 0 := fun w hw ↦ by
      by_contra hne0
      let c : 𝕜 := ((max u 0 + 1 : ℝ) : 𝕜) * (φ w)⁻¹
      have hcw : c • w ∈ W := W.smul_mem c hw
      have hre : RCLike.re (φ (c • w)) = max u 0 + 1 := by
        rw [φ.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne0, mul_one, RCLike.ofReal_re]
      linarith [hφ_W (c • w) hcw, le_max_left u 0]
    have hφ_comp :
        (ContinuousLinearMap.precomp 𝕜 S : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) φ = 0 := by
      ext y
      exact hφ_zero_W (S y) (S.range.le_topologicalClosure ⟨y, rfl⟩)
    have hφ0 : φ = 0 := hinj (hφ_comp.trans (map_zero _).symm)
    have hu_pos : 0 < u := by
      have h := hφ_W 0 W.zero_mem
      rw [hφ0, zero_apply 0, map_zero] at h
      exact h
    have hu_neg : u < 0 := by
      have h := hφ_x₀
      rw [hφ0, zero_apply x₀, map_zero] at h
      exact h
    linarith

/-- Every convex-cyclic operator $T : X \to_L[\mathbb{K}] X$ on a seminormed space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ has dense range. -/
theorem IsConvexCyclicVector.denseRange {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {x₀ : X} (hx₀ : IsConvexCyclicVector T x₀) :
    DenseRange T := by
  rw [denseRange_iff_injective_precomp]
  intro φ₁ φ₂ hφ
  let φ : StrongDual 𝕜 X := φ₁ - φ₂
  have hφ_comp : ∀ y : X, φ (T y) = 0 := fun y ↦ sub_eq_zero.mpr (DFunLike.congr_fun hφ y)
  by_contra hne
  have hφ_ne : φ ≠ 0 := sub_ne_zero.mpr hne
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ RCLike.re (φ ((T ^ n) x₀))) := by
    refine ⟨max (RCLike.re (φ x₀)) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ k =>
      dsimp only
      rw [pow_succ', mul_apply_eq_comp, hφ_comp, map_zero]
      simp
  exact (isConvexCyclicVector_iff_forall_re_clm_not_bddAbove T x₀).mp hx₀ φ hφ_ne hbdd

/-- Every positive/nonnegative power $T^{N_0}$ ($N_0 \in \mathbb{N}$) of a convex-cyclic operator
has dense range. -/
theorem IsConvexCyclicVector.denseRange_pow {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {x₀ : X} (hx₀ : IsConvexCyclicVector T x₀) (N₀ : ℕ) :
    DenseRange (T ^ N₀) := by
  induction N₀ with
  | zero => simpa using Function.surjective_id.denseRange
  | succ k ih =>
    rw [pow_succ']
    exact hx₀.denseRange.comp ih T.continuous

private lemma clm_opNorm_pow_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (T : X →L[𝕜] X) (n : ℕ) :
    ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le T (T ^ k)).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg T))

/-- **Feldman shifted convex approximation lemma**: if $x_0$ is a convex-cyclic vector for
$T : X \to_L[\mathbb{K}] X$, then for every $N_0 \in \mathbb{N}$, $x \in X$, and $\varepsilon > 0$,
there exists a convex polynomial $Q \in \mathbb{R}[X]$ such that
$‖\mathrm{evalRealPoly}(X^{N_0} Q, T) x_0 - x‖ < \varepsilon$. -/
theorem IsConvexCyclicVector.exists_convexPolynomial_X_pow_mul_norm_sub_lt {𝕜 X : Type*}
    [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {x₀ : X}
    (hx₀ : IsConvexCyclicVector T x₀) (N₀ : ℕ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ[X], IsConvexPolynomial Q ∧
      ‖evalRealPoly (Polynomial.X ^ N₀ * Q) T x₀ - x‖ < ε := by
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp
    ((hx₀.denseRange_pow N₀).closure_eq ▸ Set.mem_univ x) (ε / 2) (half_pos hε)
  rw [dist_comm, dist_eq_norm] at hz
  let δ : ℝ := (ε / 2) / (‖T ^ N₀‖ + 1)
  have hden : 0 < ‖T ^ N₀‖ + 1 := by positivity
  have hδ : 0 < δ := div_pos (half_pos hε) hden
  obtain ⟨_, ⟨Q, hQ, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
    ((isConvexCyclicVector_iff.mp hx₀).closure_eq ▸ Set.mem_univ z) δ hδ
  rw [dist_comm, dist_eq_norm] at hy
  refine ⟨Q, hQ, ?_⟩
  have hdiff :
      evalRealPoly (Polynomial.X ^ N₀ * Q) T x₀ - x =
        (T ^ N₀) (evalRealPoly Q T x₀ - z) + ((T ^ N₀) z - x) := by
    rw [evalRealPoly_mul, evalRealPoly_X_pow, mul_apply_eq_comp, map_sub]
    abel
  have hbound : ‖(T ^ N₀) (evalRealPoly Q T x₀ - z)‖ < ε / 2 := by
    calc
      ‖(T ^ N₀) (evalRealPoly Q T x₀ - z)‖
        ≤ ‖T ^ N₀‖ * ‖evalRealPoly Q T x₀ - z‖ := (T ^ N₀).le_opNorm _
      _ ≤ (‖T ^ N₀‖ + 1) * ‖evalRealPoly Q T x₀ - z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖T ^ N₀‖ + 1) * δ := mul_lt_mul_of_pos_left hy hden
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hden.ne'
  calc
    ‖evalRealPoly (Polynomial.X ^ N₀ * Q) T x₀ - x‖
      = ‖(T ^ N₀) (evalRealPoly Q T x₀ - z) + ((T ^ N₀) z - x)‖ := by rw [hdiff]
    _ ≤ ‖(T ^ N₀) (evalRealPoly Q T x₀ - z)‖ + ‖(T ^ N₀) z - x‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hbound hz
    _ = ε := add_halves ε

/-- **Feldman high-degree convex approximation lemma**: if $x_0$ is a convex-cyclic vector for
$T : X \to_L[\mathbb{K}] X$ on a normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
then for every $N_0 \in \mathbb{N}$, $x \in X$, and $\varepsilon > 0$, there exists a convex
polynomial $P \in \mathbb{R}[X]$ with $\deg P > N_0$ such that
$‖\mathrm{evalRealPoly}(P, T) x_0 - x‖ < \varepsilon$. -/
theorem IsConvexCyclicVector.exists_convexPolynomial_deg_gt_norm_sub_lt {𝕜 X : Type*}
    [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {T : X →L[𝕜] X} {x₀ : X}
    (hx₀ : IsConvexCyclicVector T x₀) (N₀ : ℕ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ[X], IsConvexPolynomial P ∧ N₀ < P.natDegree ∧
      ‖evalRealPoly P T x₀ - x‖ < ε := by
  by_cases hx0 : x₀ = 0
  · subst hx0
    have horb : convexOrbit T (0 : X) ⊆ ({0} : Set X) := by
      rintro y ⟨P, _, rfl⟩
      simp
    have hx_zero : x = 0 := by
      have hcl : closure (convexOrbit T (0 : X)) ⊆ ({0} : Set X) :=
        closure_minimal horb isClosed_singleton
      have hmem : x ∈ ({0} : Set X) :=
        hcl ((isConvexCyclicVector_iff.mp hx₀).closure_eq ▸ Set.mem_univ x)
      simpa using hmem
    refine ⟨Polynomial.X ^ (N₀ + 1), isConvexPolynomial_X_pow (N₀ + 1), by simp, ?_⟩
    rw [hx_zero]
    simp only [evalRealPoly_X_pow, map_zero, zero_sub, norm_neg, norm_zero]
    exact hε
  · have hx0_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    have hden : 0 < (‖T‖ + 1) ^ N₀ := by positivity
    let δ : ℝ := min (ε / (‖T‖ + 1) ^ N₀) ‖x₀‖
    have hδ : 0 < δ := lt_min (div_pos hε hden) hx0_pos
    obtain ⟨_, ⟨P₁, hP₁, rfl⟩, hy₁⟩ := Metric.mem_closure_iff.mp
      ((isConvexCyclicVector_iff.mp hx₀).closure_eq ▸ Set.mem_univ (0 : X)) δ hδ
    rw [dist_zero_left] at hy₁
    have hP₁_ne : P₁ ≠ 1 := by
      rintro rfl
      rw [evalRealPoly_one, one_apply_eq_self] at hy₁
      exact (lt_of_lt_of_le hy₁ (min_le_right _ _)).false
    have hP₁_deg : 1 ≤ P₁.natDegree := hP₁.one_le_natDegree_of_ne_one hP₁_ne
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hy₂⟩ := Metric.mem_closure_iff.mp
      ((isConvexCyclicVector_iff.mp hx₀).closure_eq ▸ Set.mem_univ ((2 : 𝕜) • x)) ε hε
    rw [dist_comm, dist_eq_norm] at hy₂
    let A : ℝ[X] := Polynomial.X ^ N₀ * P₁
    have hA_conv : IsConvexPolynomial A := (isConvexPolynomial_X_pow N₀).mul hP₁
    let P : ℝ[X] := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • Q
    have hP_conv : IsConvexPolynomial P :=
      hA_conv.convexCombo hQ (by norm_num) (by norm_num) (by norm_num)
    have hA_deg : A.natDegree = N₀ + P₁.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero N₀ Polynomial.X_ne_zero) hP₁.ne_zero,
        Polynomial.natDegree_X_pow]
    have hA_lead : 0 < A.coeff A.natDegree := by
      have hne : A.coeff A.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA_conv.ne_zero
      exact lt_of_le_of_ne (hA_conv.coeff_nonneg _) hne.symm
    have hP_coeff : P.coeff A.natDegree ≠ 0 := by
      simp only [P, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      have hQ_nonneg := hQ.coeff_nonneg A.natDegree
      linarith
    have hP_deg : N₀ < P.natDegree := by
      have hle := Polynomial.le_natDegree_of_ne_zero hP_coeff
      omega
    refine ⟨P, hP_conv, hP_deg, ?_⟩
    have hhalf_two : algebraMap ℝ 𝕜 (1 / 2 : ℝ) • ((2 : 𝕜) • x) = x := by
      rw [smul_smul, ← map_ofNat (algebraMap ℝ 𝕜) 2, ← map_mul]
      norm_num
    have hdiff :
        evalRealPoly P T x₀ - x =
          algebraMap ℝ 𝕜 (1 / 2 : ℝ) •
            ((T ^ N₀) (evalRealPoly P₁ T x₀) + (evalRealPoly Q T x₀ - (2 : 𝕜) • x)) := by
      simp only [P, A, evalRealPoly_add, evalRealPoly_smul_apply, evalRealPoly_mul,
        evalRealPoly_X_pow, add_apply, mul_apply_eq_comp]
      conv_lhs => rhs; rw [← hhalf_two]
      rw [smul_add, smul_sub, add_sub_assoc]
    have hTN₀_bound : ‖(T ^ N₀) (evalRealPoly P₁ T x₀)‖ < ε := by
      calc
        ‖(T ^ N₀) (evalRealPoly P₁ T x₀)‖
          ≤ ‖T ^ N₀‖ * ‖evalRealPoly P₁ T x₀‖ := (T ^ N₀).le_opNorm _
        _ ≤ ‖T‖ ^ N₀ * ‖evalRealPoly P₁ T x₀‖ :=
          mul_le_mul_of_nonneg_right (clm_opNorm_pow_le T N₀) (norm_nonneg _)
        _ ≤ (‖T‖ + 1) ^ N₀ * ‖evalRealPoly P₁ T x₀‖ := by
          gcongr
          linarith [norm_nonneg T]
        _ < (‖T‖ + 1) ^ N₀ * δ := mul_lt_mul_of_pos_left hy₁ hden
        _ ≤ (‖T‖ + 1) ^ N₀ * (ε / (‖T‖ + 1) ^ N₀) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hden.le
        _ = ε := mul_div_cancel₀ ε hden.ne'
    calc
      ‖evalRealPoly P T x₀ - x‖
        = ‖algebraMap ℝ 𝕜 (1 / 2 : ℝ)‖ *
            ‖(T ^ N₀) (evalRealPoly P₁ T x₀) + (evalRealPoly Q T x₀ - (2 : 𝕜) • x)‖ := by
          rw [hdiff, norm_smul]
      _ = (1 / 2 : ℝ) *
            ‖(T ^ N₀) (evalRealPoly P₁ T x₀) + (evalRealPoly Q T x₀ - (2 : 𝕜) • x)‖ := by
          rw [norm_algebraMap', Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) *
            (‖(T ^ N₀) (evalRealPoly P₁ T x₀)‖ + ‖evalRealPoly Q T x₀ - (2 : 𝕜) • x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ < (1 / 2 : ℝ) * (ε + ε) :=
          mul_lt_mul_of_pos_left (add_lt_add hTN₀_bound hy₂) (by norm_num)
      _ = ε := by ring

/-- **Rezaei polynomial range-density lemma**: if $T : X \to_L[\mathbb{C}] X$ is a continuous
linear operator on a complex seminormed space whose dual point spectrum is empty, then
$\mathrm{eval}(Q, T) = Q(T)$ has dense range for every nonzero polynomial $Q \in \mathbb{C}[X]$. -/
theorem denseRange_aeval_of_empty_dual_pointSpectrum {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) -
        (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)))
    {Q : ℂ[X]} (hQ : Q ≠ 0) :
    DenseRange (Polynomial.aeval T Q) := by
  suffices h : ∀ n : ℕ, ∀ Q : ℂ[X], Q ≠ 0 → Q.natDegree = n →
      DenseRange (Polynomial.aeval T Q) from
    h Q.natDegree Q hQ rfl
  intro n
  induction n with
  | zero =>
    intro Q hQ hdeg
    have hC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ (by rw [hC, h0, map_zero])
    have haeval : Polynomial.aeval T Q = Q.coeff 0 • ContinuousLinearMap.id ℂ X := by
      rw [hC, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.coeff_C_zero]
      rfl
    rw [haeval]
    refine Function.Surjective.denseRange fun y ↦ ⟨(Q.coeff 0)⁻¹ • y, ?_⟩
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  | succ n ih =>
    intro Q hQ hdeg
    have hdeg_pos : 0 < Q.natDegree := by omega
    have hdeg_ne : Q.degree ≠ 0 := fun h0 ↦ by
      have hC := Polynomial.eq_C_of_degree_eq_zero h0
      have hnat : Q.natDegree = 0 := by rw [hC, Polynomial.natDegree_C]
      omega
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root Q hdeg_ne
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hμ
    have hQ₁_ne : Q₁ ≠ 0 := right_ne_zero_of_mul (hQ₁ ▸ hQ)
    have hQ₁_deg : Q₁.natDegree = n := by
      have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hQ₁_ne
      rw [← hQ₁, hdeg, Polynomial.natDegree_X_sub_C] at hmul
      omega
    have hlin_dense : DenseRange (Polynomial.aeval T (Polynomial.X - Polynomial.C μ)) := by
      rw [denseRange_iff_injective_precomp]
      intro φ₁ φ₂ hφ
      have hinj := hspec μ
      have hsub :
          (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) -
              (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) φ₁ =
            (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) -
              (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) φ₂ := by
        ext x
        have hx := DFunLike.congr_fun hφ x
        simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ContinuousLinearMap.algebraMap_apply,
          sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          φ₁.map_smul, φ₂.map_smul] at hx ⊢
        linear_combination -hx
      exact hinj hsub
    have haeval_mul :
        (Polynomial.aeval T Q : X → X) =
          (Polynomial.aeval T (Polynomial.X - Polynomial.C μ)) ∘ (Polynomial.aeval T Q₁) := by
      ext x
      rw [hQ₁, map_mul, mul_apply_eq_comp, Function.comp_apply]
    rw [haeval_mul]
    exact hlin_dense.comp (ih Q₁ hQ₁_ne hQ₁_deg)
      (Polynomial.aeval T (Polynomial.X - Polynomial.C μ)).continuous

/-- **Rezaei's density theorem for convex-cyclic vectors**: if $T : X \to_L[\mathbb{C}] X$ is a
convex-cyclic operator on a complex seminormed space whose dual point spectrum is empty, then the
set of convex-cyclic vectors of $T$ is dense in $X$. -/
theorem IsConvexCyclic.dense_convexCyclicVectors_of_empty_dual_pointSpectrum {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : IsConvexCyclic T)
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) -
        (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X))) :
    Dense {x : X | IsConvexCyclicVector T x} := by
  obtain ⟨x₀, hx₀⟩ := isConvexCyclic_iff.mp hT
  refine (isConvexCyclicVector_iff.mp hx₀).mono ?_
  rintro y ⟨Q, hQ, rfl⟩
  rw [Set.mem_ofPred_eq, isConvexCyclicVector_iff]
  have hQ_map : Q.map (algebraMap ℝ ℂ) ≠ 0 :=
    Polynomial.map_ne_zero hQ.ne_zero
  have hQ_dense : DenseRange (evalRealPoly Q T) := by
    rw [evalRealPoly_eq_aeval]
    exact denseRange_aeval_of_empty_dual_pointSpectrum hspec hQ_map
  have himg_sub :
      (evalRealPoly Q T) '' convexOrbit T x₀ ⊆ convexOrbit T (evalRealPoly Q T x₀) := by
    rintro z ⟨w, ⟨P, hP, rfl⟩, rfl⟩
    refine ⟨P, hP, ?_⟩
    rw [← mul_apply_eq_comp, ← evalRealPoly_mul, mul_comm, evalRealPoly_mul, mul_apply_eq_comp]
  exact (hQ_dense.dense_image (evalRealPoly Q T).continuous
    (isConvexCyclicVector_iff.mp hx₀)).mono himg_sub

/-- **Contraction obstruction**: no continuous linear contraction ($‖T x‖ \le ‖x‖$ for all $x$)
on a nontrivial normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is convex-cyclic. -/
theorem not_isConvexCyclic_of_norm_le {𝕜 X : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Nontrivial X] {T : X →L[𝕜] X}
    (hT : ∀ x : X, ‖T x‖ ≤ ‖x‖) :
    ¬ IsConvexCyclic T := by
  rintro ⟨x₀, hx₀⟩
  have horb : convexOrbit T x₀ ⊆ Metric.closedBall (0 : X) ‖x₀‖ := by
    rintro y ⟨P, hP, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hP.norm_evalRealPoly_apply_le_of_norm_le hT x₀
  have huniv : Set.univ ⊆ Metric.closedBall (0 : X) ‖x₀‖ := by
    rw [← (isConvexCyclicVector_iff.mp hx₀).closure_eq]
    exact closure_minimal horb Metric.isClosed_closedBall
  obtain ⟨z, hz⟩ := exists_ne (0 : X)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let c : ℝ := ‖x₀‖ / ‖z‖ + 1
  have hc_pos : 0 < c := by positivity
  have hmem := huniv (Set.mem_univ (algebraMap ℝ 𝕜 c • z))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_algebraMap',
    Real.norm_of_nonneg hc_pos.le] at hmem
  have hlt : ‖x₀‖ < c * ‖z‖ := by
    dsimp [c]
    rw [add_mul, div_mul_cancel₀ _ hz_pos.ne', one_mul]
    linarith
  linarith

/-- The identity operator on $\mathbb{C}$ is not convex-cyclic. -/
theorem not_isConvexCyclic_id_complex : ¬ IsConvexCyclic (ContinuousLinearMap.id ℂ ℂ) :=
  not_isConvexCyclic_of_norm_le fun x ↦ by simp

/-- Every real scalar multiple $(r : \mathbb{C}) \cdot \mathrm{id}_{\mathbb{C}}$
($r \in \mathbb{R}$) on $\mathbb{C}$ fails to be convex-cyclic, since every convex orbit lies
inside a one-dimensional real line. -/
theorem not_isConvexCyclic_ofReal_smul_id_complex (r : ℝ) :
    ¬ IsConvexCyclic ((r : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  let T : ℂ →L[ℂ] ℂ := (r : ℂ) • ContinuousLinearMap.id ℂ ℂ
  change ¬ IsConvexCyclic T
  rintro ⟨x₀, hx₀⟩
  by_cases hx0 : x₀ = 0
  · subst hx0
    have horb : convexOrbit T (0 : ℂ) ⊆ ({0} : Set ℂ) := by
      rintro y ⟨P, _, rfl⟩
      simp
    have hcl : closure (convexOrbit T (0 : ℂ)) ⊆ ({0} : Set ℂ) :=
      closure_minimal horb isClosed_singleton
    have h1 : (1 : ℂ) ∈ ({0} : Set ℂ) :=
      hcl ((isConvexCyclicVector_iff.mp hx₀).closure_eq ▸ Set.mem_univ 1)
    simp at h1
  · let Λ : StrongDual ℂ ℂ := (Complex.I * star x₀) • ContinuousLinearMap.id ℂ ℂ
    have hΛ_ne : Λ ≠ 0 := by
      intro h0
      have hx := congrArg (fun f : StrongDual ℂ ℂ ↦ f x₀) h0
      simp only [Λ, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        zero_apply, mul_eq_zero, Complex.I_ne_zero, star_eq_zero, hx0, or_self] at hx
    have hpow : ∀ n : ℕ, (T ^ n) x₀ = ((r ^ n : ℝ) : ℂ) * x₀ := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        simp [T, pow_succ]
        ring
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ Complex.re (Λ ((T ^ n) x₀))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hpow n]
      have hconj : star x₀ * x₀ = (Complex.normSq x₀ : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hre :
          Complex.re (Λ (((r ^ n : ℝ) : ℂ) * x₀)) =
            Complex.re (Complex.I * (((r ^ n * Complex.normSq x₀ : ℝ) : ℂ))) := by
        simp only [Λ, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        congr 1
        calc
          Complex.I * star x₀ * (((r ^ n : ℝ) : ℂ) * x₀)
            = Complex.I * (((r ^ n : ℝ) : ℂ) * (star x₀ * x₀)) := by ring
          _ = Complex.I * (((r ^ n * Complex.normSq x₀ : ℝ) : ℂ)) := by
            rw [hconj]
            push_cast
            ring
      rw [hre, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.ofReal_im, neg_zero]
    exact (isConvexCyclicVector_iff_forall_re_clm_not_bddAbove T x₀).mp hx₀ Λ hΛ_ne hbdd

/-- In particular, $2 \cdot \mathrm{id}_{\mathbb{C}}$ is not convex-cyclic on $\mathbb{C}$. -/
theorem not_isConvexCyclic_two_smul_id_complex :
    ¬ IsConvexCyclic ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  simpa using not_isConvexCyclic_ofReal_smul_id_complex 2

private lemma max_zero_sub_max_neg (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

private lemma max_zero_add_max_neg (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

/-- On $\mathbb{C}$, the scalar operator $(2i) \cdot \mathrm{id}_{\mathbb{C}}$ is convex-cyclic,
with convex-cyclic vector $1 \in \mathbb{C}$ (whose convex orbit is all of $\mathbb{C}$). -/
theorem isConvexCyclic_two_mul_I_smul_id_complex :
    IsConvexCyclic ((2 * Complex.I) • ContinuousLinearMap.id ℂ ℂ) := by
  let T : ℂ →L[ℂ] ℂ := (2 * Complex.I) • ContinuousLinearMap.id ℂ ℂ
  refine ⟨1, isConvexCyclicVector_iff.mpr (Dense.mono (fun z _ ↦ ?_) dense_univ)⟩
  have hpow : ∀ n : ℕ, (T ^ n) 1 = (2 * Complex.I) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      simp [T, pow_succ]
      ring
  have hI4 : (2 * Complex.I) ^ 4 = (16 : ℂ) := by ring_nf; norm_num
  have h4k : ∀ k : ℕ, (T ^ (4 * k)) 1 = ((16 ^ k : ℝ) : ℂ) := fun k ↦ by
    rw [hpow, pow_mul, hI4]; push_cast; rfl
  have h4k1 : ∀ k : ℕ, (T ^ (4 * k + 1)) 1 = ((2 * 16 ^ k : ℝ) : ℂ) * Complex.I := fun k ↦ by
    have hk0 : (T ^ (4 * k)) 1 = ((16 ^ k : ℝ) : ℂ) := h4k k
    rw [hpow, pow_succ, ← hpow (4 * k), hk0]; push_cast; ring
  have h4k2 : ∀ k : ℕ, (T ^ (4 * k + 2)) 1 = -((4 * 16 ^ k : ℝ) : ℂ) := fun k ↦ by
    rw [hpow, pow_add, pow_mul, hI4]
    have hsq : (2 * Complex.I) ^ 2 = (-4 : ℂ) := by ring_nf; norm_num
    rw [hsq]; push_cast; ring
  have h4k3 : ∀ k : ℕ, (T ^ (4 * k + 3)) 1 = -((8 * 16 ^ k : ℝ) : ℂ) * Complex.I := fun k ↦ by
    have hk2 : (T ^ (4 * k + 2)) 1 = -((4 * 16 ^ k : ℝ) : ℂ) := h4k2 k
    rw [hpow, pow_succ, ← hpow (4 * k + 2), hk2]; push_cast; ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, |z.re| + |z.im| ≤ (16 : ℝ) ^ k := by
    have hlim : Tendsto (fun k : ℕ ↦ (16 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact (hlim.eventually (Filter.eventually_ge_atTop (|z.re| + |z.im|))).exists
  have h16_pos : (0 : ℝ) < 16 ^ k := by positivity
  let xp : ℝ := max z.re 0
  let xm : ℝ := max (-z.re) 0
  let yp : ℝ := max z.im 0
  let ym : ℝ := max (-z.im) 0
  have hxp_nonneg : 0 ≤ xp := le_max_right _ _
  have hxm_nonneg : 0 ≤ xm := le_max_right _ _
  have hyp_nonneg : 0 ≤ yp := le_max_right _ _
  have hym_nonneg : 0 ≤ ym := le_max_right _ _
  have hx_eq : xp - xm = z.re := max_zero_sub_max_neg z.re
  have hy_eq : yp - ym = z.im := max_zero_sub_max_neg z.im
  have hx_abs : xp + xm = |z.re| := max_zero_add_max_neg z.re
  have hy_abs : yp + ym = |z.im| := max_zero_add_max_neg z.im
  let w0 : ℝ := xp / 16 ^ k
  let w1 : ℝ := yp / (2 * 16 ^ k)
  let w2 : ℝ := xm / (4 * 16 ^ k)
  let w3 : ℝ := ym / (8 * 16 ^ k)
  let s : ℝ := w0 + w1 + w2 + w3
  have hw0_nonneg : 0 ≤ w0 := by positivity
  have hw1_nonneg : 0 ≤ w1 := by positivity
  have hw2_nonneg : 0 ≤ w2 := by positivity
  have hw3_nonneg : 0 ≤ w3 := by positivity
  have hs_le : s ≤ 1 := by
    have hle1 : w1 ≤ yp / 16 ^ k := div_le_div_of_nonneg_left hyp_nonneg h16_pos (by linarith)
    have hle2 : w2 ≤ xm / 16 ^ k := div_le_div_of_nonneg_left hxm_nonneg h16_pos (by linarith)
    have hle3 : w3 ≤ ym / 16 ^ k := div_le_div_of_nonneg_left hym_nonneg h16_pos (by linarith)
    calc
      s = w0 + w1 + w2 + w3 := rfl
      _ ≤ xp / 16 ^ k + yp / 16 ^ k + xm / 16 ^ k + ym / 16 ^ k := by gcongr
      _ = (xp + xm + (yp + ym)) / 16 ^ k := by ring
      _ = (|z.re| + |z.im|) / 16 ^ k := by rw [hx_abs, hy_abs]
      _ ≤ 16 ^ k / 16 ^ k := div_le_div_of_nonneg_right hk h16_pos.le
      _ = 1 := div_self h16_pos.ne'
  let w4 : ℝ := (4 / 5 : ℝ) * (1 - s)
  let w5 : ℝ := (1 / 5 : ℝ) * (1 - s)
  have hw4_nonneg : 0 ≤ w4 := mul_nonneg (by norm_num) (sub_nonneg.mpr hs_le)
  have hw5_nonneg : 0 ≤ w5 := mul_nonneg (by norm_num) (sub_nonneg.mpr hs_le)
  let P : ℝ[X] :=
    w0 • Polynomial.X ^ (4 * k) + w1 • Polynomial.X ^ (4 * k + 1) +
      w2 • Polynomial.X ^ (4 * k + 2) + w3 • Polynomial.X ^ (4 * k + 3) +
      w4 • Polynomial.X ^ (4 * (k + 1)) + w5 • Polynomial.X ^ (4 * (k + 1) + 2)
  have hP_conv : IsConvexPolynomial P := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · have h01 : ∀ n : ℕ, (0 : ℝ) ≤ if j = n then 1 else 0 := fun n ↦ by
        split_ifs <;> norm_num
      simp only [P, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_X_pow, smul_eq_mul]
      positivity
    · dsimp [P]
      simp only [Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one, smul_eq_mul]
      dsimp [w4, w5, s]
      ring
  refine ⟨P, hP_conv, ?_⟩
  dsimp only [P]
  simp only [evalRealPoly_add, add_apply, evalRealPoly_smul_apply, evalRealPoly_X_pow,
    Complex.coe_algebraMap, smul_eq_mul]
  rw [h4k k, h4k1 k, h4k2 k, h4k3 k, h4k (k + 1), h4k2 (k + 1)]
  have h16_ne : (16 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have ht0 : ((w0 : ℂ) * ((16 ^ k : ℝ) : ℂ)) = (xp : ℂ) := by
    dsimp [w0]; push_cast; rw [div_mul_cancel₀ _ h16_ne]
  have ht1 : ((w1 : ℂ) * (((2 * 16 ^ k : ℝ) : ℂ) * Complex.I)) = (yp : ℂ) * Complex.I := by
    dsimp [w1]; push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h16_ne)]
  have ht2 : ((w2 : ℂ) * -((4 * 16 ^ k : ℝ) : ℂ)) = -(xm : ℂ) := by
    dsimp [w2]; push_cast
    rw [mul_neg, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h16_ne)]
  have ht3 : ((w3 : ℂ) * (-((8 * 16 ^ k : ℝ) : ℂ) * Complex.I)) = -(ym : ℂ) * Complex.I := by
    dsimp [w3]; push_cast
    have hne : (8 : ℂ) * (16 : ℂ) ^ k ≠ 0 := mul_ne_zero (by norm_num) h16_ne
    calc
      (ym : ℂ) / ((8 : ℂ) * (16 : ℂ) ^ k) * (-((8 : ℂ) * (16 : ℂ) ^ k) * Complex.I)
        = -(((ym : ℂ) / ((8 : ℂ) * (16 : ℂ) ^ k) * ((8 : ℂ) * (16 : ℂ) ^ k)) * Complex.I) := by
          ring
      _ = -(ym : ℂ) * Complex.I := by rw [div_mul_cancel₀ _ hne, neg_mul]
  have ht45 :
      ((w4 : ℂ) * ((16 ^ (k + 1) : ℝ) : ℂ)) +
        ((w5 : ℂ) * -((4 * 16 ^ (k + 1) : ℝ) : ℂ)) = 0 := by
    dsimp [w4, w5]; push_cast; ring
  rw [ht0, ht1, ht2, ht3, add_assoc _ ((w4 : ℂ) * _), ht45, add_zero]
  have hcomb :
      (xp : ℂ) + (yp : ℂ) * Complex.I + -(xm : ℂ) + -(ym : ℂ) * Complex.I =
        ((xp - xm : ℝ) : ℂ) + ((yp - ym : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcomb, hx_eq, hy_eq, Complex.re_add_im]

/-- There exists a scalar operator $c \cdot \mathrm{id}_{\mathbb{C}}$ on $\mathbb{C}$ that is
convex-cyclic. -/
theorem exists_isConvexCyclic_scalar_complex :
    ∃ c : ℂ, IsConvexCyclic (c • ContinuousLinearMap.id ℂ ℂ) :=
  ⟨2 * Complex.I, isConvexCyclic_two_mul_I_smul_id_complex⟩

/-- No scalar operator $c \cdot \mathrm{id}_{\mathbb{C}}$ on $\mathbb{C}$ is hypercyclic. -/
theorem not_isHypercyclic_scalar_complex (c : ℂ) :
    ¬ IsHypercyclic (c • ContinuousLinearMap.id ℂ ℂ) := by
  let T : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
  change ¬ IsHypercyclic T
  rintro ⟨x₀, hx₀⟩
  have hpow : ∀ n : ℕ, (T ^ n) x₀ = c ^ n * x₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      simp [T, pow_succ]
      ring
  by_cases hc : ‖c‖ ≤ 1
  · have hbdd : ∀ y : ℂ, ‖y‖ ≤ ‖x₀‖ := by
      have hsub : (Set.range fun n : ℕ ↦ (T ^ n) x₀) ⊆ Metric.closedBall (0 : ℂ) ‖x₀‖ := by
        rintro _ ⟨n, rfl⟩
        dsimp only
        rw [Metric.mem_closedBall, dist_zero_right, hpow n, norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)
      have huniv : Set.univ ⊆ Metric.closedBall (0 : ℂ) ‖x₀‖ := by
        rw [← (isHypercyclicVector_iff.mp hx₀).closure_eq]
        exact closure_minimal hsub Metric.isClosed_closedBall
      intro y
      simpa [Metric.mem_closedBall, dist_zero_right] using huniv (Set.mem_univ y)
    linarith [hbdd ((‖x₀‖ + 1 : ℝ) : ℂ),
      show ‖((‖x₀‖ + 1 : ℝ) : ℂ)‖ = ‖x₀‖ + 1 by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  · push Not at hc
    have hx0 : x₀ ≠ 0 := by
      rintro rfl
      have hsub : (Set.range fun n : ℕ ↦ (T ^ n) (0 : ℂ)) ⊆ ({0} : Set ℂ) := by
        rintro _ ⟨n, rfl⟩
        simp
      have huniv : Set.univ ⊆ ({0} : Set ℂ) := by
        rw [← (isHypercyclicVector_iff.mp hx₀).closure_eq]
        exact closure_minimal hsub isClosed_singleton
      have h1 : (1 : ℂ) ∈ ({0} : Set ℂ) := huniv (Set.mem_univ 1)
      simp at h1
    have hx0_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
    obtain ⟨y, ⟨n, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
      ((isHypercyclicVector_iff.mp hx₀).closure_eq ▸ Set.mem_univ (0 : ℂ)) ‖x₀‖ hx0_pos
    dsimp only at hy
    rw [dist_zero_left, hpow n, norm_mul, norm_pow] at hy
    have h1 : 1 ≤ ‖c‖ ^ n := one_le_pow₀ hc.le
    linarith [le_mul_of_one_le_left hx0_pos.le h1]

end RangeDensityDualSpectrumAndWitnesses

end Dynamics
