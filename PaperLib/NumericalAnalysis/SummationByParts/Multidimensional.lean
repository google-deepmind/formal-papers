module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification
public import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetGaussGreen
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Multidimensional Summation-by-Parts Operators

Reusable theory for multidimensional diagonal-norm summation-by-parts (SBP) operators on bounded
finite-perimeter domains in $\mathbb{R}^d$ (Hicken, Del Rey Fernández, and Zingg): multivariate
polynomial calculus, reduced-boundary Gauss–Green and tessellation cancellation, Vandermonde full
rank, SBP exactness/existence theorems, and 2D unit-triangle benchmarks.

## Main declarations

- `NumericalAnalysis.SummationByParts.evalMvPoly`, `contDiff_evalMvPoly`,
  `hasFDerivAt_evalMvPoly`, `hasFDerivAt_evalMvPoly_single`, `fderiv_evalMvPoly_single`,
  `eq_zero_of_evalMvPoly_eq_zero_on_open`.
- `NumericalAnalysis.SummationByParts.boundaryNormalIntegral`, `IsFinitePerimeterDomain`,
  `integral_fderiv_single_eq_boundaryNormalIntegral`,
  `integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral`, `isFinitePerimeterDomain_openPolyhedron`,
  `boundaryNormalIntegral_openPolyhedron`, `sum_boundaryNormalIntegral_tessellation`.
- `NumericalAnalysis.SummationByParts.mvNodalEval`, `IsExactMvQuadrature`,
  `IsExactMvQuadrature.mono`, `IsExactMvQuadrature.eq_zero_of_mvNodalEval_eq_zero`,
  `mvVandermonde`, `mulVec_mvVandermonde_injective`, `posDef_transpose_mul_mvVandermonde`,
  `isUnit_transpose_mul_mvVandermonde`.
- `NumericalAnalysis.SummationByParts.IsMultidimSBPOperator`, `isMultidimSBPOperator_iff_basis`,
  `isExactMvQuadrature_of_diag_isMultidimSBPOperator`,
  `exists_diag_isMultidimSBPOperator_of_isExactMvQuadrature`.
- `NumericalAnalysis.SummationByParts.triangleNormal`, `triangleThreshold`, `unitTriangle`,
  `isFinitePerimeterDomain_unitTriangle`, `triangleStroudNodes2D`, `triangleStroudWeights2D`,
  `isExactMvQuadrature_triangleStroud`, `exists_diag_isMultidimSBPOperator_triangleStroud`,
  `exists_diag_isMultidimSBPOperator_triangleStroud_one`,
  `not_isMultidimSBPOperator_zero_of_pos`, `not_isMultidimSBPOperator_unitTriangle_zero`.

## References

* Ge Yan, Sharanjeet Kaur, Jeffery W. Banks, Jason E. Hicken, *Entropy-stable discontinuous
  Galerkin difference methods for hyperbolic conservation laws*, arXiv:2103.03826 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace NumericalAnalysis.SummationByParts

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Multivariate Polynomial Evaluation and Calculus on `EuclideanSpace ℝ (Fin d)` -/

section MvPolyCalculus

/-- Evaluate `P : MvPolynomial (Fin d) ℝ` at `x : EuclideanSpace ℝ (Fin d)`. -/
def evalMvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) P

theorem evalMvPoly_def {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly P x = MvPolynomial.eval (fun i ↦ x i) P := rfl

@[simp, grind =] theorem evalMvPoly_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (0 : MvPolynomial (Fin d) ℝ) x = 0 := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (1 : MvPolynomial (Fin d) ℝ) x = 1 := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_C {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (MvPolynomial.C r : MvPolynomial (Fin d) ℝ) x = r := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_X {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) x = x i := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (P + Q) x = evalMvPoly P x + evalMvPoly Q x := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_sub {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (P - Q) x = evalMvPoly P x - evalMvPoly Q x := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_neg {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : evalMvPoly (-P) x = -evalMvPoly P x := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_mul {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (P * Q) x = evalMvPoly P x * evalMvPoly Q x := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_smul {d : ℕ} (r : ℝ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (r • P) x = r * evalMvPoly P x := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_pow {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (P ^ n) x = evalMvPoly P x ^ n := by simp [evalMvPoly]

@[simp, grind =] theorem evalMvPoly_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    evalMvPoly (∑ j ∈ s, f j) x = ∑ j ∈ s, evalMvPoly (f j) x := by simp [evalMvPoly]

/-- Every multivariate polynomial induces a smooth (analytic) function on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalMvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ⊤ (evalMvPoly P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hf : evalMvPoly (MvPolynomial.C a) = fun (_ : EuclideanSpace ℝ (Fin d)) ↦ a := by ext; simp
    rw [hf]; exact contDiff_const
  | add p q hp hq =>
    have hf : evalMvPoly (p + q) = fun x ↦ evalMvPoly p x + evalMvPoly q x := by ext x; simp
    rw [hf]; exact hp.add hq
  | mul_X p i hp =>
    let πi : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hf : evalMvPoly (p * MvPolynomial.X i) = fun x ↦ evalMvPoly p x * πi x := by
      ext x; simp [πi]
    rw [hf]; exact hp.mul πi.contDiff

/-- Full Fréchet derivative of `evalMvPoly P` at `x` via `MvPolynomial.pderiv`. -/
theorem hasFDerivAt_evalMvPoly {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (evalMvPoly P)
      (∑ i : Fin d, evalMvPoly (MvPolynomial.pderiv i P) x •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hf : evalMvPoly (MvPolynomial.C a) = fun (_ : EuclideanSpace ℝ (Fin d)) ↦ a := by ext; simp
    simpa [hf, MvPolynomial.pderiv_C] using
      (hasFDerivAt_const a x : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ a) 0 x)
  | add p q hp hq =>
    have hf : evalMvPoly (p + q) = fun y ↦ evalMvPoly p y + evalMvPoly q y := by ext y; simp
    have hs : (∑ i : Fin d, evalMvPoly (MvPolynomial.pderiv i (p + q)) x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =
        (∑ i : Fin d, evalMvPoly (MvPolynomial.pderiv i p) x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) +
        (∑ i : Fin d, evalMvPoly (MvPolynomial.pderiv i q) x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [map_add, add_smul]
    rw [hf, hs]; exact hp.add hq
  | mul_X p j hp =>
    let πj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hf : evalMvPoly (p * MvPolynomial.X j) = fun y ↦ evalMvPoly p y * πj y := by
      ext y; simp [πj]
    have hs : (∑ i : Fin d, evalMvPoly (MvPolynomial.pderiv i (p * MvPolynomial.X j)) x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) =
        evalMvPoly p x • πj + πj x • ∑ i : Fin d, evalMvPoly (MvPolynomial.pderiv i p) x •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
      classical
      have ht : ∀ i : Fin d, evalMvPoly (MvPolynomial.pderiv i (p * MvPolynomial.X j)) x •
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =
            (πj x * evalMvPoly (MvPolynomial.pderiv i p) x) •
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) +
            (if j = i then evalMvPoly p x • (EuclideanSpace.proj i :
              EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) else 0) := fun i ↦ by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp [πj, add_smul, mul_comm]
        · simp [πj, hji, mul_comm]
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
      simp [πj, ← smul_smul, ← Finset.smul_sum, add_comm]
    rw [hf, hs]; exact hp.mul πj.hasFDerivAt

private lemma sum_pderiv_proj_single {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (μ : Fin d) :
    (∑ i : Fin d, evalMvPoly (MvPolynomial.pderiv i P) x •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (EuclideanSpace.single μ (1 : ℝ)) = evalMvPoly (MvPolynomial.pderiv μ P) x := by
  classical
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj]
  rw [Finset.sum_eq_single μ]
  · simp [EuclideanSpace.single]
  · intro i _ hi; simp [EuclideanSpace.single, hi.symm]
  · intro hm; exact absurd (Finset.mem_univ μ) hm

/-- Directional Fréchet derivative of `t ↦ evalMvPoly P (x + t • e_μ)` at `t = 0`. -/
theorem hasFDerivAt_evalMvPoly_single {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (μ : Fin d) :
    HasFDerivAt (fun t : ℝ ↦ evalMvPoly P (x + t • EuclideanSpace.single μ (1 : ℝ)))
      (evalMvPoly (MvPolynomial.pderiv μ P) x • ContinuousLinearMap.id ℝ ℝ) 0 := by
  have hline : HasFDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single μ (1 : ℝ))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single μ (1 : ℝ))) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single μ (1 : ℝ))).const_add x
  have hcomp := (hasFDerivAt_evalMvPoly P (x + (0 : ℝ) • EuclideanSpace.single μ (1 : ℝ))).comp
    0 hline
  simp only [zero_smul, add_zero] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  rw [map_smul, smul_eq_mul, sum_pderiv_proj_single, mul_comm]

/-- Directional derivative of `evalMvPoly P` along `EuclideanSpace.single μ (1 : ℝ)`. -/
theorem fderiv_evalMvPoly_single {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (μ : Fin d) :
    fderiv ℝ (evalMvPoly P) x (EuclideanSpace.single μ (1 : ℝ)) =
      evalMvPoly (MvPolynomial.pderiv μ P) x := by
  rw [(hasFDerivAt_evalMvPoly P x).fderiv, sum_pderiv_proj_single]

/-- **Open-set identity theorem**: a polynomial vanishing on a nonempty open set in `ℝ^d` is
zero. -/
theorem eq_zero_of_evalMvPoly_eq_zero_on_open {d : ℕ} {P : MvPolynomial (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty)
    (hP : ∀ x ∈ U, evalMvPoly P x = 0) : P = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let δ : ℝ := r / ((d : ℝ) + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  refine MvPolynomial.funext_set (fun i ↦ Set.Ioo (x₀ i - δ) (x₀ i + δ))
    (fun i ↦ Set.Ioo_infinite (by linarith)) fun y hy ↦ ?_
  rw [map_zero]
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  have hx_ball : x ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) hr.le).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin d, (x i - x₀ i) ^ 2
        ≤ ∑ _i : Fin d, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hyi := Set.mem_Ioo.1 (hy i (Set.mem_univ i))
          have habs : |x i - x₀ i| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
          nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]
      _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < r ^ 2 := by
          have hd_lt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by
            have h0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
          have hden : 0 < ((d : ℝ) + 1) ^ 2 := by positivity
          calc (d : ℝ) * (r / ((d : ℝ) + 1)) ^ 2 = ((d : ℝ) / ((d : ℝ) + 1) ^ 2) * r ^ 2 := by
                field_simp
            _ < 1 * r ^ 2 := mul_lt_mul_of_pos_right ((div_lt_one hden).2 hd_lt) (sq_pos_of_pos hr)
            _ = r ^ 2 := one_mul _
  simpa [evalMvPoly, x] using hP x (hball hx_ball)

end MvPolyCalculus

/-! ### 2. Bounded Finite-Perimeter Domains, Boundary Normal Integrals, and Gauss–Green -/

section FinitePerimeterGaussGreen

/-- Reduced-boundary outward normal integral
$\int_{\partial^* \Omega} g(y)\, (\nu_\Omega(y))_\mu\, \mathrm{d}|D\chi_\Omega|(y)$. -/
noncomputable def boundaryNormalIntegral {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))), g (y : EuclideanSpace ℝ (Fin d)) *
    (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
      (y : EuclideanSpace ℝ (Fin d))) μ
    ∂TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Ω.indicator 1)

theorem boundaryNormalIntegral_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    boundaryNormalIntegral Ω μ g =
      ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))), g (y : EuclideanSpace ℝ (Fin d)) *
        (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
          (y : EuclideanSpace ℝ (Fin d))) μ
        ∂TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
          (Ω.indicator 1) := rfl

/-- A bounded measurable subset $\Omega \subset \mathbb{R}^d$ with finite De Giorgi perimeter. -/
def IsFinitePerimeterDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
    TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω < ⊤

theorem isFinitePerimeterDomain_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsFinitePerimeterDomain Ω = (MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω < ⊤) := rfl

@[simp, grind =] theorem isFinitePerimeterDomain_iff {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsFinitePerimeterDomain Ω ↔ MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
      TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω < ⊤ := Iff.rfl

namespace IsFinitePerimeterDomain
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
theorem measurableSet (h : IsFinitePerimeterDomain Ω) : MeasurableSet Ω := h.1

theorem isBounded (h : IsFinitePerimeterDomain Ω) : Bornology.IsBounded Ω := h.2.1

theorem perimeter_lt_top (h : IsFinitePerimeterDomain Ω) :
    TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω < ⊤ := h.2.2
end IsFinitePerimeterDomain

private lemma integrableOn_of_continuous_of_isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) : IntegrableOn f Ω volume :=
  (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure

private lemma integrable_boundaryNormal_of_isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω)
    (μ : Fin d) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    Integrable (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↦
      g (y : EuclideanSpace ℝ (Fin d)) *
        (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
          (y : EuclideanSpace ℝ (Fin d))) μ)
      (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω.indicator 1)) := by
  let K : Set (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d)) ⁻¹' closure Ω
  have hK : IsCompact K := (⊤ : Opens (EuclideanSpace ℝ (Fin d))).isOpen.isOpenEmbedding_subtypeVal
    |>.isInducing.isCompact_preimage' hbdd.isCompact_closure (by simp)
  obtain ⟨M, hM⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have hmeas_nu : AEStronglyMeasurable (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↦
      (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
        (y : EuclideanSpace ℝ (Fin d))) μ)
      (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω.indicator 1)) := by
    have hp := (TauCeti.measurable_polarDensity (μ := volume)
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (u := Ω.indicator 1)).neg
    refine ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) μ).measurable.comp hp).aestronglyMeasurable.congr
      ?_
    filter_upwards [TauCeti.ae_outerNormal_eq] with y hy
    change ((-TauCeti.polarDensity volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (Ω.indicator 1) y) μ) = _
    rw [hy]
  have hIon : IntegrableOn (fun y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ↦
      g (y : EuclideanSpace ℝ (Fin d)) *
        (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω
          (y : EuclideanSpace ℝ (Fin d))) μ) K
      (TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω.indicator 1)) := by
    refine Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      ((hg.comp continuous_subtypeVal).aestronglyMeasurable.mul hmeas_nu) (M := max 0 M) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae TauCeti.ae_mem_reducedBoundary] with y hyK hy_rb
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul ((hM (y : EuclideanSpace ℝ (Fin d)) hyK).trans (le_max_right _ _))
      ((PiLp.norm_apply_le _ μ).trans_eq (TauCeti.norm_outerNormal hy_rb))
      (abs_nonneg _) (le_max_left _ _)).trans_eq (mul_one _)
  exact ((integrable_indicator_iff hK.measurableSet).2 hIon).congr
    (TauCeti.ae_mem_reducedBoundary.mono fun y hy ↦ Set.indicator_of_mem
      (show y ∈ K from frontier_subset_closure (TauCeti.reducedBoundary_subset_frontier hy)) _)

private lemma boundaryNormalIntegral_add_of_isBounded {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω) (μ : Fin d)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    boundaryNormalIntegral Ω μ (fun x ↦ g₁ x + g₂ x) =
      boundaryNormalIntegral Ω μ g₁ + boundaryNormalIntegral Ω μ g₂ := by
  simp only [boundaryNormalIntegral_def, add_mul]
  exact integral_add (integrable_boundaryNormal_of_isBounded hbdd μ hg₁)
    (integrable_boundaryNormal_of_isBounded hbdd μ hg₂)

private lemma boundaryNormalIntegral_smul {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (μ : Fin d)
    (c : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    boundaryNormalIntegral Ω μ (fun x ↦ c * g x) = c * boundaryNormalIntegral Ω μ g := by
  simp only [boundaryNormalIntegral_def, mul_assoc]; exact integral_const_mul c _

/-- **Scalar directional Gauss–Green formula on bounded finite-perimeter domains**. -/
theorem integral_fderiv_single_eq_boundaryNormalIntegral {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFinitePerimeterDomain Ω) (μ : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) :
    ∫ x in Ω, fderiv ℝ g x (EuclideanSpace.single μ (1 : ℝ)) =
      boundaryNormalIntegral Ω μ g := by
  have hu : LocallyIntegrableOn (Ω.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) volume :=
    locallyIntegrableOn_indicator_const hΩ.measurableSet.nullMeasurableSet 1
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : Opens (EuclideanSpace ℝ (Fin d))) →
      ∃ U : Opens (EuclideanSpace ℝ (Fin d)), K ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) ∧
        TauCeti.totalVariationOn volume U (Ω.indicator 1) ≠ (⊤ : ℝ≥0∞) :=
    fun _ _ _ ↦ ⟨⊤, subset_univ _,
      (by simpa [← TauCeti.perimeter_def] using hΩ.perimeter_lt_top.ne)⟩
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ := hΩ.isBounded.isCompact_closure
    |>.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ χ x * g x
  have hh : ContDiff ℝ 1 h := (hχ.of_le (by simp)).mul hg
  let eμ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single μ (1 : ℝ)
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ h x • eμ
  have hΦ : ContDiff ℝ 1 Φ := hh.smul contDiff_const
  have hgg := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hu hfin hΦ hχc.mul_right.smul_right (subset_univ _)
  have htrace : ∀ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      fderiv ℝ h x eμ := fun x ↦ by
    let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
    rw [((hh.differentiable one_ne_zero x).hasFDerivAt.smul_const eμ).fderiv,
      LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
    conv_rhs => rw [← b.sum_repr' eμ, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hlhs_ind : ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) *
        Ω.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x = ∫ x in Ω, fderiv ℝ h x eμ := by
    simp_rw [htrace]; rw [← integral_indicator hΩ.measurableSet]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Ω <;> simp [hx])
  have hlhs : ∫ x in Ω, fderiv ℝ h x eμ = ∫ x in Ω, fderiv ℝ g x eμ := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hev : h =ᶠ[𝓝 x] g := by filter_upwards [hχ1 x (subset_closure hx)] with y hy; simp [h, hy]
    rw [hev.fderiv_eq]
  have hrhs : ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin d))),
        ⟪Φ y, TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) Ω y⟫
          ∂TauCeti.variationMeasure volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (Ω.indicator 1) = boundaryNormalIntegral Ω μ g := by
    rw [boundaryNormalIntegral_def]; refine integral_congr_ae ?_
    filter_upwards [TauCeti.ae_mem_reducedBoundary] with y hy
    have h1 := (hχ1 (y : EuclideanSpace ℝ (Fin d)) (frontier_subset_closure
      (TauCeti.reducedBoundary_subset_frontier hy))).self_of_nhds
    simp only [Φ, h, h1, one_mul, real_inner_smul_left, eμ, EuclideanSpace.inner_single_left,
      map_one]
  rw [← hlhs, ← hlhs_ind, hgg, hrhs]

/-- Gauss–Green formula specialized to multivariate polynomials and `MvPolynomial.pderiv`. -/
theorem integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFinitePerimeterDomain Ω)
    (μ : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    ∫ x in Ω, evalMvPoly (MvPolynomial.pderiv μ P) x =
      boundaryNormalIntegral Ω μ (evalMvPoly P) := by
  rw [← integral_fderiv_single_eq_boundaryNormalIntegral hΩ μ
    ((contDiff_evalMvPoly P).of_le le_top)]
  exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by rw [fderiv_evalMvPoly_single]

private lemma perimeter_top_le_of_closure_subset {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) (hbdd : Bornology.IsBounded s)
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hsU : closure s ⊆ (U : Set (EuclideanSpace ℝ (Fin d)))) :
    TauCeti.perimeter volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) s ≤
      TauCeti.perimeter volume U s := by
  rw [TauCeti.perimeter_eq_iSup hs.nullMeasurableSet]
  refine iSup₂_le fun φ hφ ↦ ?_
  obtain ⟨χ, hχ, hχ01, hχ1, -, hχU⟩ := hbdd.isCompact_closure.exists_contDiff_cutoff U.isOpen hsU
  let ψ := TestFunction.cutoffCLM (n := (⊤ : ℕ∞)) hχ (inter_subset_left.trans hχU) φ
  have hψ : ∀ x, ‖ψ x‖ ≤ 1 := fun x ↦ by
    have h01 := hχ01 (mem_range_self x)
    calc ‖ψ x‖ = |χ x| * ‖φ x‖ := by rw [TestFunction.cutoffCLM_apply, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * 1 := mul_le_mul (abs_le.2 ⟨by linarith [h01.1], h01.2⟩) (hφ x)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint : ∫ x in s, TestFunction.divergenceCLM φ x =
      ∫ x in s, TestFunction.divergenceCLM ψ x := by
    refine setIntegral_congr_fun hs fun x hx ↦ ?_
    have hev : (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_interior.mem_nhds (hχ1 (subset_closure hx))] with y hy
      rw [TestFunction.cutoffCLM_apply, show χ y = 1 from interior_subset hy, one_smul]
    simp only [TestFunction.divergenceCLM_apply]; rw [hev.fderiv_eq]
  have hpair : ∫ x, TestFunction.divergenceCLM ψ x * s.indicator 1 x =
      ∫ x in s, TestFunction.divergenceCLM ψ x := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
  calc ENNReal.ofReal (∫ x in s, TestFunction.divergenceCLM φ x)
      = ENNReal.ofReal (∫ x, TestFunction.divergenceCLM ψ x * s.indicator 1 x) := by
          rw [hint, ← hpair]
    _ ≤ TauCeti.totalVariationOn volume U (s.indicator 1) :=
        TauCeti.ofReal_integral_le_totalVariationOn ψ hψ
    _ = TauCeti.perimeter volume U s := (TauCeti.perimeter_def).symm

private lemma euclideanHausdorffMeasure_inter_hyperplane_lt_top {d : ℕ}
    {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (c : ℝ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)
        (S ∩ TauCeti.polyhedronHyperplane (fun _ : Unit ↦ ν) (fun _ ↦ c) ()) < ⊤ := by
  obtain ⟨R, hSR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine lt_of_le_of_lt (measure_mono (inter_subset_inter_left _ hSR)) ?_
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν⟫ = c} :=
    (TauCeti.isClosed_polyhedronHyperplane (fun _ : Unit ↦ ν) (fun _ ↦ c) ()).measurableSet
  rw [TauCeti.polyhedronHyperplane_def, ← Measure.restrict_apply' hmeas,
    TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν,
    Measure.map_apply (TauCeti.isometry_smul_add_coe (ν := ν) c).continuous.measurable
      measurableSet_closedBall]
  exact ((TauCeti.isometry_smul_add_coe (ν := ν) c).isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall 0 R)).measure_lt_top

/-- Any bounded open convex polyhedron in `EuclideanSpace ℝ (Fin d)` presented by finitely many
unit normals has finite De Giorgi perimeter. -/
theorem isFinitePerimeterDomain_openPolyhedron {d : ℕ} {ι : Type*} [Finite ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c)) :
    IsFinitePerimeterDomain (TauCeti.openPolyhedron ν c) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨(TauCeti.isOpen_openPolyhedron ν c).measurableSet, hbdd, ?_⟩
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let U : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 (R + 1), isOpen_ball⟩
  have hclU : closure (TauCeti.openPolyhedron ν c) ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx
    have hcb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      closure_minimal hR isClosed_closedBall hx
    simp only [U, Opens.coe_mk, mem_ball, mem_closedBall] at hcb ⊢; linarith
  have hsub : ∀ s : Finset ι, NullMeasurableSet (⋂ i ∈ s, {x | ⟪x, ν i⟫ < c i})
      (volume.restrict U) ∧ TauCeti.perimeter volume U (⋂ i ∈ s, {x | ⟪x, ν i⟫ < c i}) ≤
        ∑ i ∈ s, Measure.euclideanHausdorffMeasure
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1)
          ((U : Set (EuclideanSpace ℝ (Fin d))) ∩ TauCeti.polyhedronHyperplane ν c i) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      have hk_m : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ⟪x, ν k⟫ < c k} :=
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
      have heq : (⋂ i ∈ insert k s, {x | ⟪x, ν i⟫ < c i}) =
          {x | ⟪x, ν k⟫ < c k} ∩ ⋂ i ∈ s, {x | ⟪x, ν i⟫ < c i} := by ext x; simp
      rw [heq, Finset.sum_insert hk]
      refine ⟨hk_m.nullMeasurableSet.inter ih.1,
        (TauCeti.perimeter_inter_le hk_m.nullMeasurableSet ih.1).trans ?_⟩
      rw [TauCeti.perimeter_setOf_inner_lt (hν k) (c k) U]; exact add_le_add le_rfl ih.2
  have huniv : TauCeti.openPolyhedron ν c =
      ⋂ i ∈ (Finset.univ : Finset ι), {x | ⟪x, ν i⟫ < c i} := by
    ext x; simp [TauCeti.mem_openPolyhedron_iff]
  exact (perimeter_top_le_of_closure_subset (TauCeti.isOpen_openPolyhedron ν c).measurableSet hbdd
    hclU).trans_lt (lt_of_le_of_lt (huniv ▸ (hsub Finset.univ).2)
    (ENNReal.sum_lt_top.2 fun i _ ↦
      euclideanHausdorffMeasure_inter_hyperplane_lt_top (hν i) (c i) isBounded_ball))

/-- On a bounded open convex polyhedron with pairwise distinct unit outer normals,
`boundaryNormalIntegral` equals the facet Hausdorff sum in
`TauCeti.setIntegral_openPolyhedron_fderiv_apply`. -/
theorem boundaryNormalIntegral_openPolyhedron {d : ℕ} {ι : Type*} [Fintype ι]
    {ν : ι → EuclideanSpace ℝ (Fin d)} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j ↦ ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c)) (μ : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) :
    boundaryNormalIntegral (TauCeti.openPolyhedron ν c) μ g = ∑ i : ι, ν i μ *
      ∫ x in TauCeti.polyhedronFacet ν c i, g x ∂Measure.euclideanHausdorffMeasure (d - 1) := by
  rw [← integral_fderiv_single_eq_boundaryNormalIntegral
    (isFinitePerimeterDomain_openPolyhedron hν c hbdd) μ hg,
    TauCeti.setIntegral_openPolyhedron_fderiv_apply hν hdist c hbdd hg
      (EuclideanSpace.single μ (1 : ℝ))]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [EuclideanSpace.inner_single_left]

/-- **Tessellation interior-face cancellation**: for bounded finite-perimeter elements `Ω_elem`
partitioning `Ω` up to null sets, the sum of their boundary normal integrals equals that of `Ω`. -/
theorem sum_boundaryNormalIntegral_tessellation {d K : ℕ}
    (Ω_elem : Fin K → Set (EuclideanSpace ℝ (Fin d))) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (h_elem : ∀ k, IsFinitePerimeterDomain (Ω_elem k)) (hΩ : IsFinitePerimeterDomain Ω)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) Ω_elem))
    (hcov : (⋃ k : Fin K, Ω_elem k) =ᵐ[volume] Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 1 g) (μ : Fin d) :
    ∑ k : Fin K, boundaryNormalIntegral (Ω_elem k) μ g = boundaryNormalIntegral Ω μ g := by
  have helem_eq : ∀ k, boundaryNormalIntegral (Ω_elem k) μ g =
      ∫ x in Ω_elem k, fderiv ℝ g x (EuclideanSpace.single μ (1 : ℝ)) :=
    fun k ↦ (integral_fderiv_single_eq_boundaryNormalIntegral (h_elem k) μ hg).symm
  have hΩ_eq : boundaryNormalIntegral Ω μ g =
      ∫ x in Ω, fderiv ℝ g x (EuclideanSpace.single μ (1 : ℝ)) :=
    (integral_fderiv_single_eq_boundaryNormalIntegral hΩ μ hg).symm
  have hf_int : IntegrableOn (fun x ↦ fderiv ℝ g x (EuclideanSpace.single μ (1 : ℝ)))
      (⋃ k : Fin K, Ω_elem k) volume :=
    (integrableOn_of_continuous_of_isBounded hΩ.isBounded
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)).congr_set_ae hcov
  have h_union := integral_iUnion_ae (fun k ↦ (h_elem k).measurableSet.nullMeasurableSet)
    hdisj hf_int
  rw [tsum_fintype] at h_union
  simp_rw [helem_eq, hΩ_eq]; rw [← h_union]; exact setIntegral_congr_set hcov

end FinitePerimeterGaussGreen

/-! ### 3. Multidimensional Nodal Evaluation, Quadrature, and Vandermonde Full Rank -/

section QuadratureAndVandermonde

/-- Nodal evaluation vector `[P(X_0), ..., P(X_{n_q - 1})]` of `P` on `X`. -/
def mvNodalEval {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin d) ℝ) : Fin n_q → ℝ := fun q ↦ evalMvPoly P (X q)

theorem mvNodalEval_def {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin d) ℝ) : mvNodalEval X P = fun q ↦ evalMvPoly P (X q) := rfl

@[simp, grind =] theorem mvNodalEval_apply {d n_q : ℕ}
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (P : MvPolynomial (Fin d) ℝ) (q : Fin n_q) :
    mvNodalEval X P q = evalMvPoly P (X q) := rfl

@[simp, grind =] theorem mvNodalEval_zero {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d)) :
    mvNodalEval X (0 : MvPolynomial (Fin d) ℝ) = 0 := by ext q; simp

@[simp, grind =] theorem mvNodalEval_one {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d)) :
    mvNodalEval X (1 : MvPolynomial (Fin d) ℝ) = 1 := by ext q; simp

@[simp, grind =] theorem mvNodalEval_C {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (r : ℝ) : mvNodalEval X (MvPolynomial.C r) = fun _ ↦ r := by ext q; simp

@[simp, grind =] theorem mvNodalEval_add {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (P Q : MvPolynomial (Fin d) ℝ) :
    mvNodalEval X (P + Q) = mvNodalEval X P + mvNodalEval X Q := by ext q; simp

@[simp, grind =] theorem mvNodalEval_sub {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (P Q : MvPolynomial (Fin d) ℝ) :
    mvNodalEval X (P - Q) = mvNodalEval X P - mvNodalEval X Q := by ext q; simp

@[simp, grind =] theorem mvNodalEval_neg {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin d) ℝ) : mvNodalEval X (-P) = -mvNodalEval X P := by ext q; simp

@[simp, grind =] theorem mvNodalEval_mul {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (P Q : MvPolynomial (Fin d) ℝ) :
    mvNodalEval X (P * Q) = mvNodalEval X P * mvNodalEval X Q := by ext q; simp

@[simp, grind =] theorem mvNodalEval_smul {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (r : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    mvNodalEval X (r • P) = r • mvNodalEval X P := by ext q; simp

@[simp, grind =] theorem mvNodalEval_pow {d n_q : ℕ} (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (P : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    mvNodalEval X (P ^ n) = mvNodalEval X P ^ n := by ext q; simp

@[simp, grind =] theorem mvNodalEval_sum {d n_q : ℕ} {ι : Type*}
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ) :
    mvNodalEval X (∑ j ∈ s, f j) = ∑ j ∈ s, mvNodalEval X (f j) := by
  ext q; simp [Finset.sum_apply]

/-- Positive-weight quadrature rule `(X, w)` on `Ω` exact on polynomials of total degree `≤ m`. -/
def IsExactMvQuadrature {d n_q : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (w : Fin n_q → ℝ) (m : ℕ) : Prop :=
  (∀ q, X q ∈ closure Ω) ∧ (∀ q, 0 < w q) ∧
    ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m,
      ∑ q : Fin n_q, w q * evalMvPoly P (X q) = ∫ x in Ω, evalMvPoly P x

theorem isExactMvQuadrature_def {d n_q : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (w : Fin n_q → ℝ) (m : ℕ) :
    IsExactMvQuadrature Ω X w m = ((∀ q, X q ∈ closure Ω) ∧ (∀ q, 0 < w q) ∧
      ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m,
        ∑ q : Fin n_q, w q * evalMvPoly P (X q) = ∫ x in Ω, evalMvPoly P x) := rfl

@[simp, grind =] theorem isExactMvQuadrature_iff {d n_q : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (w : Fin n_q → ℝ) (m : ℕ) :
    IsExactMvQuadrature Ω X w m ↔ (∀ q, X q ∈ closure Ω) ∧ (∀ q, 0 < w q) ∧
      ∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m,
        ∑ q : Fin n_q, w q * evalMvPoly P (X q) = ∫ x in Ω, evalMvPoly P x := Iff.rfl

namespace IsExactMvQuadrature
variable {d n_q : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {w : Fin n_q → ℝ} {m : ℕ}
theorem nodes_mem_closure (h : IsExactMvQuadrature Ω X w m) (q : Fin n_q) :
    X q ∈ closure Ω := h.1 q

theorem weight_pos (h : IsExactMvQuadrature Ω X w m) (q : Fin n_q) : 0 < w q := h.2.1 q

theorem exact (h : IsExactMvQuadrature Ω X w m) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m) :
    ∑ q : Fin n_q, w q * evalMvPoly P (X q) = ∫ x in Ω, evalMvPoly P x := h.2.2 P hP

/-- Monotonicity of quadrature exactness under lowering the degree bound. -/
theorem mono (h : IsExactMvQuadrature Ω X w m) {m' : ℕ} (hm' : m' ≤ m) :
    IsExactMvQuadrature Ω X w m' :=
  ⟨h.1, h.2.1, fun _ hP ↦ h.2.2 _ (MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ hm' hP)⟩

private lemma mul_mem_restrictTotalDegree_two_mul {p : ℕ} {P R : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hR : R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    P * R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * p) := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hP hR ⊢
  exact (MvPolynomial.totalDegree_mul P R).trans (by omega)

/-- **Uniqueness on bounded domains with nonempty interior**: a degree-`p` polynomial vanishing at
all nodes of a degree-`2p` exact quadrature rule is zero. -/
theorem eq_zero_of_mvNodalEval_eq_zero {p : ℕ} (hm : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty)
    (hq : IsExactMvQuadrature Ω X w (2 * p))
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hzero : mvNodalEval X P = 0) : P = 0 := by
  have hsum0 : ∑ q : Fin n_q, w q * evalMvPoly (P * P) (X q) = 0 := Finset.sum_eq_zero fun q _ ↦ by
    simp [evalMvPoly_mul, show evalMvPoly P (X q) = 0 from congr_fun hzero q]
  have hint_sq0 : ∫ x in Ω, evalMvPoly P x ^ 2 = 0 := by
    have hsq : (fun x ↦ evalMvPoly (P * P) x) = fun x ↦ evalMvPoly P x ^ 2 := by ext x; simp [sq]
    rw [← hsq, ← hq.exact (mul_mem_restrictTotalDegree_two_mul hP hP), hsum0]
  have hae : (fun x ↦ evalMvPoly P x ^ 2) =ᵐ[volume.restrict Ω] 0 := (integral_eq_zero_iff_of_nonneg
    (fun _ ↦ sq_nonneg _) (integrableOn_of_continuous_of_isBounded hbdd
      ((contDiff_evalMvPoly P).continuous.pow 2))).1 hint_sq0
  refine eq_zero_of_evalMvPoly_eq_zero_on_open isOpen_interior hint fun x₀ hx₀ ↦ ?_
  by_contra hx₀_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ((isOpen_lt continuous_const
    ((contDiff_evalMvPoly P).continuous.pow 2)).inter isOpen_interior) x₀
    ⟨sq_pos_iff.mpr hx₀_ne, hx₀⟩
  have hae_null : volume ({x | evalMvPoly P x ^ 2 ≠ 0} ∩ Ω) = 0 := by
    simp only [Filter.EventuallyEq, ae_iff, Pi.zero_apply] at hae
    simpa [Measure.restrict_apply', hm, inter_comm] using hae
  have hsub : ball x₀ r ⊆ {x | evalMvPoly P x ^ 2 ≠ 0} ∩ Ω := fun x hx ↦
    ⟨ne_of_gt (hball hx).1, interior_subset (hball hx).2⟩
  exact (measure_ball_pos volume x₀ hr).ne' (measure_mono_null hsub hae_null)
end IsExactMvQuadrature

/-- Generalized Vandermonde matrix `V_{q, i} = b_i(X_q)` for a basis `b` of `ℙ_p(ℝ^d)`. -/
def mvVandermonde {d n_q : ℕ} {ι : Type*} {p : ℕ}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n_q) ι ℝ :=
  Matrix.of fun q i ↦ evalMvPoly (b i).val (X q)

theorem mvVandermonde_def {d n_q : ℕ} {ι : Type*} {p : ℕ}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) :
    mvVandermonde b X = Matrix.of fun q i ↦ evalMvPoly (b i).val (X q) := rfl

@[simp, grind =] theorem mvVandermonde_apply {d n_q : ℕ} {ι : Type*} {p : ℕ}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (q : Fin n_q) (i : ι) :
    mvVandermonde b X q i = evalMvPoly (b i).val (X q) := rfl

theorem mulVec_mvVandermonde_injective {d n_q : ℕ} {ι : Type*} [Fintype ι] {p : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hm : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty)
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {w : Fin n_q → ℝ}
    (hq : IsExactMvQuadrature Ω X w (2 * p))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)) :
    Function.Injective (mvVandermonde b X).mulVec := by
  refine (injective_iff_map_eq_zero (mvVandermonde b X).mulVecLin).2 fun v hv ↦ ?_
  let P : MvPolynomial.restrictTotalDegree (Fin d) ℝ p := ∑ i : ι, v i • b i
  have hnodal : mvNodalEval X (P : MvPolynomial (Fin d) ℝ) = 0 := by
    ext q; simp only [mvNodalEval_apply, P, Submodule.coe_sum, SetLike.val_smul, evalMvPoly_sum,
      evalMvPoly_smul]; simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hv q
  exact funext ((Fintype.linearIndependent_iff.1 b.linearIndependent) v
    (Subtype.ext (hq.eq_zero_of_mvNodalEval_eq_zero hm hbdd hint P.property hnodal)))

/-- The Vandermonde Gram matrix `Vᵀ V` is symmetric positive-definite for any exact degree-`2p`
positive-weight quadrature rule on a bounded measurable domain with nonempty interior. -/
theorem posDef_transpose_mul_mvVandermonde {d n_q : ℕ} {ι : Type*} [Finite ι] {p : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hm : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty)
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {w : Fin n_q → ℝ}
    (hq : IsExactMvQuadrature Ω X w (2 * p))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)) :
    ((mvVandermonde b X)ᵀ * mvVandermonde b X).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa using Matrix.PosDef.conjTranspose_mul_self (mvVandermonde b X)
    (mulVec_mvVandermonde_injective hm hbdd hint hq b)

/-- Invertibility of the Vandermonde Gram matrix `Vᵀ V`. -/
theorem isUnit_transpose_mul_mvVandermonde {d n_q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hm : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (hint : (interior Ω).Nonempty)
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {w : Fin n_q → ℝ}
    (hq : IsExactMvQuadrature Ω X w (2 * p))
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)) :
    IsUnit ((mvVandermonde b X)ᵀ * mvVandermonde b X) :=
  (posDef_transpose_mul_mvVandermonde hm hbdd hint hq b).isUnit

end QuadratureAndVandermonde

/-! ### 4. Multidimensional SBP Operators and Characterization Theorems -/

section MultidimSBP

/-- Multidimensional summation-by-parts (SBP) operator of degree `p` along direction `μ`. -/
def IsMultidimSBPOperator {d n_q : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℕ)
    (μ : Fin d) (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (H Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ) : Prop :=
  (∀ q, X q ∈ closure Ω) ∧ (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
      D *ᵥ mvNodalEval X P = mvNodalEval X (MvPolynomial.pderiv μ P)) ∧
    H.PosDef ∧ D = H⁻¹ * Q ∧ Q = S + (2⁻¹ : ℝ) • E ∧ Sᵀ = -S ∧ Eᵀ = E ∧
    (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
      ∀ R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        mvNodalEval X P ⬝ᵥ (E *ᵥ mvNodalEval X R) =
          boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly (P * R) x))

theorem isMultidimSBPOperator_def {d n_q : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℕ)
    (μ : Fin d) (X : Fin n_q → EuclideanSpace ℝ (Fin d))
    (H Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ) :
    IsMultidimSBPOperator Ω p μ X H Q S E D = ((∀ q, X q ∈ closure Ω) ∧
      (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        D *ᵥ mvNodalEval X P = mvNodalEval X (MvPolynomial.pderiv μ P)) ∧
      H.PosDef ∧ D = H⁻¹ * Q ∧ Q = S + (2⁻¹ : ℝ) • E ∧ Sᵀ = -S ∧ Eᵀ = E ∧
      (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        ∀ R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
          mvNodalEval X P ⬝ᵥ (E *ᵥ mvNodalEval X R) =
            boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly (P * R) x))) := rfl

@[simp, grind =] theorem isMultidimSBPOperator_iff {d n_q : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℕ) (μ : Fin d)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (H Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ) :
    IsMultidimSBPOperator Ω p μ X H Q S E D ↔ (∀ q, X q ∈ closure Ω) ∧
      (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        D *ᵥ mvNodalEval X P = mvNodalEval X (MvPolynomial.pderiv μ P)) ∧
      H.PosDef ∧ D = H⁻¹ * Q ∧ Q = S + (2⁻¹ : ℝ) • E ∧ Sᵀ = -S ∧ Eᵀ = E ∧
      (∀ P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
        ∀ R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p,
          mvNodalEval X P ⬝ᵥ (E *ᵥ mvNodalEval X R) =
            boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly (P * R) x)) := Iff.rfl

namespace IsMultidimSBPOperator
variable {d n_q : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : ℕ} {μ : Fin d}
  {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {H Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ}
theorem nodes_mem_closure (h : IsMultidimSBPOperator Ω p μ X H Q S E D) (q : Fin n_q) :
    X q ∈ closure Ω := h.1 q

theorem exact (h : IsMultidimSBPOperator Ω p μ X H Q S E D) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    D *ᵥ mvNodalEval X P = mvNodalEval X (MvPolynomial.pderiv μ P) := h.2.1 P hP

theorem posDef_norm (h : IsMultidimSBPOperator Ω p μ X H Q S E D) : H.PosDef := h.2.2.1

theorem deriv_eq (h : IsMultidimSBPOperator Ω p μ X H Q S E D) : D = H⁻¹ * Q := h.2.2.2.1

theorem stiffness_decomp (h : IsMultidimSBPOperator Ω p μ X H Q S E D) :
    Q = S + (2⁻¹ : ℝ) • E := h.2.2.2.2.1

theorem skew_transpose (h : IsMultidimSBPOperator Ω p μ X H Q S E D) : Sᵀ = -S := h.2.2.2.2.2.1

theorem boundary_transpose (h : IsMultidimSBPOperator Ω p μ X H Q S E D) : Eᵀ = E :=
  h.2.2.2.2.2.2.1

theorem boundary_exact (h : IsMultidimSBPOperator Ω p μ X H Q S E D)
    {P R : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hR : R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    mvNodalEval X P ⬝ᵥ (E *ᵥ mvNodalEval X R) =
      boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly (P * R) x) := h.2.2.2.2.2.2.2 P hP R hR

/-- Generalized SBP matrix identity `Q + Qᵀ = E`. -/
theorem stiffness_add_transpose (h : IsMultidimSBPOperator Ω p μ X H Q S E D) : Q + Qᵀ = E := by
  rw [h.stiffness_decomp, Matrix.transpose_add, Matrix.transpose_smul, h.skew_transpose,
    h.boundary_transpose]
  calc (S + (2⁻¹ : ℝ) • E) + (-S + (2⁻¹ : ℝ) • E)
      = (S + -S) + ((2⁻¹ : ℝ) + 2⁻¹) • E := by rw [add_smul]; abel
    _ = E := by norm_num

/-- Recovery of the stiffness matrix via `H * D = Q`. -/
theorem norm_mul_deriv (h : IsMultidimSBPOperator Ω p μ X H Q S E D) : H * D = Q := by
  rw [h.deriv_eq, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).1 h.posDef_norm.isUnit),
    Matrix.one_mul]

/-- Action of the stiffness matrix on polynomials of total degree at most `p`. -/
theorem stiffness_mvNodalEval (h : IsMultidimSBPOperator Ω p μ X H Q S E D)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    Q *ᵥ mvNodalEval X P = H *ᵥ mvNodalEval X (MvPolynomial.pderiv μ P) := by
  rw [← h.norm_mul_deriv, ← Matrix.mulVec_mulVec, h.exact hP]
end IsMultidimSBPOperator

private lemma span_exact_deriv_of_basis {d n_q : ℕ} {ι : Type*} (μ : Fin d)
    {p : ℕ} {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {D : Matrix (Fin n_q) (Fin n_q) ℝ}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (hD : ∀ i : ι, D *ᵥ mvNodalEval X (b i).val = mvNodalEval X (MvPolynomial.pderiv μ (b i).val))
    (P : MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    D *ᵥ mvNodalEval X P.val = mvNodalEval X (MvPolynomial.pderiv μ P.val) := by
  have hspan : P ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact hD i
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Submodule.coe_add, mvNodalEval_add, Matrix.mulVec_add, map_add, hx, hy]
  | smul r x _ hx =>
    have hpderiv : MvPolynomial.pderiv μ (r • (x : MvPolynomial (Fin d) ℝ)) =
        r • MvPolynomial.pderiv μ (x : MvPolynomial (Fin d) ℝ) := by
      rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C_mul]
    simp only [SetLike.val_smul, mvNodalEval_smul, Matrix.mulVec_smul, hx, hpderiv]

private lemma span_linear_boundary {d : ℕ} {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω) (μ : Fin d) {p : ℕ}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (L : MvPolynomial.restrictTotalDegree (Fin d) ℝ p →ₗ[ℝ] ℝ) (A : MvPolynomial (Fin d) ℝ)
    (hL : ∀ i : ι, L (b i) = boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly ((b i).val * A) x))
    (P : MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    L P = boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly (P.val * A) x) := by
  have hspan : P ∈ Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hspan using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact hL i
  | zero => simp [boundaryNormalIntegral_def]
  | add x y _ _ hx hy =>
    simp only [map_add, Submodule.coe_add, add_mul, evalMvPoly_add]
    rw [hx, hy, ← boundaryNormalIntegral_add_of_isBounded hbdd μ
      (contDiff_evalMvPoly _).continuous (contDiff_evalMvPoly _).continuous]
  | smul r x _ hx =>
    simp only [map_smul, smul_eq_mul, SetLike.val_smul, smul_mul_assoc, evalMvPoly_smul]
    rw [hx, ← boundaryNormalIntegral_smul]

private lemma span_boundary_exact_of_basis {d n_q : ℕ} {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω) (μ : Fin d)
    {p : ℕ} {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {E : Matrix (Fin n_q) (Fin n_q) ℝ}
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p))
    (hEb : ∀ i j : ι, mvNodalEval X (b i).val ⬝ᵥ (E *ᵥ mvNodalEval X (b j).val) =
      boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly ((b i).val * (b j).val) x))
    (P R : MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    mvNodalEval X P.val ⬝ᵥ (E *ᵥ mvNodalEval X R.val) =
      boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly (P.val * R.val) x) := by
  have hleft : ∀ j : ι, mvNodalEval X P.val ⬝ᵥ (E *ᵥ mvNodalEval X (b j).val) =
      boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly (P.val * (b j).val) x) := fun j ↦
    span_linear_boundary hbdd μ b
      { toFun := fun Q ↦ mvNodalEval X Q.val ⬝ᵥ (E *ᵥ mvNodalEval X (b j).val)
        map_add' := fun _ _ ↦ by simp [add_dotProduct]
        map_smul' := fun _ _ ↦ by simp [smul_dotProduct] } (b j).val (fun i ↦ hEb i j) P
  have hL' := span_linear_boundary hbdd μ b
    { toFun := fun Q ↦ mvNodalEval X P.val ⬝ᵥ (E *ᵥ mvNodalEval X Q.val)
      map_add' := fun _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul, dotProduct_smul] } P.val
    (fun j ↦ by simpa [mul_comm (b j).val P.val] using hleft j) R
  simpa [mul_comm R.val P.val] using hL'

/-- Basis characterization of `IsMultidimSBPOperator` on bounded domains. -/
theorem isMultidimSBPOperator_iff_basis {d n_q : ℕ} {ι : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ω) (p : ℕ) (μ : Fin d)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (H Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ)
    (b : Module.Basis ι ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ p)) :
    IsMultidimSBPOperator Ω p μ X H Q S E D ↔ (∀ q, X q ∈ closure Ω) ∧
      (∀ i : ι, D *ᵥ mvNodalEval X (b i).val = mvNodalEval X (MvPolynomial.pderiv μ (b i).val)) ∧
      H.PosDef ∧ D = H⁻¹ * Q ∧ Q = S + (2⁻¹ : ℝ) • E ∧ Sᵀ = -S ∧ Eᵀ = E ∧
      (∀ i j : ι, mvNodalEval X (b i).val ⬝ᵥ (E *ᵥ mvNodalEval X (b j).val) =
        boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly ((b i).val * (b j).val) x)) :=
  ⟨fun h ↦ ⟨h.1, fun i ↦ h.2.1 (b i).val (b i).property, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, fun i j ↦ h.2.2.2.2.2.2.2 (b i).val (b i).property (b j).val
        (b j).property⟩,
  fun ⟨hnodes, hD, hH, hDQ, hQ, hS, hE, hEb⟩ ↦
    ⟨hnodes, fun P hP ↦ span_exact_deriv_of_basis μ b hD ⟨P, hP⟩, hH, hDQ, hQ, hS, hE,
      fun P hP R hR ↦ span_boundary_exact_of_basis hbdd μ b hEb ⟨P, hP⟩ ⟨R, hR⟩⟩⟩

private lemma finsupp_split_degree_le {d p : ℕ} :
    ∀ n : ℕ, ∀ t : Fin d →₀ ℕ, t.degree = n → n ≤ 2 * p →
      ∃ t₁ t₂ : Fin d →₀ ℕ, t = t₁ + t₂ ∧ t₁.degree ≤ p ∧ t₂.degree ≤ p := by
  intro n; induction n with
  | zero => intro t ht _; exact ⟨t, 0, by simp, by simp [ht], by simp⟩
  | succ m ih =>
    intro t ht hm
    by_cases hle : m + 1 ≤ p
    · exact ⟨t, 0, by simp, by omega, by simp⟩
    · have ht_ne : t ≠ 0 := fun h0 ↦ by simp [h0] at ht
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr ht_ne
      let t' : Fin d →₀ ℕ := t - Finsupp.single j 1
      have ht_eq : t = t' + Finsupp.single j 1 := (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)))).symm
      have ht'_deg : t'.degree = m := by
        have hdeg := congrArg Finsupp.degree ht_eq
        rw [ht, map_add, Finsupp.degree_single] at hdeg; omega
      obtain ⟨t₁', t₂', ht'_split, ht₁', ht₂'⟩ := ih t' ht'_deg (by omega)
      have hsum : t₁'.degree + t₂'.degree = m := by
        have hdeg := congrArg Finsupp.degree ht'_split
        rw [map_add, ht'_deg] at hdeg; exact hdeg.symm
      by_cases h1 : t₁'.degree < p
      · exact ⟨t₁' + Finsupp.single j 1, t₂', by rw [ht_eq, ht'_split]; abel,
          by rw [map_add, Finsupp.degree_single]; omega, ht₂'⟩
      · exact ⟨t₁', t₂' + Finsupp.single j 1, by rw [ht_eq, ht'_split]; abel, ht₁',
          by rw [map_add, Finsupp.degree_single]; omega⟩

/-- **Hicken–Del Rey Fernández–Zingg quadrature exactness theorem**: any degree-`p` (`1 ≤ p`)
diagonal-norm multidimensional SBP operator on a bounded finite-perimeter domain `Ω` induces a
positive-weight quadrature rule exact on polynomials of total degree at most `2 * p - 1`. -/
theorem isExactMvQuadrature_of_diag_isMultidimSBPOperator {d n_q : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFinitePerimeterDomain Ω)
    {p : ℕ} (hp : 1 ≤ p) {μ : Fin d} {X : Fin n_q → EuclideanSpace ℝ (Fin d)}
    {w : Fin n_q → ℝ} {Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ}
    (hsbp : IsMultidimSBPOperator Ω p μ X (Matrix.diagonal w) Q S E D) :
    IsExactMvQuadrature Ω X w (2 * p - 1) := by
  refine ⟨hsbp.nodes_mem_closure, Matrix.posDef_diagonal_iff.1 hsbp.posDef_norm, fun F hF ↦ ?_⟩
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hF
  induction hF using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨s, hs_deg, rfl⟩ := hs
    let t : Fin d →₀ ℕ := s + Finsupp.single μ 1
    have ht_deg : t.degree ≤ 2 * p := by
      have hle : s.degree ≤ 2 * p - 1 := by simpa [Set.mem_ofPred_eq] using hs_deg
      rw [map_add, Finsupp.degree_single]; omega
    obtain ⟨t₁, t₂, ht_split, ht₁, ht₂⟩ := finsupp_split_degree_le t.degree t rfl ht_deg
    let P := MvPolynomial.monomial t₁ (((s μ : ℝ) + 1)⁻¹)
    let R := MvPolynomial.monomial t₂ (1 : ℝ)
    have hP_mem := MvPolynomial.monomial_mem_restrictTotalDegree (R := ℝ) ht₁ (((s μ : ℝ) + 1)⁻¹)
    have hR_mem := MvPolynomial.monomial_mem_restrictTotalDegree (R := ℝ) ht₂ (1 : ℝ)
    have hpderiv_PR : MvPolynomial.pderiv μ (P * R) = MvPolynomial.monomial s (1 : ℝ) := by
      rw [show P * R = MvPolynomial.monomial t (((s μ : ℝ) + 1)⁻¹) by
        simp [P, R, MvPolynomial.monomial_mul_monomial, ← ht_split], MvPolynomial.pderiv_monomial,
        show t - Finsupp.single μ 1 = s by simp [t], show ((s μ : ℝ) + 1)⁻¹ * (t μ : ℝ) = 1 from by
          rw [show (t μ : ℝ) = (s μ : ℝ) + 1 by simp [t], inv_mul_cancel₀ (by positivity)]]
    have hsum_lhs : mvNodalEval X P ⬝ᵥ (Matrix.diagonal w *ᵥ (D *ᵥ mvNodalEval X R)) +
          mvNodalEval X R ⬝ᵥ (Matrix.diagonal w *ᵥ (D *ᵥ mvNodalEval X P)) =
        ∑ q : Fin n_q, w q * evalMvPoly (MvPolynomial.monomial s (1 : ℝ)) (X q) := by
      rw [hsbp.exact hR_mem, hsbp.exact hP_mem]
      simp only [dotProduct, Matrix.mulVec_diagonal, mvNodalEval_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← hpderiv_PR, MvPolynomial.pderiv_mul]; simp only [evalMvPoly_add, evalMvPoly_mul]; ring
    have hmat_rhs : mvNodalEval X P ⬝ᵥ (Matrix.diagonal w *ᵥ (D *ᵥ mvNodalEval X R)) +
          mvNodalEval X R ⬝ᵥ (Matrix.diagonal w *ᵥ (D *ᵥ mvNodalEval X P)) =
        mvNodalEval X P ⬝ᵥ (E *ᵥ mvNodalEval X R) := by
      have hQ1 : Matrix.diagonal w *ᵥ (D *ᵥ mvNodalEval X R) = Q *ᵥ mvNodalEval X R := by
        rw [Matrix.mulVec_mulVec, hsbp.norm_mul_deriv]
      have hQ2 : mvNodalEval X R ⬝ᵥ (Matrix.diagonal w *ᵥ (D *ᵥ mvNodalEval X P)) =
          mvNodalEval X P ⬝ᵥ (Qᵀ *ᵥ mvNodalEval X R) := by
        rw [Matrix.mulVec_mulVec, hsbp.norm_mul_deriv, dotProduct_comm,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hQ1, hQ2, ← dotProduct_add, ← Matrix.add_mulVec, hsbp.stiffness_add_transpose]
    rw [← hsum_lhs, hmat_rhs, hsbp.boundary_exact hP_mem hR_mem,
      ← integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral hΩ μ (P * R), hpderiv_PR]
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [evalMvPoly_add, mul_add, Finset.sum_add_distrib]
    rw [hf, hg, ← integral_add (integrableOn_of_continuous_of_isBounded hΩ.isBounded
      (contDiff_evalMvPoly f).continuous) (integrableOn_of_continuous_of_isBounded hΩ.isBounded
      (contDiff_evalMvPoly g).continuous)]
  | smul r f _ hf =>
    have hlhs : ∑ q : Fin n_q, w q * evalMvPoly (r • f) (X q) =
        r * ∑ q : Fin n_q, w q * evalMvPoly f (X q) := by
      simp only [evalMvPoly_smul, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hlhs, hf]; simp only [evalMvPoly_smul, integral_const_mul]

private lemma finite_degree_le (d p : ℕ) : Finite {s : Fin d →₀ ℕ // s.degree ≤ p} := by
  let S := (Finset.range (p + 1)).biUnion ((Finset.univ : Finset (Fin d)).finsuppAntidiag ·)
  let f : {s : Fin d →₀ ℕ // s.degree ≤ p} → S := fun s ↦ ⟨s.val, by
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
      ← Finsupp.degree_eq_sum]
    exact ⟨s.val.degree, Nat.lt_succ_of_le s.property, rfl, fun i _ ↦ Finset.mem_univ i⟩⟩
  exact Finite.of_injective f fun a b h ↦ Subtype.ext (by simpa [f] using congrArg Subtype.val h)

private lemma pderiv_mul_mem_restrictTotalDegree {d p : ℕ} (μ : Fin d)
    {P R : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p)
    (hR : R ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    MvPolynomial.pderiv μ (P * R) ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ (2 * p) := by
  have hij := IsExactMvQuadrature.mul_mem_restrictTotalDegree_two_mul hP hR
  rw [MvPolynomial.mem_restrictTotalDegree] at hij ⊢
  refine le_trans (Finset.sup_le fun m hm ↦ ?_) hij
  have hnz : (P * R).coeff (m + Finsupp.single μ 1) ≠ 0 := by
    intro hz; have hm' := MvPolynomial.coeff_pderiv (i := μ) (P * R) m
    rw [hz, zero_mul] at hm'; exact MvPolynomial.mem_support_iff.1 hm hm'
  have hsup := Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e)
    (MvPolynomial.mem_support_iff.2 hnz)
  have hle : m.degree ≤ (m + Finsupp.single μ 1).degree := by
    rw [map_add, Finsupp.degree_single]; omega
  exact hle.trans hsup

/-- **Hicken–Del Rey Fernández–Zingg existence theorem**: given any exact degree-`2p`
positive-weight quadrature rule `(X, w)` on a bounded finite-perimeter domain `Ω` with nonempty
interior, and any coordinate direction `μ : Fin d`, there exist `(Q, S, E, D)` forming a
diagonal-norm multidimensional SBP operator with `H = Matrix.diagonal w`. -/
theorem exists_diag_isMultidimSBPOperator_of_isExactMvQuadrature {d n_q : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFinitePerimeterDomain Ω)
    (hint : (interior Ω).Nonempty) {p : ℕ}
    {X : Fin n_q → EuclideanSpace ℝ (Fin d)} {w : Fin n_q → ℝ}
    (hq : IsExactMvQuadrature Ω X w (2 * p)) (μ : Fin d) :
    ∃ Q S E D : Matrix (Fin n_q) (Fin n_q) ℝ,
      IsMultidimSBPOperator Ω p μ X (Matrix.diagonal w) Q S E D := by
  classical
  have : Finite {s : Fin d →₀ ℕ // s.degree ≤ p} := finite_degree_le d p
  let _ : Fintype {s : Fin d →₀ ℕ // s.degree ≤ p} := Fintype.ofFinite _
  let b := MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p
  let V := mvVandermonde b X
  let G := Vᵀ * V
  have hG_posDef := posDef_transpose_mul_mvVandermonde hΩ.measurableSet hΩ.isBounded hint hq b
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG_posDef.isUnit
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, show Gᵀ = G by simp [G]]
  have hG_mul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_det
  have hGinv_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG_det
  let Ehat : Matrix _ _ ℝ := Matrix.of fun i j ↦
    boundaryNormalIntegral Ω μ (fun x ↦ evalMvPoly ((b i).val * (b j).val) x)
  have hEhat_symm : Ehatᵀ = Ehat := by
    ext i j; simp only [Matrix.transpose_apply, Ehat, Matrix.of_apply, mul_comm (b j).val (b i).val]
  let E := V * G⁻¹ * Ehat * G⁻¹ * Vᵀ
  let H := Matrix.diagonal w
  let Mderiv := Matrix.of fun q i ↦ evalMvPoly (MvPolynomial.pderiv μ (b i).val) (X q)
  let W := H * Mderiv
  let Y := W - (2⁻¹ : ℝ) • (E * V)
  let S := Y * G⁻¹ * Vᵀ - V * G⁻¹ * Yᵀ - V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ
  let Q := S + (2⁻¹ : ℝ) • E
  let D := H⁻¹ * Q
  refine ⟨Q, S, E, D, ?_⟩
  have hE_symm : Eᵀ = E := by
    dsimp [E]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm, hEhat_symm,
      Matrix.mul_assoc]
  have hVEV : Vᵀ * E * V = Ehat := by
    calc Vᵀ * (V * G⁻¹ * Ehat * G⁻¹ * Vᵀ) * V
        = (G * G⁻¹) * Ehat * (G⁻¹ * G) := by simp only [G, Matrix.mul_assoc]
      _ = Ehat := by rw [hG_mul, hGinv_mul, Matrix.one_mul, Matrix.mul_one]
  have hW_entry : ∀ q j, W q j = w q * Mderiv q j := fun q j ↦ by simp [W, H]
  have hVtW_symm : Vᵀ * W + (Vᵀ * W)ᵀ = Ehat := by
    ext i j
    have hlhs : (Vᵀ * W + (Vᵀ * W)ᵀ) i j =
        ∑ q : Fin n_q, w q * evalMvPoly (MvPolynomial.pderiv μ ((b i).val * (b j).val)) (X q) := by
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, hW_entry, V, Mderiv,
        mvVandermonde_apply, Matrix.of_apply, MvPolynomial.pderiv_mul, evalMvPoly_add,
        evalMvPoly_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hlhs, hq.exact (pderiv_mul_mem_restrictTotalDegree μ (b i).property (b j).property),
      integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral hΩ μ ((b i).val * (b j).val)]
    rfl
  have hVtY_skew : (Vᵀ * Y)ᵀ = -(Vᵀ * Y) := by
    have h1 : Vᵀ * Y = Vᵀ * W - (2⁻¹ : ℝ) • Ehat := by
      dsimp [Y]; rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc Vᵀ E V, hVEV]
    rw [← add_eq_zero_iff_eq_neg, h1, Matrix.transpose_sub, Matrix.transpose_smul, hEhat_symm]
    calc (Vᵀ * W)ᵀ - (2⁻¹ : ℝ) • Ehat + (Vᵀ * W - (2⁻¹ : ℝ) • Ehat)
        = (Vᵀ * W + (Vᵀ * W)ᵀ) - ((2⁻¹ : ℝ) + 2⁻¹) • Ehat := by rw [add_smul]; abel
      _ = 0 := by rw [hVtW_symm]; norm_num
  have hYtV : Yᵀ * V = -(Vᵀ * Y) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using hVtY_skew
  have hS_skew : Sᵀ = -S := by
    have hmid : (V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ)ᵀ = -(V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm]
      rw [hYtV]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    dsimp [S]; rw [Matrix.transpose_sub, Matrix.transpose_sub, hmid]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm, Matrix.mul_assoc]; abel
  have hSV : S * V = Y := by
    have h1 : Y * G⁻¹ * Vᵀ * V = Y := by
      rw [Matrix.mul_assoc (Y * G⁻¹), ← show G = Vᵀ * V from rfl, Matrix.mul_assoc Y,
        hGinv_mul, Matrix.mul_one]
    have h2 : V * G⁻¹ * Yᵀ * V = -(V * G⁻¹ * (Vᵀ * Y)) := by
      rw [Matrix.mul_assoc (V * G⁻¹), hYtV, Matrix.mul_neg]
    have h3 : V * G⁻¹ * (Vᵀ * Y) * G⁻¹ * Vᵀ * V = V * G⁻¹ * (Vᵀ * Y) := by
      rw [Matrix.mul_assoc (V * G⁻¹ * (Vᵀ * Y) * G⁻¹), ← show G = Vᵀ * V from rfl,
        Matrix.mul_assoc (V * G⁻¹ * (Vᵀ * Y)), hGinv_mul, Matrix.mul_one]
    dsimp [S]; rw [Matrix.sub_mul, Matrix.sub_mul, h1, h2, h3]; abel
  have hH_posDef : H.PosDef := Matrix.PosDef.diagonal hq.weight_pos
  have hDV : D * V = Mderiv := by
    have hQV : Q * V = W := by dsimp [Q]; rw [Matrix.add_mul, hSV, Matrix.smul_mul]; dsimp [Y]; abel
    dsimp [D]; rw [Matrix.mul_assoc, hQV, show W = H * Mderiv from rfl, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).1 hH_posDef.isUnit),
      Matrix.one_mul]
  rw [isMultidimSBPOperator_iff_basis hΩ.isBounded (b := b)]
  refine ⟨hq.nodes_mem_closure, fun i ↦ ?_, hH_posDef, rfl, rfl, hS_skew, hE_symm, fun i j ↦ ?_⟩
  · ext q; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, V, Mderiv, mvNodalEval_apply] using
      congr_fun (congr_fun hDV q) i
  · rw [Matrix.mul_assoc Vᵀ E V] at hVEV; have hent := congr_fun (congr_fun hVEV i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, mvVandermonde_apply, Ehat,
      Matrix.of_apply, evalMvPoly_mul] at hent ⊢
    simpa [dotProduct, Matrix.mulVec] using hent

end MultidimSBP

/-! ### 5. Concrete 2D Benchmark Witnesses on the Unit Right Triangle -/

section BenchmarkWitnesses

/-- Outward unit normals of the open unit right triangle `{(x, y) | 0 < x ∧ 0 < y ∧ x + y < 1}`. -/
def triangleNormal : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => -EuclideanSpace.single 0 (1 : ℝ)
  | 1 => -EuclideanSpace.single 1 (1 : ℝ)
  | 2 => (1 / Real.sqrt 2) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))

/-- Half-space thresholds associated with `triangleNormal`. -/
def triangleThreshold : Fin 3 → ℝ | 0 => 0 | 1 => 0 | 2 => 1 / Real.sqrt 2

theorem norm_triangleNormal (i : Fin 3) : ‖triangleNormal i‖ = 1 := by
  fin_cases i
  · simp [triangleNormal]
  · simp [triangleNormal]
  · dsimp [triangleNormal]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1‖ =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [EuclideanSpace.single]; norm_num
    rw [hnorm, one_div_mul_cancel (Real.sqrt_ne_zero'.2 zero_lt_two)]

theorem pairwise_ne_triangleNormal : Pairwise fun i j ↦ triangleNormal i ≠ triangleNormal j := by
  intro i j hij h_eq
  have hsqrt : 0 < (Real.sqrt 2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h_eq
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_eq
  fin_cases i <;> fin_cases j <;>
    simp [triangleNormal, EuclideanSpace.single] at hij h0 h1 <;> linarith

/-- Open unit right triangle `{(x, y) | 0 < x ∧ 0 < y ∧ x + y < 1}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def unitTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.openPolyhedron triangleNormal triangleThreshold

theorem unitTriangle_def :
    unitTriangle = TauCeti.openPolyhedron triangleNormal triangleThreshold := rfl

@[simp, grind =] theorem mem_unitTriangle_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitTriangle ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := by
  have hsqrt : 0 < 1 / Real.sqrt 2 := one_div_pos.2 (Real.sqrt_pos.2 zero_lt_two)
  have h0 : ⟪x, triangleNormal 0⟫ < triangleThreshold 0 ↔ 0 < x 0 := by
    simp [triangleNormal, triangleThreshold, EuclideanSpace.inner_single_right]
  have h1 : ⟪x, triangleNormal 1⟫ < triangleThreshold 1 ↔ 0 < x 1 := by
    simp [triangleNormal, triangleThreshold, EuclideanSpace.inner_single_right]
  have h2 : ⟪x, triangleNormal 2⟫ < triangleThreshold 2 ↔ x 0 + x 1 < 1 := by
    simp only [triangleNormal, triangleThreshold, real_inner_smul_right, inner_add_right,
      EuclideanSpace.inner_single_right, one_mul, show (starRingEnd ℝ) (x 0) = x 0 from rfl,
      show (starRingEnd ℝ) (x 1) = x 1 from rfl]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [unitTriangle_def, TauCeti.mem_openPolyhedron_iff]
  refine ⟨fun h ↦ ⟨h0.1 (h 0), h1.1 (h 1), h2.1 (h 2)⟩, fun ⟨a, b, c⟩ i ↦ ?_⟩
  fin_cases i <;> [exact h0.2 a; exact h1.2 b; exact h2.2 c]

theorem interior_unitTriangle_nonempty : (interior unitTriangle).Nonempty := by
  rw [unitTriangle_def,
    (TauCeti.isOpen_openPolyhedron triangleNormal triangleThreshold).interior_eq,
    ← unitTriangle_def]
  exact ⟨WithLp.toLp 2 ![1 / 3, 1 / 3], by rw [mem_unitTriangle_iff]; norm_num⟩

theorem isBounded_unitTriangle : Bornology.IsBounded unitTriangle := by
  refine isBounded_iff_forall_norm_le.2 ⟨2, fun x hx ↦ ?_⟩
  rw [mem_unitTriangle_iff] at hx
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_two).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [hx.1, hx.2.1, hx.2.2]

/-- `unitTriangle` is a bounded finite-perimeter domain. -/
theorem isFinitePerimeterDomain_unitTriangle : IsFinitePerimeterDomain unitTriangle :=
  isFinitePerimeterDomain_openPolyhedron norm_triangleNormal triangleThreshold
    isBounded_unitTriangle

/-- Flattened Stroud conical-product nodes of order `p` on `unitTriangle`. -/
def triangleStroudNodes2D (p : ℕ) : Fin ((p + 1) * (p + 1)) → EuclideanSpace ℝ (Fin 2) :=
  fun q ↦ WithLp.toLp 2 (Quadrature.triangleStroudNode (p + 1) (finProdFinEquiv.symm q))

/-- Flattened Stroud conical-product weights of order `p` on `unitTriangle`. -/
def triangleStroudWeights2D (p : ℕ) : Fin ((p + 1) * (p + 1)) → ℝ :=
  fun q ↦ Quadrature.triangleStroudWeight (p + 1) (finProdFinEquiv.symm q)

private lemma setIntegral_unitTriangle_eq_triangleIntegral (P : MvPolynomial (Fin 2) ℝ) :
    ∫ x in unitTriangle, evalMvPoly P x =
      Quadrature.triangleIntegral (fun y ↦ MvPolynomial.eval y P) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1}
  have hpre : e ⁻¹' T = unitTriangle := by
    ext x; change (0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1) ↔ x ∈ unitTriangle
    exact mem_unitTriangle_iff.symm
  have hset : ∫ x in unitTriangle, evalMvPoly P x =
      ∫ z in T, MvPolynomial.eval ![z.1, z.2] P ∂(volume.prod volume) := by
    rw [← hpre, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding]
    congr 1 with x; exact congrArg (fun v ↦ MvPolynomial.eval v P) (by ext i; fin_cases i <;> rfl)
  have hT_meas : MeasurableSet T := by
    have : T = {z : ℝ × ℝ | 0 < z.1} ∩ {z : ℝ × ℝ | 0 < z.2} ∩ {z : ℝ × ℝ | z.1 + z.2 < 1} := by
      ext z; simp [T, and_assoc]
    rw [this]; exact ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  have hev_cont : Continuous fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] P := by
    have : (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] P) =
        fun z : ℝ × ℝ ↦ ∑ d ∈ P.support, P.coeff d * (z.1 ^ d 0 * z.2 ^ d 1) := by
      ext z; rw [MvPolynomial.eval_eq']
      exact Finset.sum_congr rfl fun d _ ↦ by rw [Fin.prod_univ_two]; rfl
    rw [this]; fun_prop
  have hT_bdd : IsBounded T := isBounded_iff_forall_norm_le.2 ⟨2, fun z hz ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2.1, hz.2.2]⟩)
      (abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.1, hz.2.2]⟩)⟩
  have hT_int : IntegrableOn (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] P) T
      (volume.prod volume) :=
    (hev_cont.continuousOn.integrableOn_compact hT_bdd.isCompact_closure).mono_set subset_closure
  rw [hset, ← integral_indicator hT_meas, integral_prod _ (hT_int.integrable_indicator hT_meas)]
  have hslice : ∀ x : ℝ, (∫ y : ℝ, T.indicator
      (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] P) (x, y)) = (Set.Ioo (0 : ℝ) 1).indicator
      (fun x ↦ ∫ y in (0 : ℝ)..(1 - x), MvPolynomial.eval ![x, y] P) x := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, intervalIntegral.integral_of_le (by linarith [hx.2])]
      have hsub : (fun y : ℝ ↦ T.indicator (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] P)
            (x, y)) =
          (Set.Ioo (0 : ℝ) (1 - x)).indicator (fun y ↦ MvPolynomial.eval ![x, y] P) := by
        ext y; simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Set.mem_Ioo]
        split_ifs with h1 h2 h2 <;> [rfl; exact absurd ⟨h1.2.1, by linarith [h1.2.2]⟩ h2;
          exact absurd ⟨hx.1, h2.1, by linarith [h2.2]⟩ h1; rfl]
      rw [hsub, integral_indicator measurableSet_Ioo, integral_Ioc_eq_integral_Ioo]
    · rw [Set.indicator_of_notMem hx]
      have h0 : (fun y : ℝ ↦ T.indicator (fun z : ℝ × ℝ ↦ MvPolynomial.eval ![z.1, z.2] P)
            (x, y)) = 0 := by
        ext y; simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Pi.zero_apply]
        split_ifs with h1
        · exact absurd ⟨h1.1, by linarith [h1.2.1, h1.2.2]⟩ hx
        · rfl
      rw [h0]; simp
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, Quadrature.triangleIntegral_def]

/-- Stroud conical-product quadrature of order `p` is an exact degree-`2p` rule on
`unitTriangle`. -/
theorem isExactMvQuadrature_triangleStroud (p : ℕ) :
    IsExactMvQuadrature unitTriangle (triangleStroudNodes2D p) (triangleStroudWeights2D p)
      (2 * p) := by
  refine ⟨fun q ↦ subset_closure (mem_unitTriangle_iff.2
    (Quadrature.triangleStroudNode_mem_interior (p + 1) _)),
    fun q ↦ Quadrature.triangleStroudWeight_pos _ _, fun P hP ↦ ?_⟩
  rw [MvPolynomial.mem_restrictTotalDegree] at hP
  rw [setIntegral_unitTriangle_eq_triangleIntegral P,
    Quadrature.triangleIntegral_mvPolynomial_eq_stroudQuad (m := p + 1) (by omega),
    Quadrature.triangleStroudQuad_def, ← Equiv.sum_comp finProdFinEquiv.symm]
  rfl

/-- Existence of a degree-`p` diagonal-norm multidimensional SBP operator on `unitTriangle`. -/
theorem exists_diag_isMultidimSBPOperator_triangleStroud (p : ℕ) (μ : Fin 2) :
    ∃ Q S E D : Matrix (Fin ((p + 1) * (p + 1))) (Fin ((p + 1) * (p + 1))) ℝ,
      IsMultidimSBPOperator unitTriangle p μ (triangleStroudNodes2D p)
        (Matrix.diagonal (triangleStroudWeights2D p)) Q S E D :=
  exists_diag_isMultidimSBPOperator_of_isExactMvQuadrature isFinitePerimeterDomain_unitTriangle
    interior_unitTriangle_nonempty (isExactMvQuadrature_triangleStroud p) μ

/-- Concrete `p = 1` (4-node Stroud rule) diagonal-norm SBP operator witness on `unitTriangle`. -/
theorem exists_diag_isMultidimSBPOperator_triangleStroud_one (μ : Fin 2) :
    ∃ Q S E D : Matrix (Fin 4) (Fin 4) ℝ,
      IsMultidimSBPOperator unitTriangle 1 μ (triangleStroudNodes2D 1)
        (Matrix.diagonal (triangleStroudWeights2D 1)) Q S E D :=
  exists_diag_isMultidimSBPOperator_triangleStroud 1 μ

/-- Negative witness: when `0 < n_q` and `1 ≤ p`, `D = 0` fails `IsMultidimSBPOperator`. -/
theorem not_isMultidimSBPOperator_zero_of_pos {d n_q : ℕ} (hn : 0 < n_q)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {p : ℕ} (hp : 1 ≤ p) (μ : Fin d)
    (X : Fin n_q → EuclideanSpace ℝ (Fin d)) (H Q S E : Matrix (Fin n_q) (Fin n_q) ℝ) :
    ¬ IsMultidimSBPOperator Ω p μ X H Q S E 0 := by
  intro hsbp
  have hX_mem : (MvPolynomial.X μ : MvPolynomial (Fin d) ℝ) ∈
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
    rw [MvPolynomial.mem_restrictTotalDegree]; exact (MvPolynomial.totalDegree_X μ).le.trans hp
  have hex := congr_fun (hsbp.exact hX_mem) ⟨0, hn⟩
  simp at hex

/-- Negative witness on `unitTriangle`: for any `n_q : ℕ` and `1 ≤ p`, `D = 0` fails
`IsMultidimSBPOperator`. -/
theorem not_isMultidimSBPOperator_unitTriangle_zero {n_q : ℕ} {p : ℕ} (hp : 1 ≤ p) (μ : Fin 2)
    (X : Fin n_q → EuclideanSpace ℝ (Fin 2)) (H Q S E : Matrix (Fin n_q) (Fin n_q) ℝ) :
    ¬ IsMultidimSBPOperator unitTriangle p μ X H Q S E 0 := by
  by_cases hn : 0 < n_q
  · exact not_isMultidimSBPOperator_zero_of_pos hn unitTriangle hp μ X H Q S E
  · have hn0 : n_q = 0 := by omega
    subst hn0; intro hsbp
    have hX_mem : (MvPolynomial.X μ : MvPolynomial (Fin 2) ℝ) ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ p := by
      rw [MvPolynomial.mem_restrictTotalDegree]; exact (MvPolynomial.totalDegree_X μ).le.trans hp
    have h1_mem : (1 : MvPolynomial (Fin 2) ℝ) ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ p := by
      rw [MvPolynomial.mem_restrictTotalDegree]; simp
    have hbd := hsbp.boundary_exact hX_mem h1_mem
    have hbd0 : mvNodalEval X (MvPolynomial.X μ) ⬝ᵥ (E *ᵥ mvNodalEval X 1) = 0 := by
      simp [dotProduct]
    have hint_pos : 0 < ∫ x in unitTriangle, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      obtain ⟨x, hx⟩ := interior_unitTriangle_nonempty
      exact ENNReal.toReal_pos
        ((TauCeti.isOpen_openPolyhedron triangleNormal triangleThreshold).measure_pos
          volume ⟨x, interior_subset hx⟩).ne'
        (lt_of_le_of_lt (measure_mono subset_closure)
          (isBounded_unitTriangle.isCompact_closure.measure_lt_top (μ := volume))).ne
    have hgg := integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral
      isFinitePerimeterDomain_unitTriangle μ (MvPolynomial.X μ)
    simp only [MvPolynomial.pderiv_X_self, evalMvPoly_one] at hgg
    simp only [mul_one] at hbd
    linarith [hbd.symm.trans hbd0, hgg]

end BenchmarkWitnesses

end NumericalAnalysis.SummationByParts
