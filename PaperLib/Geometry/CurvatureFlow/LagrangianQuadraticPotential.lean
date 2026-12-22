module

public import PaperLib.Geometry.CurvatureFlow.LagrangianConcavity
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Quadratic Translating Potentials and Ancient Potential Lagrangian Mean Curvature Flow

This module formalizes quadratic translating potentials and classical smooth ancient solutions
under standard Lean axioms for the potential Lagrangian mean curvature flow
$\partial_t u(t, x) = \Theta(D^2_x u(t, x)) - \Theta_0$:

1. **Quadratic translating potentials**: explicit space-time quadratic potentials
   $P_{A, b, c, \Theta_0}(t, x) = c + \langle b, x \rangle + \frac{1}{2}\langle A x, x \rangle +
   (\Theta(A) - \Theta_0) t$, global $C^\infty$ smoothness, time derivative
   $\Theta(A) - \Theta_0$, spatial gradient $b$ at the origin, and constant spatial Hessian $A$
   when $A$ is symmetric.
2. **Ancient potential Lagrangian mean curvature flow**: the smooth ancient solution predicate
   `CurvatureFlow.IsAncientLagrangianPotentialFlow` on $(-\infty, T_0] \times \mathbb{R}^n$,
   verification that every symmetric quadratic translating potential solves the ancient flow, and
   classical-to-viscosity consistency (`IsParabolicViscositySolutionOn`) on the open ancient slab
   $(-\infty, T_0) \times \mathbb{R}^n$.
3. **Planar witnesses on `Fin 2`**: explicit anisotropic positive-definite translating potential
   with strictly positive speed $\frac{\pi}{4} + \arctan 2 > 0$, and failure of the stationary
   convex paraboloid $\frac{1}{2}\lVert x \rVert^2$ when $\Theta_0 = 0$.

## Main declarations

- **Quadratic potentials**: `CurvatureFlow.lagrangianQuadraticPotential`,
  `CurvatureFlow.lagrangianQuadraticPotential_def`,
  `CurvatureFlow.lagrangianQuadraticPotential_apply`,
  `CurvatureFlow.contDiff_lagrangianQuadraticPotential`,
  `CurvatureFlow.deriv_time_lagrangianQuadraticPotential`,
  `CurvatureFlow.gradient_lagrangianQuadraticPotential_zero`,
  `CurvatureFlow.spatialHessianMatrix_lagrangianQuadraticPotential`,
  `CurvatureFlow.hessianMatrix_lagrangianQuadraticPotential`.
- **Ancient potential flow & witnesses**: `CurvatureFlow.IsAncientLagrangianPotentialFlow`,
  `CurvatureFlow.isAncientLagrangianPotentialFlow_def`,
  `CurvatureFlow.isAncientLagrangianPotentialFlow_iff`,
  `CurvatureFlow.isAncientLagrangianPotentialFlow_lagrangianQuadraticPotential`,
  `CurvatureFlow.IsAncientLagrangianPotentialFlow.isParabolicViscositySolutionOn`,
  `CurvatureFlow.isAncientLagrangianPotentialFlow_fin2_witness`,
  `CurvatureFlow.not_isAncientLagrangianPotentialFlow_stationary_norm_sq_fin2`.

## References

* Arunima Bhattacharya, Micah Warren, Daniel Weser, *A Liouville type theorem for ancient
  Lagrangian mean curvature flows*, arXiv:2407.12733 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace CurvatureFlow

open Filter Function Matrix MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff Matrix.Norms.Elementwise RealInnerProductSpace

/-! ### Quadratic translating potentials and ancient potential Lagrangian mean curvature flow -/

section QuadraticPotentialAndFlow

variable {n : ℕ}

/-- Canonical quadratic translating potential on $\mathbb{R} \times \mathbb{R}^n$:
$P_{A, b, c, \Theta_0}(t, x) = c + \langle b, x \rangle + \frac{1}{2}\langle A x, x \rangle
+ (\Theta(A) - \Theta_0) t$. -/
def lagrangianQuadraticPotential (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x + (lagrangianHessianAngle A - Θ₀) * t

/-- Definitional unfolding of `CurvatureFlow.lagrangianQuadraticPotential`. -/
theorem lagrangianQuadraticPotential_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianQuadraticPotential A b c Θ₀ t x =
      c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x +
        (lagrangianHessianAngle A - Θ₀) * t := by
  rw [lagrangianQuadraticPotential]

/-- Explicit coordinate-sum evaluation of `lagrangianQuadraticPotential`. -/
@[simp, grind =]
theorem lagrangianQuadraticPotential_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangianQuadraticPotential A b c Θ₀ t x =
      c + ⟪b, x⟫ + (2⁻¹ : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) +
        (lagrangianHessianAngle A - Θ₀) * t := by
  rw [lagrangianQuadraticPotential_def, TauCeti.PDE.quadForm_eq]

private lemma contDiff_euc_coord (i : Fin n) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_sum_euc {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x)
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [← Finset.sum_insert ha] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      change ∑ i ∈ insert a s, f i y = f a y + ∑ i ∈ s, f i y
      exact Finset.sum_insert ha)

private lemma hasFDerivAt_quadForm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (TauCeti.PDE.quadForm A)
      (∑ i : Fin n, ∑ j : Fin n, (2 * A i j * x j) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  rw [funext (TauCeti.PDE.quadForm_eq A)]
  have hraw : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * y i * y j)
      (∑ i : Fin n, ∑ j : Fin n,
        ((A i j •
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).smulRight (x j) +
          (A i j * x i) •
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) x :=
    hasFDerivAt_sum_euc Finset.univ fun i _ ↦ hasFDerivAt_sum_euc Finset.univ fun j _ ↦ by
      have hi :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := x)
      have hj :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := x)
      exact ((hi.const_mul (A i j)).mul hj).congr_fderiv (by
        ext v
        simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
          EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
        ring)
  refine hraw.congr_fderiv ?_
  ext v
  simp only [sum_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, A i j * x i * v j) =
      ∑ i : Fin n, ∑ j : Fin n, A i j * v i * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show A j i = A i j from congrFun (congrFun hA.eq i) j]; ring
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, (A i j * v i * x j + A i j * x i * v j)) =
      (∑ i : Fin n, ∑ j : Fin n, A i j * v i * x j) +
        ∑ i : Fin n, ∑ j : Fin n, A i j * x i * v j := by
    simp only [← Finset.sum_add_distrib]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `Function.uncurry (lagrangianQuadraticPotential A b c Θ₀)` is globally $C^\infty$ on
$\mathbb{R} \times \mathbb{R}^n$. -/
theorem contDiff_lagrangianQuadraticPotential (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (lagrangianQuadraticPotential A b c Θ₀)) := by
  rw [show Function.uncurry (lagrangianQuadraticPotential A b c Θ₀) =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        c + (∑ i : Fin n, b i * p.2 i) +
          (2⁻¹ : ℝ) * (∑ i : Fin n, ∑ j : Fin n, A i j * p.2 i * p.2 j) +
          (lagrangianHessianAngle A - Θ₀) * p.1 by
    ext ⟨t, x⟩
    simp [Function.uncurry, lagrangianQuadraticPotential_apply, PiLp.inner_apply, mul_comm]]
  have hlin :
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, b i * p.2 i) :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_euc_coord i).comp contDiff_snd)
  have hquad : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, ∑ j : Fin n, A i j * p.2 i * p.2 j) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_const.mul ((contDiff_euc_coord i).comp contDiff_snd)).mul
        ((contDiff_euc_coord j).comp contDiff_snd)
  exact ((contDiff_const.add hlin).add (contDiff_const.mul hquad)).add
    (contDiff_const.mul contDiff_fst)

/-- Time derivative of `lagrangianQuadraticPotential A b c Θ₀` at any `(t, x)`. -/
theorem deriv_time_lagrangianQuadraticPotential (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ lagrangianQuadraticPotential A b c Θ₀ s x) t =
      lagrangianHessianAngle A - Θ₀ := by
  have hd : HasDerivAt (fun s ↦ lagrangianQuadraticPotential A b c Θ₀ s x)
      (lagrangianHessianAngle A - Θ₀) t := by
    have h1 := ((hasDerivAt_id' t).const_mul (lagrangianHessianAngle A - Θ₀)).const_add
      (c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x)
    rw [mul_one] at h1
    exact HasDerivAt.congr_of_eventuallyEq h1
      (Filter.Eventually.of_forall fun s ↦ lagrangianQuadraticPotential_def A b c Θ₀ s x)
  exact hd.deriv

private lemma hasFDerivAt_lagrangianQuadraticPotential_space {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lagrangianQuadraticPotential A b c Θ₀ t)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b) +
        ∑ i : Fin n, ∑ j : Fin n, (A i j * x j) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x := by
  have hb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪b, y⟫)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b).hasFDerivAt
  have h1 := (hasFDerivAt_const (𝕜 := ℝ) c x).add hb
  have h2 := (hasFDerivAt_quadForm hA x).const_mul (2⁻¹ : ℝ)
  have h3 :=
    (h1.add h2).add (hasFDerivAt_const (𝕜 := ℝ) ((lagrangianHessianAngle A - Θ₀) * t) x)
  refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · exact (lagrangianQuadraticPotential_def A b c Θ₀ t y).symm
  · ext v
    simp only [add_apply, sum_apply, smul_apply, zero_add, add_zero, smul_eq_mul,
      Finset.mul_sum, EuclideanSpace.proj, PiLp.proj_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spatial gradient of `lagrangianQuadraticPotential A b c Θ₀ t` at the origin equals `b`
whenever `A` is symmetric. -/
@[simp, grind =]
theorem gradient_lagrangianQuadraticPotential_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ t : ℝ) :
    gradient (lagrangianQuadraticPotential A b c Θ₀ t) 0 = b := by
  have hf := (hasFDerivAt_lagrangianQuadraticPotential_space hA b c Θ₀ t 0).fderiv
  simp only [PiLp.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, add_zero] at hf
  rw [gradient, hf, LinearIsometryEquiv.symm_apply_apply]

/-- Coordinate spatial Hessian of `lagrangianQuadraticPotential A b c Θ₀` equals `A` everywhere
whenever `A` is symmetric. -/
@[simp, grind =]
theorem spatialHessianMatrix_lagrangianQuadraticPotential {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.spatialHessianMatrix (lagrangianQuadraticPotential A b c Θ₀) t x = A := by
  ext a d
  rw [TauCeti.PDE.spatialHessianMatrix_apply]
  let L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) b
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ∑ i : Fin n, ∑ j : Fin n,
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (A i j • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
  have hf_eq : fderiv ℝ (lagrangianQuadraticPotential A b c Θ₀ t) = fun y ↦ L₀ + L y := by
    ext y v
    rw [(hasFDerivAt_lagrangianQuadraticPotential_space hA b c Θ₀ t y).fderiv]
    simp only [L₀, L, add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hf_eq]
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ L₀ + L y) L x := by
    have hraw := (hasFDerivAt_const (𝕜 := ℝ) L₀ x).add L.hasFDerivAt
    rw [zero_add] at hraw
    exact hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [h2.fderiv]
  simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single a]
    · simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, one_mul, mul_one]
      exact (congrFun (congrFun hA.eq d) a).symm
    · intro j _ hja; simp [EuclideanSpace.single, hja]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro i _ hid; exact Finset.sum_eq_zero fun j _ ↦ by simp [EuclideanSpace.single, hid]
  · intro hd; exact absurd (Finset.mem_univ d) hd

/-- Slice `hessianMatrix` of `lagrangianQuadraticPotential A b c Θ₀ t` equals `A` everywhere
whenever `A` is symmetric. -/
@[simp, grind =]
theorem hessianMatrix_lagrangianQuadraticPotential {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.hessianMatrix (lagrangianQuadraticPotential A b c Θ₀ t) x = A := by
  ext i j
  rw [TauCeti.PDE.hessianMatrix_apply,
    ← TauCeti.PDE.spatialHessianMatrix_apply (lagrangianQuadraticPotential A b c Θ₀) t x i j,
    spatialHessianMatrix_lagrangianQuadraticPotential hA]

/-- Classical smooth ancient solution predicate on $(-\infty, T_0] \times \mathbb{R}^n$ for the
potential Lagrangian mean curvature flow
$\partial_t u(t, x) = \Theta(D^2_x u(t, x)) - \Theta_0$. -/
def IsAncientLagrangianPotentialFlow (Θ₀ T₀ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
    ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) ∧
  ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
    deriv (fun s ↦ u s x) t =
      lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀

/-- Definitional unfolding of `CurvatureFlow.IsAncientLagrangianPotentialFlow`. -/
theorem isAncientLagrangianPotentialFlow_def (Θ₀ T₀ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAncientLagrangianPotentialFlow Θ₀ T₀ u =
      ((∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        deriv (fun s ↦ u s x) t =
          lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀) := by
  rw [IsAncientLagrangianPotentialFlow]

/-- Characterization of `IsAncientLagrangianPotentialFlow` in terms of joint $C^\infty$
smoothness and the pointwise potential flow equation on $(-\infty, T_0] \times \mathbb{R}^n$. -/
@[grind =]
theorem isAncientLagrangianPotentialFlow_iff {Θ₀ T₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsAncientLagrangianPotentialFlow Θ₀ T₀ u ↔
      (∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        deriv (fun s ↦ u s x) t =
          lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀ := by
  rw [isAncientLagrangianPotentialFlow_def]

/-- Every symmetric quadratic translating potential `lagrangianQuadraticPotential A b c Θ₀`
solves `IsAncientLagrangianPotentialFlow Θ₀ T₀`. -/
theorem isAncientLagrangianPotentialFlow_lagrangianQuadraticPotential
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ (Fin n))
    (c Θ₀ T₀ : ℝ) :
    IsAncientLagrangianPotentialFlow Θ₀ T₀ (lagrangianQuadraticPotential A b c Θ₀) := by
  rw [isAncientLagrangianPotentialFlow_iff]
  refine ⟨fun t _ x ↦ (contDiff_lagrangianQuadraticPotential A b c Θ₀).contDiffAt,
    fun t _ x ↦ ?_⟩
  rw [deriv_time_lagrangianQuadraticPotential,
    spatialHessianMatrix_lagrangianQuadraticPotential hA]

/-- Every classical ancient solution `IsAncientLagrangianPotentialFlow Θ₀ T₀ u` is a parabolic
viscosity solution on the open ancient slab $(-\infty, T_0) \times \mathbb{R}^n$. -/
theorem IsAncientLagrangianPotentialFlow.isParabolicViscositySolutionOn
    {Θ₀ T₀ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u) :
    TauCeti.PDE.IsParabolicViscositySolutionOn (Set.Iio T₀) Set.univ
      (fun _ _ _ _ M ↦ lagrangianHessianAngle M - Θ₀) u := by
  obtain ⟨hu_sm, hu_pde⟩ := isAncientLagrangianPotentialFlow_iff.mp hu
  have hu_t : ∀ t₀ ∈ Set.Iio T₀, ∀ x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ (fun s ↦ u s x₀) t₀ := fun t₀ ht₀ x₀ _ ↦
    ((hu_sm t₀ ht₀.le x₀).comp t₀ (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
      (by simp)
  have hu_x : ∀ t₀ ∈ Set.Iio T₀, ∀ x₀ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
      ContDiffAt ℝ 2 (u t₀) x₀ := fun t₀ ht₀ x₀ _ ↦
    ((hu_sm t₀ ht₀.le x₀).comp x₀ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  exact (TauCeti.PDE.isParabolicViscositySolutionOn_iff_classical isOpen_Iio isOpen_univ
    (isDegenerateEllipticOn_lagrangianHessianAngle_sub _ Θ₀) hu_t hu_x).mpr
    fun t₀ ht₀ x₀ _ ↦ hu_pde t₀ ht₀.le x₀

end QuadraticPotentialAndFlow

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Fin2Witnesses

/-- **Positive witness on `Fin 2`** for `IsAncientLagrangianPotentialFlow`: the anisotropic
positive-definite quadratic potential with Hessian $\mathrm{diag}(1, 2)$ solves
`IsAncientLagrangianPotentialFlow 0 0`, has strictly positive-definite bounded spatial Hessian,
and moves with strictly positive speed $\frac{\pi}{4} + \arctan 2 > 0$. -/
theorem isAncientLagrangianPotentialFlow_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let u := lagrangianQuadraticPotential A 0 0 0
    IsAncientLagrangianPotentialFlow 0 0 u ∧
      (∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
        (TauCeti.PDE.spatialHessianMatrix u t x).PosDef) ∧
      deriv (fun s ↦ u s 0) 0 = Real.pi / 4 + Real.arctan 2 ∧
      0 < deriv (fun s ↦ u s 0) 0 := by
  intro A u
  have hA_symm : A.IsSymm := Matrix.isSymm_diagonal _
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hdt : deriv (fun s ↦ u s 0) 0 = Real.pi / 4 + Real.arctan 2 := by
    rw [deriv_time_lagrangianQuadraticPotential, sub_zero]
    dsimp only [A]; rw [lagrangianHessianAngle_diagonal, Fin.sum_univ_two]; simp [Real.arctan_one]
  refine ⟨isAncientLagrangianPotentialFlow_lagrangianQuadraticPotential hA_symm 0 0 0 0,
    fun t _ x ↦ by rw [spatialHessianMatrix_lagrangianQuadraticPotential hA_symm]; exact hA_pd,
    hdt, ?_⟩
  rw [hdt]; linarith [Real.pi_pos, Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- **Negative witness on `Fin 2`** for `IsAncientLagrangianPotentialFlow`: the stationary convex
paraboloid $(t, x) \mapsto \frac{1}{2}\lVert x \rVert^2 = P_{I_2, 0, 0, \pi / 2}(t, x)$ is smooth
and convex with bounded Hessian $I_2$, yet fails `IsAncientLagrangianPotentialFlow 0 0` because
its time derivative vanishes whereas $\Theta(I_2) = \frac{\pi}{2} \neq 0$. -/
theorem not_isAncientLagrangianPotentialFlow_stationary_norm_sq_fin2 :
    ¬ IsAncientLagrangianPotentialFlow 0 0
      (lagrangianQuadraticPotential (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (Real.pi / 2)) := by
  intro hflow
  have hpde := (isAncientLagrangianPotentialFlow_iff.mp hflow).2 0 le_rfl 0
  rw [deriv_time_lagrangianQuadraticPotential,
    spatialHessianMatrix_lagrangianQuadraticPotential Matrix.isSymm_one,
    lagrangianHessianAngle_one, Fintype.card_fin] at hpde
  push_cast at hpde; linarith [Real.pi_pos]

end Fin2Witnesses

end CurvatureFlow
end
