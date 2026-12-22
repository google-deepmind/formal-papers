module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeightedSobolev
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.LaplacianLeibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Linear
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Matrix
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Real
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# Divergence-Form Coupled Parabolic–ODE Systems, Compatibility, and Maximal Horizons

Foundational predicates and theorems under standard Lean axioms for coupled nonlocal
divergence-form parabolic–ODE
Cauchy problems $\partial_t u = \mathrm{div}_v(A(y(t), v) \nabla_v u)$, $\dot{y} = B(u, y)$ on
$\mathbb{R}^d \times U$ ($U \subseteq \mathbb{R}^m$): Euclidean coordinate-sum divergence (reusing
`TauCeti.PDE.pointwiseDiv`), admissible and $\mathrm{O}(d)$-equivariant systems, spacetime test
functions, weak and classical interior $C^{1,2}$ solutions with compatibility, regular coupled
trajectories, precompactness and tempered moment weights, and the maximal existence horizon and
glued trajectory.

## Main declarations

- `TauCeti.PDE.pointwiseDiv_eq_sum`, `TauCeti.PDE.pointwiseDiv_congr_of_eventuallyEq`: Euclidean
  coordinate-sum and local-congruence lemmas for `TauCeti.PDE.pointwiseDiv`.
- `TauCeti.PDE.IsUniformlyEllipticDiffusion`, `TauCeti.PDE.IsLocallyLipschitzODEField`,
  `TauCeti.PDE.IsAdmissibleParabolicODESystem`, `TauCeti.PDE.IsRotationallySymmetricParabolicODE`,
  `TauCeti.PDE.IsAdmissibleParabolicODEInitialData`,
  `TauCeti.PDE.IsUniformlyEllipticDiffusion.norm_toEuclideanLin_le`,
  `TauCeti.PDE.IsUniformlyEllipticDiffusion.norm_toEuclideanLin_le_japaneseBracket`: system
  admissibility, operator bounds, rotational symmetry, and initial data.
- `TauCeti.PDE.IsSpacetimeTestFunctionOn`, `TauCeti.PDE.exists_nonzero_isSpacetimeTestFunctionOn`,
  `TauCeti.PDE.not_isSpacetimeTestFunctionOn_const_one`: spacetime test functions and witnesses.
- `TauCeti.PDE.IsWeakParabolicDivSolutionOn`, `TauCeti.PDE.IsClassicalParabolicDivSolutionOn`,
  `TauCeti.PDE.IsClassicalParabolicDivSolutionOn.isWeakParabolicDivSolutionOn`: weak and classical
  solutions, restriction, congruence, and classical-to-weak compatibility.
- `TauCeti.PDE.IsRegularParabolicODESolutionOn`,
  `TauCeti.PDE.HasPrecompactParabolicODETrajectoryOn`, `TauCeti.PDE.IsTemperedMomentWeightOn`:
  regular trajectories, ODE continuity, restriction, congruence, precompactness, tempered weights.
- `TauCeti.PDE.regularExistenceHorizons`, `TauCeti.PDE.maximalExistenceHorizon`,
  `TauCeti.PDE.HasCoveringRegularSolutionAt`, `TauCeti.PDE.maximalParabolicSolution`,
  `TauCeti.PDE.maximalODESolution`: proved under standard Lean axioms, maximal horizon and glued
  maximal trajectory.
-/

@[expose] public section

namespace TauCeti.PDE

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

/-! ### Classical Euclidean divergence helpers -/

section ClassicalDivergence

variable {d : ℕ} {F F₁ F₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {v : EuclideanSpace ℝ (Fin d)}

/-- Coordinate-sum formula for `pointwiseDiv` at any point of Fréchet differentiability:
$\mathrm{div}_v F(v) = \sum_{i} \partial_{v^i} F_i(v)$. -/
theorem pointwiseDiv_eq_sum (hF : DifferentiableAt ℝ F v) :
    pointwiseDiv F v = ∑ i : Fin d, fderiv ℝ (fun w ↦ F w i) v (EuclideanSpace.single i 1) := by
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : HasFDerivAt (fun w ↦ F w i) ((EuclideanSpace.proj i).comp (fderiv ℝ F v)) v := by
    simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp v hF.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one,
    one_mul]
  rfl

/-- Local congruence for `pointwiseDiv`: vector fields that agree on a neighborhood of $v$ have the
same pointwise divergence at $v$. -/
lemma pointwiseDiv_congr_of_eventuallyEq (h : F₁ =ᶠ[𝓝 v] F₂) :
    pointwiseDiv F₁ v = pointwiseDiv F₂ v := by
  rw [pointwiseDiv_apply, pointwiseDiv_apply, h.fderiv_eq]

end ClassicalDivergence

/-! ### Admissible coupled parabolic–ODE systems and initial data -/

section AdmissibleCoupledSystem

variable {d m : ℕ} {U K : Set (EuclideanSpace ℝ (Fin m))}
  {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ} {y y₀ : EuclideanSpace ℝ (Fin m)}

/-- Uniform ellipticity and smooth bounded-derivative predicate on compact subsets of $U$ for a
parameter-dependent diffusion matrix family $A : \mathbb{R}^m \times \mathbb{R}^d \to
\mathrm{M}_d(\mathbb{R})$. -/
def IsUniformlyEllipticDiffusion (U : Set (EuclideanSpace ℝ (Fin m)))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    Prop :=
  (∀ y ∈ U, ∀ v, (A y v).IsSymm) ∧
  (∀ i j, ContDiffOn ℝ ∞
    (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)
    (U ×ˢ Set.univ)) ∧
  (∀ K ⊆ U, IsCompact K →
    ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧ ∀ y ∈ K, ∀ v ξ,
      lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A y v).toEuclideanLin ξ) ∧
      inner ℝ ξ ((A y v).toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2) ∧
  (∀ K ⊆ U, IsCompact K → ∃ C_A ≥ 0, ∀ i j, ∀ y ∈ K, ∀ v,
    ‖fderiv ℝ (fun w ↦ A y w i j) v‖ ≤ C_A ∧
    ‖fderiv ℝ (fun z ↦ A z v i j) y‖ ≤ C_A ∧
    ‖iteratedFDeriv ℝ 2 (fun w ↦ A y w i j) v‖ ≤ C_A)

/-- Unfolding characterization of `IsUniformlyEllipticDiffusion`. -/
@[grind =]
lemma isUniformlyEllipticDiffusion_iff : IsUniformlyEllipticDiffusion U A ↔
    (∀ y ∈ U, ∀ v, (A y v).IsSymm) ∧
    (∀ i j, ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)
      (U ×ˢ Set.univ)) ∧
    (∀ K ⊆ U, IsCompact K →
      ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧ ∀ y ∈ K, ∀ v ξ,
        lam * ‖ξ‖ ^ 2 ≤ inner ℝ ξ ((A y v).toEuclideanLin ξ) ∧
        inner ℝ ξ ((A y v).toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2) ∧
    (∀ K ⊆ U, IsCompact K → ∃ C_A ≥ 0, ∀ i j, ∀ y ∈ K, ∀ v,
      ‖fderiv ℝ (fun w ↦ A y w i j) v‖ ≤ C_A ∧
      ‖fderiv ℝ (fun z ↦ A z v i j) y‖ ≤ C_A ∧
      ‖iteratedFDeriv ℝ 2 (fun w ↦ A y w i j) v‖ ≤ C_A) := Iff.rfl

/-- Every diffusion matrix $A(y, v)$ of a uniformly elliptic family is symmetric for $y \in U$. -/
lemma IsUniformlyEllipticDiffusion.isSymm (hA : IsUniformlyEllipticDiffusion U A)
    (hy : y ∈ U) (v : EuclideanSpace ℝ (Fin d)) : (A y v).IsSymm := hA.1 y hy v

private lemma inner_toEuclideanLin_symm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (M.toEuclideanLin y) = inner ℝ (M.toEuclideanLin x) y := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show M j i = M i j from congrFun (congrFun hM i) j]; ring

private lemma norm_toEuclideanLin_le_of_isSymm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hquad : ∀ ξ : EuclideanSpace ℝ (Fin d),
      0 ≤ inner ℝ ξ (M.toEuclideanLin ξ) ∧
        inner ℝ ξ (M.toEuclideanLin ξ) ≤ Lam * ‖ξ‖ ^ 2)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖M.toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖ := by
  set y := M.toEuclideanLin ξ
  have hdisc := discrim_le_zero (a := inner ℝ y (M.toEuclideanLin y))
    (b := 2 * inner ℝ ξ (M.toEuclideanLin y))
    (c := inner ℝ ξ (M.toEuclideanLin ξ)) fun t ↦ by
      have h0 := (hquad (ξ + t • y)).1
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (M.toEuclideanLin ξ) y, ← inner_toEuclideanLin_symm hM] at h0
      linarith
  rw [discrim] at hdisc
  have hcs : (‖y‖ ^ 2) ^ 2 ≤
      inner ℝ ξ (M.toEuclideanLin ξ) * inner ℝ y (M.toEuclideanLin y) := by
    rw [← real_inner_self_eq_norm_sq, ← inner_toEuclideanLin_symm hM]; linarith
  have hprod : inner ℝ ξ (M.toEuclideanLin ξ) * inner ℝ y (M.toEuclideanLin y) ≤
      (Lam * ‖ξ‖ ^ 2) * (Lam * ‖y‖ ^ 2) :=
    mul_le_mul (hquad ξ).2 (hquad y).2 (hquad y).1 (mul_nonneg hLam (sq_nonneg ‖ξ‖))
  have hsq : ‖y‖ ^ 2 ≤ (Lam * ‖ξ‖) ^ 2 := by
    by_cases hy0 : ‖y‖ = 0
    · rw [hy0]; simp [sq_nonneg]
    · exact le_of_mul_le_mul_right (by nlinarith) (sq_pos_of_ne_zero hy0)
  nlinarith [norm_nonneg y, mul_nonneg hLam (norm_nonneg ξ)]

/-- Symmetric uniform ellipticity on a compact set $K \subseteq U$ implies a uniform operator-norm
bound $\|A(y, v) \xi\| \le \Lambda \|\xi\|$ over $K \times \mathbb{R}^d$. -/
theorem IsUniformlyEllipticDiffusion.norm_toEuclideanLin_le
    (hA : IsUniformlyEllipticDiffusion U A) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ Lam > 0, ∀ y ∈ K, ∀ v ξ, ‖(A y v).toEuclideanLin ξ‖ ≤ Lam * ‖ξ‖ := by
  obtain ⟨lam, Lam, hlam, hle, hbound⟩ := hA.2.2.1 K hKU hK
  exact ⟨Lam, lt_of_lt_of_le hlam hle, fun y hy v ξ ↦
    norm_toEuclideanLin_le_of_isSymm (hA.isSymm (hKU hy) v) (lt_of_lt_of_le hlam hle).le
      (fun ζ ↦ ⟨le_trans (mul_nonneg hlam.le (sq_nonneg ‖ζ‖)) (hbound y hy v ζ).1,
        (hbound y hy v ζ).2⟩) ξ⟩

/-- Operator-norm bound against the Japanese bracket: $\|A(y, v) \xi\| \le \Lambda \langle v
\rangle \|\xi\|$ uniformly over compact subsets $K \subseteq U$. -/
theorem IsUniformlyEllipticDiffusion.norm_toEuclideanLin_le_japaneseBracket
    (hA : IsUniformlyEllipticDiffusion U A) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ Lam > 0, ∀ y ∈ K, ∀ v ξ,
      ‖(A y v).toEuclideanLin ξ‖ ≤ Lam * japaneseBracket v * ‖ξ‖ := by
  obtain ⟨Lam, hLam, hbound⟩ := hA.norm_toEuclideanLin_le hKU hK
  exact ⟨Lam, hLam, fun y hy v ξ ↦ (hbound y hy v ξ).trans <|
    mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hLam.le (one_le_japaneseBracket v)) (norm_nonneg ξ)⟩

/-- Local Lipschitzness and almost-everywhere invariance on $\mathcal{L}_1(\mathbb{R}^d) \times U$
for the nonlocal ODE vector field $B$. -/
def IsLocallyLipschitzODEField (U : Set (EuclideanSpace ℝ (Fin m)))
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ y ∈ U, ∀ u₁ u₂, u₁ =ᵐ[volume] u₂ → B u₁ y = B u₂ y) ∧
  ∀ K ⊆ U, IsCompact K → ∀ M ≥ 0, ∃ L ≥ 0, ∀ u₁ u₂,
    MemWeightedSpaceL 1 u₁ → MemWeightedSpaceL 1 u₂ →
    weightedSpaceLNorm 1 u₁ ≤ M → weightedSpaceLNorm 1 u₂ ≤ M →
    ∀ y₁ ∈ K, ∀ y₂ ∈ K,
      ‖B u₁ y₁ - B u₂ y₂‖ ≤
        L * (weightedSpaceLNorm 1 (u₁ - u₂) + ‖y₁ - y₂‖)

/-- Unfolding characterization of `IsLocallyLipschitzODEField`. -/
@[grind =]
lemma isLocallyLipschitzODEField_iff : IsLocallyLipschitzODEField U B ↔
    (∀ y ∈ U, ∀ u₁ u₂, u₁ =ᵐ[volume] u₂ → B u₁ y = B u₂ y) ∧
    ∀ K ⊆ U, IsCompact K → ∀ M ≥ 0, ∃ L ≥ 0, ∀ u₁ u₂,
      MemWeightedSpaceL 1 u₁ → MemWeightedSpaceL 1 u₂ →
      weightedSpaceLNorm 1 u₁ ≤ M → weightedSpaceLNorm 1 u₂ ≤ M →
      ∀ y₁ ∈ K, ∀ y₂ ∈ K,
        ‖B u₁ y₁ - B u₂ y₂‖ ≤
          L * (weightedSpaceLNorm 1 (u₁ - u₂) + ‖y₁ - y₂‖) := Iff.rfl

/-- Almost-everywhere invariance of a locally Lipschitz ODE field $B(u, y)$ in its density
argument $u$ for $y \in U$. -/
lemma IsLocallyLipschitzODEField.congr_ae (hB : IsLocallyLipschitzODEField U B)
    (hy : y ∈ U) (heq : u₁ =ᵐ[volume] u₂) : B u₁ y = B u₂ y := hB.1 y hy u₁ u₂ heq

/-- Admissibility predicate for a coupled nonlocal parabolic–ODE system $(U, A, B)$: $U$ is open
and nonempty, $A$ is uniformly elliptic with bounded derivatives on compact subsets of $U$, and $B$
is locally Lipschitz on $\mathcal{L}_1(\mathbb{R}^d) \times U$. -/
def IsAdmissibleParabolicODESystem (U : Set (EuclideanSpace ℝ (Fin m)))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ IsUniformlyEllipticDiffusion U A ∧ IsLocallyLipschitzODEField U B

/-- Unfolding characterization of `IsAdmissibleParabolicODESystem`. -/
@[grind =]
lemma isAdmissibleParabolicODESystem_iff : IsAdmissibleParabolicODESystem U A B ↔
    IsOpen U ∧ U.Nonempty ∧ IsUniformlyEllipticDiffusion U A ∧
      IsLocallyLipschitzODEField U B := Iff.rfl

/-- Orthogonal $\mathrm{O}(d)$ equivariance predicate for a coupled parabolic–ODE system
$(U, A, B)$. -/
def IsRotationallySymmetricParabolicODE (U : Set (EuclideanSpace ℝ (Fin m)))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ y ∈ U, ∀ (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (v ξ η : EuclideanSpace ℝ (Fin d)),
      inner ℝ (R ξ) ((A y (R v)).toEuclideanLin (R η)) =
        inner ℝ ξ ((A y v).toEuclideanLin η)) ∧
  (∀ (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → ℝ),
      MemWeightedSpaceL 1 u → ∀ y ∈ U, B (u ∘ R) y = B u y)

/-- Unfolding characterization of `IsRotationallySymmetricParabolicODE`. -/
@[grind =]
lemma isRotationallySymmetricParabolicODE_iff : IsRotationallySymmetricParabolicODE U A B ↔
    (∀ y ∈ U, ∀ (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
        (v ξ η : EuclideanSpace ℝ (Fin d)),
        inner ℝ (R ξ) ((A y (R v)).toEuclideanLin (R η)) =
          inner ℝ ξ ((A y v).toEuclideanLin η)) ∧
    (∀ (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        MemWeightedSpaceL 1 u → ∀ y ∈ U, B (u ∘ R) y = B u y) := Iff.rfl

/-- Admissible Cauchy initial data $(u_0, y_0) \in X_d \times U$ with $u_0 \ge 0$ almost
everywhere on $\mathbb{R}^d$. -/
def IsAdmissibleParabolicODEInitialData (U : Set (EuclideanSpace ℝ (Fin m)))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) : Prop :=
  MemParabolicInitialSpace u₀ ∧ (∀ᵐ v ∂volume, 0 ≤ u₀ v) ∧ y₀ ∈ U

/-- Unfolding characterization of `IsAdmissibleParabolicODEInitialData`. -/
@[grind =]
lemma isAdmissibleParabolicODEInitialData_iff : IsAdmissibleParabolicODEInitialData U u₀ y₀ ↔
    MemParabolicInitialSpace u₀ ∧ (∀ᵐ v ∂volume, 0 ≤ u₀ v) ∧ y₀ ∈ U := Iff.rfl

end AdmissibleCoupledSystem

/-! ### Spacetime test functions, weak and classical solutions, and compatibility -/

section WeakAndClassicalSolutions

variable {d : ℕ} {T T₁ T₂ : ℝ} {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  {A A₁ A₂ : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {u u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Smooth compactly supported spacetime test function on $(0, T) \times \mathbb{R}^d$. -/
def IsSpacetimeTestFunctionOn (T : ℝ) (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Set.univ

/-- Unfolding characterization of `IsSpacetimeTestFunctionOn`. -/
@[grind =]
lemma isSpacetimeTestFunctionOn_iff : IsSpacetimeTestFunctionOn T ψ ↔
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Set.univ := Iff.rfl

/-- Every spacetime test function on $(0, T) \times \mathbb{R}^d$ ($T > 0$) has topological support
contained in a compact cylinder $[t_1, t_2] \times \overline{B(0, R)}$ with $0 < t_1 \le t_2 < T$
and $R \ge 0$. -/
theorem IsSpacetimeTestFunctionOn.exists_compact_cylinder (hT : 0 < T)
    (hψ : IsSpacetimeTestFunctionOn T ψ) :
    ∃ t₁ t₂ R : ℝ, 0 < t₁ ∧ t₁ ≤ t₂ ∧ t₂ < T ∧ 0 ≤ R ∧
      tsupport ψ ⊆ Set.Icc t₁ t₂ ×ˢ Metric.closedBall 0 R := by
  by_cases hne : (tsupport ψ).Nonempty
  · have hK₁ : IsCompact (Prod.fst '' tsupport ψ) := hψ.2.1.image continuous_fst
    have hK₂ : IsCompact (Prod.snd '' tsupport ψ) := hψ.2.1.image continuous_snd
    obtain ⟨t₁, ⟨p₁, hp₁, rfl⟩, ht₁_min⟩ :=
      hK₁.exists_isMinOn (hne.image Prod.fst) continuousOn_id
    obtain ⟨t₂, ⟨p₂, hp₂, rfl⟩, ht₂_max⟩ :=
      hK₁.exists_isMaxOn (hne.image Prod.fst) continuousOn_id
    obtain ⟨R₀, hR₀⟩ := hK₂.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    exact ⟨p₁.1, p₂.1, max R₀ 0, (hψ.2.2 hp₁).1.1, ht₁_min ⟨p₂, hp₂, rfl⟩,
      (hψ.2.2 hp₂).1.2, le_max_right _ _, fun p hp ↦
        ⟨⟨ht₁_min ⟨p, hp, rfl⟩, ht₂_max ⟨p, hp, rfl⟩⟩,
          Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ ⟨p, hp, rfl⟩)⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨T / 3, T / 2, 0, by linarith, by linarith, by linarith, le_rfl, by rw [hne]; simp⟩

/-- A spacetime test function on $(0, T) \times \mathbb{R}^d$ vanishes at every time
$t \notin (0, T)$. -/
lemma IsSpacetimeTestFunctionOn.eq_zero_of_notMem_Ioo (hψ : IsSpacetimeTestFunctionOn T ψ)
    {t : ℝ} (ht : t ∉ Set.Ioo 0 T) (v : EuclideanSpace ℝ (Fin d)) : ψ (t, v) = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hψ.2.2 hmem).1

private lemma eventuallyEq_zero_of_notMem_tsupport {α : Type*} [TopologicalSpace α] {x : α}
    {g : α → ℝ × EuclideanSpace ℝ (Fin d)} (hg : Continuous g)
    (hnot : g x ∉ tsupport ψ) : (fun s ↦ ψ (g s)) =ᶠ[𝓝 x] 0 :=
  Filter.mem_of_superset
    (hg.continuousAt.preimage_mem_nhds ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot))
    fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs

private lemma eventuallyEq_zero_time {t : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hnot : (t, v) ∉ tsupport ψ) : (fun s ↦ ψ (s, v)) =ᶠ[𝓝 t] 0 :=
  eventuallyEq_zero_of_notMem_tsupport (continuous_id.prodMk continuous_const) hnot

private lemma eventuallyEq_zero_space {t : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hnot : (t, v) ∉ tsupport ψ) : (fun w ↦ ψ (t, w)) =ᶠ[𝓝 v] 0 :=
  eventuallyEq_zero_of_notMem_tsupport (continuous_const.prodMk continuous_id) hnot

private lemma gradient_eq_zero_of_eventuallyEq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (h : f =ᶠ[𝓝 v] 0) : gradient f v = 0 := by
  simpa using ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq h).hasGradientAt.gradient

/-- The time derivative of a spacetime test function on $(0, T) \times \mathbb{R}^d$ vanishes at
every $t \notin (0, T)$. -/
lemma IsSpacetimeTestFunctionOn.deriv_time_eq_zero_of_notMem_Ioo
    (hψ : IsSpacetimeTestFunctionOn T ψ) {t : ℝ} (ht : t ∉ Set.Ioo 0 T)
    (v : EuclideanSpace ℝ (Fin d)) : deriv (fun s ↦ ψ (s, v)) t = 0 := by
  rw [(eventuallyEq_zero_time fun hmem ↦ ht (hψ.2.2 hmem).1).deriv_eq]; simp

/-- The spatial gradient of a spacetime test function on $(0, T) \times \mathbb{R}^d$ vanishes at
every $t \notin (0, T)$. -/
lemma IsSpacetimeTestFunctionOn.gradient_space_eq_zero_of_notMem_Ioo
    (hψ : IsSpacetimeTestFunctionOn T ψ) {t : ℝ} (ht : t ∉ Set.Ioo 0 T)
    (v : EuclideanSpace ℝ (Fin d)) : gradient (fun w ↦ ψ (t, w)) v = 0 :=
  gradient_eq_zero_of_eventuallyEq_zero (eventuallyEq_zero_space fun hmem ↦ ht (hψ.2.2 hmem).1)

/-- Monotonicity of spacetime test functions in the horizon: any test function on
$(0, T_1) \times \mathbb{R}^d$ is also a test function on $(0, T_2) \times \mathbb{R}^d$ when
$T_1 \le T_2$. -/
lemma IsSpacetimeTestFunctionOn.mono (hT : T₁ ≤ T₂)
    (hψ : IsSpacetimeTestFunctionOn T₁ ψ) : IsSpacetimeTestFunctionOn T₂ ψ :=
  ⟨hψ.1, hψ.2.1, hψ.2.2.trans (Set.prod_mono_left (Set.Ioo_subset_Ioo_right hT))⟩

/-- Positive witness for `IsSpacetimeTestFunctionOn`: whenever $T > 0$, there exists a nonzero
spacetime test function on $(0, T) \times \mathbb{R}^d$. -/
theorem exists_nonzero_isSpacetimeTestFunctionOn (hT : 0 < T) :
    ∃ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSpacetimeTestFunctionOn T ψ ∧ ∃ p, ψ p ≠ 0 := by
  let ρ₁ : ContDiffBump (T / 2 : ℝ) := ⟨T / 6, T / 3, by positivity, by linarith⟩
  let ρ₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ ρ₁ p.1 * ρ₂ p.2
  have hK_sub : tsupport ψ ⊆ Metric.closedBall (T / 2) (T / 3) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
    refine closure_minimal (fun p hp ↦ ?_)
      (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    rw [Function.mem_support] at hp
    exact ⟨Metric.ball_subset_closedBall (ρ₁.support_eq ▸ fun h ↦ hp (by simp [ψ, h])),
      Metric.ball_subset_closedBall (ρ₂.support_eq ▸ fun h ↦ hp (by simp [ψ, h]))⟩
  refine ⟨ψ, ⟨(ρ₁.contDiff.comp contDiff_fst).mul (ρ₂.contDiff.comp contDiff_snd),
    IsCompact.of_isClosed_subset ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      (isClosed_tsupport ψ) hK_sub, fun p hp ↦ ⟨?_, trivial⟩⟩, (T / 2, 0), ?_⟩
  · have hdist : |p.1 - T / 2| ≤ T / 3 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using (hK_sub hp).1
    exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
  · simp [ψ, ρ₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
      ρ₂.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]

/-- Negative witness for `IsSpacetimeTestFunctionOn`: the constant function $1$ is never a
spacetime test function on $(0, T) \times \mathbb{R}^d$. -/
theorem not_isSpacetimeTestFunctionOn_const_one (T : ℝ) :
    ¬IsSpacetimeTestFunctionOn (d := d) T (fun _ ↦ (1 : ℝ)) := fun h ↦
  (lt_irrefl (0 : ℝ)) (h.2.2 (subset_tsupport (fun _ : ℝ × _ ↦ (1 : ℝ))
    (a := (0, (0 : EuclideanSpace ℝ (Fin d)))) (by simp))).1.1

/-- Weak divergence-form parabolic solution on $(0, T) \times \mathbb{R}^d$ for a time-dependent
diffusion matrix $A : \mathbb{R} \times \mathbb{R}^d \to \mathrm{M}_d(\mathbb{R})$. -/
def IsWeakParabolicDivSolutionOn (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, MemWholeSpaceSobolevH1 (u t)) ∧
  ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, IsSpacetimeTestFunctionOn T ψ →
    IntegrableOn (fun t ↦ ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) (Set.Ioo 0 T) volume ∧
    IntegrableOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
      ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) (Set.Ioo 0 T) volume ∧
    -(∫ t in Set.Ioo 0 T, ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) +
      (∫ t in Set.Ioo 0 T, ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) = 0

/-- Unfolding characterization of `IsWeakParabolicDivSolutionOn`. -/
@[grind =]
lemma isWeakParabolicDivSolutionOn_iff : IsWeakParabolicDivSolutionOn T A u ↔
    (∀ t ∈ Set.Ioo 0 T, MemWholeSpaceSobolevH1 (u t)) ∧
    ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, IsSpacetimeTestFunctionOn T ψ →
      IntegrableOn (fun t ↦ ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) (Set.Ioo 0 T) volume ∧
      IntegrableOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) (Set.Ioo 0 T) volume ∧
      -(∫ t in Set.Ioo 0 T, ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) +
        (∫ t in Set.Ioo 0 T, ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
          ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) = 0 := Iff.rfl

/-- Interval restriction for weak divergence-form parabolic solutions: a weak solution on
$(0, T_2)$ restricts to a weak solution on $(0, T_1)$ for every $T_1 \le T_2$. -/
theorem IsWeakParabolicDivSolutionOn.mono (hT : T₁ ≤ T₂)
    (hu : IsWeakParabolicDivSolutionOn T₂ A u) : IsWeakParabolicDivSolutionOn T₁ A u := by
  have hsub : Set.Ioo 0 T₁ ⊆ Set.Ioo 0 T₂ := Set.Ioo_subset_Ioo_right hT
  refine ⟨fun t ht ↦ hu.1 t (hsub ht), fun ψ hψ ↦ ?_⟩
  obtain ⟨hint₁, hint₂, heq⟩ := hu.2 ψ (hψ.mono hT)
  refine ⟨hint₁.mono_set hsub, hint₂.mono_set hsub, ?_⟩
  rw [← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      (Eventually.of_forall fun t ht ↦ by simp [hψ.deriv_time_eq_zero_of_notMem_Ioo ht.2]),
    ← setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hsub
      (Eventually.of_forall fun t ht ↦ by simp [hψ.gradient_space_eq_zero_of_notMem_Ioo ht.2])]
  exact heq

/-- Congruence for weak divergence-form parabolic solutions under pointwise equality of $A(t)$ and
almost-everywhere equality of $u(t)$ on $(0, T)$. -/
theorem IsWeakParabolicDivSolutionOn.congr_ae (hu : IsWeakParabolicDivSolutionOn T A₁ u₁)
    (hA : ∀ t ∈ Set.Ioo 0 T, ∀ v, A₁ t v = A₂ t v)
    (heq : ∀ t ∈ Set.Ioo 0 T, u₁ t =ᵐ[volume] u₂ t) :
    IsWeakParabolicDivSolutionOn T A₂ u₂ := by
  refine ⟨fun t ht ↦ (hu.1 t ht).congr_ae (heq t ht), fun ψ hψ ↦ ?_⟩
  obtain ⟨hint₁, hint₂, hid⟩ := hu.2 ψ hψ
  have heq₁ : EqOn (fun t ↦ ∫ v, u₁ t v * deriv (fun s ↦ ψ (s, v)) t)
      (fun t ↦ ∫ v, u₂ t v * deriv (fun s ↦ ψ (s, v)) t) (Set.Ioo 0 T) := fun t ht ↦
    integral_congr_ae ((heq t ht).mono fun _ hv ↦ by simp [hv])
  have heq₂ : EqOn (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A₁ t v).toEuclideanLin (wholeSpaceWeakGradient (u₁ t) v)))
      (fun t ↦ ∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A₂ t v).toEuclideanLin (wholeSpaceWeakGradient (u₂ t) v)))
      (Set.Ioo 0 T) := fun t ht ↦
    integral_congr_ae ((wholeSpaceWeakGradient_congr_ae (heq t ht)).mono fun v hv ↦ by
      simp [hA t ht v, hv])
  refine ⟨hint₁.congr_fun heq₁ measurableSet_Ioo,
    hint₂.congr_fun heq₂ measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo heq₁,
    ← setIntegral_congr_fun measurableSet_Ioo heq₂]
  exact hid

/-- Classical interior $C^{1,2}$ divergence-form parabolic solution on $(0, T) \times
\mathbb{R}^d$. -/
def IsClassicalParabolicDivSolutionOn (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ v, DifferentiableAt ℝ (fun s ↦ u s v) t) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2)
    (Set.Ioo 0 T ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ u s p.2) p.1)
    (Set.Ioo 0 T ×ˢ Set.univ) ∧
  (∀ i : Fin d, ContinuousOn
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (u p.1) p.2 i)
    (Set.Ioo 0 T ×ˢ Set.univ)) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ v,
    deriv (fun s ↦ u s v) t = pointwiseDiv (fun w ↦ (A t w).toEuclideanLin (gradient (u t) w)) v)

/-- Unfolding characterization of `IsClassicalParabolicDivSolutionOn`. -/
@[grind =]
lemma isClassicalParabolicDivSolutionOn_iff : IsClassicalParabolicDivSolutionOn T A u ↔
    (∀ t ∈ Set.Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ v, DifferentiableAt ℝ (fun s ↦ u s v) t) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2)
      (Set.Ioo 0 T ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ u s p.2) p.1)
      (Set.Ioo 0 T ×ˢ Set.univ) ∧
    (∀ i : Fin d, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (u p.1) p.2 i)
      (Set.Ioo 0 T ×ˢ Set.univ)) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ v, deriv (fun s ↦ u s v) t =
      pointwiseDiv (fun w ↦ (A t w).toEuclideanLin (gradient (u t) w)) v) := Iff.rfl

private lemma continuous_and_integrable_of_continuousOn_Ioo
    {K : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKW : K ⊆ Set.Ioo 0 T ×ˢ Set.univ) {F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : ContinuousOn F (Set.Ioo 0 T ×ˢ Set.univ)) (hF_zero : ∀ p ∉ K, F p = 0) :
    Continuous F ∧ Integrable F (volume.prod volume) := by
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun p ↦ by
    by_cases hp : p ∈ K
    · exact hF_cont.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hKW hp))
    · exact continuousAt_const.congr
        (Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hp) hF_zero).symm
  exact ⟨hcont, hcont.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact hK fun p hp ↦
      by_contra fun hnot ↦ hp (hF_zero p hnot)⟩

private lemma continuous_deriv_time_of_contDiff (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ ψ (s, p.2)) p.1) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ ψ (s, p.2)) p.1) =
      fun p ↦ fderiv ℝ ψ p (1, 0) := funext fun ⟨t, v⟩ ↦ by
    simpa [Function.comp_def] using ((hψ.differentiable (by simp) (t, v)).hasFDerivAt.comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const v t))).hasDerivAt.deriv
  rw [heq]; exact (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma continuous_gradient_space_of_contDiff (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      gradient (fun w ↦ ψ (p.1, w)) p.2) := by
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (fun w ↦ ψ (p.1, w)) p.2) =
      fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ ψ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) :=
    funext fun ⟨t, v⟩ ↦ ((hψ.differentiable (by simp) (t, v)).hasFDerivAt.comp v
      ((hasFDerivAt_const t v).prodMk (hasFDerivAt_id v) : HasFDerivAt _
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) v)).hasGradientAt.gradient
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp <|
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))).continuous.comp
      (hψ.continuous_fderiv (by simp))

private lemma toEuclideanLin_eq_sum_single (M : Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d)) :
    M.toEuclideanLin g =
      ∑ i : Fin d, (∑ j : Fin d, M i j * g j) • EuclideanSpace.single i 1 := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]

private lemma contDiff_one_toEuclideanLin_apply
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i j, ContDiff ℝ 1 (fun w ↦ M w i j)) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun w ↦ (M w).toEuclideanLin (g w)) := by
  simp_rw [toEuclideanLin_eq_sum_single]
  refine ContDiff.sum fun i _ ↦ (ContDiff.sum fun j _ ↦ (hM i j).mul
    (by simpa [Function.comp_def] using (EuclideanSpace.proj j).contDiff.comp hg)).smul
      (contDiff_const (c := EuclideanSpace.single i 1))

private lemma continuousOn_finset_sum_helper {X E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {ι : Type*}
    {s : Finset ι} {t : Set X} {f : ι → X → E} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma classical_spatial_ibp_slice {R : ℝ}
    (hu : IsClassicalParabolicDivSolutionOn T A u)
    (hA_c1 : ∀ t ∈ Set.Ioo 0 T, ∀ i j, ContDiff ℝ 1 (fun w ↦ A t w i j))
    (hψ : IsSpacetimeTestFunctionOn T ψ)
    (hsuppR : ∀ p ∈ tsupport ψ, p.2 ∈ Metric.closedBall 0 R)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    (∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) =
      -(∫ v, deriv (fun s ↦ u s v) t * ψ (t, v)) := by
  set G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ (A t w).toEuclideanLin (gradient (u t) w)
  have hG_c1 : ContDiff ℝ 1 G := contDiff_one_toEuclideanLin_apply (hA_c1 t ht)
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      ((hu.1 t ht).fderiv_right (by norm_num)))
  have hG_weak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) G
      (fderiv ℝ G) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      ((hG_c1.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn
        isOpen_univ.measurableSet) fun x _ ↦ hG_c1.differentiable one_ne_zero x
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    { toFun := fun w ↦ ψ (t, w)
      contDiff' := hψ.1.comp (contDiff_const.prodMk contDiff_id)
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall 0 R) fun w hw ↦ hsuppR (t, w) (subset_tsupport ψ hw)
      tsupport_subset' := fun _ _ ↦ trivial }
  have hφ_coe : (φ : EuclideanSpace ℝ (Fin d) → ℝ) = fun w ↦ ψ (t, w) := rfl
  have hcongr : (∫ v, inner ℝ (gradient (fun w ↦ ψ (t, w)) v)
        ((A t v).toEuclideanLin (wholeSpaceWeakGradient (u t) v))) =
      ∫ v, inner ℝ (gradient (φ : EuclideanSpace ℝ (Fin d) → ℝ) v) (G v) :=
    integral_congr_ae ((wholeSpaceWeakGradient_of_contDiff_ae ((hu.1 t ht).of_le one_le_two)).mono
      fun v hv ↦ by rw [hφ_coe]; simp [G, hv])
  rw [hcongr, hG_weak.integral_inner_gradient_eq_neg_integral_smul_trace φ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [hφ_coe, smul_eq_mul, mul_comm, hu.2.2.2.2.2 t ht v, pointwiseDiv_apply]

private lemma classical_temporal_ibp_zero {t₁ t₂ R : ℝ}
    (hu_diff : ∀ t ∈ Set.Ioo 0 T, ∀ v, DifferentiableAt ℝ (fun s ↦ u s v) t)
    (hψ : IsSpacetimeTestFunctionOn T ψ) (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ < T) (hsupp : tsupport ψ ⊆ Set.Icc t₁ t₂ ×ˢ Metric.closedBall 0 R)
    (hF1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        u p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1) ∧
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        u p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1) (volume.prod volume))
    (hF2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun s ↦ u s p.2) p.1 * ψ p) ∧
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun s ↦ u s p.2) p.1 * ψ p) (volume.prod volume)) :
    (∫ t, ∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) +
      (∫ t, ∫ v, deriv (fun s ↦ u s v) t * ψ (t, v)) = 0 := by
  set F12 : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    u p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1 + deriv (fun s ↦ u s p.2) p.1 * ψ p
  have hF12_int : Integrable F12 (volume.prod volume) := hF1.2.add hF2.2
  rw [← integral_add hF1.2.integral_prod_left hF2.2.integral_prod_left]
  have hprod_eq : (∫ t, (∫ v, u t v * deriv (fun s ↦ ψ (s, v)) t) +
        (∫ v, deriv (fun s ↦ u s v) t * ψ (t, v))) = ∫ p, F12 p ∂(volume.prod volume) := by
    rw [integral_prod F12 hF12_int]
    exact integral_congr_ae ((hF1.2.prod_right_ae.and hF2.2.prod_right_ae).mono
      fun _ ⟨h1, h2⟩ ↦ (integral_add h1 h2).symm)
  rw [hprod_eq, integral_prod_symm F12 hF12_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only; set a := t₁ / 2 with ha; set b := (t₂ + T) / 2 with hb
  have hab : a ≤ b := by linarith
  have hIoc : (∫ t, F12 (t, v)) = ∫ t in a..b, F12 (t, v) := by
    rw [intervalIntegral.integral_of_le hab, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    have hnot : (t, v) ∉ tsupport ψ := fun hmem ↦
      ht ⟨by linarith [(hsupp hmem).1.1], by linarith [(hsupp hmem).1.2]⟩
    simp [F12, (eventuallyEq_zero_time hnot).deriv_eq, image_eq_zero_of_notMem_tsupport hnot]
  rw [hIoc]
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ u s v * ψ (s, v)) (F12 (t, v)) t := by
    intro t ht; rw [Set.uIcc_of_le hab] at ht
    have hmul := (hu_diff t ⟨by linarith [ht.1], by linarith [ht.2]⟩ v).hasDerivAt.fun_mul
      ((hψ.1.comp (contDiff_id.prodMk (contDiff_const (c := v)))).differentiable
        (by simp) t).hasDerivAt
    rwa [add_comm] at hmul
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hF1.1.add hF2.1).comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)]
  simp [image_eq_zero_of_notMem_tsupport (show (a, v) ∉ tsupport ψ from
      fun h ↦ by linarith [(hsupp h).1.1]),
    image_eq_zero_of_notMem_tsupport (show (b, v) ∉ tsupport ψ from
      fun h ↦ by linarith [(hsupp h).1.2])]

/-- Classical-to-weak compatibility: every classical interior $C^{1,2}$ divergence-form parabolic
solution on $(0, T) \times \mathbb{R}^d$ with $H^1(\mathbb{R}^d)$ spatial slices and jointly
continuous, spatially $C^1$ diffusion coefficients is a weak divergence-form parabolic solution. -/
theorem IsClassicalParabolicDivSolutionOn.isWeakParabolicDivSolutionOn
    (hu : IsClassicalParabolicDivSolutionOn T A u)
    (hH1 : ∀ t ∈ Set.Ioo 0 T, MemWholeSpaceSobolevH1 (u t))
    (hA_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j) (Set.Ioo 0 T ×ˢ Set.univ))
    (hA_c1 : ∀ t ∈ Set.Ioo 0 T, ∀ i j, ContDiff ℝ 1 (fun w ↦ A t w i j)) :
    IsWeakParabolicDivSolutionOn T A u := by
  refine ⟨hH1, fun ψ hψ ↦ ?_⟩
  by_cases hT : 0 < T
  · obtain ⟨t₁, t₂, R, ht₁, ht₁₂, ht₂, _, hsupp⟩ := hψ.exists_compact_cylinder hT
    set K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc t₁ t₂ ×ˢ Metric.closedBall 0 R
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
    have hKW : K ⊆ Set.Ioo 0 T ×ˢ Set.univ := fun p hp ↦
      ⟨⟨lt_of_lt_of_le ht₁ hp.1.1, lt_of_le_of_lt hp.1.2 ht₂⟩, trivial⟩
    have hAgrad : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (A p.1 p.2).toEuclideanLin (gradient (u p.1) p.2)) (Set.Ioo 0 T ×ˢ Set.univ) := by
      simp_rw [toEuclideanLin_eq_sum_single]
      exact continuousOn_finset_sum_helper fun i _ ↦ (continuousOn_finset_sum_helper fun j _ ↦
        (hA_cont i j).mul (hu.2.2.2.2.1 j)).smul continuousOn_const
    have hF1 := continuous_and_integrable_of_continuousOn_Ioo hK hKW
      (F := fun p ↦ u p.1 p.2 * deriv (fun s ↦ ψ (s, p.2)) p.1)
      (hu.2.2.1.mul (continuous_deriv_time_of_contDiff hψ.1).continuousOn)
      fun p hp ↦ by rw [(eventuallyEq_zero_time fun h ↦ hp (hsupp h)).deriv_eq]; simp
    have hF2 := continuous_and_integrable_of_continuousOn_Ioo hK hKW
      (F := fun p ↦ deriv (fun s ↦ u s p.2) p.1 * ψ p)
      (hu.2.2.2.1.mul hψ.1.continuous.continuousOn)
      fun p hp ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hp (hsupp h), mul_zero]
    have hF3 := continuous_and_integrable_of_continuousOn_Ioo hK hKW
      ((continuous_gradient_space_of_contDiff hψ.1).continuousOn.inner hAgrad)
      fun p hp ↦ by
        rw [gradient_eq_zero_of_eventuallyEq_zero (eventuallyEq_zero_space fun h ↦ hp (hsupp h))]
        simp
    refine ⟨hF1.2.integral_prod_left.integrableOn,
      hF3.2.integral_prod_left.integrableOn.congr_fun (fun t ht ↦ integral_congr_ae
        ((wholeSpaceWeakGradient_of_contDiff_ae ((hu.1 t ht).of_le one_le_two)).symm.mono
          fun _ hv ↦ by simp [hv])) measurableSet_Ioo, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by
        simp [hψ.deriv_time_eq_zero_of_notMem_Ioo ht]),
      setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦
        classical_spatial_ibp_slice hu hA_c1 hψ (fun p hp ↦ (hsupp hp).2) ht),
      integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by
        simp [hψ.eq_zero_of_notMem_Ioo ht])]
    linarith [classical_temporal_ibp_zero hu.2.1 hψ ht₁ ht₁₂ ht₂ hsupp hF1 hF2]
  · simp [Set.Ioo_eq_empty hT]

end WeakAndClassicalSolutions

/-! ### Regular coupled trajectories, precompactness, and tempered moment weights -/

section RegularSolutionsAndWeights

variable {d m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : EuclideanSpace ℝ (Fin m)}
  {T T₁ T₂ γ : ℝ} {u u₁ u₂ χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {y y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin m)}

/-- Regular coupled parabolic–ODE solution $(u, y)$ on $[0, T)$ with initial data $(u_0, y_0)$. -/
def IsRegularParabolicODESolutionOn (U : Set (EuclideanSpace ℝ (Fin m)))
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (y₀ : EuclideanSpace ℝ (Fin m)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  0 < T ∧ y 0 = y₀ ∧ u 0 = u₀ ∧ (∀ t ∈ Set.Ico 0 T, y t ∈ U) ∧
  ContDiffOn ℝ 1 y (Set.Ioo 0 T) ∧ Tendsto y (𝓝[>] 0) (𝓝 y₀) ∧
  (∀ t ∈ Set.Ioo 0 T, deriv y t = B (u t) (y t)) ∧
  (∀ t ∈ Set.Ioo 0 T, MemParabolicInitialSpace (u t) ∧ ∀ᵐ v ∂volume, 0 ≤ u t v) ∧
  (∀ t₀ ∈ Set.Ioo 0 T,
    Tendsto (fun t ↦ parabolicInitialSpaceENorm (u t - u t₀)) (𝓝 t₀) (𝓝 0)) ∧
  Tendsto (fun t ↦ weightedSpaceLENorm 1 (u t - u₀)) (𝓝[>] 0) (𝓝 0) ∧
  IsWeakParabolicDivSolutionOn T (fun t v ↦ A (y t) v) u

/-- Unfolding characterization of `IsRegularParabolicODESolutionOn`. -/
@[grind =]
lemma isRegularParabolicODESolutionOn_iff :
    IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y ↔
      0 < T ∧ y 0 = y₀ ∧ u 0 = u₀ ∧ (∀ t ∈ Set.Ico 0 T, y t ∈ U) ∧
      ContDiffOn ℝ 1 y (Set.Ioo 0 T) ∧ Tendsto y (𝓝[>] 0) (𝓝 y₀) ∧
      (∀ t ∈ Set.Ioo 0 T, deriv y t = B (u t) (y t)) ∧
      (∀ t ∈ Set.Ioo 0 T,
        MemParabolicInitialSpace (u t) ∧ ∀ᵐ v ∂volume, 0 ≤ u t v) ∧
      (∀ t₀ ∈ Set.Ioo 0 T,
        Tendsto (fun t ↦ parabolicInitialSpaceENorm (u t - u t₀)) (𝓝 t₀) (𝓝 0)) ∧
      Tendsto (fun t ↦ weightedSpaceLENorm 1 (u t - u₀)) (𝓝[>] 0) (𝓝 0) ∧
      IsWeakParabolicDivSolutionOn T (fun t v ↦ A (y t) v) u := Iff.rfl

/-- Interior $X_d$-continuity in the real seminorm `parabolicInitialSpaceNorm`. -/
theorem IsRegularParabolicODESolutionOn.tendsto_parabolicInitialSpaceNorm_interior
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 T) :
    Tendsto (fun t ↦ parabolicInitialSpaceNorm (u t - u t₀)) (𝓝 t₀) (𝓝 0) :=
  (tendsto_parabolicInitialSpaceNorm_nhds_zero_iff
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) fun t ht ↦
      (hsol.2.2.2.2.2.2.2.1 t ht).1.sub (hsol.2.2.2.2.2.2.2.1 t₀ ht₀).1)).mpr
    (hsol.2.2.2.2.2.2.2.2.1 t₀ ht₀)

/-- Initial $\mathcal{L}_1(\mathbb{R}^d)$-trace continuity in `weightedSpaceLNorm 1`. -/
theorem IsRegularParabolicODESolutionOn.tendsto_weightedSpaceLNorm_zero
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y)
    (hu₀ : MemWeightedSpaceL 1 u₀) :
    Tendsto (fun t ↦ weightedSpaceLNorm 1 (u t - u₀)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_weightedSpaceLNorm_nhds_zero_iff (Filter.mem_of_superset (Ioo_mem_nhdsGT hsol.1)
    fun t ht ↦ (hsol.2.2.2.2.2.2.2.1 t ht).1.1.sub hu₀)).mpr hsol.2.2.2.2.2.2.2.2.2.1

/-- The ODE component $y$ of any regular solution on $[0, T)$ is continuous on $[0, T)$. -/
theorem IsRegularParabolicODESolutionOn.continuousOn_ode
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    ContinuousOn y (Set.Ico 0 T) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · have hIci : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    have hlim : Tendsto y (𝓝[≥] 0) (𝓝 (y 0)) := by
      rw [hIci, nhdsWithin_insert, tendsto_sup, hsol.2.1]
      exact ⟨by simpa [hsol.2.1] using tendsto_pure_nhds y 0, hsol.2.2.2.2.2.1⟩
    exact hlim.mono_left (nhdsWithin_mono 0 Set.Ico_subset_Ici_self)
  · exact (hsol.2.2.2.2.1.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨hpos, ht.2⟩)).continuousWithinAt

/-- Interval restriction for regular solutions on $[0, T_1) \subseteq [0, T_2)$ ($T_1 > 0$). -/
theorem IsRegularParabolicODESolutionOn.mono (hT₁ : 0 < T₁) (hT : T₁ ≤ T₂)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T₂ u y) :
    IsRegularParabolicODESolutionOn U A B u₀ y₀ T₁ u y :=
  ⟨hT₁, hsol.2.1, hsol.2.2.1, fun t ht ↦ hsol.2.2.2.1 t (Set.Ico_subset_Ico_right hT ht),
    hsol.2.2.2.2.1.mono (Set.Ioo_subset_Ioo_right hT), hsol.2.2.2.2.2.1,
    fun t ht ↦ hsol.2.2.2.2.2.2.1 t (Set.Ioo_subset_Ioo_right hT ht),
    fun t ht ↦ hsol.2.2.2.2.2.2.2.1 t (Set.Ioo_subset_Ioo_right hT ht),
    fun t₀ ht₀ ↦ hsol.2.2.2.2.2.2.2.2.1 t₀ (Set.Ioo_subset_Ioo_right hT ht₀),
    hsol.2.2.2.2.2.2.2.2.2.1, hsol.2.2.2.2.2.2.2.2.2.2.mono hT⟩

/-- Congruence for regular solutions under equality of $y$ on $[0, T)$ and a.e. equality of
$u(t)$ on $(0, T)$. -/
theorem IsRegularParabolicODESolutionOn.congr_ae (hB : IsLocallyLipschitzODEField U B)
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₁ y₁) (hu0 : u₂ 0 = u₀)
    (hy : ∀ t ∈ Set.Ico 0 T, y₁ t = y₂ t)
    (hu : ∀ t ∈ Set.Ioo 0 T, u₁ t =ᵐ[volume] u₂ t) :
    IsRegularParabolicODESolutionOn U A B u₀ y₀ T u₂ y₂ := by
  have hy_oo : ∀ t ∈ Set.Ioo 0 T, y₁ t = y₂ t := fun t ht ↦ hy t ⟨ht.1.le, ht.2⟩
  refine ⟨hsol.1, by rw [← hy 0 ⟨le_rfl, hsol.1⟩, hsol.2.1], hu0,
    fun t ht ↦ by rw [← hy t ht]; exact hsol.2.2.2.1 t ht,
    hsol.2.2.2.2.1.congr fun t ht ↦ (hy_oo t ht).symm,
    hsol.2.2.2.2.2.1.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hsol.1) hy_oo),
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t₀ ht₀ ↦ ?_, ?_,
    hsol.2.2.2.2.2.2.2.2.2.2.congr_ae (fun t ht _ ↦ by rw [hy_oo t ht]) hu⟩
  · rw [← (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hy_oo).deriv_eq, ← hy_oo t ht,
      hsol.2.2.2.2.2.2.1 t ht]
    exact hB.congr_ae (hsol.2.2.2.1 t ⟨ht.1.le, ht.2⟩) (hu t ht)
  · obtain ⟨hX, hnn⟩ := hsol.2.2.2.2.2.2.2.1 t ht
    exact ⟨hX.congr_ae (hu t ht), (hnn.and (hu t ht)).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1⟩
  · exact (hsol.2.2.2.2.2.2.2.2.1 t₀ ht₀).congr'
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht₀) fun t ht ↦
        parabolicInitialSpaceENorm_congr_ae ((hu t ht).sub (hu t₀ ht₀)))
  · exact hsol.2.2.2.2.2.2.2.2.2.1.congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hsol.1) fun t ht ↦
        weightedSpaceLENorm_congr_ae ((hu t ht).sub EventuallyEq.rfl))

/-- Precompactness predicate for a coupled parabolic–ODE trajectory on $[0, T)$ in $U$. -/
def HasPrecompactParabolicODETrajectoryOn (U : Set (EuclideanSpace ℝ (Fin m))) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∃ K ⊆ U, IsCompact K ∧ ∀ t ∈ Set.Ico 0 T, y t ∈ K) ∧
  (∃ M_y ≥ 0, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ y t ∧ ‖deriv y t‖ ≤ M_y) ∧
  (∃ M_u ≥ 0, ∀ t ∈ Set.Ioo 0 T, parabolicInitialSpaceENorm (u t) ≤ ENNReal.ofReal M_u)

/-- Unfolding characterization of `HasPrecompactParabolicODETrajectoryOn`. -/
@[grind =]
lemma hasPrecompactParabolicODETrajectoryOn_iff :
    HasPrecompactParabolicODETrajectoryOn U T u y ↔
      (∃ K ⊆ U, IsCompact K ∧ ∀ t ∈ Set.Ico 0 T, y t ∈ K) ∧
      (∃ M_y ≥ 0, ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ y t ∧ ‖deriv y t‖ ≤ M_y) ∧
      (∃ M_u ≥ 0, ∀ t ∈ Set.Ioo 0 T, parabolicInitialSpaceENorm (u t) ≤ ENNReal.ofReal M_u) :=
  Iff.rfl

/-- Restriction of trajectory precompactness to any shorter horizon $T_1 \le T_2$. -/
lemma HasPrecompactParabolicODETrajectoryOn.mono (hT : T₁ ≤ T₂)
    (hpre : HasPrecompactParabolicODETrajectoryOn U T₂ u y) :
    HasPrecompactParabolicODETrajectoryOn U T₁ u y :=
  let ⟨⟨K, hKU, hK, hyK⟩, ⟨M_y, hMy, hdy⟩, ⟨M_u, hMu, hu⟩⟩ := hpre
  ⟨⟨K, hKU, hK, fun t ht ↦ hyK t (Set.Ico_subset_Ico_right hT ht)⟩,
    ⟨M_y, hMy, fun t ht ↦ hdy t (Set.Ioo_subset_Ioo_right hT ht)⟩,
    ⟨M_u, hMu, fun t ht ↦ hu t (Set.Ioo_subset_Ioo_right hT ht)⟩⟩

/-- Tempered moment weight of order $\gamma \ge 0$ on $[0, T)$ relative to $(A, y)$. -/
def IsTemperedMomentWeightOn
    (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin m)) (T γ : ℝ)
    (χ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ γ ∧ (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (χ t)) ∧
  (∀ v, ContinuousOn (fun s ↦ χ s v) (Set.Ico 0 T)) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ v, DifferentiableAt ℝ (fun s ↦ χ s v) t) ∧
  (∀ t₁ ∈ Set.Ico 0 T, ∃ C₀ ≥ 0, ∀ t ∈ Set.Icc 0 t₁, ∀ v,
    |χ t v| ≤ C₀ * japaneseBracket v ^ γ) ∧
  (∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ < T →
    ∃ C ≥ 0, ∀ t ∈ Set.Icc t₁ t₂, ∀ v,
      |deriv (fun s ↦ χ s v) t| ≤ C * japaneseBracket v ^ γ ∧
      japaneseBracket v * ‖gradient (χ t) v‖ ≤ C * japaneseBracket v ^ γ ∧
      |pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v| ≤
        C * japaneseBracket v ^ γ)

/-- Unfolding characterization of `IsTemperedMomentWeightOn`. -/
@[grind =]
lemma isTemperedMomentWeightOn_iff : IsTemperedMomentWeightOn A y T γ χ ↔
    0 ≤ γ ∧ (∀ t ∈ Set.Ico 0 T, ContDiff ℝ 2 (χ t)) ∧
    (∀ v, ContinuousOn (fun s ↦ χ s v) (Set.Ico 0 T)) ∧
    (∀ t ∈ Set.Ioo 0 T, ∀ v, DifferentiableAt ℝ (fun s ↦ χ s v) t) ∧
    (∀ t₁ ∈ Set.Ico 0 T, ∃ C₀ ≥ 0, ∀ t ∈ Set.Icc 0 t₁, ∀ v,
      |χ t v| ≤ C₀ * japaneseBracket v ^ γ) ∧
    (∀ t₁ t₂, 0 < t₁ → t₁ ≤ t₂ → t₂ < T →
      ∃ C ≥ 0, ∀ t ∈ Set.Icc t₁ t₂, ∀ v,
        |deriv (fun s ↦ χ s v) t| ≤ C * japaneseBracket v ^ γ ∧
        japaneseBracket v * ‖gradient (χ t) v‖ ≤ C * japaneseBracket v ^ γ ∧
        |pointwiseDiv (fun w ↦ (A (y t) w).toEuclideanLin (gradient (χ t) w)) v| ≤
          C * japaneseBracket v ^ γ) := Iff.rfl

/-- Restriction of a tempered moment weight to any shorter horizon $T_1 \le T_2$. -/
lemma IsTemperedMomentWeightOn.mono (hT : T₁ ≤ T₂)
    (hχ : IsTemperedMomentWeightOn A y T₂ γ χ) : IsTemperedMomentWeightOn A y T₁ γ χ :=
  ⟨hχ.1, fun t ht ↦ hχ.2.1 t (Set.Ico_subset_Ico_right hT ht),
    fun v ↦ (hχ.2.2.1 v).mono (Set.Ico_subset_Ico_right hT),
    fun t ht ↦ hχ.2.2.2.1 t (Set.Ioo_subset_Ioo_right hT ht),
    fun t₁ ht₁ ↦ hχ.2.2.2.2.1 t₁ (Set.Ico_subset_Ico_right hT ht₁),
    fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦
      hχ.2.2.2.2.2 t₁ t₂ ht₁ ht₁₂ (lt_of_lt_of_le ht₂ hT)⟩

end RegularSolutionsAndWeights

/-! ### Maximal existence horizon and glued maximal trajectory -/

section MaximalExistenceHorizon

variable {d m : ℕ} (U : Set (EuclideanSpace ℝ (Fin m)))
  (A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (B : (EuclideanSpace ℝ (Fin d) → ℝ) →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
  (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (y₀ : EuclideanSpace ℝ (Fin m))

/-- Set $\mathcal{H}(U, A, B; u_0, y_0) \subseteq [0, \infty]$ of finite positive horizons $T$ on
which $(U, A, B)$ admits a regular solution with initial data $(u_0, y_0)$. -/
def regularExistenceHorizons : Set ℝ≥0∞ :=
  {τ : ℝ≥0∞ | ∃ T : ℝ, 0 < T ∧ τ = ENNReal.ofReal T ∧
    ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y}

/-- Definitional equation for `regularExistenceHorizons`. -/
lemma regularExistenceHorizons_def : regularExistenceHorizons U A B u₀ y₀ =
    {τ : ℝ≥0∞ | ∃ T : ℝ, 0 < T ∧ τ = ENNReal.ofReal T ∧
      ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y} := rfl

/-- Membership characterization for `regularExistenceHorizons`. -/
@[grind =]
lemma mem_regularExistenceHorizons_iff {τ : ℝ≥0∞} :
    τ ∈ regularExistenceHorizons U A B u₀ y₀ ↔
      ∃ T : ℝ, 0 < T ∧ τ = ENNReal.ofReal T ∧
        ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y := Iff.rfl

/-- Canonical maximal existence horizon $T_{\max} = \sup \mathcal{H}(U, A, B; u_0, y_0)$. -/
noncomputable def maximalExistenceHorizon : ℝ≥0∞ :=
  sSup (regularExistenceHorizons U A B u₀ y₀)

/-- Definitional equation for `maximalExistenceHorizon`. -/
lemma maximalExistenceHorizon_def :
    maximalExistenceHorizon U A B u₀ y₀ = sSup (regularExistenceHorizons U A B u₀ y₀) := rfl

/-- Predicate asserting that $t \in \mathbb{R}$ is covered by a regular solution on $[0, T)$. -/
def HasCoveringRegularSolutionAt (t : ℝ) : Prop :=
  ∃ T : ℝ, t < T ∧ ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y

/-- Unfolding characterization of `HasCoveringRegularSolutionAt`. -/
@[grind =]
lemma hasCoveringRegularSolutionAt_iff (t : ℝ) :
    HasCoveringRegularSolutionAt U A B u₀ y₀ t ↔
      ∃ T : ℝ, t < T ∧
        ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y := Iff.rfl

/-- Canonical glued maximal parabolic profile $u_{\max}(t)$, equal to $u_0$ at $t = 0$, evaluating
a chosen covering regular solution at $t > 0$ when one exists, and $0$ otherwise. -/
noncomputable def maximalParabolicSolution (t : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ := by
  classical
  exact if t = 0 then u₀
    else if h : 0 < t ∧ HasCoveringRegularSolutionAt U A B u₀ y₀ t then
      Classical.choose (Classical.choose_spec h.2).2 t else 0

/-- Canonical glued maximal ODE trajectory $y_{\max}(t)$, equal to $y_0$ at $t = 0$, evaluating the
same chosen covering regular solution at $t > 0$ when one exists, and $0$ otherwise. -/
noncomputable def maximalODESolution (t : ℝ) : EuclideanSpace ℝ (Fin m) := by
  classical
  exact if t = 0 then y₀
    else if h : 0 < t ∧ HasCoveringRegularSolutionAt U A B u₀ y₀ t then
      Classical.choose (Classical.choose_spec (Classical.choose_spec h.2).2) t else 0

/-- Evaluation of `maximalParabolicSolution` at $t = 0$ recovers the initial profile $u_0$. -/
@[simp]
lemma maximalParabolicSolution_zero : maximalParabolicSolution U A B u₀ y₀ 0 = u₀ := by
  classical simp [maximalParabolicSolution]

/-- Evaluation of `maximalODESolution` at $t = 0$ recovers the initial state $y_0$. -/
@[simp]
lemma maximalODESolution_zero : maximalODESolution U A B u₀ y₀ 0 = y₀ := by
  classical simp [maximalODESolution]

/-- Specification of the glued maximal trajectory at any covered positive time $t > 0$. -/
theorem exists_covering_regular_eq_maximalSolution_of_pos {t : ℝ} (ht : 0 < t)
    (hcov : HasCoveringRegularSolutionAt U A B u₀ y₀ t) :
    ∃ T : ℝ, t < T ∧ ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y ∧
      maximalParabolicSolution U A B u₀ y₀ t = u t ∧
      maximalODESolution U A B u₀ y₀ t = y t := by
  classical
  have hne : t ≠ 0 := ht.ne'
  refine ⟨Classical.choose hcov, (Classical.choose_spec hcov).1,
    Classical.choose (Classical.choose_spec hcov).2,
    Classical.choose (Classical.choose_spec (Classical.choose_spec hcov).2),
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hcov).2),
    by simp only [maximalParabolicSolution, hne, ↓reduceIte, ht, hcov, and_self, ↓reduceDIte],
    by simp only [maximalODESolution, hne, ↓reduceIte, ht, hcov, and_self, ↓reduceDIte]⟩

/-- Any finite horizon $T$ admitting a regular solution lies below `maximalExistenceHorizon`. -/
theorem ofReal_le_maximalExistenceHorizon_of_isRegular {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin m)}
    (hsol : IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    ENNReal.ofReal T ≤ maximalExistenceHorizon U A B u₀ y₀ :=
  le_sSup ⟨T, hsol.1, rfl, u, y, hsol⟩

/-- Strict inequality below `maximalExistenceHorizon` is equivalent to the existence of a covering
regular coupled parabolic–ODE solution. -/
theorem lt_maximalExistenceHorizon_iff_exists_regular (t : ℝ) :
    ENNReal.ofReal t < maximalExistenceHorizon U A B u₀ y₀ ↔
      HasCoveringRegularSolutionAt U A B u₀ y₀ t := by
  rw [maximalExistenceHorizon_def, lt_sSup_iff]
  exact ⟨fun ⟨_, ⟨T, hT, rfl, u, y, hsol⟩, hlt⟩ ↦
      ⟨T, (ENNReal.ofReal_lt_ofReal_iff hT).mp hlt, u, y, hsol⟩,
    fun ⟨T, htT, u, y, hsol⟩ ↦
      ⟨ENNReal.ofReal T, ⟨T, hsol.1, rfl, u, y, hsol⟩,
        (ENNReal.ofReal_lt_ofReal_iff hsol.1).mpr htT⟩⟩

/-- If a regular solution exists on $[0, T)$ for every finite $T > 0$, then the maximal existence
horizon is $\infty$. -/
theorem maximalExistenceHorizon_eq_top_of_forall_regular
    (h : ∀ T : ℝ, 0 < T → ∃ u y, IsRegularParabolicODESolutionOn U A B u₀ y₀ T u y) :
    maximalExistenceHorizon U A B u₀ y₀ = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
  obtain ⟨u, y, hsol⟩ := h (b.toReal + 1) (by positivity)
  have hb_lt : b < ENNReal.ofReal (b.toReal + 1) := by
    calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
      _ < ENNReal.ofReal (b.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  exact lt_of_lt_of_le hb_lt (ofReal_le_maximalExistenceHorizon_of_isRegular U A B u₀ y₀ hsol)

end MaximalExistenceHorizon

end TauCeti.PDE
