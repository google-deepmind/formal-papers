module

public import PaperLib.Probability.Possibility.CostDuality
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate Gaussian Possibility Profiles and Quadratic Bellman Marginals

This module formalizes determinant-free multivariate positive-definite Gaussian possibility profiles
and their exact closed-form quadratic Bellman marginals under surjective linear maps:

1. **Gaussian possibility profile and quadratic Maslov cost**
   (`ProbabilityTheory.gaussianQuadraticCost`, `ProbabilityTheory.gaussianPossibilityProfile`):
   unit mode normalization `sup_x L(x) = L(μ) = 1` without `(2π)^{-d/2} (det S)^{-1/2}` prefactors
   (`ProbabilityTheory.isRealPossibilityDist_gaussianPossibilityProfile`) and quadratic Maslov cost
   `maslovCostVal (L x) = ↑(((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ))) / 2)`.
2. **Constrained quadratic Bellman projection** (`ProbabilityTheory.gaussianLinearMaximizer`,
   `ProbabilityTheory.infCostPushforward_gaussianQuadraticCost`,
   `ProbabilityTheory.possPushforwardReal_gaussianPossibilityProfile`): positive definiteness of
   `A * S * Aᵀ` for surjective `A.mulVec`, exact fiber minimizer / profile maximizer
   `μ + S Aᵀ (A S Aᵀ)⁻¹ (t - A μ)`, and closed-form marginal covariance `A * S * Aᵀ`.

## Main declarations

* `ProbabilityTheory.gaussianQuadraticCost`, `ProbabilityTheory.gaussianPossibilityProfile`,
  `ProbabilityTheory.isRealPossibilityDist_gaussianPossibilityProfile`,
  `ProbabilityTheory.maslovCostVal_gaussianPossibilityProfile`: multivariate Gaussian possibility
  profiles and quadratic Maslov cost.
* `ProbabilityTheory.posDef_mul_mul_transpose_of_surjective`,
  `ProbabilityTheory.gaussianLinearMaximizer`,
  `ProbabilityTheory.isMinOn_gaussianQuadraticCost_gaussianLinearMaximizer`,
  `ProbabilityTheory.isMaxOn_gaussianPossibilityProfile_gaussianLinearMaximizer`,
  `ProbabilityTheory.infCostPushforward_gaussianQuadraticCost`,
  `ProbabilityTheory.possPushforwardReal_gaussianPossibilityProfile`: closed-form quadratic Bellman
  projection and Gaussian marginal covariance under surjective linear maps.

## References

* Oliver J. Maclaren, *Is profile likelihood a true likelihood? An argument in favor*,
  arXiv:1801.04369 (2018) (source licensed under CC BY 4.0).
-/

public section

open Matrix Real Set

namespace ProbabilityTheory

section GaussianQuadraticMarginals

/-- Quadratic Maslov cost `((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ))) / 2` associated with mean `μ : d → ℝ`
and covariance matrix `S : Matrix d d ℝ`. -/
@[expose]
noncomputable def gaussianQuadraticCost {d : Type*} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) (S : Matrix d d ℝ) (x : d → ℝ) : ℝ :=
  ((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ))) / 2

/-- Definitional unfolding of `gaussianQuadraticCost`. -/
theorem gaussianQuadraticCost_def {d : Type*} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) (S : Matrix d d ℝ) (x : d → ℝ) :
    gaussianQuadraticCost μ S x = ((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ))) / 2 := rfl

/-- At the mean `x = μ`, `gaussianQuadraticCost μ S μ = 0`. -/
@[simp, grind =] theorem gaussianQuadraticCost_self {d : Type*} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) (S : Matrix d d ℝ) :
    gaussianQuadraticCost μ S μ = 0 := by
  simp [gaussianQuadraticCost_def]

/-- Nonnegativity of `gaussianQuadraticCost μ S x` when `S` is positive definite. -/
theorem gaussianQuadraticCost_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef) (x : d → ℝ) :
    0 ≤ gaussianQuadraticCost μ S x := by
  rw [gaussianQuadraticCost_def]
  have hq : 0 ≤ (x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ)) := by
    simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg (x - μ)
  linarith

/-- Determinant-free multivariate Gaussian possibility profile
`L(x) := exp (-gaussianQuadraticCost μ S x)` on `d → ℝ`. -/
@[expose]
noncomputable def gaussianPossibilityProfile {d : Type*} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) (S : Matrix d d ℝ) (x : d → ℝ) : ℝ :=
  Real.exp (-gaussianQuadraticCost μ S x)

/-- Definitional unfolding of `gaussianPossibilityProfile`. -/
theorem gaussianPossibilityProfile_def {d : Type*} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) (S : Matrix d d ℝ) (x : d → ℝ) :
    gaussianPossibilityProfile μ S x = exp (-gaussianQuadraticCost μ S x) := rfl

/-- At `x = μ`, `gaussianPossibilityProfile μ S μ = 1`. -/
@[simp, grind =] theorem gaussianPossibilityProfile_self {d : Type*} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) (S : Matrix d d ℝ) :
    gaussianPossibilityProfile μ S μ = 1 := by
  simp [gaussianPossibilityProfile_def]

/-- For any positive-definite covariance matrix `S : Matrix d d ℝ`,
`gaussianPossibilityProfile μ S` is a normalized real point possibility distribution. -/
theorem isRealPossibilityDist_gaussianPossibilityProfile {d : Type*} [Fintype d] [DecidableEq d]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef) :
    IsRealPossibilityDist (gaussianPossibilityProfile μ S) := by
  have hle1 : ∀ x, gaussianPossibilityProfile μ S x ≤ 1 := fun x ↦ by
    rw [gaussianPossibilityProfile_def]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (gaussianQuadraticCost_nonneg μ hS x))
  have hbdd : BddAbove (Set.range (gaussianPossibilityProfile μ S)) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact hle1 x⟩
  refine ⟨fun x ↦ (exp_pos _).le, hbdd, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨gaussianPossibilityProfile μ S μ, ⟨μ, rfl⟩⟩
      (by rintro _ ⟨x, rfl⟩; exact hle1 x)
  · exact (gaussianPossibilityProfile_self μ S).symm.trans_le
      (le_csSup hbdd (Set.mem_range_self μ))

/-- The Maslov negative-logarithm cost of `gaussianPossibilityProfile μ S x` is the quadratic
form `↑(gaussianQuadraticCost μ S x)`. -/
@[simp, grind =] theorem maslovCostVal_gaussianPossibilityProfile {d : Type*} [Fintype d]
    [DecidableEq d] (μ : d → ℝ) (S : Matrix d d ℝ) (x : d → ℝ) :
    maslovCostVal (gaussianPossibilityProfile μ S x) = ↑(gaussianQuadraticCost μ S x) := by
  rw [gaussianPossibilityProfile_def, maslovCostVal_of_pos (exp_pos _), log_exp, neg_neg]

/-- If `S : Matrix d d ℝ` is positive definite and `A.mulVec : (d → ℝ) → (m → ℝ)` is surjective,
then the marginal covariance matrix `A * S * Aᵀ` is positive definite. -/
theorem posDef_mul_mul_transpose_of_surjective {d m : Type*} [Fintype d] [Finite m]
    {S : Matrix d d ℝ} (hS : S.PosDef) {A : Matrix m d ℝ}
    (hA : Function.Surjective A.mulVec) :
    (A * S * Aᵀ).PosDef := by
  cases nonempty_fintype m
  have hinj : Function.Injective A.vecMul := by
    intro u v huv
    change u ᵥ* A = v ᵥ* A at huv
    have hdot : ∀ x : d → ℝ, (u - v) ⬝ᵥ (A *ᵥ x) = 0 := by
      intro x
      rw [dotProduct_mulVec, sub_vecMul, huv, sub_self, zero_dotProduct]
    have h0 : (u - v) ⬝ᵥ (u - v) = 0 := by
      obtain ⟨x, hx⟩ := hA (u - v)
      simpa [hx] using hdot x
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)
  simpa using hS.mul_mul_conjTranspose_same hinj

/-- Constrained quadratic minimizer / Gaussian profile maximizer
`x̂(t) := μ + S Aᵀ (A S Aᵀ)⁻¹ (t - A μ)` over the affine fiber `{x | A *ᵥ x = t}`. -/
@[expose]
noncomputable def gaussianLinearMaximizer {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]
    (μ : d → ℝ) (S : Matrix d d ℝ) (A : Matrix m d ℝ) (t : m → ℝ) : d → ℝ :=
  μ + S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ (t - A *ᵥ μ)))

/-- Definitional unfolding of `gaussianLinearMaximizer`. -/
theorem gaussianLinearMaximizer_def {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]
    (μ : d → ℝ) (S : Matrix d d ℝ) (A : Matrix m d ℝ) (t : m → ℝ) :
    gaussianLinearMaximizer μ S A t =
      μ + S *ᵥ (Aᵀ *ᵥ ((A * S * Aᵀ)⁻¹ *ᵥ (t - A *ᵥ μ))) := rfl

/-- `gaussianLinearMaximizer μ S A t` lies in the affine fiber `A *ᵥ x̂(t) = t`. -/
theorem mulVec_gaussianLinearMaximizer {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef)
    {A : Matrix m d ℝ} (hA : Function.Surjective A.mulVec) (t : m → ℝ) :
    A *ᵥ gaussianLinearMaximizer μ S A t = t := by
  have hASA : (A * S * Aᵀ).PosDef := posDef_mul_mul_transpose_of_surjective hS hA
  let _ := hASA.isUnit.invertible
  simp [gaussianLinearMaximizer_def, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc]

/-- Evaluating `gaussianQuadraticCost μ S` at `gaussianLinearMaximizer μ S A t` yields the
marginal quadratic cost `gaussianQuadraticCost (A *ᵥ μ) (A * S * Aᵀ) t`. -/
theorem gaussianQuadraticCost_gaussianLinearMaximizer {d m : Type*} [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef)
    {A : Matrix m d ℝ} (hA : Function.Surjective A.mulVec) (t : m → ℝ) :
    gaussianQuadraticCost μ S (gaussianLinearMaximizer μ S A t) =
      gaussianQuadraticCost (A *ᵥ μ) (A * S * Aᵀ) t := by
  have hASA : (A * S * Aᵀ).PosDef := posDef_mul_mul_transpose_of_surjective hS hA
  let _ := hS.isUnit.invertible
  let _ := hASA.isUnit.invertible
  set v := (A * S * Aᵀ)⁻¹ *ᵥ (t - A *ᵥ μ)
  have hdiff : gaussianLinearMaximizer μ S A t - μ = S *ᵥ (Aᵀ *ᵥ v) := by
    simp [gaussianLinearMaximizer_def, v]
  have hSinv : S⁻¹ *ᵥ (S *ᵥ (Aᵀ *ᵥ v)) = Aᵀ *ᵥ v := by simp [mulVec_mulVec]
  have hAv : A *ᵥ (S *ᵥ (Aᵀ *ᵥ v)) = t - A *ᵥ μ := by
    simp [v, mulVec_mulVec, ← Matrix.mul_assoc]
  rw [gaussianQuadraticCost_def, gaussianQuadraticCost_def, hdiff, hSinv,
    dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hAv, dotProduct_comm]

/-- Orthogonal precision decomposition lower bound: every `x` in the fiber `A *ᵥ x = t` has
quadratic cost at least `gaussianQuadraticCost (A *ᵥ μ) (A * S * Aᵀ) t`. -/
theorem gaussianQuadraticCost_le_of_mulVec_eq {d m : Type*} [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef)
    {A : Matrix m d ℝ} (hA : Function.Surjective A.mulVec) {t : m → ℝ} {x : d → ℝ}
    (hx : A *ᵥ x = t) :
    gaussianQuadraticCost (A *ᵥ μ) (A * S * Aᵀ) t ≤ gaussianQuadraticCost μ S x := by
  let xhat := gaussianLinearMaximizer μ S A t
  let _ := hS.isUnit.invertible
  have hxhat : A *ᵥ xhat = t := mulVec_gaussianLinearMaximizer μ hS hA t
  set w := x - xhat
  set u := xhat - μ
  have hsplit : x - μ = u + w := by simp [u, w]
  have hAw : A *ᵥ w = 0 := by simp [w, mulVec_sub, hx, hxhat]
  set v := (A * S * Aᵀ)⁻¹ *ᵥ (t - A *ᵥ μ)
  have hu : S⁻¹ *ᵥ u = Aᵀ *ᵥ v := by
    simp [u, xhat, gaussianLinearMaximizer_def, v, mulVec_mulVec]
  have horth1 : w ⬝ᵥ (S⁻¹ *ᵥ u) = 0 := by
    rw [hu, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hAw, dotProduct_zero]
  have hSinvSymm : S⁻¹ᵀ = S⁻¹ := (isHermitian_iff_isSymm.mp hS.inv.isHermitian).eq
  have horth2 : u ⬝ᵥ (S⁻¹ *ᵥ w) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSinvSymm, dotProduct_comm, horth1]
  have hnonneg : 0 ≤ w ⬝ᵥ (S⁻¹ *ᵥ w) := by
    simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg w
  have hexpand : (x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ)) = u ⬝ᵥ (S⁻¹ *ᵥ u) + w ⬝ᵥ (S⁻¹ *ᵥ w) := by
    rw [hsplit, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2]
    ring
  rw [← gaussianQuadraticCost_gaussianLinearMaximizer μ hS hA t, gaussianQuadraticCost_def,
    gaussianQuadraticCost_def, hexpand]
  linarith

/-- `gaussianLinearMaximizer μ S A t` minimizes `gaussianQuadraticCost μ S` over
`{x | A *ᵥ x = t}`. -/
theorem isMinOn_gaussianQuadraticCost_gaussianLinearMaximizer {d m : Type*} [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef)
    {A : Matrix m d ℝ} (hA : Function.Surjective A.mulVec) (t : m → ℝ) :
    IsMinOn (gaussianQuadraticCost μ S) {x | A *ᵥ x = t} (gaussianLinearMaximizer μ S A t) := by
  intro x hx
  rw [gaussianQuadraticCost_gaussianLinearMaximizer μ hS hA t]
  exact gaussianQuadraticCost_le_of_mulVec_eq μ hS hA hx

/-- `gaussianLinearMaximizer μ S A t` maximizes `gaussianPossibilityProfile μ S` over
`{x | A *ᵥ x = t}`. -/
theorem isMaxOn_gaussianPossibilityProfile_gaussianLinearMaximizer {d m : Type*}
    [Fintype d] [Fintype m] [DecidableEq d] [DecidableEq m]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef)
    {A : Matrix m d ℝ} (hA : Function.Surjective A.mulVec) (t : m → ℝ) :
    IsMaxOn (gaussianPossibilityProfile μ S) {x | A *ᵥ x = t}
      (gaussianLinearMaximizer μ S A t) := by
  intro x hx
  change gaussianPossibilityProfile μ S x ≤
    gaussianPossibilityProfile μ S (gaussianLinearMaximizer μ S A t)
  rw [gaussianPossibilityProfile_def, gaussianPossibilityProfile_def]
  exact exp_le_exp.mpr
    (neg_le_neg (isMinOn_gaussianQuadraticCost_gaussianLinearMaximizer μ hS hA t hx))

/-- Closed-form quadratic Bellman marginal projection: pushing `gaussianQuadraticCost μ S`
forward along a surjective linear map `A.mulVec` yields
`gaussianQuadraticCost (A *ᵥ μ) (A * S * Aᵀ)`. -/
theorem infCostPushforward_gaussianQuadraticCost {d m : Type*} [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef)
    {A : Matrix m d ℝ} (hA : Function.Surjective A.mulVec) (t : m → ℝ) :
    infCostPushforward A.mulVec (fun x ↦ (gaussianQuadraticCost μ S x : WithTop ℝ)) t =
      ↑(gaussianQuadraticCost (A *ᵥ μ) (A * S * Aᵀ) t) := by
  have hbdd : BddBelow (Set.range fun x : d → ℝ ↦ (gaussianQuadraticCost μ S x : WithTop ℝ)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact WithTop.coe_le_coe.mpr (gaussianQuadraticCost_nonneg μ hS x)⟩
  apply le_antisymm
  · rw [← gaussianQuadraticCost_gaussianLinearMaximizer μ hS hA t]
    exact maslovSetCost_le hbdd (mulVec_gaussianLinearMaximizer μ hS hA t)
  · refine (le_maslovSetCost_iff hbdd).mpr fun x hx ↦ ?_
    exact WithTop.coe_le_coe.mpr (gaussianQuadraticCost_le_of_mulVec_eq μ hS hA hx)

/-- Closed-form Gaussian possibility pushforward: profiling `gaussianPossibilityProfile μ S`
along a surjective linear map `A.mulVec` yields the exact marginal Gaussian possibility profile
`gaussianPossibilityProfile (A *ᵥ μ) (A * S * Aᵀ)`. -/
theorem possPushforwardReal_gaussianPossibilityProfile {d m : Type*} [Fintype d] [Fintype m]
    [DecidableEq d] [DecidableEq m]
    (μ : d → ℝ) {S : Matrix d d ℝ} (hS : S.PosDef)
    {A : Matrix m d ℝ} (hA : Function.Surjective A.mulVec) (t : m → ℝ) :
    possPushforwardReal A.mulVec (gaussianPossibilityProfile μ S) t =
      gaussianPossibilityProfile (A *ᵥ μ) (A * S * Aᵀ) t := by
  have hdist := isRealPossibilityDist_gaussianPossibilityProfile μ hS
  rw [possPushforwardReal_eq_maslovExpVal_infCostPushforward A.mulVec hdist.nonneg hdist.bddAbove]
  have hcost : (fun x ↦ maslovCostVal (gaussianPossibilityProfile μ S x)) =
      fun x ↦ (gaussianQuadraticCost μ S x : WithTop ℝ) :=
    funext fun x ↦ maslovCostVal_gaussianPossibilityProfile μ S x
  rw [hcost, infCostPushforward_gaussianQuadraticCost μ hS hA, maslovExpVal_coe,
    gaussianPossibilityProfile_def]

end GaussianQuadraticMarginals

end ProbabilityTheory
