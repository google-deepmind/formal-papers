module

public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Continuous-Time Group-Action Markov Chains and Spectral Mixing

Continuous-time symmetric Markov chains induced by a transitive action of a finite group `Γ` on a
nonempty finite set `X` with jump-rate function `c : Γ → ℝ`, including:

* the uniform distribution `uniformDist`, constant-one vector `constOneEuclidean`, and isometric
  permutation action `permAction` on `EuclideanSpace 𝕜 X` (`[RCLike 𝕜]`, covering both `ℝ` and `ℂ`),
* the group-action generator `groupActionGenerator`, positive-semidefinite Laplacian
  `groupActionLaplacian`, exponential semigroup `groupActionSemigroup`, and worst-case continuous-
  time total-variation distance `ctTvDist` and mixing time `ctMixingTime` (bridged to
  `Matrix.ctmcMaxTvDist` and `Matrix.ctmcMixingTime`),
* the transitive projection-trace identity
  `(Fintype.card X : ℝ) * ‖U.starProjection (EuclideanSpace.basisFun X 𝕜 x)‖ ^ 2 = finrank 𝕜 U`
  for any `Γ`-invariant subspace `U`,
* the Diaconis / Hermon–Kozma–Salez spectral mixing inequality
  `4 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2`
  `≤ ∑ i, finrank 𝕜 (W i) * exp (-2 * t * lam i)`
  in unified `[RCLike 𝕜]`, real, complex, and isotypic-multiplicity forms, with the resulting
  mixing-time upper bound `ctMixingTime X c ≤ t`,
* concrete sharp positive (`swapRateFinTwo` on `Equiv.Perm (Fin 2)`) and non-mixing negative
  (`0` rate on `Equiv.Perm (Fin 2)`) witnesses.

## Main declarations

* `ProbabilityTheory.uniformDist`, `ProbabilityTheory.isProbDist_uniformDist`,
  `ProbabilityTheory.constOneEuclidean`, `ProbabilityTheory.permAction`.
* `ProbabilityTheory.groupActionGenerator`, `ProbabilityTheory.groupActionGenerator_mulVec`,
  `ProbabilityTheory.isMarkovGenerator_groupActionGenerator`,
  `ProbabilityTheory.isSymm_groupActionGenerator`, `ProbabilityTheory.groupActionLaplacian`,
  `ProbabilityTheory.isSymmetric_groupActionLaplacian`,
  `ProbabilityTheory.inner_groupActionLaplacian_self`,
  `ProbabilityTheory.inner_groupActionLaplacian_self_nonneg`.
* `ProbabilityTheory.groupActionSemigroup`, `ProbabilityTheory.isSymm_groupActionSemigroup`,
  `ProbabilityTheory.isStochasticMatrix_groupActionSemigroup`,
  `ProbabilityTheory.mem_doublyStochastic_groupActionSemigroup`,
  `ProbabilityTheory.uniformDist_vecMul_groupActionSemigroup`,
  `ProbabilityTheory.groupActionSemigroupLin`, `ProbabilityTheory.ctTvDist`,
  `ProbabilityTheory.ctTvDist_eq_ctmcMaxTvDist`, `ProbabilityTheory.ctMixingTime`,
  `ProbabilityTheory.ctMixingTime_eq_ctmcMixingTime`.
* `ProbabilityTheory.permAction_starProjection_comm`,
  `ProbabilityTheory.card_mul_norm_sq_starProjection_basisFun_eq_finrank`,
  `ProbabilityTheory.norm_sq_groupActionSemigroupLin_starProjection_le`.
* `ProbabilityTheory.card_mul_sq_l2Dist_groupActionSemigroup_le`,
  `ProbabilityTheory.four_mul_sq_tvDistVec_groupActionSemigroup_le`,
  `ProbabilityTheory.four_mul_sq_tvDistVec_groupActionSemigroup_le_real`,
  `ProbabilityTheory.four_mul_sq_tvDistVec_groupActionSemigroup_le_complex`,
  `ProbabilityTheory.four_mul_sq_tvDistVec_groupActionSemigroup_le_isotypic`,
  `ProbabilityTheory.ctTvDist_le_of_spectral_bound`,
  `ProbabilityTheory.ctMixingTime_le_of_spectral_bound`.
* `ProbabilityTheory.swapRateFinTwo`, `ProbabilityTheory.groupActionGenerator_swapRateFinTwo`,
  `ProbabilityTheory.ctTvDist_swapRateFinTwo`, `ProbabilityTheory.ctMixingTime_swapRateFinTwo`,
  `ProbabilityTheory.four_mul_sq_tvDistVec_swapRateFinTwo_eq_spectral_bound`,
  `ProbabilityTheory.ctTvDist_zero_rate_finTwo`.
-/

@[expose] public section

open scoped BigOperators Matrix InnerProductSpace
open Finset

namespace ProbabilityTheory

/-! ### 1. Uniform distribution, constant-one vector, and isometric permutation action -/

section UniformAndAction

/-- The uniform distribution `x ↦ |X|⁻¹` on a finite type `X`. -/
noncomputable def uniformDist (X : Type*) [Fintype X] : X → ℝ :=
  fun _ ↦ (Fintype.card X : ℝ)⁻¹

/-- Definitional expansion of `ProbabilityTheory.uniformDist`. -/
lemma uniformDist_def (X : Type*) [Fintype X] :
    uniformDist X = fun _ ↦ (Fintype.card X : ℝ)⁻¹ := rfl

@[simp, grind =] lemma uniformDist_apply (X : Type*) [Fintype X] (x : X) :
    uniformDist X x = (Fintype.card X : ℝ)⁻¹ := rfl

/-- On a nonempty finite type, `uniformDist X` is a probability distribution. -/
theorem isProbDist_uniformDist (X : Type*) [Fintype X] [Nonempty X] :
    IsProbDist (uniformDist X) := by
  refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  simp only [uniformDist_apply, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The all-ones vector in `EuclideanSpace 𝕜 X`. -/
noncomputable def constOneEuclidean (𝕜 : Type*) [RCLike 𝕜] (X : Type*) :
    EuclideanSpace 𝕜 X :=
  WithLp.toLp 2 (fun _ : X ↦ (1 : 𝕜))

/-- Definitional expansion of `ProbabilityTheory.constOneEuclidean`. -/
lemma constOneEuclidean_def (𝕜 : Type*) [RCLike 𝕜] (X : Type*) :
    constOneEuclidean 𝕜 X = WithLp.toLp 2 (fun _ : X ↦ (1 : 𝕜)) := rfl

@[simp, grind =] lemma constOneEuclidean_apply (𝕜 : Type*) [RCLike 𝕜] (X : Type*)
    (x : X) : constOneEuclidean 𝕜 X x = 1 := rfl

/-- Squared Euclidean norm of the all-ones vector equals `|X|`. -/
lemma norm_sq_constOneEuclidean (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [Fintype X] :
    ‖constOneEuclidean 𝕜 X‖ ^ 2 = (Fintype.card X : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [constOneEuclidean_apply]

/-- Inner product with `constOneEuclidean` sums the coordinates. -/
lemma inner_constOneEuclidean_left {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [Fintype X]
    (v : EuclideanSpace 𝕜 X) : ⟪constOneEuclidean 𝕜 X, v⟫_𝕜 = ∑ x : X, v x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, constOneEuclidean_apply]

/-- Inner product with `constOneEuclidean` on the right sums the conjugates of the coordinates. -/
lemma inner_constOneEuclidean_right {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [Fintype X]
    (v : EuclideanSpace 𝕜 X) : ⟪v, constOneEuclidean 𝕜 X⟫_𝕜 = ∑ x : X, star (v x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, constOneEuclidean_apply]

/-- The left permutation action `(permAction 𝕜 g f) x = f (g⁻¹ • x)` as a linear isometry
equivalence on `EuclideanSpace 𝕜 X`. -/
noncomputable def permAction (𝕜 : Type*) [RCLike 𝕜] {Γ X : Type*} [Group Γ] [Fintype X]
    [MulAction Γ X] (g : Γ) : EuclideanSpace 𝕜 X ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 X where
  toFun f := WithLp.toLp 2 (fun x : X ↦ f (g⁻¹ • x))
  invFun f := WithLp.toLp 2 (fun x : X ↦ f (g • x))
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f₁ f₂ := by ext x; simp
  map_smul' a f := by ext x; simp
  norm_map' f := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ ↦ rfl

/-- Definitional evaluation of `ProbabilityTheory.permAction`. -/
@[simp, grind =] lemma permAction_apply {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] (g : Γ) (f : EuclideanSpace 𝕜 X) (x : X) :
    permAction 𝕜 g f x = f (g⁻¹ • x) := rfl

lemma permAction_symm_apply {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] (g : Γ) (f : EuclideanSpace 𝕜 X) (x : X) :
    (permAction 𝕜 g).symm f x = f (g • x) := rfl

@[simp] lemma permAction_symm {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] (g : Γ) :
    (permAction 𝕜 g).symm = permAction (X := X) 𝕜 g⁻¹ := by
  ext f x; simp [permAction_symm_apply]

@[simp] lemma permAction_one {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] :
    (permAction 𝕜 (1 : Γ) : EuclideanSpace 𝕜 X ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 X) =
      LinearIsometryEquiv.refl 𝕜 (EuclideanSpace 𝕜 X) := by
  ext f x; simp

lemma permAction_mul {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] (g h : Γ) (f : EuclideanSpace 𝕜 X) :
    permAction 𝕜 (g * h) f = permAction 𝕜 g (permAction 𝕜 h f) := by
  ext x; simp [mul_smul]

@[simp] lemma permAction_constOneEuclidean {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] (g : Γ) :
    permAction 𝕜 g (constOneEuclidean 𝕜 X) = constOneEuclidean 𝕜 X := by
  ext x; simp

/-- The permutation action moves standard basis vectors by `g • x`. -/
@[simp] lemma permAction_basisFun {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] (g : Γ) (x : X) :
    permAction 𝕜 g (EuclideanSpace.basisFun X 𝕜 x) = EuclideanSpace.basisFun X 𝕜 (g • x) := by
  classical
  ext y
  simp only [permAction_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hiff : g⁻¹ • y = x ↔ y = g • x := by
    constructor
    · intro h; rw [← h, smul_inv_smul]
    · intro h; rw [h, inv_smul_smul]
  by_cases h : g⁻¹ • y = x
  · simp [hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Adjoint identity for `permAction`: `⟪permAction 𝕜 g u, v⟫ = ⟪u, permAction 𝕜 g⁻¹ v⟫`. -/
lemma inner_permAction_left {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] (g : Γ) (u v : EuclideanSpace 𝕜 X) :
    ⟪permAction 𝕜 g u, v⟫_𝕜 = ⟪u, permAction 𝕜 g⁻¹ v⟫_𝕜 := by
  have h := (permAction 𝕜 g⁻¹).inner_map_map (permAction 𝕜 g u) v
  simpa [← permAction_mul] using h.symm

end UniformAndAction

/-! ### 2. Group-action Markov generator, Laplacian, and exponential semigroup -/

section GeneratorBasic
variable {Γ X : Type*} [Group Γ] [Fintype Γ] [DecidableEq X] [MulAction Γ X]

/-- Continuous-time Markov generator matrix on `X` induced by a `Γ`-action with jump-rate function
`c : Γ → ℝ`, corresponding to `(L f)(x) = ∑ g : Γ, c g * (f (g⁻¹ • x) - f x)`. -/
noncomputable def groupActionGenerator (c : Γ → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦
    (∑ g : Γ, if g⁻¹ • x = y then c g else 0) - if x = y then ∑ g : Γ, c g else 0

/-- Definitional expansion of `ProbabilityTheory.groupActionGenerator`. -/
lemma groupActionGenerator_def (c : Γ → ℝ) :
    groupActionGenerator (X := X) c = Matrix.of fun x y ↦
      (∑ g : Γ, if g⁻¹ • x = y then c g else 0) - if x = y then ∑ g : Γ, c g else 0 := rfl

@[simp, grind =] lemma groupActionGenerator_apply (c : Γ → ℝ) (x y : X) :
    groupActionGenerator c x y =
      (∑ g : Γ, if g⁻¹ • x = y then c g else 0) - if x = y then ∑ g : Γ, c g else 0 := rfl

/-- For symmetric jump rates `c g⁻¹ = c g`, `groupActionGenerator c` is a symmetric matrix. -/
theorem isSymm_groupActionGenerator {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g) :
    (groupActionGenerator (X := X) c).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, groupActionGenerator_apply]
  congr 1
  · refine Fintype.sum_equiv (Equiv.inv Γ) _ _ fun g ↦ ?_
    have hiff : g⁻¹ • y = x ↔ g • x = y := by
      constructor
      · intro h; rw [← h, smul_inv_smul]
      · intro h; rw [← h, inv_smul_smul]
    simp only [Equiv.inv_apply, inv_inv, hc_symm g, hiff]
  · simp [eq_comm]

end GeneratorBasic

section GeneratorFinite
variable {Γ X : Type*} [Group Γ] [Fintype Γ] [Fintype X] [DecidableEq X] [MulAction Γ X]

/-- Action of `groupActionGenerator c` on observables `f : X → ℝ`:
`(L f)(x) = ∑ g : Γ, c g * (f (g⁻¹ • x) - f x)`. -/
theorem groupActionGenerator_mulVec (c : Γ → ℝ) (f : X → ℝ) (x : X) :
    (groupActionGenerator c *ᵥ f) x = ∑ g : Γ, c g * (f (g⁻¹ • x) - f x) := by
  simp only [Matrix.mulVec, dotProduct, groupActionGenerator_apply, sub_mul, sum_sub_distrib]
  have h1 : ∑ y : X, (∑ g : Γ, if g⁻¹ • x = y then c g else 0) * f y =
      ∑ g : Γ, c g * f (g⁻¹ • x) := by
    calc ∑ y : X, (∑ g : Γ, if g⁻¹ • x = y then c g else 0) * f y
        = ∑ y : X, ∑ g : Γ, if g⁻¹ • x = y then c g * f y else 0 := by
          refine sum_congr rfl fun y _ ↦ ?_
          rw [sum_mul]
          exact sum_congr rfl fun g _ ↦ by split_ifs <;> simp
      _ = ∑ g : Γ, ∑ y : X, if g⁻¹ • x = y then c g * f y else 0 := sum_comm
      _ = ∑ g : Γ, c g * f (g⁻¹ • x) := sum_congr rfl fun g _ ↦ by simp
  have h2 : ∑ y : X, (if x = y then ∑ g : Γ, c g else 0) * f y = ∑ g : Γ, c g * f x := by
    calc ∑ y : X, (if x = y then ∑ g : Γ, c g else 0) * f y
        = ∑ y : X, if x = y then (∑ g : Γ, c g) * f y else 0 :=
          sum_congr rfl fun y _ ↦ by split_ifs <;> simp
      _ = (∑ g : Γ, c g) * f x := by simp
      _ = ∑ g : Γ, c g * f x := sum_mul _ _ _
  rw [h1, h2, ← sum_sub_distrib]
  exact sum_congr rfl fun g _ ↦ by ring

/-- Every row of `groupActionGenerator c` sums to `0`. -/
theorem sum_groupActionGenerator_row (c : Γ → ℝ) (x : X) :
    ∑ y : X, groupActionGenerator c x y = 0 := by
  have h := groupActionGenerator_mulVec c (fun _ : X ↦ (1 : ℝ)) x
  simpa [Matrix.mulVec, dotProduct] using h

/-- The constant-one function is annihilated by `groupActionGenerator c`. -/
theorem groupActionGenerator_mulVec_one (c : Γ → ℝ) :
    groupActionGenerator c *ᵥ (fun _ : X ↦ (1 : ℝ)) = 0 := by
  ext x; simp [groupActionGenerator_mulVec]

/-- For nonnegative jump rates `c`, `groupActionGenerator c` is a conservative Markov generator. -/
theorem isMarkovGenerator_groupActionGenerator {c : Γ → ℝ} (hc_nonneg : ∀ g, 0 ≤ c g) :
    (groupActionGenerator (X := X) c).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun x y hxy ↦ ?_, sum_groupActionGenerator_row c⟩
  simp only [groupActionGenerator_apply, hxy, ↓reduceIte, sub_zero]
  exact sum_nonneg fun g _ ↦ by split_ifs <;> [exact hc_nonneg g; exact le_rfl]

/-- For symmetric jump rates `c`, every column of `groupActionGenerator c` sums to `0`. -/
theorem sum_groupActionGenerator_col {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g) (y : X) :
    ∑ x : X, groupActionGenerator c x y = 0 := by
  have hsymm := isSymm_groupActionGenerator (X := X) hc_symm
  calc ∑ x : X, groupActionGenerator c x y
      = ∑ x : X, groupActionGenerator c y x :=
        sum_congr rfl fun x _ ↦ by simpa using congr_fun (congr_fun hsymm y) x
    _ = 0 := sum_groupActionGenerator_row c y

/-- For symmetric jump rates `c`, `uniformDist X ᵥ* groupActionGenerator c = 0`. -/
theorem uniformDist_vecMul_groupActionGenerator {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g) :
    uniformDist X ᵥ* groupActionGenerator c = 0 := by
  ext y
  simp only [Matrix.vecMul, dotProduct, uniformDist_apply, Pi.zero_apply, ← mul_sum,
    sum_groupActionGenerator_col hc_symm y, mul_zero]

end GeneratorFinite

section Laplacian
variable {Γ X : Type*} [Group Γ] [Fintype Γ] [Fintype X] [MulAction Γ X]

/-- The group-action Laplacian `-L` acting on `EuclideanSpace 𝕜 X`:
`(groupActionLaplacian 𝕜 c v) x = ∑ g : Γ, (c g : 𝕜) * (v x - v (g⁻¹ • x))`. -/
noncomputable def groupActionLaplacian (𝕜 : Type*) [RCLike 𝕜] (c : Γ → ℝ) :
    EuclideanSpace 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 X :=
  ∑ g : Γ, (c g : 𝕜) • (LinearMap.id - (permAction 𝕜 g).toLinearMap)

/-- Definitional expansion of `ProbabilityTheory.groupActionLaplacian`. -/
lemma groupActionLaplacian_def (𝕜 : Type*) [RCLike 𝕜] (c : Γ → ℝ) :
    groupActionLaplacian (X := X) 𝕜 c =
      ∑ g : Γ, (c g : 𝕜) • (LinearMap.id - (permAction 𝕜 g).toLinearMap) := rfl

@[simp, grind =] lemma groupActionLaplacian_apply {𝕜 : Type*} [RCLike 𝕜] (c : Γ → ℝ)
    (v : EuclideanSpace 𝕜 X) (x : X) :
    groupActionLaplacian 𝕜 c v x = ∑ g : Γ, (c g : 𝕜) * (v x - v (g⁻¹ • x)) := by
  simp only [groupActionLaplacian_def, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply]
  change (∑ g : Γ, (c g : 𝕜) • (v - permAction 𝕜 g v)).ofLp x = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact sum_congr rfl fun g _ ↦ rfl

/-- The all-ones vector lies in the kernel of `groupActionLaplacian 𝕜 c`. -/
@[simp] lemma groupActionLaplacian_constOneEuclidean {𝕜 : Type*} [RCLike 𝕜] (c : Γ → ℝ) :
    groupActionLaplacian 𝕜 c (constOneEuclidean 𝕜 X) = 0 := by
  ext x; simp

/-- Every `Γ`-invariant subspace of `EuclideanSpace 𝕜 X` is invariant under
`groupActionLaplacian 𝕜 c`. -/
theorem groupActionLaplacian_mem_of_permAction_mem {𝕜 : Type*} [RCLike 𝕜] (c : Γ → ℝ)
    {U : Submodule 𝕜 (EuclideanSpace 𝕜 X)} (hU : ∀ g : Γ, ∀ v ∈ U, permAction 𝕜 g v ∈ U)
    {v : EuclideanSpace 𝕜 X} (hv : v ∈ U) : groupActionLaplacian 𝕜 c v ∈ U := by
  rw [groupActionLaplacian_def, LinearMap.sum_apply]
  exact U.sum_mem fun g _ ↦ U.smul_mem _ (U.sub_mem hv (hU g v hv))

/-- For symmetric jump rates `c`, `groupActionLaplacian 𝕜 c` is self-adjoint (`IsSymmetric`). -/
theorem isSymmetric_groupActionLaplacian {𝕜 : Type*} [RCLike 𝕜] {c : Γ → ℝ}
    (hc_symm : ∀ g, c g⁻¹ = c g) : (groupActionLaplacian (X := X) 𝕜 c).IsSymmetric := by
  intro u v
  simp only [groupActionLaplacian_def, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.id_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, RCLike.conj_ofReal, mul_sub,
    sum_sub_distrib]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv Γ) _ _ fun g ↦ ?_
  simpa [Equiv.inv_apply, hc_symm g] using
    congrArg ((c g : 𝕜) * ·) (inner_permAction_left (𝕜 := 𝕜) g u v)

/-- Dirichlet-form identity for symmetric jump rates:
`RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜`
`= (1 / 2) * ∑ g, c g * ∑ x, ‖v x - v (g⁻¹ • x)‖ ^ 2`. -/
theorem re_inner_groupActionLaplacian_self {𝕜 : Type*} [RCLike 𝕜] {c : Γ → ℝ}
    (hc_symm : ∀ g, c g⁻¹ = c g) (v : EuclideanSpace 𝕜 X) :
    RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜 =
      (1 / 2 : ℝ) * ∑ g : Γ, c g * ∑ x : X, ‖v x - v (g⁻¹ • x)‖ ^ 2 := by
  have h1 : ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜 =
      ∑ g : Γ, (c g : 𝕜) * ∑ x : X, star (v x) * (v x - v (g⁻¹ • x)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, groupActionLaplacian_apply, Pi.star_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  have h2 : ∑ g : Γ, (c g : 𝕜) * ∑ x : X, star (v x) * (v x - v (g⁻¹ • x)) =
      ∑ g : Γ, (c g : 𝕜) * ∑ x : X, star (v (g⁻¹ • x)) * (v (g⁻¹ • x) - v x) := by
    refine Fintype.sum_equiv (Equiv.inv Γ) _ _ fun g ↦ ?_
    simp only [Equiv.inv_apply, hc_symm g]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun x ↦ ?_
    simp
  have hdouble : (2 : ℝ) * RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜 =
      ∑ g : Γ, c g * ∑ x : X, ‖v x - v (g⁻¹ • x)‖ ^ 2 := by
    have hsum : ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜 + ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜 =
        ∑ g : Γ, (c g : 𝕜) * ∑ x : X, (star (v x - v (g⁻¹ • x)) * (v x - v (g⁻¹ • x))) := by
      conv_lhs => rw [h1]; arg 2; rw [h2]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun x _ ↦ ?_
      rw [star_sub]
      ring
    have hre := congrArg (RCLike.re : 𝕜 → ℝ) hsum
    rw [map_add, ← two_mul, map_sum] at hre
    refine hre.trans (sum_congr rfl fun g _ ↦ ?_)
    rw [RCLike.re_ofReal_mul, map_sum]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  linarith

/-- Real Dirichlet-form identity for symmetric jump rates:
`⟪v, groupActionLaplacian ℝ c v⟫_ℝ = (1 / 2) * ∑ g, c g * ∑ x, (v x - v (g⁻¹ • x)) ^ 2`. -/
theorem inner_groupActionLaplacian_self {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (v : EuclideanSpace ℝ X) :
    ⟪v, groupActionLaplacian ℝ c v⟫_ℝ =
      (1 / 2 : ℝ) * ∑ g : Γ, c g * ∑ x : X, (v x - v (g⁻¹ • x)) ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs] using re_inner_groupActionLaplacian_self (𝕜 := ℝ) hc_symm v

/-- Positive semidefiniteness of `groupActionLaplacian 𝕜 c` (equivalently negative semidefiniteness
of `groupActionGenerator c`) for nonnegative symmetric jump rates. -/
theorem re_inner_groupActionLaplacian_self_nonneg {𝕜 : Type*} [RCLike 𝕜] {c : Γ → ℝ}
    (hc_nonneg : ∀ g, 0 ≤ c g) (hc_symm : ∀ g, c g⁻¹ = c g) (v : EuclideanSpace 𝕜 X) :
    0 ≤ RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜 := by
  rw [re_inner_groupActionLaplacian_self hc_symm]
  exact mul_nonneg (by norm_num) (sum_nonneg fun g _ ↦
    mul_nonneg (hc_nonneg g) (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Real positive semidefiniteness of `groupActionLaplacian ℝ c`. -/
theorem inner_groupActionLaplacian_self_nonneg {c : Γ → ℝ} (hc_nonneg : ∀ g, 0 ≤ c g)
    (hc_symm : ∀ g, c g⁻¹ = c g) (v : EuclideanSpace ℝ X) :
    0 ≤ ⟪v, groupActionLaplacian ℝ c v⟫_ℝ :=
  re_inner_groupActionLaplacian_self_nonneg (𝕜 := ℝ) hc_nonneg hc_symm v

end Laplacian

section Semigroup
variable {Γ X : Type*} [Group Γ] [Fintype Γ] [Fintype X] [DecidableEq X] [MulAction Γ X]

/-- Over `ℝ`, `groupActionLaplacian ℝ c` equals `-groupActionGenerator c` via `mulVec`. -/
lemma groupActionLaplacian_real_eq_neg_mulVec (c : Γ → ℝ) (v : EuclideanSpace ℝ X) (x : X) :
    groupActionLaplacian ℝ c v x = -(groupActionGenerator c *ᵥ v.ofLp) x := by
  rw [groupActionLaplacian_apply, groupActionGenerator_mulVec, ← sum_neg_distrib]
  exact sum_congr rfl fun g _ ↦ by simp only [RCLike.ofReal_real_eq_id, id_eq]; ring

/-- Over any `[RCLike 𝕜]`, `groupActionLaplacian 𝕜 c` matches the negated real generator matrix. -/
lemma map_groupActionGenerator_mulVec {𝕜 : Type*} [RCLike 𝕜] (c : Γ → ℝ)
    (v : EuclideanSpace 𝕜 X) (x : X) :
    ((groupActionGenerator c).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v.ofLp) x =
      -(groupActionLaplacian 𝕜 c v x) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, groupActionGenerator_apply,
    RCLike.ofReal_sub, sub_mul, sum_sub_distrib, groupActionLaplacian_apply]
  have h1 : ∑ y : X, (RCLike.ofReal (∑ g : Γ, if g⁻¹ • x = y then c g else 0) : 𝕜) * v y =
      ∑ g : Γ, (c g : 𝕜) * v (g⁻¹ • x) := by
    calc ∑ y : X, (RCLike.ofReal (∑ g : Γ, if g⁻¹ • x = y then c g else 0) : 𝕜) * v y
        = ∑ y : X, ∑ g : Γ, if g⁻¹ • x = y then (c g : 𝕜) * v y else 0 := by
          refine sum_congr rfl fun y _ ↦ ?_
          rw [RCLike.ofReal_sum, sum_mul]
          exact sum_congr rfl fun g _ ↦ by split_ifs <;> simp
      _ = ∑ g : Γ, ∑ y : X, if g⁻¹ • x = y then (c g : 𝕜) * v y else 0 := sum_comm
      _ = ∑ g : Γ, (c g : 𝕜) * v (g⁻¹ • x) := sum_congr rfl fun g _ ↦ by simp
  have h2 : ∑ y : X, (RCLike.ofReal (if x = y then ∑ g : Γ, c g else 0) : 𝕜) * v y =
      ∑ g : Γ, (c g : 𝕜) * v x := by
    calc ∑ y : X, (RCLike.ofReal (if x = y then ∑ g : Γ, c g else 0) : 𝕜) * v y
        = ∑ y : X, if x = y then (∑ g : Γ, (c g : 𝕜)) * v y else 0 :=
          sum_congr rfl fun y _ ↦ by split_ifs <;> simp
      _ = (∑ g : Γ, (c g : 𝕜)) * v x := by simp
      _ = ∑ g : Γ, (c g : 𝕜) * v x := sum_mul _ _ _
  rw [h1, h2, ← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun g _ ↦ by ring

/-- Transition semigroup `P_t = exp (t • groupActionGenerator c)` of the continuous-time
group-action Markov chain. -/
noncomputable def groupActionSemigroup (c : Γ → ℝ) (t : ℝ) : Matrix X X ℝ :=
  NormedSpace.exp (t • groupActionGenerator c)

/-- Definitional expansion of `ProbabilityTheory.groupActionSemigroup`. -/
lemma groupActionSemigroup_def (c : Γ → ℝ) (t : ℝ) :
    groupActionSemigroup (X := X) c t = NormedSpace.exp (t • groupActionGenerator c) := rfl

@[simp] lemma groupActionSemigroup_zero (c : Γ → ℝ) :
    groupActionSemigroup (X := X) c 0 = 1 := by
  simp [groupActionSemigroup_def]

/-- Semigroup law `P_{s + t} = P_s * P_t`. -/
theorem groupActionSemigroup_add (c : Γ → ℝ) (s t : ℝ) :
    groupActionSemigroup (X := X) c (s + t) =
      groupActionSemigroup c s * groupActionSemigroup c t :=
  Matrix.exp_add_smul (groupActionGenerator c) s t

/-- For symmetric jump rates, `groupActionSemigroup c t` is a symmetric matrix for all `t : ℝ`. -/
theorem isSymm_groupActionSemigroup {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g) (t : ℝ) :
    (groupActionSemigroup (X := X) c t).IsSymm :=
  ((isSymm_groupActionGenerator hc_symm).smul t).exp

/-- For nonnegative jump rates and `0 ≤ t`, `groupActionSemigroup c t` is row-stochastic. -/
theorem isStochasticMatrix_groupActionSemigroup {c : Γ → ℝ} (hc_nonneg : ∀ g, 0 ≤ c g)
    {t : ℝ} (ht : 0 ≤ t) : IsStochasticMatrix (groupActionSemigroup (X := X) c t) :=
  Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_groupActionGenerator hc_nonneg) ht

/-- For nonnegative symmetric jump rates and `0 ≤ t`, `groupActionSemigroup c t` is doubly
stochastic. -/
theorem mem_doublyStochastic_groupActionSemigroup {c : Γ → ℝ} (hc_nonneg : ∀ g, 0 ≤ c g)
    (hc_symm : ∀ g, c g⁻¹ = c g) {t : ℝ} (ht : 0 ≤ t) :
    groupActionSemigroup (X := X) c t ∈ doublyStochastic ℝ X := by
  have hstoch := isStochasticMatrix_groupActionSemigroup (X := X) hc_nonneg ht
  have hsymm := isSymm_groupActionSemigroup (X := X) hc_symm t
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨hstoch.nonneg, hstoch.row_sum, fun y ↦ ?_⟩
  calc ∑ x : X, groupActionSemigroup c t x y
      = ∑ x : X, groupActionSemigroup c t y x :=
        sum_congr rfl fun x _ ↦ by simpa using congr_fun (congr_fun hsymm y) x
    _ = 1 := hstoch.row_sum y

/-- For symmetric jump rates, the uniform distribution is stationary for
`groupActionSemigroup c t`. -/
theorem uniformDist_vecMul_groupActionSemigroup {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (t : ℝ) : uniformDist X ᵥ* groupActionSemigroup c t = uniformDist X :=
  Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero
    (uniformDist_vecMul_groupActionGenerator hc_symm) t

/-- Linear action of `groupActionSemigroup c t` on `EuclideanSpace 𝕜 X`. -/
noncomputable def groupActionSemigroupLin (𝕜 : Type*) [RCLike 𝕜] (c : Γ → ℝ) (t : ℝ) :
    EuclideanSpace 𝕜 X →ₗ[𝕜] EuclideanSpace 𝕜 X where
  toFun v := WithLp.toLp 2 ((groupActionSemigroup c t).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v.ofLp)
  map_add' u v := by ext x; simp [Matrix.mulVec_add]
  map_smul' a v := by ext x; simp [Matrix.mulVec_smul]

/-- Definitional expansion of `ProbabilityTheory.groupActionSemigroupLin`. -/
lemma groupActionSemigroupLin_def {𝕜 : Type*} [RCLike 𝕜] (c : Γ → ℝ) (t : ℝ)
    (v : EuclideanSpace 𝕜 X) :
    groupActionSemigroupLin 𝕜 c t v =
      WithLp.toLp 2 ((groupActionSemigroup c t).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v.ofLp) := rfl

@[simp, grind =] lemma groupActionSemigroupLin_apply {𝕜 : Type*} [RCLike 𝕜] (c : Γ → ℝ)
    (t : ℝ) (v : EuclideanSpace 𝕜 X) (x : X) :
    groupActionSemigroupLin 𝕜 c t v x = ∑ y : X, (groupActionSemigroup c t x y : 𝕜) * v y := by
  simp [groupActionSemigroupLin, Matrix.mulVec, dotProduct]

private lemma exp_smul_map_mulVec_of_mulVec_eq_smul {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix X X ℝ) (t μ : ℝ) (v : X → 𝕜)
    (hv : A.map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v = (μ : 𝕜) • v) :
    (NormedSpace.exp (t • A)).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v =
      (Real.exp (t * μ) : 𝕜) • v := by
  have hpow : ∀ n : ℕ, ((t • A) ^ n).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v =
      (((t * μ) ^ n : ℝ) : 𝕜) • v := by
    intro n
    induction n with
    | zero => ext x; simp
    | succ k ih =>
      have hmul : ((t • A) ^ (k + 1)).map (RCLike.ofReal : ℝ → 𝕜) =
          (t • A).map (RCLike.ofReal : ℝ → 𝕜) * ((t • A) ^ k).map (RCLike.ofReal : ℝ → 𝕜) := by
        rw [pow_succ']
        simpa [RingHom.mapMatrix_apply] using
          map_mul (algebraMap ℝ 𝕜).mapMatrix (t • A) ((t • A) ^ k)
      have hstep : (t • A).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v = ((t * μ : ℝ) : 𝕜) • v := by
        have hsmul : (t • A).map (RCLike.ofReal : ℝ → 𝕜) =
            (t : 𝕜) • A.map (RCLike.ofReal : ℝ → 𝕜) := by
          ext i j; simp
        rw [hsmul, Matrix.smul_mulVec, hv, smul_smul, ← map_mul]
      rw [hmul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hstep, smul_smul,
        ← map_mul, pow_succ]
  let act : Matrix X X ℝ →+ (X → 𝕜) :=
    ⟨⟨fun M ↦ M.map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v, by ext x; simp⟩,
      fun M N ↦ by ext x; simp [Matrix.mulVec, dotProduct, add_mul, sum_add_distrib]⟩
  have hcont : Continuous act := continuous_pi fun x ↦
    continuous_finsetSum _ fun y _ ↦
      (RCLike.continuous_ofReal.comp (continuous_apply_apply x y)).mul continuous_const
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (t • A) ^ n)
      (NormedSpace.exp (t • A)) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  have hlhs : HasSum (fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹ * (t * μ) ^ n : ℝ) : 𝕜) • v)
      ((NormedSpace.exp (t • A)).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v) := by
    refine (hexp.map act hcont).congr_fun fun n ↦ ?_
    change (((n.factorial : ℝ)⁻¹ * (t * μ) ^ n : ℝ) : 𝕜) • v =
      ((((n.factorial : ℝ)⁻¹) • (t • A) ^ n).map (RCLike.ofReal : ℝ → 𝕜)) *ᵥ v
    have hsm : (((n.factorial : ℝ)⁻¹) • (t • A) ^ n).map (RCLike.ofReal : ℝ → 𝕜) =
        (((n.factorial : ℝ)⁻¹ : ℝ) : 𝕜) • ((t • A) ^ n).map (RCLike.ofReal : ℝ → 𝕜) := by
      ext i j; simp
    rw [hsm, Matrix.smul_mulVec, hpow n, smul_smul, ← map_mul]
  have hreal : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (t * μ) ^ n) (Real.exp (t * μ)) := by
    simpa [smul_eq_mul, Real.exp_eq_exp_ℝ] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t * μ)
  have hrhs : HasSum (fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹ * (t * μ) ^ n : ℝ) : 𝕜) • v)
      ((Real.exp (t * μ) : 𝕜) • v) :=
    (hreal.map (algebraMap ℝ 𝕜).toAddMonoidHom RCLike.continuous_ofReal).smul_const v
  exact hlhs.unique hrhs

/-- Action of `groupActionSemigroupLin 𝕜 c t` on eigenvectors of `groupActionLaplacian 𝕜 c`:
if `(-L) v = μ • v`, then `P_t v = exp (-t * μ) • v`. -/
theorem groupActionSemigroupLin_of_laplacian_eq_smul {𝕜 : Type*} [RCLike 𝕜] (c : Γ → ℝ)
    (t μ : ℝ) {v : EuclideanSpace 𝕜 X} (hv : groupActionLaplacian 𝕜 c v = (μ : 𝕜) • v) :
    groupActionSemigroupLin 𝕜 c t v = (Real.exp (-t * μ) : 𝕜) • v := by
  have hmul : (groupActionGenerator c).map (RCLike.ofReal : ℝ → 𝕜) *ᵥ v.ofLp =
      ((-μ : ℝ) : 𝕜) • v.ofLp := by
    ext x
    rw [map_groupActionGenerator_mulVec, hv]
    simp [RCLike.real_smul_eq_coe_mul]
  have h := exp_smul_map_mulVec_of_mulVec_eq_smul (groupActionGenerator c) t (-μ) v.ofLp hmul
  ext x
  have hx := congr_fun h x
  simpa [groupActionSemigroupLin, groupActionSemigroup_def, mul_neg, neg_mul,
    RCLike.real_smul_eq_coe_mul] using hx

/-- The semigroup fixes the all-ones vector. -/
@[simp] lemma groupActionSemigroupLin_constOneEuclidean {𝕜 : Type*} [RCLike 𝕜] (c : Γ → ℝ)
    (t : ℝ) : groupActionSemigroupLin 𝕜 c t (constOneEuclidean 𝕜 X) = constOneEuclidean 𝕜 X := by
  have h := groupActionSemigroupLin_of_laplacian_eq_smul (𝕜 := 𝕜) c t 0
    (by simp : groupActionLaplacian 𝕜 c (constOneEuclidean 𝕜 X) = ((0 : ℝ) : 𝕜) • _)
  simpa using h

end Semigroup

/-! ### 3. Worst-case continuous-time TV distance and mixing time -/

section ContinuousTimeMixing
variable {Γ : Type*} (X : Type*) [Group Γ] [Fintype Γ] [Fintype X] [DecidableEq X] [MulAction Γ X]

/-- Worst-case continuous-time total-variation distance to the uniform distribution at time `t`:
`sup_{x ∈ X} tvDistVec (groupActionSemigroup c t x) (uniformDist X)`. -/
noncomputable def ctTvDist [Nonempty X] (c : Γ → ℝ) (t : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun x : X ↦ tvDistVec (groupActionSemigroup c t x) (uniformDist X)

/-- Definitional expansion of `ProbabilityTheory.ctTvDist`. -/
lemma ctTvDist_def [Nonempty X] (c : Γ → ℝ) (t : ℝ) :
    ctTvDist X c t =
      univ.sup' univ_nonempty fun x : X ↦ tvDistVec (groupActionSemigroup c t x) (uniformDist X) :=
  rfl

lemma ctTvDist_nonneg [Nonempty X] (c : Γ → ℝ) (t : ℝ) : 0 ≤ ctTvDist X c t :=
  (tvDistVec_nonneg _ _).trans
    (le_sup' (f := fun x : X ↦ tvDistVec (groupActionSemigroup c t x) (uniformDist X))
      (mem_univ (Classical.arbitrary X)))

lemma tvDistVec_groupActionSemigroup_le_ctTvDist [Nonempty X] (c : Γ → ℝ) (t : ℝ) (x : X) :
    tvDistVec (groupActionSemigroup c t x) (uniformDist X) ≤ ctTvDist X c t :=
  le_sup' (f := fun y : X ↦ tvDistVec (groupActionSemigroup c t y) (uniformDist X)) (mem_univ x)

lemma ctTvDist_le_iff [Nonempty X] (c : Γ → ℝ) (t r : ℝ) :
    ctTvDist X c t ≤ r ↔
      ∀ x : X, tvDistVec (groupActionSemigroup c t x) (uniformDist X) ≤ r := by
  simp [ctTvDist_def, sup'_le_iff]

/-- Bridge to `Matrix.ctmcMaxTvDist`: `ctTvDist X c t` equals the worst-case CTMC TV distance over
all initial distributions. -/
theorem ctTvDist_eq_ctmcMaxTvDist [Nonempty X] (c : Γ → ℝ) (t : ℝ) :
    ctTvDist X c t = (groupActionGenerator (X := X) c).ctmcMaxTvDist (uniformDist X) t :=
  (Matrix.ctmcMaxTvDist_eq_sup' (groupActionGenerator c) (uniformDist X) t).symm

/-- For nonnegative symmetric jump rates, `t ↦ ctTvDist X c t` is antitone on `ℝ`. -/
theorem ctTvDist_antitone [Nonempty X] {c : Γ → ℝ} (hc_nonneg : ∀ g, 0 ≤ c g)
    (hc_symm : ∀ g, c g⁻¹ = c g) : Antitone (ctTvDist X c) := by
  intro s t hst
  rw [ctTvDist_eq_ctmcMaxTvDist, ctTvDist_eq_ctmcMaxTvDist]
  exact Matrix.ctmcMaxTvDist_antitone (isMarkovGenerator_groupActionGenerator hc_nonneg)
    (uniformDist_vecMul_groupActionGenerator hc_symm) hst

/-- For nonnegative jump rates and `0 ≤ t`, `ctTvDist X c t ≤ 1`. -/
theorem ctTvDist_le_one [Nonempty X] {c : Γ → ℝ} (hc_nonneg : ∀ g, 0 ≤ c g) {t : ℝ}
    (ht : 0 ≤ t) : ctTvDist X c t ≤ 1 := by
  rw [ctTvDist_eq_ctmcMaxTvDist]
  exact Matrix.ctmcMaxTvDist_le_one (isMarkovGenerator_groupActionGenerator hc_nonneg)
    (isProbDist_uniformDist X) ht

/-- Continuous-time total-variation mixing time at threshold `1 / 4`:
`sInf {t ≥ 0 | ∀ x, tvDistVec (groupActionSemigroup c t x) (uniformDist X) ≤ 1 / 4}`. -/
noncomputable def ctMixingTime (c : Γ → ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∀ x : X, tvDistVec (groupActionSemigroup c t x) (uniformDist X) ≤ 1 / 4}

/-- Definitional expansion of `ProbabilityTheory.ctMixingTime`. -/
lemma ctMixingTime_def (c : Γ → ℝ) :
    ctMixingTime X c =
      sInf {t : ℝ | 0 ≤ t ∧
        ∀ x : X, tvDistVec (groupActionSemigroup c t x) (uniformDist X) ≤ 1 / 4} := rfl

lemma ctMixingTime_nonneg (c : Γ → ℝ) : 0 ≤ ctMixingTime X c :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- Upper bound for `ctMixingTime` from a uniform `1 / 4` TV bound at time `t ≥ 0`. -/
theorem ctMixingTime_le_of_forall_le {c : Γ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x : X, tvDistVec (groupActionSemigroup c t x) (uniformDist X) ≤ 1 / 4) :
    ctMixingTime X c ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht, h⟩

/-- Bridge to `Matrix.ctmcMixingTime`: on a nonempty finite set `X`, `ctMixingTime X c` equals
`(groupActionGenerator c).ctmcMixingTime (uniformDist X) (1 / 4)`. -/
theorem ctMixingTime_eq_ctmcMixingTime [Nonempty X] (c : Γ → ℝ) :
    ctMixingTime X c =
      (groupActionGenerator (X := X) c).ctmcMixingTime (uniformDist X) (1 / 4) := by
  rw [ctMixingTime_def, Matrix.ctmcMixingTime_def]
  congr 1; ext t
  simp only [Set.mem_ofPred_eq, ← Matrix.ctmcMaxTvDist_le_iff, ← ctTvDist_eq_ctmcMaxTvDist,
    ctTvDist_le_iff]

end ContinuousTimeMixing

/-! ### 4. Projection equivariance, transitive trace identity, and spectral contraction -/

section ProjectionAndSpectralBound

/-- Orthogonal projection onto any `Γ`-invariant subspace commutes with `permAction 𝕜 g`. -/
theorem permAction_starProjection_comm {𝕜 : Type*} [RCLike 𝕜] {Γ X : Type*} [Group Γ]
    [Fintype X] [MulAction Γ X] {U : Submodule 𝕜 (EuclideanSpace 𝕜 X)}
    (hU : ∀ g : Γ, ∀ v ∈ U, permAction 𝕜 g v ∈ U) (g : Γ) (v : EuclideanSpace 𝕜 X) :
    permAction 𝕜 g (U.starProjection v) = U.starProjection (permAction 𝕜 g v) := by
  have hmap : U.map (permAction 𝕜 g).toLinearIsometry.toLinearMap = U := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩; exact hU g u hu
    · intro u hu
      exact ⟨permAction 𝕜 g⁻¹ u, hU g⁻¹ u hu, by
        change permAction 𝕜 g (permAction 𝕜 g⁻¹ u) = u
        rw [← permAction_mul, mul_inv_cancel, permAction_one]; rfl⟩
  have hproj := (permAction 𝕜 g).toLinearIsometry.map_starProjection U v
  simpa [hmap] using hproj

/-- **Transitive projection-trace identity**: for a transitive action of `Γ` on a finite set `X`
and any `Γ`-invariant subspace `U ≤ EuclideanSpace 𝕜 X`, the squared norm of the projection of a
Dirac basis vector `e_x` is constant in `x` and satisfies
`(|X| : ℝ) * ‖U.starProjection (basisFun X 𝕜 x)‖ ^ 2 = finrank 𝕜 U`. -/
theorem card_mul_norm_sq_starProjection_basisFun_eq_finrank {𝕜 : Type*} [RCLike 𝕜]
    {Γ X : Type*} [Group Γ] [Fintype X] [MulAction Γ X]
    [MulAction.IsPretransitive Γ X] (U : Submodule 𝕜 (EuclideanSpace 𝕜 X))
    (hU : ∀ g : Γ, ∀ v ∈ U, permAction 𝕜 g v ∈ U) (x : X) :
    (Fintype.card X : ℝ) * ‖U.starProjection (EuclideanSpace.basisFun X 𝕜 x)‖ ^ 2 =
      (Module.finrank 𝕜 U : ℝ) := by
  have hconst (y : X) : ‖U.starProjection (EuclideanSpace.basisFun X 𝕜 y)‖ ^ 2 =
      ‖U.starProjection (EuclideanSpace.basisFun X 𝕜 x)‖ ^ 2 := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Γ x y
    rw [← permAction_basisFun (𝕜 := 𝕜) g x, ← permAction_starProjection_comm hU g,
      (permAction 𝕜 g).norm_map]
  have hid_symm : (LinearMap.id : U →ₗ[𝕜] U).IsSymmetric := fun _ _ ↦ rfl
  let b : OrthonormalBasis (Fin (Module.finrank 𝕜 U)) 𝕜 U := hid_symm.eigenvectorBasis rfl
  have hproj_norm (y : X) : ‖U.starProjection (EuclideanSpace.basisFun X 𝕜 y)‖ ^ 2 =
      ∑ l : Fin (Module.finrank 𝕜 U),
        ‖⟪(b l : EuclideanSpace 𝕜 X), EuclideanSpace.basisFun X 𝕜 y⟫_𝕜‖ ^ 2 := by
    have h1 : ‖U.starProjection (EuclideanSpace.basisFun X 𝕜 y)‖ =
        ‖U.orthogonalProjectionOnto (EuclideanSpace.basisFun X 𝕜 y)‖ := rfl
    rw [h1, ← b.sum_sq_norm_inner_right]
    refine sum_congr rfl fun l _ ↦ ?_
    congr 2
    have hinner : ⟪b l, U.orthogonalProjectionOnto (EuclideanSpace.basisFun X 𝕜 y)⟫_𝕜 =
        ⟪(b l : EuclideanSpace 𝕜 X), U.starProjection (EuclideanSpace.basisFun X 𝕜 y)⟫_𝕜 := rfl
    rw [hinner]
    have horth := U.starProjection_inner_eq_zero (EuclideanSpace.basisFun X 𝕜 y) (b l)
        (b l).property
    have horth' : ⟪(b l : EuclideanSpace 𝕜 X),
        EuclideanSpace.basisFun X 𝕜 y - U.starProjection (EuclideanSpace.basisFun X 𝕜 y)⟫_𝕜 =
        0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [inner_sub_right] at horth'
    exact (sub_eq_zero.mp horth').symm
  calc (Fintype.card X : ℝ) * ‖U.starProjection (EuclideanSpace.basisFun X 𝕜 x)‖ ^ 2
      = ∑ y : X, ‖U.starProjection (EuclideanSpace.basisFun X 𝕜 y)‖ ^ 2 := by
        simp_rw [hconst]; simp [sum_const, nsmul_eq_mul]
    _ = ∑ y : X, ∑ l : Fin (Module.finrank 𝕜 U),
          ‖⟪(b l : EuclideanSpace 𝕜 X), EuclideanSpace.basisFun X 𝕜 y⟫_𝕜‖ ^ 2 :=
        sum_congr rfl fun y _ ↦ hproj_norm y
    _ = ∑ l : Fin (Module.finrank 𝕜 U), ∑ y : X,
          ‖⟪EuclideanSpace.basisFun X 𝕜 y, (b l : EuclideanSpace 𝕜 X)⟫_𝕜‖ ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun l _ ↦ sum_congr rfl fun y _ ↦ by rw [norm_inner_symm]
    _ = ∑ l : Fin (Module.finrank 𝕜 U), ‖(b l : EuclideanSpace 𝕜 X)‖ ^ 2 :=
        sum_congr rfl fun l _ ↦ (EuclideanSpace.basisFun X 𝕜).sum_sq_norm_inner_right _
    _ = ∑ _l : Fin (Module.finrank 𝕜 U), (1 : ℝ) :=
        sum_congr rfl fun l _ ↦ by
          have hn : ‖(b l : EuclideanSpace 𝕜 X)‖ = 1 := b.orthonormal.1 l
          rw [hn, one_pow]
    _ = (Module.finrank 𝕜 U : ℝ) := by simp

/-- **Spectral contraction on an invariant subspace**: for symmetric jump rates `c`, any
`Γ`-invariant subspace `U ≤ EuclideanSpace 𝕜 X` with Rayleigh lower bound
`∀ v ∈ U, lam * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜`, and `0 ≤ t`,
`groupActionSemigroupLin 𝕜 c t` preserves `U` and contracts `U.starProjection v` by
`exp (-2 * t * lam)` in squared norm. -/
theorem norm_sq_groupActionSemigroupLin_starProjection_le {𝕜 : Type*} [RCLike 𝕜]
    {Γ X : Type*} [Group Γ] [Fintype Γ] [Fintype X] [DecidableEq X] [MulAction Γ X]
    {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    {U : Submodule 𝕜 (EuclideanSpace 𝕜 X)} (hU : ∀ g : Γ, ∀ v ∈ U, permAction 𝕜 g v ∈ U)
    {lam : ℝ} (hlam : ∀ v ∈ U, lam * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜)
    {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace 𝕜 X) :
    groupActionSemigroupLin 𝕜 c t (U.starProjection v) ∈ U ∧
      ‖groupActionSemigroupLin 𝕜 c t (U.starProjection v)‖ ^ 2 ≤
        Real.exp (-2 * t * lam) * ‖U.starProjection v‖ ^ 2 := by
  have hU_inv : ∀ u ∈ U, groupActionLaplacian 𝕜 c u ∈ U :=
    fun _ hu ↦ groupActionLaplacian_mem_of_permAction_mem c hU hu
  let T_U : U →ₗ[𝕜] U := (groupActionLaplacian 𝕜 c).restrict hU_inv
  have hT_symm : T_U.IsSymmetric := fun x y ↦ isSymmetric_groupActionLaplacian hc_symm x.val y.val
  let n : ℕ := Module.finrank 𝕜 U
  let b : OrthonormalBasis (Fin n) 𝕜 U := hT_symm.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hT_symm.eigenvalues rfl
  have heig (l : Fin n) :
      groupActionLaplacian 𝕜 c (b l : EuclideanSpace 𝕜 X) =
        (μ l : 𝕜) • (b l : EuclideanSpace 𝕜 X) :=
    congrArg Subtype.val (hT_symm.apply_eigenvectorBasis rfl l)
  have hμ_ge (l : Fin n) : lam ≤ μ l := by
    have hnorm : ‖(b l : EuclideanSpace 𝕜 X)‖ = 1 := b.orthonormal.1 l
    have hle := hlam (b l) (b l).property
    rw [heig l, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] at hle
    simpa using hle
  let u₀ : U := U.orthogonalProjectionOnto v
  have hu₀_repr : U.starProjection v = ∑ l : Fin n, ⟪b l, u₀⟫_𝕜 • (b l : EuclideanSpace 𝕜 X) := by
    have hsum := congrArg Subtype.val (b.sum_repr' u₀).symm
    rw [Submodule.coe_orthogonalProjectionOnto_apply] at hsum
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hsum
  let w : U := ∑ l : Fin n, ((Real.exp (-t * μ l) : 𝕜) * ⟪b l, u₀⟫_𝕜) • b l
  have hPt_eq : groupActionSemigroupLin 𝕜 c t (U.starProjection v) = (w : EuclideanSpace 𝕜 X) := by
    rw [hu₀_repr, map_sum]
    simp only [w, Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.map_smul]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [groupActionSemigroupLin_of_laplacian_eq_smul c t (μ l) (heig l), smul_smul, mul_comm]
  refine ⟨hPt_eq ▸ w.property, ?_⟩
  have hnorm_w : ‖w‖ ^ 2 = ∑ l : Fin n, Real.exp (-2 * t * μ l) * ‖⟪b l, u₀⟫_𝕜‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right w]
    refine sum_congr rfl fun l _ ↦ ?_
    have hcoord : ⟪b l, w⟫_𝕜 = (Real.exp (-t * μ l) : 𝕜) * ⟪b l, u₀⟫_𝕜 := by
      simp only [w, inner_sum, inner_smul_right]
      rw [sum_eq_single l]
      · have h1 : ⟪b l, b l⟫_𝕜 = 1 := by
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 l]; simp
        rw [h1, mul_one]
      · intro j _ hjl; rw [b.orthonormal.2 hjl.symm, mul_zero]
      · intro hl; exact absurd (mem_univ l) hl
    rw [hcoord, norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), mul_pow,
      ← Real.exp_natCast_mul]
    congr 2; ring
  have hnorm_u₀ : ‖U.starProjection v‖ ^ 2 = ∑ l : Fin n, ‖⟪b l, u₀⟫_𝕜‖ ^ 2 := by
    change ‖u₀‖ ^ 2 = _
    exact (b.sum_sq_norm_inner_right u₀).symm
  rw [hPt_eq, show ‖(w : EuclideanSpace 𝕜 X)‖ = ‖w‖ from rfl, hnorm_w, hnorm_u₀, mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Real.exp_le_exp.mpr (by nlinarith [hμ_ge l])

private lemma norm_sq_sum_of_pairwise_orthogonal {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (s : Finset ι) (f : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_𝕜 = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hinner : ⟪f a, ∑ i ∈ t, f i⟫_𝕜 = 0 := by
      rw [inner_sum]
      exact sum_eq_zero fun i hi ↦
        horth a (mem_insert_self a t) i (mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hpyth : ‖f a + ∑ i ∈ t, f i‖ ^ 2 = ‖f a‖ ^ 2 + ‖∑ i ∈ t, f i‖ ^ 2 := by
      have h := @norm_add_sq 𝕜 E _ _ _ (f a) (∑ i ∈ t, f i)
      rw [hinner, map_zero, mul_zero, add_zero] at h
      exact h
    rw [hpyth, ih fun i hi j hj hij ↦
      horth i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij]

private lemma starProjection_constOne_add_sum_eq_self {𝕜 : Type*} [RCLike 𝕜]
    {X ι : Type*} [Fintype X] [Fintype ι]
    (W : ι → Submodule 𝕜 (EuclideanSpace 𝕜 X))
    (hW_orth : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_const : ∀ i, W i ≤ (𝕜 ∙ constOneEuclidean 𝕜 X)ᗮ)
    (hW_span : (𝕜 ∙ constOneEuclidean 𝕜 X) ⊔ (⨆ i, W i) = ⊤)
    (v : EuclideanSpace 𝕜 X) :
    (𝕜 ∙ constOneEuclidean 𝕜 X).starProjection v + ∑ i : ι, (W i).starProjection v = v := by
  classical
  set r : EuclideanSpace 𝕜 X :=
    v - ((𝕜 ∙ constOneEuclidean 𝕜 X).starProjection v + ∑ i : ι, (W i).starProjection v)
  have hr_const : r ∈ (𝕜 ∙ constOneEuclidean 𝕜 X)ᗮ := by
    have h1 : v - (𝕜 ∙ constOneEuclidean 𝕜 X).starProjection v ∈ (𝕜 ∙ constOneEuclidean 𝕜 X)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal v
    have h2 : ∑ i : ι, (W i).starProjection v ∈ (𝕜 ∙ constOneEuclidean 𝕜 X)ᗮ :=
      Submodule.sum_mem _ fun i _ ↦ hW_const i (Submodule.starProjection_apply_mem (W i) v)
    have hrew : r = (v - (𝕜 ∙ constOneEuclidean 𝕜 X).starProjection v) -
        ∑ i : ι, (W i).starProjection v := by dsimp only [r]; abel
    rw [hrew]
    exact Submodule.sub_mem _ h1 h2
  have hr_W (j : ι) : r ∈ (W j)ᗮ := by
    have h1 : v - (W j).starProjection v ∈ (W j)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal v
    have h2 : (𝕜 ∙ constOneEuclidean 𝕜 X).starProjection v ∈ (W j)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have := (Submodule.mem_orthogonal _ _).mp (hW_const j hu) _
        (Submodule.starProjection_apply_mem _ v)
      rw [← inner_conj_symm, this, map_zero]
    have h3 : ∑ i ∈ univ.erase j, (W i).starProjection v ∈ (W j)ᗮ :=
      Submodule.sum_mem _ fun i hi ↦
        hW_orth (mem_erase.mp hi).1 (Submodule.starProjection_apply_mem (W i) v)
    have hsplit : ∑ i : ι, (W i).starProjection v =
        (W j).starProjection v + ∑ i ∈ univ.erase j, (W i).starProjection v :=
      (add_sum_erase univ _ (mem_univ j)).symm
    have hrew : r = (v - (W j).starProjection v) - (𝕜 ∙ constOneEuclidean 𝕜 X).starProjection v -
        ∑ i ∈ univ.erase j, (W i).starProjection v := by
      dsimp only [r]; rw [hsplit]; abel
    rw [hrew]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3
  have hr_top : r ∈ (⊤ : Submodule 𝕜 (EuclideanSpace 𝕜 X))ᗮ := by
    rw [← hW_span, Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_sup] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
    rw [inner_add_left, (Submodule.mem_orthogonal _ _).mp hr_const u₁ hu₁, zero_add]
    have hr_iSup : r ∈ (⨆ i, W i)ᗮ := by
      have hle : (⨆ i, W i) ≤ (Submodule.span 𝕜 {r})ᗮ := iSup_le fun j u hu ↦ by
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨a, rfl⟩ := hw
        rw [inner_smul_left, ← inner_conj_symm,
          (Submodule.mem_orthogonal _ _).mp (hr_W j) u hu, map_zero, mul_zero]
      rw [Submodule.mem_orthogonal]
      intro u hu
      have h := (Submodule.mem_orthogonal _ _).mp (hle hu) r (Submodule.mem_span_singleton_self r)
      rwa [← inner_conj_symm, map_eq_zero] at h
    exact (Submodule.mem_orthogonal _ _).mp hr_iSup u₂ hu₂
  rw [Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hr_top
  exact (sub_eq_zero.mp hr_top).symm

private lemma starProjection_constOne_basisFun {𝕜 : Type*} [RCLike 𝕜] {X : Type*}
    [Fintype X] [Nonempty X] (x : X) :
    (𝕜 ∙ constOneEuclidean 𝕜 X).starProjection (EuclideanSpace.basisFun X 𝕜 x) =
      ((Fintype.card X : ℝ)⁻¹ : 𝕜) • constOneEuclidean 𝕜 X := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem (𝕜 ∙ constOneEuclidean 𝕜 X) _
      (Submodule.mem_span_singleton_self (constOneEuclidean 𝕜 X)))
    fun w hw ↦ ?_
  rw [Submodule.mem_span_singleton] at hw
  obtain ⟨a, rfl⟩ := hw
  rw [inner_smul_right, inner_sub_left, inner_smul_left, EuclideanSpace.basisFun_inner,
    constOneEuclidean_apply, inner_constOneEuclidean_left]
  simp only [constOneEuclidean_apply, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_eq_zero]
  right
  rw [map_inv₀, RCLike.conj_ofReal, RCLike.ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

end ProjectionAndSpectralBound

/-! ### 5. Main spectral mixing inequalities (unified `RCLike`, real, complex, isotypic) -/

section SpectralMixing
variable {Γ X ι : Type*} [Group Γ] [Fintype Γ] [Fintype X] [Nonempty X] [DecidableEq X]
  [MulAction Γ X] [MulAction.IsPretransitive Γ X] [Fintype ι]

/-- **Chi-squared ($\ell^2$) spectral mixing bound** over `[RCLike 𝕜]` (`ℝ` or `ℂ`): for a
transitive `Γ`-action on `X`, symmetric rates `c`, and a pairwise orthogonal family of
`Γ`-invariant subspaces `W : ι → Submodule 𝕜 (EuclideanSpace 𝕜 X)` spanning
`(𝕜 ∙ 1)ᗮ` with spectral lower bounds `lam i`,
`(|X| : ℝ) * l2Dist (groupActionSemigroup c t x) (uniformDist X) ^ 2`
`≤ ∑ i, finrank 𝕜 (W i) * exp (-2 * t * lam i)`. -/
theorem card_mul_sq_l2Dist_groupActionSemigroup_le {𝕜 : Type*} [RCLike 𝕜]
    {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (W : ι → Submodule 𝕜 (EuclideanSpace 𝕜 X))
    (hW_inv : ∀ i (g : Γ), ∀ v ∈ W i, permAction 𝕜 g v ∈ W i)
    (hW_orth : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_const : ∀ i, W i ≤ (𝕜 ∙ constOneEuclidean 𝕜 X)ᗮ)
    (hW_span : (𝕜 ∙ constOneEuclidean 𝕜 X) ⊔ (⨆ i, W i) = ⊤)
    (lam : ι → ℝ)
    (hlam : ∀ i, ∀ v ∈ W i, lam i * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    (Fintype.card X : ℝ) * l2Dist (groupActionSemigroup c t x) (uniformDist X) ^ 2 ≤
      ∑ i : ι, (Module.finrank 𝕜 (W i) : ℝ) * Real.exp (-2 * t * lam i) := by
  let ex : EuclideanSpace 𝕜 X := EuclideanSpace.basisFun X 𝕜 x
  let u : EuclideanSpace 𝕜 X := ((Fintype.card X : ℝ)⁻¹ : 𝕜) • constOneEuclidean 𝕜 X
  have hdecomp : ex = u + ∑ i : ι, (W i).starProjection ex := by
    dsimp only [u, ex]
    rw [← starProjection_constOne_basisFun (𝕜 := 𝕜) x]
    exact (starProjection_constOne_add_sum_eq_self W hW_orth hW_const hW_span _).symm
  have hPt_ex : groupActionSemigroupLin 𝕜 c t ex - u =
      ∑ i : ι, groupActionSemigroupLin 𝕜 c t ((W i).starProjection ex) := by
    have h1 := congrArg (groupActionSemigroupLin 𝕜 c t) hdecomp
    rw [map_add, map_sum] at h1
    have hu : groupActionSemigroupLin 𝕜 c t u = u := by
      simp [u, groupActionSemigroupLin_constOneEuclidean]
    rw [hu] at h1
    exact sub_eq_of_eq_add' h1
  have hstep (i : ι) := norm_sq_groupActionSemigroupLin_starProjection_le hc_symm
    (hW_inv i) (hlam i) ht ex
  have hl2_eq : l2Dist (groupActionSemigroup c t x) (uniformDist X) ^ 2 =
      ‖groupActionSemigroupLin 𝕜 c t ex - u‖ ^ 2 := by
    rw [l2Dist_apply, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun y _ ↦ ?_
    have hsymm_xy : groupActionSemigroup c t y x = groupActionSemigroup c t x y := by
      simpa using congr_fun (congr_fun (isSymm_groupActionSemigroup hc_symm t) x) y
    have hval : (groupActionSemigroupLin 𝕜 c t ex - u) y =
        ((groupActionSemigroup c t x y - uniformDist X y : ℝ) : 𝕜) := by
      simp only [PiLp.sub_apply, groupActionSemigroupLin_apply, ex,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single, u, PiLp.smul_apply,
        constOneEuclidean_apply, smul_eq_mul, mul_one, uniformDist_apply, map_sub]
      rw [sum_eq_single x]
      · simp [hsymm_xy]
      · intro z _ hzx; simp [hzx]
      · intro hx; exact absurd (mem_univ x) hx
    rw [hval, RCLike.norm_ofReal, sq_abs]
  have hpyth : ‖groupActionSemigroupLin 𝕜 c t ex - u‖ ^ 2 =
      ∑ i : ι, ‖groupActionSemigroupLin 𝕜 c t ((W i).starProjection ex)‖ ^ 2 := by
    rw [hPt_ex]
    exact norm_sq_sum_of_pairwise_orthogonal univ _ fun i _ j _ hij ↦
      (Submodule.mem_orthogonal _ _).mp (hW_orth hij.symm (hstep j).1) _ (hstep i).1
  calc (Fintype.card X : ℝ) * l2Dist (groupActionSemigroup c t x) (uniformDist X) ^ 2
      = (Fintype.card X : ℝ) *
          ∑ i : ι, ‖groupActionSemigroupLin 𝕜 c t ((W i).starProjection ex)‖ ^ 2 := by
        rw [hl2_eq, hpyth]
    _ = ∑ i : ι, (Fintype.card X : ℝ) *
          ‖groupActionSemigroupLin 𝕜 c t ((W i).starProjection ex)‖ ^ 2 := mul_sum _ _ _
    _ ≤ ∑ i : ι, (Fintype.card X : ℝ) *
          (Real.exp (-2 * t * lam i) * ‖(W i).starProjection ex‖ ^ 2) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hstep i).2 (Nat.cast_nonneg _)
    _ = ∑ i : ι, ((Fintype.card X : ℝ) * ‖(W i).starProjection ex‖ ^ 2) *
          Real.exp (-2 * t * lam i) := sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : ι, (Module.finrank 𝕜 (W i) : ℝ) * Real.exp (-2 * t * lam i) :=
        sum_congr rfl fun i _ ↦ by
          rw [card_mul_norm_sq_starProjection_basisFun_eq_finrank (W i) (hW_inv i) x]

/-- **Diaconis / Hermon–Kozma–Salez spectral total-variation mixing bound** (unified `[RCLike 𝕜]`
form): for every `x : X` and `t ≥ 0`,
`4 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2`
`≤ ∑ i, finrank 𝕜 (W i) * exp (-2 * t * lam i)`. -/
theorem four_mul_sq_tvDistVec_groupActionSemigroup_le {𝕜 : Type*} [RCLike 𝕜]
    {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (W : ι → Submodule 𝕜 (EuclideanSpace 𝕜 X))
    (hW_inv : ∀ i (g : Γ), ∀ v ∈ W i, permAction 𝕜 g v ∈ W i)
    (hW_orth : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_const : ∀ i, W i ≤ (𝕜 ∙ constOneEuclidean 𝕜 X)ᗮ)
    (hW_span : (𝕜 ∙ constOneEuclidean 𝕜 X) ⊔ (⨆ i, W i) = ⊤)
    (lam : ι → ℝ)
    (hlam : ∀ i, ∀ v ∈ W i, lam i * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    4 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2 ≤
      ∑ i : ι, (Module.finrank 𝕜 (W i) : ℝ) * Real.exp (-2 * t * lam i) := by
  have hcs := tvDistVec_le_half_sqrt_card_mul_l2Dist (groupActionSemigroup c t x) (uniformDist X)
  have hsq : 4 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2 ≤
      (Fintype.card X : ℝ) * l2Dist (groupActionSemigroup c t x) (uniformDist X) ^ 2 := by
    have h2 : 2 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ≤
        √(Fintype.card X : ℝ) * l2Dist (groupActionSemigroup c t x) (uniformDist X) := by
      linarith
    have htv_nn : 0 ≤ tvDistVec (groupActionSemigroup c t x) (uniformDist X) :=
      tvDistVec_nonneg _ _
    have hrhs_nn : 0 ≤ √(Fintype.card X : ℝ) *
        l2Dist (groupActionSemigroup c t x) (uniformDist X) :=
      mul_nonneg (Real.sqrt_nonneg _) (l2Dist_nonneg _ _)
    have hpow := sq_le_sq' (by linarith) h2
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hpow
    linarith
  exact hsq.trans (card_mul_sq_l2Dist_groupActionSemigroup_le hc_symm W hW_inv hW_orth hW_const
    hW_span lam hlam x ht)

/-- **Real spectral mixing bound**: specialization of
`four_mul_sq_tvDistVec_groupActionSemigroup_le` to `EuclideanSpace ℝ X`. -/
theorem four_mul_sq_tvDistVec_groupActionSemigroup_le_real
    {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (W : ι → Submodule ℝ (EuclideanSpace ℝ X))
    (hW_inv : ∀ i (g : Γ), ∀ v ∈ W i, permAction ℝ g v ∈ W i)
    (hW_orth : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_const : ∀ i, W i ≤ (ℝ ∙ constOneEuclidean ℝ X)ᗮ)
    (hW_span : (ℝ ∙ constOneEuclidean ℝ X) ⊔ (⨆ i, W i) = ⊤)
    (lam : ι → ℝ)
    (hlam : ∀ i, ∀ v ∈ W i, lam i * ‖v‖ ^ 2 ≤ ⟪v, groupActionLaplacian ℝ c v⟫_ℝ)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    4 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2 ≤
      ∑ i : ι, (Module.finrank ℝ (W i) : ℝ) * Real.exp (-2 * t * lam i) :=
  four_mul_sq_tvDistVec_groupActionSemigroup_le (𝕜 := ℝ) hc_symm W hW_inv hW_orth hW_const
    hW_span lam hlam x ht

/-- **Complex spectral mixing bound**: specialization of
`four_mul_sq_tvDistVec_groupActionSemigroup_le` to `EuclideanSpace ℂ X`. -/
theorem four_mul_sq_tvDistVec_groupActionSemigroup_le_complex
    {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (W : ι → Submodule ℂ (EuclideanSpace ℂ X))
    (hW_inv : ∀ i (g : Γ), ∀ v ∈ W i, permAction ℂ g v ∈ W i)
    (hW_orth : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_const : ∀ i, W i ≤ (ℂ ∙ constOneEuclidean ℂ X)ᗮ)
    (hW_span : (ℂ ∙ constOneEuclidean ℂ X) ⊔ (⨆ i, W i) = ⊤)
    (lam : ι → ℝ)
    (hlam : ∀ i, ∀ v ∈ W i, lam i * ‖v‖ ^ 2 ≤ Complex.re ⟪v, groupActionLaplacian ℂ c v⟫_ℂ)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    4 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2 ≤
      ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) * Real.exp (-2 * t * lam i) :=
  four_mul_sq_tvDistVec_groupActionSemigroup_le (𝕜 := ℂ) hc_symm W hW_inv hW_orth hW_const
    hW_span lam hlam x ht

/-- **Complex isotypic spectral mixing bound**: when each `Γ`-invariant isotypic component `W i`
has dimension `m i * d i`,
`4 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2`
`≤ ∑ i, (m i : ℝ) * (d i : ℝ) * exp (-2 * t * lam i)`. -/
theorem four_mul_sq_tvDistVec_groupActionSemigroup_le_isotypic
    {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (W : ι → Submodule ℂ (EuclideanSpace ℂ X))
    (hW_inv : ∀ i (g : Γ), ∀ v ∈ W i, permAction ℂ g v ∈ W i)
    (hW_orth : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_const : ∀ i, W i ≤ (ℂ ∙ constOneEuclidean ℂ X)ᗮ)
    (hW_span : (ℂ ∙ constOneEuclidean ℂ X) ⊔ (⨆ i, W i) = ⊤)
    (m d : ι → ℕ) (hdim : ∀ i, Module.finrank ℂ (W i) = m i * d i)
    (lam : ι → ℝ)
    (hlam : ∀ i, ∀ v ∈ W i, lam i * ‖v‖ ^ 2 ≤ Complex.re ⟪v, groupActionLaplacian ℂ c v⟫_ℂ)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    4 * tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2 ≤
      ∑ i : ι, (m i : ℝ) * (d i : ℝ) * Real.exp (-2 * t * lam i) := by
  have h := four_mul_sq_tvDistVec_groupActionSemigroup_le_complex hc_symm W hW_inv hW_orth
    hW_const hW_span lam hlam x ht
  simpa [hdim, Nat.cast_mul] using h

/-- Uniform worst-case TV upper bound at threshold `ε ≥ 0` from the spectral sum. -/
theorem ctTvDist_le_of_spectral_bound {𝕜 : Type*} [RCLike 𝕜]
    {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (W : ι → Submodule 𝕜 (EuclideanSpace 𝕜 X))
    (hW_inv : ∀ i (g : Γ), ∀ v ∈ W i, permAction 𝕜 g v ∈ W i)
    (hW_orth : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_const : ∀ i, W i ≤ (𝕜 ∙ constOneEuclidean 𝕜 X)ᗮ)
    (hW_span : (𝕜 ∙ constOneEuclidean 𝕜 X) ⊔ (⨆ i, W i) = ⊤)
    (lam : ι → ℝ)
    (hlam : ∀ i, ∀ v ∈ W i, lam i * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hsum : ∑ i : ι, (Module.finrank 𝕜 (W i) : ℝ) * Real.exp (-2 * t * lam i) ≤ 4 * ε ^ 2) :
    ctTvDist X c t ≤ ε := by
  rw [ctTvDist_le_iff]
  intro x
  have hbd := (four_mul_sq_tvDistVec_groupActionSemigroup_le hc_symm W hW_inv hW_orth hW_const
    hW_span lam hlam x ht).trans hsum
  have hsq : tvDistVec (groupActionSemigroup c t x) (uniformDist X) ^ 2 ≤ ε ^ 2 := by linarith
  nlinarith [tvDistVec_nonneg (groupActionSemigroup c t x) (uniformDist X), hε]

/-- **Continuous-time mixing-time upper bound** from the spectral sum: if `0 ≤ t` and
`∑ i, (finrank 𝕜 (W i) : ℝ) * exp (-2 * t * lam i) ≤ 1 / 4`, then `ctMixingTime X c ≤ t`. -/
theorem ctMixingTime_le_of_spectral_bound {𝕜 : Type*} [RCLike 𝕜]
    {c : Γ → ℝ} (hc_symm : ∀ g, c g⁻¹ = c g)
    (W : ι → Submodule 𝕜 (EuclideanSpace 𝕜 X))
    (hW_inv : ∀ i (g : Γ), ∀ v ∈ W i, permAction 𝕜 g v ∈ W i)
    (hW_orth : Pairwise fun i j ↦ W i ≤ (W j)ᗮ)
    (hW_const : ∀ i, W i ≤ (𝕜 ∙ constOneEuclidean 𝕜 X)ᗮ)
    (hW_span : (𝕜 ∙ constOneEuclidean 𝕜 X) ⊔ (⨆ i, W i) = ⊤)
    (lam : ι → ℝ)
    (hlam : ∀ i, ∀ v ∈ W i, lam i * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, groupActionLaplacian 𝕜 c v⟫_𝕜)
    {t : ℝ} (ht : 0 ≤ t)
    (hsum : ∑ i : ι, (Module.finrank 𝕜 (W i) : ℝ) * Real.exp (-2 * t * lam i) ≤ 1 / 4) :
    ctMixingTime X c ≤ t := by
  refine ctMixingTime_le_of_forall_le X ht ?_
  rw [← ctTvDist_le_iff]
  exact ctTvDist_le_of_spectral_bound hc_symm W hW_inv hW_orth hW_const hW_span lam hlam ht
    (by norm_num) (by linarith)

end SpectralMixing

/-! ### 6. Concrete nontrivial witnesses on `Equiv.Perm (Fin 2)` acting on `Fin 2` -/

section Witnesses

/-- Unit-rate swap jump-rate function on `Equiv.Perm (Fin 2)`: rate `1` on the transposition and
`0` on the identity. -/
noncomputable def swapRateFinTwo : Equiv.Perm (Fin 2) → ℝ :=
  fun g ↦ if g = 1 then 0 else 1

/-- Definitional expansion of `ProbabilityTheory.swapRateFinTwo`. -/
lemma swapRateFinTwo_def :
    swapRateFinTwo = fun g : Equiv.Perm (Fin 2) ↦ if g = 1 then 0 else 1 := rfl

@[simp, grind =] lemma swapRateFinTwo_apply (g : Equiv.Perm (Fin 2)) :
    swapRateFinTwo g = if g = 1 then 0 else 1 := rfl

lemma swapRateFinTwo_nonneg (g : Equiv.Perm (Fin 2)) : 0 ≤ swapRateFinTwo g := by
  simp only [swapRateFinTwo_apply]; split_ifs <;> norm_num

lemma swapRateFinTwo_symm (g : Equiv.Perm (Fin 2)) : swapRateFinTwo g⁻¹ = swapRateFinTwo g := by
  simp only [swapRateFinTwo_apply, inv_eq_one]

private lemma fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma perm_fin_two_eq_one_or_swap (g : Equiv.Perm (Fin 2)) :
    g = 1 ∨ g = Equiv.swap (0 : Fin 2) 1 := by
  rcases fin_two_eq_zero_or_one (g 0) with h0 | h0
  · left; ext i; fin_cases i
    · simp [h0]
    · have h1 : g 1 ≠ g 0 := g.injective.ne (by decide)
      rcases fin_two_eq_zero_or_one (g 1) with h1' | h1' <;> simp_all
  · right; ext i; fin_cases i
    · simp [h0]
    · have h1 : g 1 ≠ g 0 := g.injective.ne (by decide)
      rcases fin_two_eq_zero_or_one (g 1) with h1' | h1' <;> simp_all

private lemma univ_perm_fin_two :
    (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
  ext g
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  exact perm_fin_two_eq_one_or_swap g

private lemma swap_fin_two_ne_one : Equiv.swap (0 : Fin 2) 1 ≠ 1 := fun h ↦ by
  have := Equiv.congr_fun h (0 : Fin 2); simp at this

/-- Positive witness: `groupActionGenerator swapRateFinTwo` coincides with
`Matrix.flipGeneratorFinTwo`. -/
theorem groupActionGenerator_swapRateFinTwo :
    groupActionGenerator (X := Fin 2) swapRateFinTwo = Matrix.flipGeneratorFinTwo := by
  ext i j
  rw [groupActionGenerator_apply, Matrix.flipGeneratorFinTwo_apply, univ_perm_fin_two,
    sum_pair swap_fin_two_ne_one.symm, sum_pair swap_fin_two_ne_one.symm]
  simp only [swapRateFinTwo_apply, ↓reduceIte, swap_fin_two_ne_one, zero_add, inv_one, one_smul,
    Equiv.swap_inv]
  fin_cases i <;> fin_cases j <;>
    simp [Equiv.Perm.smul_def, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- Exact closed form for `groupActionSemigroup swapRateFinTwo t`. -/
theorem groupActionSemigroup_swapRateFinTwo_apply (t : ℝ) (i j : Fin 2) :
    groupActionSemigroup (X := Fin 2) swapRateFinTwo t i j =
      if i = j then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2 := by
  rw [groupActionSemigroup_def, groupActionGenerator_swapRateFinTwo]
  exact Matrix.exp_smul_flipGeneratorFinTwo_apply t i j

/-- Exact worst-case TV distance for `swapRateFinTwo`:
`ctTvDist (Fin 2) swapRateFinTwo t = (1 / 2) * Real.exp (-2 * t)`. -/
theorem ctTvDist_swapRateFinTwo (t : ℝ) :
    ctTvDist (Fin 2) swapRateFinTwo t = (1 / 2 : ℝ) * Real.exp (-2 * t) := by
  rw [ctTvDist_eq_ctmcMaxTvDist, groupActionGenerator_swapRateFinTwo]
  have hu : uniformDist (Fin 2) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext _; simp [uniformDist_apply]
  rw [hu]
  exact Matrix.ctmcMaxTvDist_flipGeneratorFinTwo t

/-- Exact continuous-time mixing time for `swapRateFinTwo`:
`ctMixingTime (Fin 2) swapRateFinTwo = Real.log 2 / 2`. -/
theorem ctMixingTime_swapRateFinTwo :
    ctMixingTime (Fin 2) swapRateFinTwo = Real.log 2 / 2 := by
  rw [ctMixingTime_eq_ctmcMixingTime, groupActionGenerator_swapRateFinTwo]
  have hu : uniformDist (Fin 2) = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    ext _; simp [uniformDist_apply]
  rw [hu, Matrix.ctmcMixingTime_flipGeneratorFinTwo_of_le_half (by norm_num) (by norm_num)]
  have hlog : Real.log (2 * (1 / 4 : ℝ)) = -Real.log 2 := by
    rw [show (2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hlog]; ring

/-- Sharpness witness: on `Fin 2` with `Equiv.Perm (Fin 2)` and `swapRateFinTwo`, the single
nontrivial orthogonal subspace `W₀ = (ℝ ∙ 1)ᗮ` is `1`-dimensional with eigenvalue `2`, and the
spectral mixing bound holds with exact equality `4 * tvDistVec^2 = finrank ℝ W₀ * exp (-4 * t)`. -/
theorem four_mul_sq_tvDistVec_swapRateFinTwo_eq_spectral_bound (x : Fin 2) (t : ℝ) :
    let W : Unit → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ (ℝ ∙ constOneEuclidean ℝ (Fin 2))ᗮ
    (∀ i (g : Equiv.Perm (Fin 2)), ∀ v ∈ W i, permAction ℝ g v ∈ W i) ∧
      (∀ i, ∀ v ∈ W i, (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, groupActionLaplacian ℝ swapRateFinTwo v⟫_ℝ) ∧
      Module.finrank ℝ (W ()) = 1 ∧
      4 * tvDistVec (groupActionSemigroup swapRateFinTwo t x) (uniformDist (Fin 2)) ^ 2 =
        ∑ i : Unit, (Module.finrank ℝ (W i) : ℝ) * Real.exp (-2 * t * 2) := by
  intro W
  have hmem_W {v : EuclideanSpace ℝ (Fin 2)} : v ∈ W () ↔ v 0 + v 1 = 0 := by
    simp only [W, Submodule.mem_orthogonal, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h1 := h _ ⟨1, one_smul _ _⟩
      rwa [inner_constOneEuclidean_left, Fin.sum_univ_two] at h1
    · rintro h _ ⟨a, rfl⟩
      rw [inner_smul_left, inner_constOneEuclidean_left, Fin.sum_univ_two, h, mul_zero]
  have hinv : ∀ i (g : Equiv.Perm (Fin 2)), ∀ v ∈ W i, permAction ℝ g v ∈ W i := by
    intro _ g v hv
    rw [hmem_W] at hv ⊢
    rcases perm_fin_two_eq_one_or_swap g with rfl | rfl
    · simpa using hv
    · simp only [permAction_apply, Equiv.swap_inv, Equiv.Perm.smul_def,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      linarith
  have hlam : ∀ i, ∀ v ∈ W i,
      (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, groupActionLaplacian ℝ swapRateFinTwo v⟫_ℝ := by
    intro _ v hv
    have hv01 : v 0 + v 1 = 0 := hmem_W.mp hv
    rw [inner_groupActionLaplacian_self swapRateFinTwo_symm, EuclideanSpace.norm_sq_eq,
      univ_perm_fin_two, sum_pair swap_fin_two_ne_one.symm]
    simp only [swapRateFinTwo_apply, ↓reduceIte, swap_fin_two_ne_one, zero_mul, zero_add, one_mul,
      Equiv.swap_inv, Fin.sum_univ_two, Equiv.Perm.smul_def, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hfinrank : Module.finrank ℝ (W ()) = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ constOneEuclidean ℝ (Fin 2))
    have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      simp [finrank_euclideanSpace]
    have hne : constOneEuclidean ℝ (Fin 2) ≠ 0 := fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp at this
    have hspan : Module.finrank ℝ (ℝ ∙ constOneEuclidean ℝ (Fin 2)) = 1 :=
      finrank_span_singleton hne
    dsimp only [W]
    omega
  refine ⟨hinv, hlam, hfinrank, ?_⟩
  have hrow : tvDistVec (groupActionSemigroup swapRateFinTwo t x) (uniformDist (Fin 2)) =
      (1 / 2 : ℝ) * Real.exp (-2 * t) := by
    rw [tvDistVec_apply, Fin.sum_univ_two]
    have hexp : 0 < Real.exp (-(2 * t)) := Real.exp_pos _
    have hterm (y : Fin 2) :
        |groupActionSemigroup swapRateFinTwo t x y - uniformDist (Fin 2) y| =
          Real.exp (-2 * t) / 2 := by
      rw [groupActionSemigroup_swapRateFinTwo_apply, uniformDist_apply]
      norm_num
      split_ifs
      · rw [show (1 + Real.exp (-(2 * t))) / 2 - 1 / 2 = Real.exp (-(2 * t)) / 2 by ring,
          abs_of_pos (half_pos hexp)]
      · rw [show (1 - Real.exp (-(2 * t))) / 2 - 1 / 2 = -(Real.exp (-(2 * t)) / 2) by ring,
          abs_neg, abs_of_pos (half_pos hexp)]
    rw [hterm 0, hterm 1]; ring
  simp only [univ_unique, PUnit.default_eq_unit, sum_singleton, hfinrank, Nat.cast_one, one_mul,
    hrow]
  rw [mul_pow, ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-2 * t) =
      -2 * t * 2 by push_cast; ring]
  ring

/-- Negative / non-mixing witness: for the zero jump-rate function on `Equiv.Perm (Fin 2)`, the
semigroup stays at the identity and `ctTvDist (Fin 2) 0 t = 1 / 2` for every `t : ℝ`. -/
theorem ctTvDist_zero_rate_finTwo (t : ℝ) :
    ctTvDist (Fin 2) (fun _ : Equiv.Perm (Fin 2) ↦ (0 : ℝ)) t = 1 / 2 := by
  have hgen : groupActionGenerator (X := Fin 2) (fun _ : Equiv.Perm (Fin 2) ↦ (0 : ℝ)) = 0 := by
    ext i j; simp [groupActionGenerator_apply]
  have hsemi : groupActionSemigroup (X := Fin 2) (fun _ : Equiv.Perm (Fin 2) ↦ (0 : ℝ)) t = 1 := by
    simp [groupActionSemigroup_def, hgen]
  rw [ctTvDist_def]
  have hrow (x : Fin 2) :
      tvDistVec (groupActionSemigroup (fun _ : Equiv.Perm (Fin 2) ↦ (0 : ℝ)) t x)
        (uniformDist (Fin 2)) = 1 / 2 := by
    rw [hsemi, tvDistVec_apply, Fin.sum_univ_two]
    fin_cases x <;> norm_num [Matrix.one_apply, uniformDist_apply]
  refine le_antisymm (sup'_le _ _ fun x _ ↦ (hrow x).le) ?_
  exact (hrow 0).symm.trans_le (le_sup' (f := fun x : Fin 2 ↦
    tvDistVec (groupActionSemigroup (fun _ : Equiv.Perm (Fin 2) ↦ (0 : ℝ)) t x)
      (uniformDist (Fin 2))) (mem_univ (0 : Fin 2)))

/-- Negative witness: the zero-rate chain on `Fin 2` never reaches TV distance `≤ 1 / 4`. -/
theorem not_forall_tvDistVec_zero_rate_finTwo_le_quarter (t : ℝ) :
    ¬ ∀ x : Fin 2,
      tvDistVec (groupActionSemigroup (fun _ : Equiv.Perm (Fin 2) ↦ (0 : ℝ)) t x)
        (uniformDist (Fin 2)) ≤ 1 / 4 := by
  rw [← ctTvDist_le_iff, ctTvDist_zero_rate_finTwo]
  norm_num

end Witnesses

end ProbabilityTheory
