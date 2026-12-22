module

public import PaperLib.Geometry.MetricLieGroup.Milnor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Geometry.Lie.RightInvariantVectorField
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

/-!
# Left-Trivialized Covariant Calculus, Higher Variations, and Equivariant Potentials

Left-trivialized Riemannian calculus along curves in finite-dimensional real metric Lie groups:
1. Adjoint-transpose $\mathrm{ad}_X^*$, Koszul decomposition, bi-invariant reductions, and
   pointwise curve lifts preserving `ContDiff` / `ContDiffOn`.
2. Left-trivialized velocities and fields,
   $D_t(g\eta) = g(\dot{\eta} + \nabla^{\mathfrak{g}}_\xi\eta)$,
   iterated derivatives $D_t\dot{g}$, $D_t^2\dot{g}$, $D_t^3\dot{g}$, curvature along curves, and
   the bi-invariant cubic reduction $\dddot{\xi} + [\xi, \ddot{\xi}]$.
3. Relative kinematics for $h = g_1^{-1} g_2$, left-invariant distance, equivariant partial
   gradients, and concrete witnesses on `LieAlgebra.Milnor3`.

## Main declarations

* `LieAlgebra.adAdjoint`, `metricLeviCivita_eq_half_lie_sub_adAdjoint`,
  `eulerArnoldDrift_eq_neg_adAdjoint_self`, `metricLeviCivita_eq_half_lie_of_lieInvariant`,
  `metricCurvature_eq_neg_quarter_lie_of_lieInvariant`, `covDerivLieCurveWithin`,
  `covDerivLieCurve`, `biInvariant_cubic_operator_eq`.
* `TauCeti.Manifold.leftTrivializedVelocityWithin`, `leftTrivializedVelocity`,
  `leftTrivializedField`, `leftInvariantFieldAlongCurve`, `leftTrivializedCovDerivWithin`,
  `leftTrivializedCovDeriv`, `curveVelocityWithin_inv_mul`, `curveVelocity_inv_mul`.
* `CovariantDerivative.IsLeviCivitaConnection.alongCurveWithin_leftInvariantFieldAlongCurve`,
  `leftTrivialized_alongCurve`, `acceleration_eq_mulInvariantVectorField`,
  `iteratedCovDeriv_{two,three}_eq_mulInvariantVectorField`,
  `curvatureTensor_acceleration_curveVelocity`, `biInvariant_cubic_eulerLagrange_eq`.
* `TauCeti.{riemannianEDist,edist,dist}_mul_left`, `TauCeti.Manifold.mfderiv_mul_left_mgradient`,
  `mgradient_fst_mul_left_invariant`, `mfderiv_inv_mul_mgradient_fst`,
  `dist_sq_potential_diag_left_invariant`, `dist_sq_potential_symm`.
* Witnesses: `LieAlgebra.Milnor3.so3_lieInvariant_inner` through
  `not_lieInvariant_inner_two_one_one`.

## References

* Efstratios Stratoglou, Leonardo Colombo, Tomoki Ohsawa, *Optimal Control with Broken Symmetry
  of Multi-Agent Systems on Lie Groups*, arXiv:2204.06050 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace ContDiff Manifold
noncomputable section

/-! ### 1. Adjoint-Transpose Decomposition and Algebraic Curve Calculus -/

namespace LieAlgebra
section AdAdjoint

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- The metric adjoint $\mathrm{ad}_X^* \colon L \to L$ of $\mathrm{ad}_X$. -/
def adAdjoint (X : L) : L →ₗ[ℝ] L := LinearMap.adjoint (LieAlgebra.ad ℝ L X)

theorem adAdjoint_def (X : L) : adAdjoint X = LinearMap.adjoint (LieAlgebra.ad ℝ L X) := rfl

@[simp, grind =] theorem inner_adAdjoint_left (X Y Z : L) :
    ⟪adAdjoint X Y, Z⟫ = ⟪Y, ⁅X, Z⁆⟫ := by
  rw [adAdjoint_def, LinearMap.adjoint_inner_left, LieAlgebra.ad_apply]

@[simp, grind =] theorem inner_adAdjoint_right (X Y Z : L) :
    ⟪Y, adAdjoint X Z⟫ = ⟪⁅X, Y⁆, Z⟫ := by
  rw [adAdjoint_def, LinearMap.adjoint_inner_right, LieAlgebra.ad_apply]

@[simp, grind =] theorem adAdjoint_add (X₁ X₂ : L) :
    adAdjoint (X₁ + X₂) = adAdjoint X₁ + adAdjoint X₂ := by
  rw [adAdjoint_def, adAdjoint_def, adAdjoint_def, map_add, map_add]

@[simp, grind =] theorem adAdjoint_smul (c : ℝ) (X : L) :
    adAdjoint (c • X) = c • adAdjoint X := by
  rw [adAdjoint_def, adAdjoint_def, map_smul, map_smulₛₗ, starRingEnd_apply, star_trivial]

@[simp, grind =] theorem adAdjoint_zero : adAdjoint (0 : L) = 0 := by
  rw [adAdjoint_def, map_zero, map_zero]

@[simp, grind =] theorem adAdjoint_neg (X : L) : adAdjoint (-X) = -adAdjoint X := by
  rw [adAdjoint_def, adAdjoint_def, map_neg, map_neg]

/-- **Adjoint-transpose Koszul decomposition:**
$\nabla_X Y = \frac{1}{2}([X, Y] - \mathrm{ad}_X^* Y - \mathrm{ad}_Y^* X)$. -/
theorem metricLeviCivita_eq_half_lie_sub_adAdjoint (X Y : L) :
    metricLeviCivita X Y = (2 : ℝ)⁻¹ • (⁅X, Y⁆ - adAdjoint X Y - adAdjoint Y X) := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  rw [inner_metricLeviCivita, real_inner_smul_left, inner_sub_left, inner_sub_left,
    inner_adAdjoint_left, inner_adAdjoint_left, ← lie_skew X Z, inner_neg_right,
    real_inner_comm Y ⁅Z, X⁆, real_inner_comm X ⁅Y, Z⁆]; ring

/-- The Euler--Arnold drift satisfies $B(X) = \nabla_X X = -\mathrm{ad}_X^* X$. -/
theorem eulerArnoldDrift_eq_neg_adAdjoint_self (X : L) : eulerArnoldDrift X = -adAdjoint X X := by
  rw [eulerArnoldDrift_def, metricLeviCivita_eq_half_lie_sub_adAdjoint, lie_self, zero_sub]; module

/-- For an $\mathrm{ad}$-invariant inner product, $\mathrm{ad}_X^* Y = -[X, Y]$. -/
theorem adAdjoint_eq_neg_ad_of_lieInvariant
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L)) (X Y : L) :
    adAdjoint X Y = -⁅X, Y⁆ := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  have h : ⟪⁅X, Y⁆, Z⟫ = -⟪Y, ⁅X, Z⁆⟫ := by
    simpa only [innerₗ_apply_apply] using had X Y Z
  rw [inner_adAdjoint_left, inner_neg_left, h, neg_neg]

/-- For an $\mathrm{ad}$-invariant inner product, $\mathrm{ad}_X^* Y = [Y, X]$. -/
theorem adAdjoint_eq_lie_swap_of_lieInvariant
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L)) (X Y : L) :
    adAdjoint X Y = ⁅Y, X⁆ := by
  rw [adAdjoint_eq_neg_ad_of_lieInvariant had, lie_skew]

/-- For an $\mathrm{ad}$-invariant inner product, $\nabla_X Y = \frac{1}{2}[X, Y]$. -/
theorem metricLeviCivita_eq_half_lie_of_lieInvariant
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L)) (X Y : L) :
    metricLeviCivita X Y = (2 : ℝ)⁻¹ • ⁅X, Y⁆ := by
  rw [metricLeviCivita_eq_half_lie_sub_adAdjoint, adAdjoint_eq_neg_ad_of_lieInvariant had,
    adAdjoint_eq_neg_ad_of_lieInvariant had, ← lie_skew X Y]; module

/-- For an $\mathrm{ad}$-invariant inner product, the Euler--Arnold drift vanishes. -/
theorem eulerArnoldDrift_eq_zero_of_lieInvariant
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L)) (X : L) : eulerArnoldDrift X = 0 := by
  rw [eulerArnoldDrift_def, metricLeviCivita_eq_half_lie_of_lieInvariant had, lie_self, smul_zero]

/-- For an $\mathrm{ad}$-invariant inner product, $R(X, Y) Z = -\frac{1}{4}[[X, Y], Z]$. -/
theorem metricCurvature_eq_neg_quarter_lie_of_lieInvariant
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L)) (X Y Z : L) :
    metricCurvature X Y Z = -(4 : ℝ)⁻¹ • ⁅⁅X, Y⁆, Z⁆ := by
  rw [metricCurvature_def, metricLeviCivita_eq_half_lie_of_lieInvariant had Y Z,
    metricLeviCivita_eq_half_lie_of_lieInvariant had X ((2 : ℝ)⁻¹ • ⁅Y, Z⁆),
    metricLeviCivita_eq_half_lie_of_lieInvariant had X Z,
    metricLeviCivita_eq_half_lie_of_lieInvariant had Y ((2 : ℝ)⁻¹ • ⁅X, Z⁆),
    metricLeviCivita_eq_half_lie_of_lieInvariant had ⁅X, Y⁆ Z,
    lie_smul, lie_smul, leibniz_lie X Y Z]; module

/-- The algebraic Levi-Civita connection bundled as a continuous bilinear map. -/
def metricLeviCivitaBilin : L →L[ℝ] L →L[ℝ] L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Y ↦ metricLeviCivita X Y
          map_add' := fun Y₁ Y₂ ↦ metricLeviCivita_add_right X Y₁ Y₂
          map_smul' := fun c Y ↦ metricLeviCivita_smul_right c X Y }
      map_add' := fun X₁ X₂ ↦ by ext Y; exact metricLeviCivita_add_left X₁ X₂ Y
      map_smul' := fun c X ↦ by ext Y; exact metricLeviCivita_smul_left c X Y }

@[simp, grind =] theorem metricLeviCivitaBilin_apply (X Y : L) :
    metricLeviCivitaBilin X Y = metricLeviCivita X Y := rfl

/-- The Lie bracket bundled as a continuous bilinear map. -/
def lieBracketBilin : L →L[ℝ] L →L[ℝ] L :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap
        { toFun := fun Y ↦ ⁅X, Y⁆
          map_add' := fun Y₁ Y₂ ↦ lie_add X Y₁ Y₂
          map_smul' := fun c Y ↦ lie_smul c X Y }
      map_add' := fun X₁ X₂ ↦ by ext Y; exact add_lie X₁ X₂ Y
      map_smul' := fun c X ↦ by ext Y; exact smul_lie c X Y }

@[simp, grind =] theorem lieBracketBilin_apply (X Y : L) : lieBracketBilin X Y = ⁅X, Y⁆ := rfl

/-- Pointwise `metricLeviCivita` preserves `ContDiff ℝ n`. -/
theorem contDiff_metricLeviCivita {n : WithTop ℕ∞} {ξ η : ℝ → L}
    (hξ : ContDiff ℝ n ξ) (hη : ContDiff ℝ n η) :
    ContDiff ℝ n (fun t ↦ metricLeviCivita (ξ t) (η t)) := by
  simpa only [Function.comp_apply, metricLeviCivitaBilin_apply] using
    (metricLeviCivitaBilin.contDiff.comp hξ).clm_apply hη

/-- Pointwise `metricLeviCivita` preserves `ContDiffOn ℝ n`. -/
theorem contDiffOn_metricLeviCivita {n : WithTop ℕ∞} {s : Set ℝ} {ξ η : ℝ → L}
    (hξ : ContDiffOn ℝ n ξ s) (hη : ContDiffOn ℝ n η s) :
    ContDiffOn ℝ n (fun t ↦ metricLeviCivita (ξ t) (η t)) s := by
  simpa only [Function.comp_apply, metricLeviCivitaBilin_apply] using
    (metricLeviCivitaBilin.contDiff.comp_contDiffOn hξ).clm_apply hη

private theorem bilin_hasDerivWithinAt (B : L →ₗ[ℝ] L →ₗ[ℝ] L)
    {ξ η : ℝ → L} {ξ' η' : L} {s : Set ℝ} {t : ℝ}
    (hξ : HasDerivWithinAt ξ ξ' s t) (hη : HasDerivWithinAt η η' s t) :
    HasDerivWithinAt (fun r ↦ B (ξ r) (η r)) (B ξ' (η t) + B (ξ t) η') s t := by
  let b := stdOrthonormalBasis ℝ L
  have hcξ (i) : HasDerivWithinAt (fun r ↦ ⟪b i, ξ r⟫) ⟪b i, ξ'⟫ s t := by
    simpa only [inner_zero_left, add_zero] using (hasDerivWithinAt_const t s (b i)).inner ℝ hξ
  have hcη (j) : HasDerivWithinAt (fun r ↦ ⟪b j, η r⟫) ⟪b j, η'⟫ s t := by
    simpa only [inner_zero_left, add_zero] using (hasDerivWithinAt_const t s (b j)).inner ℝ hη
  have hsum : HasDerivWithinAt
      (fun r ↦ ∑ i, ⟪b i, ξ r⟫ • ∑ j, ⟪b j, η r⟫ • B (b i) (b j))
      (∑ i, (⟪b i, ξ'⟫ • ∑ j, ⟪b j, η t⟫ • B (b i) (b j) +
        ⟪b i, ξ t⟫ • ∑ j, ⟪b j, η'⟫ • B (b i) (b j))) s t := by
    rw [show (fun r ↦ ∑ i, ⟪b i, ξ r⟫ • ∑ j, ⟪b j, η r⟫ • B (b i) (b j)) =
      ∑ i, fun r ↦ ⟪b i, ξ r⟫ • ∑ j, ⟪b j, η r⟫ • B (b i) (b j) from
        funext fun r ↦ by simp only [Finset.sum_apply]]
    refine HasDerivWithinAt.sum fun i _ ↦ ?_
    have hinner : HasDerivWithinAt (fun r ↦ ∑ j, ⟪b j, η r⟫ • B (b i) (b j))
        (∑ j, ⟪b j, η'⟫ • B (b i) (b j)) s t := by
      rw [show (fun r ↦ ∑ j, ⟪b j, η r⟫ • B (b i) (b j)) =
          ∑ j, fun r ↦ ⟪b j, η r⟫ • B (b i) (b j) from
        funext fun r ↦ by simp only [Finset.sum_apply]]
      exact HasDerivWithinAt.sum fun j _ ↦ (hcη j).smul_const (B (b i) (b j))
    have hsmul :
        HasDerivWithinAt (fun r ↦ ⟪b i, ξ r⟫ • ∑ j, ⟪b j, η r⟫ • B (b i) (b j))
          (⟪b i, ξ'⟫ • ∑ j, ⟪b j, η t⟫ • B (b i) (b j) +
            ⟪b i, ξ t⟫ • ∑ j, ⟪b j, η'⟫ • B (b i) (b j)) s t := by
      rw [add_comm]; exact (hcξ i).smul hinner
    exact hsmul
  have hexp (u v : L) :
      B u v = ∑ i, ⟪b i, u⟫ • ∑ j, ⟪b j, v⟫ • B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr' u]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (⟪b i, u⟫ • ·) ?_
    conv_lhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul]
  have hfun : (fun r ↦ ∑ i, ⟪b i, ξ r⟫ • ∑ j, ⟪b j, η r⟫ • B (b i) (b j)) =
      fun r ↦ B (ξ r) (η r) := funext fun r ↦ (hexp (ξ r) (η r)).symm
  have hval : (∑ i, (⟪b i, ξ'⟫ • ∑ j, ⟪b j, η t⟫ • B (b i) (b j) +
      ⟪b i, ξ t⟫ • ∑ j, ⟪b j, η'⟫ • B (b i) (b j))) =
      B ξ' (η t) + B (ξ t) η' := by
    rw [Finset.sum_add_distrib, ← hexp ξ' (η t), ← hexp (ξ t) η']
  rwa [hfun, hval] at hsum

/-- Within-set product rule for `t ↦ metricLeviCivita (ξ t) (η t)`. -/
theorem hasDerivWithinAt_metricLeviCivita {ξ η : ℝ → L} {ξ' η' : L} {s : Set ℝ} {t : ℝ}
    (hξ : HasDerivWithinAt ξ ξ' s t) (hη : HasDerivWithinAt η η' s t) :
    HasDerivWithinAt (fun r ↦ metricLeviCivita (ξ r) (η r))
      (metricLeviCivita ξ' (η t) + metricLeviCivita (ξ t) η') s t :=
  bilin_hasDerivWithinAt metricLeviCivitaBilin.toLinearMap₁₂ hξ hη

/-- Product rule for `t ↦ metricLeviCivita (ξ t) (η t)`. -/
theorem hasDerivAt_metricLeviCivita {ξ η : ℝ → L} {ξ' η' : L} {t : ℝ}
    (hξ : HasDerivAt ξ ξ' t) (hη : HasDerivAt η η' t) :
    HasDerivAt (fun r ↦ metricLeviCivita (ξ r) (η r))
      (metricLeviCivita ξ' (η t) + metricLeviCivita (ξ t) η') t :=
  hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_metricLeviCivita hξ.hasDerivWithinAt hη.hasDerivWithinAt)

/-- Within-set product rule for `t ↦ ⁅ξ t, η t⁆`. -/
theorem hasDerivWithinAt_lie {ξ η : ℝ → L} {ξ' η' : L} {s : Set ℝ} {t : ℝ}
    (hξ : HasDerivWithinAt ξ ξ' s t) (hη : HasDerivWithinAt η η' s t) :
    HasDerivWithinAt (fun r ↦ ⁅ξ r, η r⁆) (⁅ξ', η t⁆ + ⁅ξ t, η'⁆) s t :=
  bilin_hasDerivWithinAt lieBracketBilin.toLinearMap₁₂ hξ hη

/-- Product rule for `t ↦ ⁅ξ t, η t⁆`. -/
theorem hasDerivAt_lie {ξ η : ℝ → L} {ξ' η' : L} {t : ℝ}
    (hξ : HasDerivAt ξ ξ' t) (hη : HasDerivAt η η' t) :
    HasDerivAt (fun r ↦ ⁅ξ r, η r⁆) (⁅ξ', η t⁆ + ⁅ξ t, η'⁆) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_lie hξ.hasDerivWithinAt hη.hasDerivWithinAt)

/-- Left-trivialized covariant derivative operator within `s`:
$D_\xi^{\mathrm{within}} \eta(t) = \dot{\eta}_s(t) + \nabla^{\mathfrak{g}}_{\xi(t)} \eta(t)$. -/
def covDerivLieCurveWithin (ξ η : ℝ → L) (s : Set ℝ) (t : ℝ) : L :=
  derivWithin η s t + metricLeviCivita (ξ t) (η t)

/-- Unrestricted left-trivialized covariant derivative operator. -/
def covDerivLieCurve (ξ η : ℝ → L) (t : ℝ) : L :=
  deriv η t + metricLeviCivita (ξ t) (η t)

theorem covDerivLieCurveWithin_def (ξ η : ℝ → L) (s : Set ℝ) (t : ℝ) :
    covDerivLieCurveWithin ξ η s t = derivWithin η s t + metricLeviCivita (ξ t) (η t) := rfl

theorem covDerivLieCurve_def (ξ η : ℝ → L) (t : ℝ) :
    covDerivLieCurve ξ η t = deriv η t + metricLeviCivita (ξ t) (η t) := rfl

@[simp, grind =] theorem covDerivLieCurveWithin_univ (ξ η : ℝ → L) :
    covDerivLieCurveWithin ξ η Set.univ = covDerivLieCurve ξ η := by
  funext t; rw [covDerivLieCurveWithin_def, covDerivLieCurve_def, derivWithin_univ]

/-- Metric compatibility of `covDerivLieCurveWithin`. -/
theorem hasDerivWithinAt_inner_eq_covDerivLieCurveWithin {ξ η₁ η₂ : ℝ → L}
    {s : Set ℝ} {t : ℝ}
    (h₁ : DifferentiableWithinAt ℝ η₁ s t) (h₂ : DifferentiableWithinAt ℝ η₂ s t) :
    HasDerivWithinAt (fun r ↦ ⟪η₁ r, η₂ r⟫)
      (⟪covDerivLieCurveWithin ξ η₁ s t, η₂ t⟫ +
        ⟪η₁ t, covDerivLieCurveWithin ξ η₂ s t⟫) s t := by
  have h := h₁.hasDerivWithinAt.inner ℝ h₂.hasDerivWithinAt
  have hcompat := inner_metricLeviCivita_add (ξ t) (η₁ t) (η₂ t)
  have heq : ⟪η₁ t, derivWithin η₂ s t⟫ + ⟪derivWithin η₁ s t, η₂ t⟫ =
      ⟪covDerivLieCurveWithin ξ η₁ s t, η₂ t⟫ +
        ⟪η₁ t, covDerivLieCurveWithin ξ η₂ s t⟫ := by
    rw [covDerivLieCurveWithin_def, covDerivLieCurveWithin_def, inner_add_left, inner_add_right]
    linarith
  rwa [← heq]

/-- For an $\mathrm{ad}$-invariant inner product, $D_\xi \xi = \dot{\xi}$ within `s`. -/
theorem covDerivLieCurveWithin_self_of_lieInvariant
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L))
    (ξ : ℝ → L) (s : Set ℝ) (t : ℝ) :
    covDerivLieCurveWithin ξ ξ s t = derivWithin ξ s t := by
  rw [covDerivLieCurveWithin_def, metricLeviCivita_eq_half_lie_of_lieInvariant had, lie_self,
    smul_zero, add_zero]

/-- For an $\mathrm{ad}$-invariant inner product, $D_\xi \xi = \dot{\xi}$. -/
theorem covDerivLieCurve_self_of_lieInvariant
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L)) (ξ : ℝ → L) (t : ℝ) :
    covDerivLieCurve ξ ξ t = deriv ξ t := by
  rw [← congrFun (covDerivLieCurveWithin_univ ξ ξ) t,
    covDerivLieCurveWithin_self_of_lieInvariant had, derivWithin_univ]

/-- **Bi-invariant cubic operator reduction (within `s`):**
$D_\xi \xi^{(2)}(t) + R(\xi^{(1)}(t), \xi(t))\xi(t) = \dddot{\xi}(t) + [\xi(t), \ddot{\xi}(t)]$. -/
theorem biInvariant_cubic_operator_within_eq
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L))
    {ξ : ℝ → L} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hξ1 : DifferentiableWithinAt ℝ ξ s t)
    (hξ2 : DifferentiableWithinAt ℝ (derivWithin ξ s) s t)
    (hξ3 : DifferentiableWithinAt ℝ (derivWithin (derivWithin ξ s) s) s t) :
    let ξ₁ := covDerivLieCurveWithin ξ ξ s; let ξ₂ := covDerivLieCurveWithin ξ ξ₁ s
    covDerivLieCurveWithin ξ ξ₂ s t + metricCurvature (ξ₁ t) (ξ t) (ξ t) =
      derivWithin (derivWithin (derivWithin ξ s) s) s t +
        ⁅ξ t, derivWithin (derivWithin ξ s) s t⁆ := by
  intro ξ₁ ξ₂
  have hξ₁_eq : ξ₁ = derivWithin ξ s :=
    funext fun r ↦ covDerivLieCurveWithin_self_of_lieInvariant had ξ s r
  have hξ₂_eq : ξ₂ = fun r ↦ derivWithin (derivWithin ξ s) s r +
      (2 : ℝ)⁻¹ • ⁅ξ r, derivWithin ξ s r⁆ := funext fun r ↦ by
    simp only [ξ₂, covDerivLieCurveWithin_def, hξ₁_eq,
      metricLeviCivita_eq_half_lie_of_lieInvariant had]
  have hξ₂_deriv : HasDerivWithinAt ξ₂ (derivWithin (derivWithin (derivWithin ξ s) s) s t +
      (2 : ℝ)⁻¹ • (⁅derivWithin ξ s t, derivWithin ξ s t⁆ +
        ⁅ξ t, derivWithin (derivWithin ξ s) s t⁆)) s t := by
    rw [hξ₂_eq]; exact hξ3.hasDerivWithinAt.add
      ((hasDerivWithinAt_lie hξ1.hasDerivWithinAt hξ2.hasDerivWithinAt).const_smul (2 : ℝ)⁻¹)
  have hcurv : metricCurvature (ξ₁ t) (ξ t) (ξ t) =
      -(4 : ℝ)⁻¹ • ⁅ξ t, ⁅ξ t, derivWithin ξ s t⁆⁆ := by
    rw [hξ₁_eq, metricCurvature_eq_neg_quarter_lie_of_lieInvariant had,
      ← lie_skew (derivWithin ξ s t) (ξ t), neg_lie,
      ← lie_skew (ξ t) ⁅ξ t, derivWithin ξ s t⁆]
  rw [covDerivLieCurveWithin_def, hξ₂_deriv.derivWithin hs,
    metricLeviCivita_eq_half_lie_of_lieInvariant had, hξ₂_eq, hcurv]
  dsimp only; rw [lie_self, zero_add, lie_add, lie_smul]; module

/-- **Bi-invariant cubic operator reduction (unrestricted):**
$D_\xi \xi^{(2)}(t) + R(\xi^{(1)}(t), \xi(t))\xi(t) = \dddot{\xi}(t) + [\xi(t), \ddot{\xi}(t)]$. -/
theorem biInvariant_cubic_operator_eq
    (had : LinearMap.BilinForm.lieInvariant L (innerₗ L)) {ξ : ℝ → L} {t : ℝ}
    (hξ1 : DifferentiableAt ℝ ξ t) (hξ2 : DifferentiableAt ℝ (deriv ξ) t)
    (hξ3 : DifferentiableAt ℝ (deriv (deriv ξ)) t) :
    let ξ₁ := covDerivLieCurve ξ ξ; let ξ₂ := covDerivLieCurve ξ ξ₁
    covDerivLieCurve ξ ξ₂ t + metricCurvature (ξ₁ t) (ξ t) (ξ t) =
      deriv (deriv (deriv ξ)) t + ⁅ξ t, deriv (deriv ξ) t⁆ := by
  have h := biInvariant_cubic_operator_within_eq had (s := Set.univ) (t := t)
    uniqueDiffWithinAt_univ hξ1.differentiableWithinAt
    (by simpa only [derivWithin_univ] using hξ2.differentiableWithinAt)
    (by simpa only [derivWithin_univ] using hξ3.differentiableWithinAt)
  simpa only [covDerivLieCurveWithin_univ, derivWithin_univ] using h

end AdAdjoint
end LieAlgebra

/-! ### 2. Left-Trivialized Velocity, Vector Fields, and Relative Kinematics -/

open Bundle Manifold VectorField
open scoped Topology
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Manifold
section LeftTrivializationDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

variable (I) in
/-- Left-trivialized velocity within `s`:
$\xi_s(t) = d(L_{g(t)^{-1}})_{g(t)}(\dot{g}_s(t))$. -/
def leftTrivializedVelocityWithin (g : ℝ → G) (s : Set ℝ) (t : ℝ) :
    TangentSpace I (1 : G) :=
  mfderiv I I ((g t)⁻¹ * ·) (g t) (curveVelocityWithin I g s t)

variable (I) in
/-- Unrestricted left-trivialized velocity $\xi(t) = d(L_{g(t)^{-1}})_{g(t)}(\dot{g}(t))$. -/
def leftTrivializedVelocity (g : ℝ → G) (t : ℝ) : TangentSpace I (1 : G) :=
  leftTrivializedVelocityWithin I g Set.univ t

theorem leftTrivializedVelocityWithin_def (g : ℝ → G) (s : Set ℝ) (t : ℝ) :
    leftTrivializedVelocityWithin I g s t =
      mfderiv I I ((g t)⁻¹ * ·) (g t) (curveVelocityWithin I g s t) := rfl

@[simp, grind =] theorem leftTrivializedVelocityWithin_univ (g : ℝ → G) :
    leftTrivializedVelocityWithin I g Set.univ = leftTrivializedVelocity I g := rfl

theorem leftTrivializedVelocity_def (g : ℝ → G) (t : ℝ) :
    leftTrivializedVelocity I g t = mfderiv I I ((g t)⁻¹ * ·) (g t) (curveVelocity I g t) := by
  rw [← congrFun (leftTrivializedVelocityWithin_univ (I := I) g) t,
    leftTrivializedVelocityWithin_def, curveVelocityWithin_univ]

@[simp] theorem leftTrivializedVelocityWithin_const (x : G) (s : Set ℝ) (t : ℝ) :
    leftTrivializedVelocityWithin I (fun _ : ℝ ↦ x) s t = 0 := by
  rw [leftTrivializedVelocityWithin_def, curveVelocityWithin_const, map_zero]; rfl

@[simp] theorem leftTrivializedVelocity_const (x : G) (t : ℝ) :
    leftTrivializedVelocity I (fun _ : ℝ ↦ x) t = 0 :=
  leftTrivializedVelocityWithin_const x Set.univ t

@[simp, grind =] theorem mulInvariantVectorField_leftTrivializedVelocityWithin
    [ContMDiffMul I 1 G] (g : ℝ → G) (s : Set ℝ) (t : ℝ) :
    mulInvariantVectorField (leftTrivializedVelocityWithin I g s t) (g t) =
      curveVelocityWithin I g s t := TauCeti.mulInvariantVectorField_mfderiv_inv_mul _

@[simp, grind =] theorem mulInvariantVectorField_leftTrivializedVelocity [ContMDiffMul I 1 G]
    (g : ℝ → G) (t : ℝ) :
    mulInvariantVectorField (leftTrivializedVelocity I g t) (g t) = curveVelocity I g t := by
  rw [← curveVelocityWithin_univ]
  exact mulInvariantVectorField_leftTrivializedVelocityWithin (I := I) g Set.univ t

variable (I) in
/-- Left-trivialization of a vector field `X` along `g : ℝ → G`. -/
def leftTrivializedField (g : ℝ → G) (X : ∀ t : ℝ, TangentSpace I (g t)) (t : ℝ) :
    TangentSpace I (1 : G) := mfderiv I I ((g t)⁻¹ * ·) (g t) (X t)

variable (I) in
/-- Left-translated vector field along `g : ℝ → G` reconstructed from a curve in `T_1 G`. -/
def leftInvariantFieldAlongCurve (g : ℝ → G) (η : ℝ → TangentSpace I (1 : G)) (t : ℝ) :
    TangentSpace I (g t) := mulInvariantVectorField (η t) (g t)

theorem leftTrivializedField_def (g : ℝ → G) (X : ∀ t : ℝ, TangentSpace I (g t)) (t : ℝ) :
    leftTrivializedField I g X t = mfderiv I I ((g t)⁻¹ * ·) (g t) (X t) := rfl

theorem leftInvariantFieldAlongCurve_def (g : ℝ → G)
    (η : ℝ → TangentSpace I (1 : G)) (t : ℝ) :
    leftInvariantFieldAlongCurve I g η t = mulInvariantVectorField (η t) (g t) := rfl

@[simp, grind =] theorem leftInvariantFieldAlongCurve_leftTrivializedField [ContMDiffMul I 1 G]
    (g : ℝ → G) (X : ∀ t : ℝ, TangentSpace I (g t)) (t : ℝ) :
    leftInvariantFieldAlongCurve I g (leftTrivializedField I g X) t = X t :=
  TauCeti.mulInvariantVectorField_mfderiv_inv_mul (X t)

@[simp, grind =] theorem leftTrivializedField_leftInvariantFieldAlongCurve [ContMDiffMul I 1 G]
    (g : ℝ → G) (η : ℝ → TangentSpace I (1 : G)) (t : ℝ) :
    leftTrivializedField I g (leftInvariantFieldAlongCurve I g η) t = η t :=
  TauCeti.mfderiv_inv_mul_mulInvariantVectorField (η t) (g t)

@[simp] theorem leftTrivializedField_curveVelocityWithin (g : ℝ → G) (s : Set ℝ) (t : ℝ) :
    leftTrivializedField I g (curveVelocityWithin I g s) t =
      leftTrivializedVelocityWithin I g s t := rfl

@[simp] theorem leftTrivializedField_curveVelocity (g : ℝ → G) (t : ℝ) :
    leftTrivializedField I g (curveVelocity I g) t = leftTrivializedVelocity I g t := by
  rw [leftTrivializedField_def, leftTrivializedVelocity_def]
end LeftTrivializationDefs

section RelativeConfiguration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
/-- **Within-set relative configuration kinematics.** For $h(r) = g_1(r)^{-1} g_2(r)$,
$\dot{h}_s(t) = -d(R_{h(t)})_1(\xi_1(t)) + d(L_{h(t)})_1(\xi_2(t))$. -/
theorem curveVelocityWithin_inv_mul {g₁ g₂ : ℝ → G} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hg₁ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I g₁ s t)
    (hg₂ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I g₂ s t) :
    curveVelocityWithin I (fun r ↦ (g₁ r)⁻¹ * g₂ r) s t =
      -mulRightInvariantVectorField
          (leftTrivializedVelocityWithin I g₁ s t) ((g₁ t)⁻¹ * g₂ t) +
        mulInvariantVectorField
          (leftTrivializedVelocityWithin I g₂ s t) ((g₁ t)⁻¹ * g₂ t) := by
  have hinv_diff : MDifferentiableAt I I (fun x : G ↦ x⁻¹) (g₁ t) :=
    (contMDiff_inv I 1).mdifferentiableAt one_ne_zero
  have hmul_diff : MDifferentiableAt (I.prod I) I
      (fun p : G × G ↦ p.1 * p.2) ((g₁ t)⁻¹, g₂ t) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have hg₁_inv : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun r ↦ (g₁ r)⁻¹) s t :=
    hinv_diff.comp_mdifferentiableWithinAt t hg₁
  have hcomp := hmul_diff.hasMFDerivAt.comp_hasMFDerivWithinAt t
    ((hasMFDerivWithinAt_curveVelocityWithin hg₁_inv).prodMk
      (hasMFDerivWithinAt_curveVelocityWithin hg₂))
  let v : TangentSpace (I.prod I) ((g₁ t)⁻¹, g₂ t) :=
    ((curveVelocityWithin I (fun r ↦ (g₁ r)⁻¹) s t : E),
      (curveVelocityWithin I g₂ s t : E))
  have hvel : curveVelocityWithin I (fun r ↦ (g₁ r)⁻¹ * g₂ r) s t =
      mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) ((g₁ t)⁻¹, g₂ t) v := by
    have hmd := hcomp.mfderivWithin hs.uniqueMDiffWithinAt
    rw [curveVelocityWithin_apply]
    change mfderivWithin 𝓘(ℝ, ℝ) I
      ((fun p : G × G ↦ p.1 * p.2) ∘ fun y ↦ ((g₁ y)⁻¹, g₂ y))
      s t (1 : TangentSpace 𝓘(ℝ, ℝ) t) = _
    rw [hmd]; change mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) ((g₁ t)⁻¹, g₂ t)
      ((1 : ℝ) • (curveVelocityWithin I (fun r ↦ (g₁ r)⁻¹) s t : E),
        (1 : ℝ) • (curveVelocityWithin I g₂ s t : E)) = _
    simp only [one_smul, v]
  rw [hvel, mfderiv_prod_eq_add_apply hmul_diff]
  have hfirst : mfderiv I I (· * g₂ t) (g₁ t)⁻¹
      (curveVelocityWithin I (fun r ↦ (g₁ r)⁻¹) s t) =
      -mulRightInvariantVectorField
        (leftTrivializedVelocityWithin I g₁ s t) ((g₁ t)⁻¹ * g₂ t) := by
    have hinv_vel : curveVelocityWithin I (fun r ↦ (g₁ r)⁻¹) s t =
        -mulRightInvariantVectorField (leftTrivializedVelocityWithin I g₁ s t) (g₁ t)⁻¹ := by
      have hmap := curveVelocityWithin_map (f := fun x : G ↦ x⁻¹) hinv_diff hs hg₁
      rw [← mulInvariantVectorField_leftTrivializedVelocityWithin g₁ s t] at hmap
      exact hmap.trans (GroupLieAlgebra.mfderiv_inv_mulInvariantVectorField _ (g₁ t))
    rw [hinv_vel, map_neg, mulRightInvariantVectorField_apply, mulRightInvariantVectorField_apply]
    have hfun : (· * g₂ t) ∘ (fun x : G ↦ x * (g₁ t)⁻¹) =
        fun x : G ↦ x * ((g₁ t)⁻¹ * g₂ t) :=
      funext fun x ↦ by simp only [Function.comp_apply, mul_assoc]
    rw [← mfderiv_comp_apply_of_eq (1 : G) ((contMDiff_mul_right (n := 1)).mdifferentiableAt
      one_ne_zero) ((contMDiff_mul_right (n := 1)).mdifferentiableAt one_ne_zero) (one_mul _),
      hfun]
  have hsecond : mfderiv I I ((g₁ t)⁻¹ * ·) (g₂ t) (curveVelocityWithin I g₂ s t) =
      mulInvariantVectorField
        (leftTrivializedVelocityWithin I g₂ s t) ((g₁ t)⁻¹ * g₂ t) := by
    rw [← mulInvariantVectorField_leftTrivializedVelocityWithin g₂ s t,
      mfderiv_mul_left_mulInvariantVectorField]
  exact congrArg₂ (· + ·) hfirst hsecond

/-- **Unrestricted relative configuration kinematics.** -/
theorem curveVelocity_inv_mul {g₁ g₂ : ℝ → G} {t : ℝ}
    (hg₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I g₁ t)
    (hg₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I g₂ t) :
    curveVelocity I (fun r ↦ (g₁ r)⁻¹ * g₂ r) t =
      -mulRightInvariantVectorField (leftTrivializedVelocity I g₁ t) ((g₁ t)⁻¹ * g₂ t) +
        mulInvariantVectorField (leftTrivializedVelocity I g₂ t) ((g₁ t)⁻¹ * g₂ t) := by
  simpa only [curveVelocityWithin_univ, leftTrivializedVelocityWithin_univ] using
    curveVelocityWithin_inv_mul (s := Set.univ) uniqueDiffWithinAt_univ
      hg₁.mdifferentiableWithinAt hg₂.mdifferentiableWithinAt
end RelativeConfiguration

section LeftTrivializedCovDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 3 G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
attribute [local instance] LieAlgebra.normedLieRingTangentSpaceOne
  LieAlgebra.innerProductLieAlgebraTangentSpaceOne LieAlgebra.finiteDimensionalTangentSpaceOne
variable (I) in
/-- Left-trivialized covariant derivative within `s` on `TangentSpace I (1 : G)`. -/
def leftTrivializedCovDerivWithin (ξ η : ℝ → TangentSpace I (1 : G)) (s : Set ℝ) (t : ℝ) :
    TangentSpace I (1 : G) := LieAlgebra.covDerivLieCurveWithin ξ η s t

variable (I) in
/-- Unrestricted left-trivialized covariant derivative on `TangentSpace I (1 : G)`. -/
def leftTrivializedCovDeriv (ξ η : ℝ → TangentSpace I (1 : G)) (t : ℝ) :
    TangentSpace I (1 : G) := leftTrivializedCovDerivWithin I ξ η Set.univ t

variable (I) in
/-- Left-trivialized algebraic Riemann curvature on `TangentSpace I (1 : G)`. -/
def leftTrivializedCurvature (a b c : TangentSpace I (1 : G)) : TangentSpace I (1 : G) :=
  LieAlgebra.metricCurvature a b c

theorem leftTrivializedCovDerivWithin_def (ξ η : ℝ → TangentSpace I (1 : G))
    (s : Set ℝ) (t : ℝ) :
    leftTrivializedCovDerivWithin I ξ η s t = LieAlgebra.covDerivLieCurveWithin ξ η s t := rfl

@[simp, grind =] theorem leftTrivializedCovDerivWithin_univ
    (ξ η : ℝ → TangentSpace I (1 : G)) :
    leftTrivializedCovDerivWithin I ξ η Set.univ = leftTrivializedCovDeriv I ξ η := rfl

theorem leftTrivializedCovDeriv_def (ξ η : ℝ → TangentSpace I (1 : G)) (t : ℝ) :
    leftTrivializedCovDeriv I ξ η t = LieAlgebra.covDerivLieCurve ξ η t :=
  congrFun (LieAlgebra.covDerivLieCurveWithin_univ ξ η) t

theorem leftTrivializedCurvature_def (a b c : TangentSpace I (1 : G)) :
    leftTrivializedCurvature I a b c = LieAlgebra.metricCurvature a b c := rfl
end LeftTrivializedCovDeriv
end TauCeti.Manifold

/-! ### 3. Left-Trivialized Covariant Derivatives and Higher Variations Along Curves -/

namespace CovariantDerivative.IsLeviCivitaConnection
section AlongCurveBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I 3 G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
  {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
open TauCeti.Manifold
attribute [local instance] LieAlgebra.normedLieRingTangentSpaceOne
  LieAlgebra.innerProductLieAlgebraTangentSpaceOne LieAlgebra.finiteDimensionalTangentSpaceOne
/-- **Left-trivialized covariant derivative along a curve (within `s`):**
$D_t(r \mapsto d(L_{g(r)})_1(\eta(r)))(t)
  = d(L_{g(t)})_1(\dot{\eta}_s(t) + \nabla^{\mathfrak{g}}_{\xi(t)} \eta(t))$. -/
theorem alongCurveWithin_leftInvariantFieldAlongCurve (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {η : ℝ → TangentSpace I (1 : G)} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I g s t)
    (hη : DifferentiableWithinAt ℝ η s t) :
    cov.alongCurveWithin g (leftInvariantFieldAlongCurve I g η) s t = mulInvariantVectorField
      (leftTrivializedCovDerivWithin I (leftTrivializedVelocityWithin I g s) η s t) (g t) := by
  have : ContMDiffMul I 1 G := .of_le (n := 3) (by norm_num)
  let b := stdOrthonormalBasis ℝ (TangentSpace I (1 : G))
  let c : Fin (Module.finrank ℝ (TangentSpace I (1 : G))) → ℝ → ℝ :=
    fun i r ↦ ⟪b i, η r⟫
  have hc_diff (i) : DifferentiableWithinAt ℝ (c i) s t :=
    (innerSL ℝ (b i)).differentiableAt.comp_differentiableWithinAt t hη
  have hbi_coord (i) : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) g (fun r ↦ mulInvariantVectorField (b i) (g r)) (g t)) s t :=
    differentiableWithinAt_sectionCoord g (fun r ↦ mulInvariantVectorField (b i) (g r))
      ((mdifferentiableAt_mulInvariantVectorField (b i)).comp_mdifferentiableWithinAt t hg)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (g t))
  have hterm_coord (i) : DifferentiableWithinAt ℝ
      (sectionCoord ℝ (F := E) g (fun r ↦ c i r • mulInvariantVectorField (b i) (g r)) (g t))
      s t := by rw [sectionCoord_fun_smul]; exact (hc_diff i).smul (hbi_coord i)
  have hfield_eq : leftInvariantFieldAlongCurve I g η =
      fun r ↦ ∑ i, c i r • mulInvariantVectorField (b i) (g r) := funext fun r ↦ by
    rw [leftInvariantFieldAlongCurve_def, ← b.sum_repr' (η r)]
    simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_sum, map_smul]; rfl
  rw [hfield_eq, cov.alongCurveWithin_sum g Finset.univ _ (fun i _ ↦ hterm_coord i)]
  have hterm (i) : cov.alongCurveWithin g (fun r ↦ c i r • mulInvariantVectorField (b i) (g r))
      s t = mulInvariantVectorField (derivWithin (c i) s t • b i +
        c i t • LieAlgebra.metricLeviCivita (leftTrivializedVelocityWithin I g s t) (b i))
        (g t) := by
    rw [cov.alongCurveWithin_smul g _ (c i) s (hc_diff i) (hbi_coord i),
      cov.alongCurveWithin_pullback_curveVelocityWithin g (mulInvariantVectorField (b i)) hs hg
        (mdifferentiableAt_mulInvariantVectorField (b i)),
      ← mulInvariantVectorField_leftTrivializedVelocityWithin g s t,
      hcov.apply_mulInvariantVectorField_eq_metricLeviCivita hL]
    simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_add, map_smul]; rfl
  simp_rw [hterm]
  have hderiv_η : derivWithin η s t = ∑ i, derivWithin (c i) s t • b i := by
    have hsum : HasDerivWithinAt (fun r ↦ ∑ i, c i r • b i)
        (∑ i, derivWithin (c i) s t • b i) s t := by
      rw [show (fun r ↦ ∑ i, c i r • b i) = ∑ i, fun r ↦ c i r • b i from
        funext fun r ↦ by simp [Finset.sum_apply]]
      exact HasDerivWithinAt.sum fun i _ ↦ (hc_diff i).hasDerivWithinAt.smul_const (b i)
    rw [show η = fun r ↦ ∑ i, c i r • b i from funext fun r ↦ (b.sum_repr' (η r)).symm]
    exact hsum.derivWithin hs
  have hconn_η : LieAlgebra.metricLeviCivita (leftTrivializedVelocityWithin I g s t) (η t) =
      ∑ i, c i t •
        LieAlgebra.metricLeviCivita (leftTrivializedVelocityWithin I g s t) (b i) := by
    conv_lhs => rw [← b.sum_repr' (η t)]
    change LieAlgebra.metricLeviCivitaBilin (leftTrivializedVelocityWithin I g s t)
      (∑ i, ⟪b i, η t⟫ • b i) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  rw [leftTrivializedCovDerivWithin_def, LieAlgebra.covDerivLieCurveWithin_def,
    hderiv_η, hconn_η, ← Finset.sum_add_distrib]
  simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_sum]; rfl

/-- Unrestricted left-trivialized covariant derivative along a curve. -/
theorem alongCurve_leftInvariantFieldAlongCurve (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {η : ℝ → TangentSpace I (1 : G)} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t) (hη : DifferentiableAt ℝ η t) :
    cov.alongCurve g (leftInvariantFieldAlongCurve I g η) t = mulInvariantVectorField
      (leftTrivializedCovDeriv I (leftTrivializedVelocity I g) η t) (g t) := by
  simpa only [alongCurveWithin_univ, leftTrivializedVelocityWithin_univ,
    leftTrivializedCovDerivWithin_univ] using hcov.alongCurveWithin_leftInvariantFieldAlongCurve hL
      (s := Set.univ) uniqueDiffWithinAt_univ hg.mdifferentiableWithinAt hη.differentiableWithinAt

/-- Left-trivialization of `cov.alongCurveWithin g X s`. -/
theorem leftTrivialized_alongCurveWithin (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {X : ∀ r : ℝ, TangentSpace I (g r)} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I g s t)
    (hX : DifferentiableWithinAt ℝ (leftTrivializedField I g X) s t) :
    leftTrivializedField I g (cov.alongCurveWithin g X s) t = leftTrivializedCovDerivWithin I
      (leftTrivializedVelocityWithin I g s) (leftTrivializedField I g X) s t := by
  have : ContMDiffMul I 1 G := .of_le (n := 3) (by norm_num)
  have hXeq : X = leftInvariantFieldAlongCurve I g (leftTrivializedField I g X) :=
    funext fun r ↦ (leftInvariantFieldAlongCurve_leftTrivializedField g X r).symm
  rw [leftTrivializedField_def]; conv_lhs => rw [hXeq]
  rw [hcov.alongCurveWithin_leftInvariantFieldAlongCurve hL hs hg hX,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

/-- Unrestricted left-trivialization of `cov.alongCurve g X`. -/
theorem leftTrivialized_alongCurve (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {X : ∀ r : ℝ, TangentSpace I (g r)} {t : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t)
    (hX : DifferentiableAt ℝ (leftTrivializedField I g X) t) :
    leftTrivializedField I g (cov.alongCurve g X) t =
      leftTrivializedCovDeriv I (leftTrivializedVelocity I g) (leftTrivializedField I g X) t := by
  have hfun : cov.alongCurveWithin g X Set.univ = cov.alongCurve g X :=
    funext fun r ↦ cov.alongCurveWithin_univ g X r
  simpa only [hfun, leftTrivializedVelocityWithin_univ, leftTrivializedCovDerivWithin_univ] using
    hcov.leftTrivialized_alongCurveWithin hL (s := Set.univ)
      uniqueDiffWithinAt_univ hg.mdifferentiableWithinAt hX.differentiableWithinAt

/-- First covariant derivative (acceleration) in left trivialization (within `s`). -/
theorem accelerationWithin_eq_mulInvariantVectorField (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I g s t)
    (hξ : DifferentiableWithinAt ℝ (leftTrivializedVelocityWithin I g s) s t) :
    cov.accelerationWithin g s t = mulInvariantVectorField (leftTrivializedCovDerivWithin I
      (leftTrivializedVelocityWithin I g s) (leftTrivializedVelocityWithin I g s) s t) (g t) := by
  have : ContMDiffMul I 1 G := .of_le (n := 3) (by norm_num)
  have hv : curveVelocityWithin I g s =
      leftInvariantFieldAlongCurve I g (leftTrivializedVelocityWithin I g s) :=
    funext fun r ↦ (mulInvariantVectorField_leftTrivializedVelocityWithin g s r).symm
  rw [cov.accelerationWithin_def, hv]
  exact hcov.alongCurveWithin_leftInvariantFieldAlongCurve hL hs hg hξ

/-- Unrestricted left-trivialized covariant acceleration. -/
theorem acceleration_eq_mulInvariantVectorField (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t)
    (hξ : DifferentiableAt ℝ (leftTrivializedVelocity I g) t) :
    cov.acceleration g t = mulInvariantVectorField (leftTrivializedCovDeriv I
      (leftTrivializedVelocity I g) (leftTrivializedVelocity I g) t) (g t) := by
  simpa only [accelerationWithin_univ, leftTrivializedVelocityWithin_univ,
    leftTrivializedCovDerivWithin_univ] using hcov.accelerationWithin_eq_mulInvariantVectorField hL
      (s := Set.univ) uniqueDiffWithinAt_univ hg.mdifferentiableWithinAt hξ.differentiableWithinAt

/-- Second iterated covariant derivative in left trivialization (within `s`). -/
theorem iteratedCovDeriv_two_within_eq_mulInvariantVectorField (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hg : MDifferentiableOn 𝓘(ℝ, ℝ) I g s)
    (hξ : DifferentiableOn ℝ (leftTrivializedVelocityWithin I g s) s)
    (hξ₁ : DifferentiableWithinAt ℝ (leftTrivializedCovDerivWithin I
      (leftTrivializedVelocityWithin I g s) (leftTrivializedVelocityWithin I g s) s) s t) :
    let ξ₀ := leftTrivializedVelocityWithin I g s
    cov.alongCurveWithin g (cov.accelerationWithin g s) s t = mulInvariantVectorField
      (leftTrivializedCovDerivWithin I ξ₀ (leftTrivializedCovDerivWithin I ξ₀ ξ₀ s) s t)
      (g t) := by
  have hacc : ∀ r ∈ s, cov.accelerationWithin g s r = leftInvariantFieldAlongCurve I g
      (leftTrivializedCovDerivWithin I (leftTrivializedVelocityWithin I g s)
        (leftTrivializedVelocityWithin I g s) s) r := fun r hr ↦
    hcov.accelerationWithin_eq_mulInvariantVectorField hL (hs r hr) (hg r hr) (hξ r hr)
  rw [cov.alongCurveWithin_congr g _ (Filter.eventually_iff.mpr <|
      Filter.mem_of_superset self_mem_nhdsWithin fun r hr ↦ hacc r hr) (hacc t ht)]
  exact hcov.alongCurveWithin_leftInvariantFieldAlongCurve hL (hs t ht) (hg t ht) hξ₁

/-- Unrestricted second iterated covariant derivative in left trivialization. -/
theorem iteratedCovDeriv_two_eq_mulInvariantVectorField (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {t : ℝ} (hg : MDifferentiable 𝓘(ℝ, ℝ) I g)
    (hξ : Differentiable ℝ (leftTrivializedVelocity I g))
    (hξ₁ : DifferentiableAt ℝ
      (leftTrivializedCovDeriv I (leftTrivializedVelocity I g) (leftTrivializedVelocity I g)) t) :
    let ξ₀ := leftTrivializedVelocity I g
    cov.alongCurve g (cov.acceleration g) t = mulInvariantVectorField
      (leftTrivializedCovDeriv I ξ₀ (leftTrivializedCovDeriv I ξ₀ ξ₀) t) (g t) := by
  have hacc_fun : cov.accelerationWithin g Set.univ = cov.acceleration g :=
    funext fun r ↦ cov.accelerationWithin_univ g r
  have h := hcov.iteratedCovDeriv_two_within_eq_mulInvariantVectorField hL (s := Set.univ) (t := t)
    uniqueDiffOn_univ (Set.mem_univ t) hg.mdifferentiableOn hξ.differentiableOn
    (by simpa only [leftTrivializedVelocityWithin_univ, leftTrivializedCovDerivWithin_univ]
      using hξ₁.differentiableWithinAt (s := Set.univ))
  simpa only [hacc_fun, alongCurveWithin_univ, leftTrivializedVelocityWithin_univ,
    leftTrivializedCovDerivWithin_univ] using h

/-- Third iterated covariant derivative in left trivialization (within `s`). -/
theorem iteratedCovDeriv_three_within_eq_mulInvariantVectorField
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s) (ht : t ∈ s)
    (hg : MDifferentiableOn 𝓘(ℝ, ℝ) I g s)
    (hξ : DifferentiableOn ℝ (leftTrivializedVelocityWithin I g s) s)
    (hξ₁ : DifferentiableOn ℝ (leftTrivializedCovDerivWithin I
      (leftTrivializedVelocityWithin I g s) (leftTrivializedVelocityWithin I g s) s) s)
    (hξ₂ : DifferentiableWithinAt ℝ
      (leftTrivializedCovDerivWithin I (leftTrivializedVelocityWithin I g s)
        (leftTrivializedCovDerivWithin I (leftTrivializedVelocityWithin I g s)
          (leftTrivializedVelocityWithin I g s) s) s) s t) :
    let ξ₀ := leftTrivializedVelocityWithin I g s
    let ξ₂ :=
      leftTrivializedCovDerivWithin I ξ₀ (leftTrivializedCovDerivWithin I ξ₀ ξ₀ s) s
    cov.alongCurveWithin g (cov.alongCurveWithin g (cov.accelerationWithin g s) s) s t =
      mulInvariantVectorField (leftTrivializedCovDerivWithin I ξ₀ ξ₂ s t) (g t) := by
  let ξ₀ := leftTrivializedVelocityWithin I g s
  let ξ₂ :=
    leftTrivializedCovDerivWithin I ξ₀ (leftTrivializedCovDerivWithin I ξ₀ ξ₀ s) s
  have hjerk : ∀ r ∈ s, cov.alongCurveWithin g (cov.accelerationWithin g s) s r =
      leftInvariantFieldAlongCurve I g ξ₂ r := fun r hr ↦
    hcov.iteratedCovDeriv_two_within_eq_mulInvariantVectorField hL hs hr hg hξ (hξ₁ r hr)
  rw [cov.alongCurveWithin_congr g _ (Filter.eventually_iff.mpr <|
      Filter.mem_of_superset self_mem_nhdsWithin fun r hr ↦ hjerk r hr) (hjerk t ht)]
  exact hcov.alongCurveWithin_leftInvariantFieldAlongCurve hL (hs t ht) (hg t ht) hξ₂

/-- Unrestricted third iterated covariant derivative in left trivialization. -/
theorem iteratedCovDeriv_three_eq_mulInvariantVectorField (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {t : ℝ} (hg : MDifferentiable 𝓘(ℝ, ℝ) I g)
    (hξ : Differentiable ℝ (leftTrivializedVelocity I g))
    (hξ₁ : Differentiable ℝ
      (leftTrivializedCovDeriv I (leftTrivializedVelocity I g) (leftTrivializedVelocity I g)))
    (hξ₂ : DifferentiableAt ℝ (let ξ₀ := leftTrivializedVelocity I g
       leftTrivializedCovDeriv I ξ₀ (leftTrivializedCovDeriv I ξ₀ ξ₀)) t) :
    let ξ₀ := leftTrivializedVelocity I g
    let ξ₂ := leftTrivializedCovDeriv I ξ₀ (leftTrivializedCovDeriv I ξ₀ ξ₀)
    cov.alongCurve g (cov.alongCurve g (cov.acceleration g)) t =
      mulInvariantVectorField (leftTrivializedCovDeriv I ξ₀ ξ₂ t) (g t) := by
  have hacc_fun : cov.accelerationWithin g Set.univ = cov.acceleration g :=
    funext fun r ↦ cov.accelerationWithin_univ g r
  have halong_fun : cov.alongCurveWithin g (cov.acceleration g) Set.univ =
      cov.alongCurve g (cov.acceleration g) :=
    funext fun r ↦ cov.alongCurveWithin_univ g (cov.acceleration g) r
  have h := hcov.iteratedCovDeriv_three_within_eq_mulInvariantVectorField hL (s := Set.univ)
    (t := t) uniqueDiffOn_univ (Set.mem_univ t) hg.mdifferentiableOn hξ.differentiableOn
    (by simpa only [leftTrivializedVelocityWithin_univ, leftTrivializedCovDerivWithin_univ]
      using hξ₁.differentiableOn (s := Set.univ))
    (by simpa only [leftTrivializedVelocityWithin_univ, leftTrivializedCovDerivWithin_univ]
      using hξ₂.differentiableWithinAt (s := Set.univ))
  simpa only [hacc_fun, halong_fun, alongCurveWithin_univ, leftTrivializedVelocityWithin_univ,
    leftTrivializedCovDerivWithin_univ] using h
end AlongCurveBridge

section CurvatureAlongCurve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
  [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
  {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
  [ContMDiffCovariantDerivative cov ∞]
open TauCeti.Manifold
attribute [local instance] LieAlgebra.normedLieRingTangentSpaceOne
  LieAlgebra.innerProductLieAlgebraTangentSpaceOne LieAlgebra.finiteDimensionalTangentSpaceOne
/-- Left-invariance of the Riemann curvature tensor along a curve (within `s`). -/
theorem curvatureTensor_accelerationWithin_curveVelocityWithin
    (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I g s t)
    (hξ : DifferentiableWithinAt ℝ (leftTrivializedVelocityWithin I g s) s t) :
    let ξ₀ := leftTrivializedVelocityWithin I g s
    cov.curvatureTensor (g t) (cov.accelerationWithin g s t)
        (curveVelocityWithin I g s t) (curveVelocityWithin I g s t) =
      mulInvariantVectorField (leftTrivializedCurvature I
        (leftTrivializedCovDerivWithin I ξ₀ ξ₀ s t) (ξ₀ t) (ξ₀ t)) (g t) := by
  rw [hcov.accelerationWithin_eq_mulInvariantVectorField hL hs hg hξ,
    ← mulInvariantVectorField_leftTrivializedVelocityWithin g s t,
    hcov.curvatureTensor_mulInvariantVectorField_eq_metricCurvature hL]; rfl

/-- Unrestricted left-invariance of $R_{g(t)}(D_t \dot{g}(t), \dot{g}(t))\dot{g}(t)$. -/
theorem curvatureTensor_acceleration_curveVelocity (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {g : ℝ → G} {t : ℝ} (hg : MDifferentiableAt 𝓘(ℝ, ℝ) I g t)
    (hξ : DifferentiableAt ℝ (leftTrivializedVelocity I g) t) :
    let ξ₀ := leftTrivializedVelocity I g
    cov.curvatureTensor (g t) (cov.acceleration g t) (curveVelocity I g t) (curveVelocity I g t) =
      mulInvariantVectorField (leftTrivializedCurvature I
        (leftTrivializedCovDeriv I ξ₀ ξ₀ t) (ξ₀ t) (ξ₀ t)) (g t) := by
  simpa only [accelerationWithin_univ, curveVelocityWithin_univ,
    leftTrivializedVelocityWithin_univ, leftTrivializedCovDerivWithin_univ] using
    hcov.curvatureTensor_accelerationWithin_curveVelocityWithin hL (s := Set.univ)
      uniqueDiffWithinAt_univ hg.mdifferentiableWithinAt hξ.differentiableWithinAt

/-- At the identity, `cov.curvatureTensor 1` agrees with `leftTrivializedCurvature`. -/
theorem curvatureTensor_one_eq_metricCurvature (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    (a b c : TangentSpace I (1 : G)) :
    cov.curvatureTensor 1 a b c = leftTrivializedCurvature I a b c := by
  rw [leftTrivializedCurvature_def]
  simpa only [mulInvariantVectorField_one] using
    hcov.curvatureTensor_mulInvariantVectorField_eq_metricCurvature hL a b c 1

/-- **Bi-invariant cubic Euler--Lagrange operator along a curve:**
$D_t^3 \dot{g}(t) + R_{g(t)}(D_t \dot{g}(t), \dot{g}(t))\dot{g}(t)
  = d(L_{g(t)})_1(\dddot{\xi}(t) + [\xi(t), \ddot{\xi}(t)])$. -/
theorem biInvariant_cubic_eulerLagrange_eq (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    (had : LinearMap.BilinForm.lieInvariant (TangentSpace I (1 : G))
      (innerₗ (TangentSpace I (1 : G))))
    {g : ℝ → G} {t : ℝ} (hg : MDifferentiable 𝓘(ℝ, ℝ) I g)
    (hξ1 : Differentiable ℝ (leftTrivializedVelocity I g))
    (hξ2 : Differentiable ℝ (deriv (leftTrivializedVelocity I g)))
    (hξ3 : DifferentiableAt ℝ (deriv (deriv (leftTrivializedVelocity I g))) t) :
    cov.alongCurve g (cov.alongCurve g (cov.acceleration g)) t +
        cov.curvatureTensor (g t) (cov.acceleration g t)
          (curveVelocity I g t) (curveVelocity I g t) =
      mulInvariantVectorField (deriv (deriv (deriv (leftTrivializedVelocity I g))) t +
        ⁅leftTrivializedVelocity I g t,
          deriv (deriv (leftTrivializedVelocity I g)) t⁆) (g t) := by
  let ξ := leftTrivializedVelocity I g
  have hfun1 : leftTrivializedCovDeriv I ξ ξ = LieAlgebra.covDerivLieCurve ξ ξ :=
    funext fun r ↦ leftTrivializedCovDeriv_def ξ ξ r
  have hfun2 : leftTrivializedCovDeriv I ξ (leftTrivializedCovDeriv I ξ ξ) =
      LieAlgebra.covDerivLieCurve ξ (LieAlgebra.covDerivLieCurve ξ ξ) :=
    funext fun r ↦ by rw [leftTrivializedCovDeriv_def, hfun1]
  have hξ₁_eq : leftTrivializedCovDeriv I ξ ξ = deriv ξ := funext fun r ↦ by
    rw [hfun1, LieAlgebra.covDerivLieCurve_self_of_lieInvariant had]
  have hξ₂_diff : DifferentiableAt ℝ
      (leftTrivializedCovDeriv I ξ (leftTrivializedCovDeriv I ξ ξ)) t := by
    have hξ₂_eq : leftTrivializedCovDeriv I ξ (leftTrivializedCovDeriv I ξ ξ) = fun r ↦
        deriv (deriv ξ) r + (2 : ℝ)⁻¹ • ⁅ξ r, deriv ξ r⁆ := funext fun r ↦ by
      rw [leftTrivializedCovDeriv_def, LieAlgebra.covDerivLieCurve_def, hξ₁_eq,
        LieAlgebra.metricLeviCivita_eq_half_lie_of_lieInvariant had]
    rw [hξ₂_eq]
    exact hξ3.add ((LieAlgebra.hasDerivAt_lie (hξ1 t).hasDerivAt
      (hξ2 t).hasDerivAt).const_smul (2 : ℝ)⁻¹).differentiableAt
  rw [hcov.iteratedCovDeriv_three_eq_mulInvariantVectorField
      hL hg hξ1 (hξ₁_eq ▸ hξ2) hξ₂_diff,
    hcov.curvatureTensor_acceleration_curveVelocity hL (hg t) (hξ1 t),
    show ∀ u v : TangentSpace I (1 : G),
      mulInvariantVectorField u (g t) + mulInvariantVectorField v (g t) =
        mulInvariantVectorField (u + v) (g t) from fun u v ↦ by
          simp only [GroupLieAlgebra.mulInvariantVectorField_apply, map_add]; rfl,
    leftTrivializedCovDeriv_def, leftTrivializedCurvature_def, hfun2, hfun1,
    LieAlgebra.biInvariant_cubic_operator_eq had (hξ1 t) (hξ2 t) hξ3]
end CurvatureAlongCurve
end CovariantDerivative.IsLeviCivitaConnection

/-! ### 4. Left-Invariant Riemannian Distance and Equivariant Partial Gradients -/

namespace TauCeti
section LeftInvariantDistance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
/-- Left-invariance of the intrinsic Riemannian extended distance $d_I(k x, k y) = d_I(x, y)$. -/
theorem riemannianEDist_mul_left {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫ = ⟪a, c⟫)
    (k x y : G) :
    Manifold.riemannianEDist I (k * x) (k * y) = Manifold.riemannianEDist I x y := by
  simpa only [mulLeftIsom_apply] using (mulLeftIsom hL k).riemannianEDist_eq x y

/-- Left-invariance of `edist` for a left-invariant Riemannian manifold. -/
theorem edist_mul_left {G : Type*} [PseudoEMetricSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsRiemannianManifold I G]
    (hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫ = ⟪a, c⟫)
    (k x y : G) : edist (k * x) (k * y) = edist x y := by
  simpa only [mulLeftIsom_apply] using IsometryClass.isometry (mulLeftIsom hL k) x y

/-- Left-invariance of `dist` for a left-invariant Riemannian manifold. -/
theorem dist_mul_left {G : Type*} [PseudoMetricSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsRiemannianManifold I G]
    (hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫ = ⟪a, c⟫)
    (k x y : G) : dist (k * x) (k * y) = dist x y := by
  simpa only [mulLeftIsom_apply] using (IsometryClass.isometry (mulLeftIsom hL k)).dist_eq x y
end LeftInvariantDistance
end TauCeti

namespace TauCeti.Manifold
section EquivariantPotential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
/-- **Equivariance of the Riemannian gradient under left translation:**
$d(L_k)_x(\mathrm{grad}(f \circ L_k)(x)) = \mathrm{grad}\,f(k x)$. -/
theorem mfderiv_mul_left_mgradient
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {f : G → ℝ} {k x : G} (hf : MDifferentiableAt I 𝓘(ℝ) f (k * x)) :
    mfderiv I I (k * ·) x (mgradient I (fun z ↦ f (k * z)) x) = mgradient I f (k * x) := by
  have hmul : MDifferentiableAt I I (k * ·) x :=
    (contMDiff_mul_left (n := 1)).mdifferentiableAt one_ne_zero
  have hmul_inv : MDifferentiableAt I I (k⁻¹ * ·) (k * x) :=
    (contMDiff_mul_left (n := 1)).mdifferentiableAt one_ne_zero
  rw [eq_mgradient_iff]; intro w
  let v : TangentSpace I x := mfderiv I I (k⁻¹ * ·) (k * x) w
  have hw : mfderiv I I (k * ·) x v = w := by
    have hcomp : (k * ·) ∘ (k⁻¹ * ·) = id := funext fun z ↦ mul_inv_cancel_left k z
    rw [← mfderiv_comp_apply_of_eq (k * x) hmul hmul_inv (inv_mul_cancel_left k x), hcomp,
      mfderiv_id, ContinuousLinearMap.id_apply]
  rw [← hw, TauCeti.inner_mfderiv_mul_left_of_inner_mulInvariantVectorField hL k x,
    inner_mgradient]
  change mvfderiv I (f ∘ (k * ·)) x v = _
  rw [mvfderiv_comp_apply x hf hmul v, hw]

/-- **Left-trivialized partial gradient identity for diagonally left-invariant potentials:**
$\mathrm{grad}_1 V(x, y) = d(L_x)_1(\mathrm{grad}_1 V(1, x^{-1} y))$. -/
theorem mgradient_fst_mul_left_invariant
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {V : G → G → ℝ} (hV : ∀ k x y : G, V (k * x) (k * y) = V x y)
    {x y : G} (hdiff : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ V z y) x) :
    mgradient I (fun z ↦ V z y) x =
      mulInvariantVectorField (mgradient I (fun z ↦ V z (x⁻¹ * y)) 1) x := by
  have hmul : MDifferentiableAt I I (x * ·) 1 :=
    (contMDiff_mul_left (n := 1)).mdifferentiableAt one_ne_zero
  have hrel : (fun z ↦ V z (x⁻¹ * y)) = (fun z ↦ V z y) ∘ (x * ·) := funext fun z ↦ by
    simpa only [Function.comp_apply, mul_inv_cancel_left] using (hV x z (x⁻¹ * y)).symm
  symm; rw [eq_mgradient_iff]; intro w
  let v : TangentSpace I (1 : G) := mfderiv I I (x⁻¹ * ·) x w
  have hw : mulInvariantVectorField v x = w := TauCeti.mulInvariantVectorField_mfderiv_inv_mul w
  rw [← hw, hL, inner_mgradient, hrel,
    mvfderiv_comp_apply (1 : G) (by simpa only [mul_one] using hdiff) hmul v]
  have hcast : ∀ (a : G) (_ : x * 1 = a) (u : TangentSpace I a),
      (u : E) = (mfderiv I I (x * ·) 1 v : E) →
      mvfderiv I (fun z ↦ V z y) (x * 1) (mfderiv I I (x * ·) 1 v) =
        mvfderiv I (fun z ↦ V z y) a u := by
    rintro _ rfl u hu; exact congrArg (mvfderiv I (fun z ↦ V z y) (x * 1)) hu.symm
  exact hcast x (mul_one x) (mulInvariantVectorField v x) rfl

/-- **Left-trivialized partial gradient at the identity:**
$d(L_{x^{-1}})_x(\mathrm{grad}_1 V(x, y)) = \mathrm{grad}_1 V(1, x^{-1} y)$. -/
theorem mfderiv_inv_mul_mgradient_fst
    (hL : ∀ (x : G) (a b : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField b x⟫ = ⟪a, b⟫)
    {V : G → G → ℝ} (hV : ∀ k x y : G, V (k * x) (k * y) = V x y)
    {x y : G} (hdiff : MDifferentiableAt I 𝓘(ℝ) (fun z ↦ V z y) x) :
    mfderiv I I (x⁻¹ * ·) x (mgradient I (fun z ↦ V z y) x) =
      mgradient I (fun z ↦ V z (x⁻¹ * y)) 1 := by
  rw [mgradient_fst_mul_left_invariant hL hV hdiff, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
end EquivariantPotential
section DistancePotential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
/-- Any potential $V(x, y) = \phi(\mathrm{dist}(x, y)^2)$ built from a left-invariant Riemannian
distance is diagonally left-invariant. -/
theorem dist_sq_potential_diag_left_invariant {G : Type*} [PseudoMetricSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    [IsRiemannianManifold I G]
    (hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      ⟪mulInvariantVectorField a x, mulInvariantVectorField c x⟫ = ⟪a, c⟫)
    (φ : ℝ → ℝ) (k x y : G) : φ (dist (k * x) (k * y) ^ 2) = φ (dist x y ^ 2) := by
  rw [TauCeti.dist_mul_left hL]

/-- Any distance-squared potential $V(x, y) = \phi(\mathrm{dist}(x, y)^2)$ is symmetric. -/
theorem dist_sq_potential_symm {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (x y : X) :
    φ (dist x y ^ 2) = φ (dist y x ^ 2) := by rw [dist_comm]
end DistancePotential
end TauCeti.Manifold

/-! ### 5. Concrete `[Nontrivial]` Witnesses on $\mathfrak{so}(3)$ and `Milnor3` -/

namespace LieAlgebra.Milnor3
/-- On $\mathfrak{so}(3) \cong \mathrm{Milnor3}(1, 1, 1)$, the inner product is
$\mathrm{ad}$-invariant. -/
theorem so3_lieInvariant_inner :
    LinearMap.BilinForm.lieInvariant (Milnor3 1 1 1) (innerₗ (Milnor3 1 1 1)) := by
  intro u v w; simp only [innerₗ_apply_apply]
  change ⟪⁅u, v⁆.toEuclidean, w.toEuclidean⟫ = -⟪v.toEuclidean, ⁅u, w⁆.toEuclidean⟫
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [star_trivial, toEuclidean_lie_zero, toEuclidean_lie_one, toEuclidean_lie_two]; ring

/-- On `Milnor3 1 1 1`, $\mathrm{ad}_{e_0}^* e_1 = -e_2$. -/
theorem so3_adAdjoint_zero_one :
    adAdjoint (orthonormalBasis 1 1 1 0) (orthonormalBasis 1 1 1 1) =
      -(orthonormalBasis 1 1 1 2) := by
  rw [adAdjoint_eq_neg_ad_of_lieInvariant so3_lieInvariant_inner,
    (isMilnorBasis 1 1 1).lie_zero_one, one_smul]

/-- Non-commuting curve witness on `Milnor3 1 1 1`: $D_{e_0} e_1(t) = \frac{1}{2} e_2 \ne 0$. -/
theorem so3_covDerivLieCurve_const_ne_zero (t : ℝ) :
    covDerivLieCurve (fun _ : ℝ ↦ orthonormalBasis 1 1 1 0)
      (fun _ : ℝ ↦ orthonormalBasis 1 1 1 1) t ≠ 0 := by
  rw [covDerivLieCurve_def, deriv_const, zero_add,
    metricLeviCivita_eq_half_lie_of_lieInvariant so3_lieInvariant_inner,
    (isMilnorBasis 1 1 1).lie_zero_one, one_smul]
  intro h; have h0 := congrArg (fun x : Milnor3 1 1 1 ↦ x.toEuclidean 2) h
  simp only [toEuclidean_smul, toEuclidean_orthonormalBasis, ↓reduceIte, mul_one] at h0
  change (2 : ℝ)⁻¹ = 0 at h0; norm_num at h0

/-- Exact curvature witness on `Milnor3 1 1 1`: $R(e_0, e_1) e_1 = \frac{1}{4} e_0$. -/
theorem so3_metricCurvature_zero_one_one :
    metricCurvature (orthonormalBasis 1 1 1 0) (orthonormalBasis 1 1 1 1)
      (orthonormalBasis 1 1 1 1) = (4 : ℝ)⁻¹ • orthonormalBasis 1 1 1 0 := by
  rw [metricCurvature_eq_neg_quarter_lie_of_lieInvariant so3_lieInvariant_inner,
    (isMilnorBasis 1 1 1).lie_zero_one, one_smul, (isMilnorBasis 1 1 1).lie_two_one]; module

/-- Curvature sign-sharpness witness on `Milnor3 1 1 1`:
$R(e_0, e_1) e_1 \ne -\frac{1}{4} e_0$. -/
theorem so3_metricCurvature_zero_one_one_ne_neg :
    metricCurvature (orthonormalBasis 1 1 1 0) (orthonormalBasis 1 1 1 1)
      (orthonormalBasis 1 1 1 1) ≠ -(4 : ℝ)⁻¹ • orthonormalBasis 1 1 1 0 := by
  rw [so3_metricCurvature_zero_one_one]
  intro h; have h0 := congrArg (fun x : Milnor3 1 1 1 ↦ x.toEuclidean 0) h
  simp only [toEuclidean_smul, toEuclidean_orthonormalBasis, ↓reduceIte, mul_one] at h0
  norm_num at h0

/-- Non-bi-invariant witness on `Milnor3 2 1 1`: the inner product is not
$\mathrm{ad}$-invariant. -/
theorem not_lieInvariant_inner_two_one_one :
    ¬ LinearMap.BilinForm.lieInvariant (Milnor3 2 1 1) (innerₗ (Milnor3 2 1 1)) := by
  intro had
  have h := had (orthonormalBasis 2 1 1 1) (orthonormalBasis 2 1 1 2) (orthonormalBasis 2 1 1 0)
  simp only [innerₗ_apply_apply] at h
  rw [(isMilnorBasis 2 1 1).lie_one_two, (isMilnorBasis 2 1 1).lie_one_zero,
    real_inner_smul_left, real_inner_smul_right,
    (orthonormalBasis 2 1 1).inner_eq_ite, (orthonormalBasis 2 1 1).inner_eq_ite] at h
  norm_num at h
end LieAlgebra.Milnor3
