module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Convex.Deriv
public import TauCeti.Analysis.Calculus.Rademacher
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Trace.Rank
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Differentiability and Stability of Regularized Robust M-Estimators

Finite-sample convex optimization, KKT optimality, Baillon–Haddad co-coercivity, Lipschitz
stability, and Rademacher/Fréchet differentiability for unregularized and ridge-regularized robust
M-estimators.

## Main declarations

- `ProbabilityTheory.vecMap`, `ProbabilityTheory.inner_sub_ge_sq_of_monotone_lipschitz`,
  `ProbabilityTheory.norm_vecMap_sub_sq_le_inner`,
  `ProbabilityTheory.monotone_deriv_of_convexOn_differentiable`.
- `ProbabilityTheory.mEstimatorObj`, `ProbabilityTheory.ridgeMEstimatorObj`,
  `ProbabilityTheory.ridgeMEstimator`, `ProbabilityTheory.existsUnique_isMinOn_ridgeMEstimatorObj`,
  `ProbabilityTheory.isMinOn_ridgeMEstimator`, `ProbabilityTheory.eq_ridgeMEstimator_of_isMinOn`.
- `ProbabilityTheory.kkt_ridgeMEstimatorObj`, `ProbabilityTheory.kkt_mEstimatorObj`,
  `ProbabilityTheory.norm_sub_ridgeMEstimator_sq_le`,
  `ProbabilityTheory.norm_vecMap_ridge_sub_unreg_sq_le`.
- `ProbabilityTheory.norm_vecMap_sub_le_of_isMinOn_penalized`,
  `ProbabilityTheory.vecMap_eq_of_isMinOn_mEstimatorObj`,
  `ProbabilityTheory.lipschitzWith_vecMap_ridge`,
  `ProbabilityTheory.ae_differentiableAt_vecMap_ridge`,
  `ProbabilityTheory.norm_fderiv_vecMap_ridge_le_one`.
- `ProbabilityTheory.posDef_gram_add_smul`, `ProbabilityTheory.smoothedInvHessian`,
  `ProbabilityTheory.smoothedJacobianMatrix`, `ProbabilityTheory.smoothedAuxProjection_bounds`,
  `ProbabilityTheory.smoothedJacobianMatrix_bounds`,
  `ProbabilityTheory.trace_smoothedJacobianMatrix_ge`.
- `ProbabilityTheory.norm_ridgeMEstimator_le_of_bounded_deriv`,
  `ProbabilityTheory.locallyLipschitz_ridgeMEstimator`.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory MeasureTheory.Measure Metric Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Convex Loss & Baillon–Haddad Co-Coercivity -/

section BaillonHaddad

/-- Scalar Baillon–Haddad co-coercivity for a monotone `L`-Lipschitz function:
`(ψ x - ψ y) ^ 2 ≤ L * ((ψ x - ψ y) * (x - y))`. -/
theorem inner_sub_ge_sq_of_monotone_lipschitz {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hmono : Monotone ψ) (hlip : LipschitzWith L ψ) (x y : ℝ) :
    (ψ x - ψ y) ^ 2 ≤ (L : ℝ) * ((ψ x - ψ y) * (x - y)) := by
  have habs : |ψ x - ψ y| ≤ (L : ℝ) * |x - y| := by
    simpa [Real.dist_eq] using hlip.dist_le_mul x y
  rcases le_total y x with hxy | hyx
  · have hψ : 0 ≤ ψ x - ψ y := sub_nonneg.2 (hmono hxy)
    have hx : 0 ≤ x - y := sub_nonneg.2 hxy
    rw [abs_of_nonneg hψ, abs_of_nonneg hx] at habs
    calc (ψ x - ψ y) ^ 2 = (ψ x - ψ y) * (ψ x - ψ y) := sq _
      _ ≤ (ψ x - ψ y) * ((L : ℝ) * (x - y)) := mul_le_mul_of_nonneg_left habs hψ
      _ = (L : ℝ) * ((ψ x - ψ y) * (x - y)) := by ring
  · have hψ : ψ x - ψ y ≤ 0 := sub_nonpos.2 (hmono hyx)
    have hx : x - y ≤ 0 := sub_nonpos.2 hyx
    rw [abs_of_nonpos hψ, abs_of_nonpos hx] at habs
    calc (ψ x - ψ y) ^ 2 = (-(ψ x - ψ y)) * (-(ψ x - ψ y)) := by ring
      _ ≤ (-(ψ x - ψ y)) * ((L : ℝ) * (-(x - y))) :=
          mul_le_mul_of_nonneg_left habs (neg_nonneg.2 hψ)
      _ = (L : ℝ) * ((ψ x - ψ y) * (x - y)) := by ring

/-- Scalar Baillon–Haddad co-coercivity for a monotone `1`-Lipschitz function:
`(ψ x - ψ y) ^ 2 ≤ (ψ x - ψ y) * (x - y)`. -/
theorem inner_sub_ge_sq_of_monotone_lipschitz_one {ψ : ℝ → ℝ}
    (hmono : Monotone ψ) (hlip : LipschitzWith 1 ψ) (x y : ℝ) :
    (ψ x - ψ y) ^ 2 ≤ (ψ x - ψ y) * (x - y) := by
  simpa using inner_sub_ge_sq_of_monotone_lipschitz hmono hlip x y

/-- Coordinatewise application of a scalar score function `ψ` on `EuclideanSpace ℝ (Fin n)`. -/
def vecMap {n : ℕ} (ψ : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ψ (r i))

theorem vecMap_def {n : ℕ} (ψ : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin n)) :
    vecMap ψ r = WithLp.toLp 2 (fun i ↦ ψ (r i)) := rfl

@[simp, grind =]
theorem vecMap_apply {n : ℕ} (ψ : ℝ → ℝ) (r : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    vecMap ψ r i = ψ (r i) := rfl

/-- Euclidean Baillon–Haddad co-coercivity (`lm:psi_increasing`): for monotone `L`-Lipschitz `ψ`,
`‖vecMap ψ u - vecMap ψ v‖ ^ 2 ≤ L * ⟪vecMap ψ u - vecMap ψ v, u - v⟫_ℝ`. -/
theorem norm_vecMap_sub_sq_le_inner {n : ℕ} {ψ : ℝ → ℝ} {L : ℝ≥0}
    (hmono : Monotone ψ) (hlip : LipschitzWith L ψ) (u v : EuclideanSpace ℝ (Fin n)) :
    ‖vecMap ψ u - vecMap ψ v‖ ^ 2 ≤ (L : ℝ) * ⟪vecMap ψ u - vecMap ψ v, u - v⟫_ℝ := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  simpa [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, mul_comm (u i - v i)] using
    inner_sub_ge_sq_of_monotone_lipschitz hmono hlip (u i) (v i)

/-- Unit-Lipschitz Euclidean Baillon–Haddad co-coercivity (`lm:psi_increasing`):
`‖vecMap ψ u - vecMap ψ v‖ ^ 2 ≤ ⟪vecMap ψ u - vecMap ψ v, u - v⟫_ℝ`. -/
theorem norm_vecMap_sub_sq_le_inner_one {n : ℕ} {ψ : ℝ → ℝ}
    (hmono : Monotone ψ) (hlip : LipschitzWith 1 ψ) (u v : EuclideanSpace ℝ (Fin n)) :
    ‖vecMap ψ u - vecMap ψ v‖ ^ 2 ≤ ⟪vecMap ψ u - vecMap ψ v, u - v⟫_ℝ := by
  simpa using norm_vecMap_sub_sq_le_inner hmono hlip u v

/-- Coordinatewise `L`-Lipschitz continuity of `vecMap ψ`. -/
theorem lipschitzWith_vecMap {n : ℕ} {ψ : ℝ → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L ψ) :
    LipschitzWith L (vecMap ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro u v
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hi : |ψ (u i) - ψ (v i)| ≤ (L : ℝ) * |u i - v i| := by
    simpa [Real.dist_eq] using hlip.dist_le_mul (u i) (v i)
  have hsq := sq_le_sq' (by linarith [abs_nonneg (ψ (u i) - ψ (v i))]) hi
  simpa [Real.norm_eq_abs, sq_abs, mul_pow] using hsq

/-- If `ρ : ℝ → ℝ` is convex on `Set.univ` and differentiable, then `deriv ρ` is monotone. -/
theorem monotone_deriv_of_convexOn_differentiable {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ) :
    Monotone (deriv ρ) :=
  fun _ _ hxy ↦ hconv.monotoneOn_deriv (fun z _ ↦ hdiff z) (mem_univ _) (mem_univ _) hxy

private lemma convex_affine_lower_bound {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ) (x y : ℝ) :
    ρ x + deriv ρ x * (y - x) ≤ ρ y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsl := hconv.deriv_le_slope (mem_univ x) (mem_univ y) hlt (hdiff x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at hsl
    linarith
  · simp
  · have hsl := hconv.slope_le_deriv (mem_univ y) (mem_univ x) hgt (hdiff x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at hsl
    linarith

end BaillonHaddad

/-! ### 2. Objectives, Existence/Uniqueness, KKT Conditions, and Deterministic Differences -/

section ObjectivesAndKKT

private lemma toEuclideanLin_coord {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin m) :
    (A.toEuclideanLin x) i = ∑ j : Fin k, A i j * x j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma inner_toEuclideanLin_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma hasFDerivAt_mEstimatorSum {n p : ℕ} {ρ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun h' : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h') i))
      (-innerSL ℝ (Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h)))) h := by
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    G.toEuclideanLin.toContinuousLinearMap
  have hsum : HasFDerivAt
      (fun h' : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h') i))
      (∑ i : Fin n, (deriv ρ (ε i - (G.toEuclideanLin h) i)) •
        (-((EuclideanSpace.proj (𝕜 := ℝ) i).comp L))) h := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hcoord : HasFDerivAt (fun h' : EuclideanSpace ℝ (Fin p) ↦ ε i - (G.toEuclideanLin h') i)
        (-((EuclideanSpace.proj (𝕜 := ℝ) i).comp L)) h :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp L).hasFDerivAt).const_sub (ε i)
    exact (hdiff (ε i - (G.toEuclideanLin h) i)).hasDerivAt.comp_hasFDerivAt h hcoord
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, mul_neg, sum_neg_distrib,
    innerSL_apply_apply, L, LinearMap.coe_toContinuousLinearMap']
  congr 1
  rw [← inner_toEuclideanLin_transpose, PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Unregularized empirical M-estimator objective
`mEstimatorObj ρ G ε h = (1 / n) ∑ i, ρ (ε_i - (G h)_i)`. -/
noncomputable def mEstimatorObj {n p : ℕ} (ρ : ℝ → ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i)

theorem mEstimatorObj_def {n p : ℕ} (ρ : ℝ → ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin p)) :
    mEstimatorObj ρ G ε h = (1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) := rfl

/-- Ridge-regularized empirical M-estimator objective
`ridgeMEstimatorObj ρ μ G ε h = mEstimatorObj ρ G ε h + (μ / 2) * ‖h‖ ^ 2`. -/
noncomputable def ridgeMEstimatorObj {n p : ℕ} (ρ : ℝ → ℝ) (μ : ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin p)) : ℝ :=
  mEstimatorObj ρ G ε h + (μ / 2) * ‖h‖ ^ 2

theorem ridgeMEstimatorObj_def {n p : ℕ} (ρ : ℝ → ℝ) (μ : ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin p)) :
    ridgeMEstimatorObj ρ μ G ε h = mEstimatorObj ρ G ε h + (μ / 2) * ‖h‖ ^ 2 := rfl

@[simp, grind =]
theorem ridgeMEstimatorObj_zero_mu {n p : ℕ} (ρ : ℝ → ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) (h : EuclideanSpace ℝ (Fin p)) :
    ridgeMEstimatorObj ρ 0 G ε h = mEstimatorObj ρ G ε h := by
  simp [ridgeMEstimatorObj]

/-- Convexity of `mEstimatorObj` on `Set.univ` when `ρ` is convex on `Set.univ`. -/
theorem convexOn_mEstimatorObj {n p : ℕ} {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (mEstimatorObj ρ G ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [mEstimatorObj, smul_eq_mul]
  have hrew : a * ((1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin x) i)) +
      b * ((1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin y) i)) =
      (1 / (n : ℝ)) * (a * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin x) i) +
        b * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin y) i)) := by ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  have hlin : ε i - (G.toEuclideanLin (a • x + b • y)) i =
      a * (ε i - (G.toEuclideanLin x) i) + b * (ε i - (G.toEuclideanLin y) i) := by
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [congrArg (· * ε i) hab]
  rw [hlin]
  exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab

private lemma strictConvexOn_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ c * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hident : a * (c * ‖x‖ ^ 2) + b * (c * ‖y‖ ^ 2) - c * ‖a • x + b • y‖ ^ 2 =
      c * (a * b * ‖x - y‖ ^ 2) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have hpos : 0 < c * (a * b * ‖x - y‖ ^ 2) :=
    mul_pos hc (mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_sub_pos_iff.2 hxy)))
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity of `ridgeMEstimatorObj` when `0 < μ` and `ρ` is convex. -/
theorem strictConvexOn_ridgeMEstimatorObj {n p : ℕ} {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (ridgeMEstimatorObj ρ μ G ε) :=
  (convexOn_mEstimatorObj hconv G ε).add_strictConvexOn
    (strictConvexOn_mul_norm_sq (E := EuclideanSpace ℝ (Fin p)) (half_pos hμ))

/-- Fréchet derivative of `ridgeMEstimatorObj` with respect to `h`. -/
theorem hasFDerivAt_ridgeMEstimatorObj {n p : ℕ} {ρ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ)
    (μ : ℝ) (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (ridgeMEstimatorObj ρ μ G ε)
      (innerSL ℝ (μ • h - (1 / (n : ℝ)) • Gᵀ.toEuclideanLin
        (vecMap (deriv ρ) (ε - G.toEuclideanLin h)))) h := by
  have h1 := (hasFDerivAt_mEstimatorSum hdiff G ε h).const_mul (1 / (n : ℝ))
  have h2 := ((hasFDerivAt_id h).norm_sq).const_mul (μ / 2)
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, inner_sub_left, real_inner_smul_left, one_div]
  ring

/-- Coercivity of `ridgeMEstimatorObj` at infinity when `0 < μ` and `ρ` is convex and
differentiable. -/
theorem tendsto_ridgeMEstimatorObj_cocompact_atTop {n p : ℕ} {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    Tendsto (ridgeMEstimatorObj ρ μ G ε) (cocompact (EuclideanSpace ℝ (Fin p))) atTop := by
  let L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    G.toEuclideanLin.toContinuousLinearMap
  let c₀ : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (ρ 0 + deriv ρ 0 * ε i)
  let c₁ : ℝ := (1 / (n : ℝ)) * (n : ℝ) * |deriv ρ 0| * ‖L‖
  have hlow : ∀ h : EuclideanSpace ℝ (Fin p),
      c₀ - c₁ * ‖h‖ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) := by
    intro h
    have hsum : (∑ i : Fin n, (ρ 0 + deriv ρ 0 * ε i)) -
        (n : ℝ) * |deriv ρ 0| * ‖L‖ * ‖h‖ ≤
        ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) := by
      have hterm : ∀ i : Fin n,
          (ρ 0 + deriv ρ 0 * ε i) - |deriv ρ 0| * ‖L‖ * ‖h‖ ≤
            ρ (ε i - (G.toEuclideanLin h) i) := by
        intro i
        have haff := convex_affine_lower_bound hconv hdiff 0 (ε i - (G.toEuclideanLin h) i)
        have hcoord : |(G.toEuclideanLin h) i| ≤ ‖L‖ * ‖h‖ := by
          calc |(G.toEuclideanLin h) i| = ‖L h i‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖L h‖ := PiLp.norm_apply_le (L h) i
            _ ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
        have hmul : -(|deriv ρ 0| * (‖L‖ * ‖h‖)) ≤ -(deriv ρ 0 * (G.toEuclideanLin h) i) := by
          have habs := le_abs_self (deriv ρ 0 * (G.toEuclideanLin h) i)
          rw [abs_mul] at habs
          have hle := mul_le_mul_of_nonneg_left hcoord (abs_nonneg (deriv ρ 0))
          linarith
        linarith
      calc (∑ i : Fin n, (ρ 0 + deriv ρ 0 * ε i)) - (n : ℝ) * |deriv ρ 0| * ‖L‖ * ‖h‖
          = ∑ i : Fin n, ((ρ 0 + deriv ρ 0 * ε i) - |deriv ρ 0| * ‖L‖ * ‖h‖) := by
            rw [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
            ring
        _ ≤ ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i) := sum_le_sum fun i _ ↦ hterm i
    have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hsum hn0
    linarith [show (1 / (n : ℝ)) * ((∑ i : Fin n, (ρ 0 + deriv ρ 0 * ε i)) -
      (n : ℝ) * |deriv ρ 0| * ‖L‖ * ‖h‖) = c₀ - c₁ * ‖h‖ by simp [c₀, c₁]; ring]
  have hquad : ∀ h : EuclideanSpace ℝ (Fin p),
      (μ / 4) * ‖h‖ ^ 2 + (c₀ - c₁ ^ 2 / μ) ≤ ridgeMEstimatorObj ρ μ G ε h := by
    intro h
    have hid : (μ / 4) * ‖h‖ ^ 2 + (c₀ - c₁ ^ 2 / μ) + (μ / 4) * (‖h‖ - 2 * c₁ / μ) ^ 2 =
        c₀ - c₁ * ‖h‖ + (μ / 2) * ‖h‖ ^ 2 := by
      field_simp [hμ.ne']
      ring
    have hnn : 0 ≤ (μ / 4) * (‖h‖ - 2 * c₁ / μ) ^ 2 := by positivity
    have hl := hlow h
    rw [ridgeMEstimatorObj_def, mEstimatorObj_def]
    linarith
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max 0 ((B - (c₀ - c₁ ^ 2 / μ)) / (μ / 4))
  let R : ℝ := max 0 (Real.sqrt M)
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin p)) R) :=
    isCompact_closedBall 0 R
  filter_upwards [hcomp.compl_mem_cocompact] with h hh
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hh
  have hR0 : 0 ≤ R := le_max_left _ _
  have hsqR : R ^ 2 < ‖h‖ ^ 2 := sq_lt_sq' (by linarith) hh
  have hge : (B - (c₀ - c₁ ^ 2 / μ)) / (μ / 4) ≤ R ^ 2 := by
    have h1 : Real.sqrt M ≤ R := le_max_right _ _
    have h1_nn : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
    have h2 : (Real.sqrt M) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) h1
    rw [Real.sq_sqrt (le_max_left _ _)] at h2
    exact (le_max_right _ _).trans h2
  have hμ4 : 0 < μ / 4 := by positivity
  have hB : B - (c₀ - c₁ ^ 2 / μ) < (μ / 4) * ‖h‖ ^ 2 :=
    (div_lt_iff₀' hμ4).mp (hge.trans_lt hsqR)
  linarith [hquad h]

/-- Existence and uniqueness of the global minimizer of `ridgeMEstimatorObj` when `0 < μ` and
`ρ` is convex and differentiable. -/
theorem existsUnique_isMinOn_ridgeMEstimatorObj {n p : ℕ} {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    ∃! h : EuclideanSpace ℝ (Fin p), IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h := by
  let J := ridgeMEstimatorObj ρ μ G ε
  have hdiffJ : Differentiable ℝ J :=
    fun h ↦ (hasFDerivAt_ridgeMEstimatorObj hdiff μ G ε h).differentiableAt
  have hcont : Continuous J := hdiffJ.continuous
  have hcoerc := tendsto_ridgeMEstimatorObj_cocompact_atTop hμ hconv hdiff G ε
  have hmem : {h : EuclideanSpace ℝ (Fin p) | J 0 + 1 ≤ J h} ∈
      cocompact (EuclideanSpace ℝ (Fin p)) := hcoerc (Ici_mem_atTop (J 0 + 1))
  obtain ⟨K, hKcomp, hKsub⟩ := mem_cocompact.mp hmem
  have h0K : (0 : EuclideanSpace ℝ (Fin p)) ∈ closure K := by
    by_contra hnot
    have h0sub : (0 : EuclideanSpace ℝ (Fin p)) ∈ Kᶜ :=
      fun h0 ↦ hnot (subset_closure h0)
    have hle : J 0 + 1 ≤ J 0 := hKsub h0sub
    linarith
  obtain ⟨h₀, hh₀K, hh₀min⟩ :=
    hKcomp.closure.exists_isMinOn ⟨0, h0K⟩ hcont.continuousOn
  have hmin : IsMinOn J Set.univ h₀ := by
    intro h _
    by_cases hh : h ∈ closure K
    · exact hh₀min hh
    · have hhK : h ∉ K := fun hk ↦ hh (subset_closure hk)
      have hgt : J 0 + 1 ≤ J h := hKsub hhK
      have hle0 : J h₀ ≤ J 0 := hh₀min h0K
      change J h₀ ≤ J h
      linarith
  refine ⟨h₀, hmin, fun h₁ hh₁ ↦ by_contra fun hne ↦ ?_⟩
  have hsc := (strictConvexOn_ridgeMEstimatorObj hμ hconv G ε).2
    (mem_univ h₁) (mem_univ h₀) hne (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num)
  have hmid : J h₀ ≤ J ((2⁻¹ : ℝ) • h₁ + (2⁻¹ : ℝ) • h₀) := hmin (mem_univ _)
  have heq : J h₁ = J h₀ := le_antisymm (hh₁ (mem_univ h₀)) (hmin (mem_univ h₁))
  simp only [smul_eq_mul, J] at hsc hmid heq
  linarith

/-- Global minimizer of the ridge-regularized M-estimator objective `ridgeMEstimatorObj ρ μ G ε`
when one exists (and `0` otherwise). -/
noncomputable def ridgeMEstimator {n p : ℕ} (ρ : ℝ → ℝ) (μ : ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin p) := by
  classical
  exact if hex : ∃ h, IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h then Classical.choose hex
    else 0

theorem ridgeMEstimator_def {n p : ℕ} (ρ : ℝ → ℝ) (μ : ℝ) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    ridgeMEstimator ρ μ G ε =
      @dite _ (∃ h, IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h) (Classical.propDecidable _)
        (fun hex ↦ Classical.choose hex) (fun _ ↦ 0) := rfl

/-- For `0 < μ` and convex differentiable `ρ`, `ridgeMEstimator ρ μ G ε` globally minimizes
`ridgeMEstimatorObj ρ μ G ε`. -/
theorem isMinOn_ridgeMEstimator {n p : ℕ} {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ (ridgeMEstimator ρ μ G ε) := by
  obtain ⟨h₀, hh₀, _⟩ := existsUnique_isMinOn_ridgeMEstimatorObj hμ hconv hdiff G ε
  have hex : ∃ h, IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h := ⟨h₀, hh₀⟩
  have hdef : ridgeMEstimator ρ μ G ε = Classical.choose hex := by
    rw [ridgeMEstimator_def]
    simp [hex]
  rw [hdef]
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `ridgeMEstimator`: for `0 < μ` and convex differentiable `ρ`,
any global minimizer of `ridgeMEstimatorObj ρ μ G ε` equals `ridgeMEstimator ρ μ G ε`. -/
theorem eq_ridgeMEstimator_of_isMinOn {n p : ℕ} {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h) :
    h = ridgeMEstimator ρ μ G ε := by
  obtain ⟨h₀, _, huniq⟩ := existsUnique_isMinOn_ridgeMEstimatorObj hμ hconv hdiff G ε
  exact (huniq h hmin).trans (huniq _ (isMinOn_ridgeMEstimator hμ hconv hdiff G ε)).symm

/-- First-order KKT optimality condition for `ridgeMEstimatorObj`: if `0 < n` and `h` minimizes
`ridgeMEstimatorObj ρ μ G ε` on `Set.univ`, then
`Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h)) = ((n : ℝ) * μ) • h`. -/
theorem kkt_ridgeMEstimatorObj {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ)
    {μ : ℝ} {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin p)} (hmin : IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h) :
    Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h)) = ((n : ℝ) * μ) • h := by
  have hloc : IsLocalMin (ridgeMEstimatorObj ρ μ G ε) h := hmin.isLocalMin univ_mem
  have hf0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_ridgeMEstimatorObj hdiff μ G ε h)
  set g := μ • h - (1 / (n : ℝ)) • Gᵀ.toEuclideanLin
    (vecMap (deriv ρ) (ε - G.toEuclideanLin h))
  have hg0 : g = 0 := by
    have hinner := congrArg (fun L : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ ↦ L g) hf0
    simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at hinner
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)
  have hsub : (1 / (n : ℝ)) • Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h)) =
      μ • h := (sub_eq_zero.mp hg0).symm
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h))
      = (n : ℝ) • ((1 / (n : ℝ)) • Gᵀ.toEuclideanLin
          (vecMap (deriv ρ) (ε - G.toEuclideanLin h))) := by
        rw [smul_smul]; field_simp [hn0]; simp
    _ = ((n : ℝ) * μ) • h := by rw [hsub, smul_smul]

/-- First-order KKT optimality condition for the unregularized M-estimator (`μ = 0`):
`Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h)) = 0`. -/
theorem kkt_mEstimatorObj {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)} {h : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn (mEstimatorObj ρ G ε) Set.univ h) :
    Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h)) = 0 := by
  have hmin0 : IsMinOn (ridgeMEstimatorObj ρ 0 G ε) Set.univ h := by
    simpa [show ridgeMEstimatorObj ρ 0 G ε = mEstimatorObj ρ G ε from
      funext (ridgeMEstimatorObj_zero_mu ρ G ε)] using hmin
  simpa using kkt_ridgeMEstimatorObj hn hdiff hmin0

/-- Bregman / strong-convexity inequality (`lm:h_diff` deterministic step): if `h₀` minimizes
`mEstimatorObj ρ G ε` and `h_μ` minimizes `ridgeMEstimatorObj ρ μ G ε` with `0 < μ` and `0 < n`,
then `‖h₀ - h_μ‖ ^ 2 ≤ ‖h₀‖ ^ 2 - ‖h_μ‖ ^ 2`. -/
theorem norm_sub_ridgeMEstimator_sq_le {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    {h₀ h_μ : EuclideanSpace ℝ (Fin p)}
    (hmin₀ : IsMinOn (mEstimatorObj ρ G ε) Set.univ h₀)
    (hmin_μ : IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h_μ) :
    ‖h₀ - h_μ‖ ^ 2 ≤ ‖h₀‖ ^ 2 - ‖h_μ‖ ^ 2 := by
  have hkkt := kkt_ridgeMEstimatorObj hn hdiff hmin_μ
  have hmono : ∑ i : Fin n,
      deriv ρ (ε i - (G.toEuclideanLin h_μ) i) *
        ((G.toEuclideanLin h_μ) i - (G.toEuclideanLin h₀) i) ≤ 0 := by
    have hle : mEstimatorObj ρ G ε h₀ ≤ mEstimatorObj ρ G ε h_μ := hmin₀ (mem_univ h_μ)
    rw [mEstimatorObj_def, mEstimatorObj_def] at hle
    have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    have hsum_le : ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h₀) i) ≤
        ∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h_μ) i) :=
      le_of_mul_le_mul_left hle hn_pos
    have haff : ∀ i : Fin n,
        ρ (ε i - (G.toEuclideanLin h_μ) i) +
          deriv ρ (ε i - (G.toEuclideanLin h_μ) i) *
            ((G.toEuclideanLin h_μ) i - (G.toEuclideanLin h₀) i) ≤
          ρ (ε i - (G.toEuclideanLin h₀) i) := by
      intro i
      simpa [sub_sub_sub_cancel_left] using
        convex_affine_lower_bound hconv hdiff
          (ε i - (G.toEuclideanLin h_μ) i) (ε i - (G.toEuclideanLin h₀) i)
    have hsum_aff := sum_le_sum (s := Finset.univ) fun i _ ↦ haff i
    rw [sum_add_distrib] at hsum_aff
    linarith
  have hinner : ⟪Gᵀ.toEuclideanLin (vecMap (deriv ρ) (ε - G.toEuclideanLin h_μ)),
      h_μ - h₀⟫_ℝ = ∑ i : Fin n,
        deriv ρ (ε i - (G.toEuclideanLin h_μ) i) *
          ((G.toEuclideanLin h_μ) i - (G.toEuclideanLin h₀) i) := by
    rw [← inner_toEuclideanLin_transpose, map_sub, PiLp.inner_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hkkt, real_inner_smul_left] at hinner
  have hnμ : 0 < (n : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hn) hμ
  have hle0 : ⟪h_μ, h_μ - h₀⟫_ℝ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    linarith [mul_pos hnμ hpos]
  have hid : ‖h₀‖ ^ 2 - ‖h_μ‖ ^ 2 - ‖h₀ - h_μ‖ ^ 2 = -2 * ⟪h_μ, h_μ - h₀⟫_ℝ := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm h₀ h_μ]
    ring
  linarith

/-- Deterministic `ψ`-difference bound (`lm:psi_diff` deterministic step): for `0 < n`, `0 ≤ μ`,
and convex differentiable `ρ` with `1`-Lipschitz `deriv ρ`,
`‖vecMap (deriv ρ) (ε - G h_μ) - vecMap (deriv ρ) (ε - G h₀)‖ ^ 2 ≤ n * μ * ‖h_μ‖ * ‖h₀ - h_μ‖`. -/
theorem norm_vecMap_ridge_sub_unreg_sq_le {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ))
    {G : Matrix (Fin n) (Fin p) ℝ} {ε : EuclideanSpace ℝ (Fin n)}
    {h₀ h_μ : EuclideanSpace ℝ (Fin p)}
    (hmin₀ : IsMinOn (mEstimatorObj ρ G ε) Set.univ h₀)
    (hmin_μ : IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h_μ) :
    ‖vecMap (deriv ρ) (ε - G.toEuclideanLin h_μ) -
        vecMap (deriv ρ) (ε - G.toEuclideanLin h₀)‖ ^ 2 ≤
      (n : ℝ) * μ * ‖h_μ‖ * ‖h₀ - h_μ‖ := by
  set ψ_μ := vecMap (deriv ρ) (ε - G.toEuclideanLin h_μ)
  set ψ₀ := vecMap (deriv ρ) (ε - G.toEuclideanLin h₀)
  have hbh := norm_vecMap_sub_sq_le_inner_one
    (monotone_deriv_of_convexOn_differentiable hconv hdiff) hlip
    (ε - G.toEuclideanLin h_μ) (ε - G.toEuclideanLin h₀)
  have hsub : (ε - G.toEuclideanLin h_μ) - (ε - G.toEuclideanLin h₀) =
      G.toEuclideanLin (h₀ - h_μ) := by
    rw [sub_sub_sub_cancel_left, ← map_sub]
  rw [hsub, inner_toEuclideanLin_transpose, map_sub,
    kkt_ridgeMEstimatorObj hn hdiff hmin_μ, kkt_mEstimatorObj hn hdiff hmin₀, sub_zero,
    real_inner_smul_left] at hbh
  calc ‖ψ_μ - ψ₀‖ ^ 2
      ≤ ((n : ℝ) * μ) * ⟪h_μ, h₀ - h_μ⟫_ℝ := hbh
    _ ≤ ((n : ℝ) * μ) * (‖h_μ‖ * ‖h₀ - h_μ‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm h_μ (h₀ - h_μ)) (by positivity)
    _ = (n : ℝ) * μ * ‖h_μ‖ * ‖h₀ - h_μ‖ := by ring

end ObjectivesAndKKT

/-! ### 3. Bellec (2023) Proposition 4.1 (`prop:psi_lip`) -/

section PsiLipschitz

private lemma variational_penalized_le {n p : ℕ} {ρ : ℝ → ℝ} (hdiff : Differentiable ℝ ρ)
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {G : Matrix (Fin n) (Fin p) ℝ} {y : EuclideanSpace ℝ (Fin n)}
    {h₁ : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn (fun h ↦ (∑ i : Fin n, ρ (y i - (G.toEuclideanLin h) i)) + g h) Set.univ h₁)
    (h₂ : EuclideanSpace ℝ (Fin p)) :
    ⟪Gᵀ.toEuclideanLin (vecMap (deriv ρ) (y - G.toEuclideanLin h₁)), h₂ - h₁⟫_ℝ ≤
      g h₂ - g h₁ := by
  let F : EuclideanSpace ℝ (Fin p) → ℝ :=
    fun h' ↦ ∑ i : Fin n, ρ (y i - (G.toEuclideanLin h') i)
  let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ h₁ + t • (h₂ - h₁)
  let φ : ℝ → ℝ := fun t ↦ F (γ t)
  have hφ : HasDerivAt φ
      (-⟪Gᵀ.toEuclideanLin (vecMap (deriv ρ) (y - G.toEuclideanLin h₁)), h₂ - h₁⟫_ℝ) 0 := by
    have hline : HasDerivAt γ (h₂ - h₁) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (h₂ - h₁)).const_add h₁
      simpa [γ, one_smul] using h1
    have h0 : γ 0 = h₁ := by simp [γ]
    have hcomp := (hasFDerivAt_mEstimatorSum hdiff G y (γ 0)).comp_hasDerivAt 0 hline
    rw [h0] at hcomp
    simpa only [Function.comp_def, _root_.neg_apply, innerSL_apply_apply] using hcomp
  have hlim : Tendsto (slope φ 0) (𝓝[>] 0)
      (𝓝 (-⟪Gᵀ.toEuclideanLin (vecMap (deriv ρ) (y - G.toEuclideanLin h₁)), h₂ - h₁⟫_ℝ)) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hφ.hasDerivWithinAt
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, -(g h₂ - g h₁) ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hcomb : γ t = (1 - t) • h₁ + t • h₂ := by
      dsimp [γ]
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hg_conv : g (γ t) ≤ (1 - t) * g h₁ + t * g h₂ := by
      rw [hcomb]
      simpa [smul_eq_mul] using
        hg.2 (mem_univ h₁) (mem_univ h₂) (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
    have hopt : F h₁ + g h₁ ≤ F (γ t) + g (γ t) := hmin (mem_univ (γ t))
    have hφ0 : φ 0 = F h₁ := by simp [φ, γ]
    rw [slope_def_field, sub_zero, le_div_iff₀ ht0, hφ0]
    change -(g h₂ - g h₁) * t ≤ F (γ t) - F h₁
    linarith
  have hge := ge_of_tendsto hlim hbound
  linarith

/-- **Bellec (2023) Proposition 4.1 (`prop:psi_lip`)** for general `L`-Lipschitz `deriv ρ` and
arbitrary (possibly non-differentiable) convex penalty `g`: the score residual vector
`vecMap (deriv ρ) (y - G ĥ)` is `L`-Lipschitz in `y`. -/
theorem norm_vecMap_sub_le_of_isMinOn_penalized {n p : ℕ} {ρ : ℝ → ℝ} {L : ℝ≥0}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith L (deriv ρ))
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (G : Matrix (Fin n) (Fin p) ℝ) {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    {h₁ h₂ : EuclideanSpace ℝ (Fin p)}
    (hmin₁ : IsMinOn (fun h ↦ (∑ i : Fin n, ρ (y₁ i - (G.toEuclideanLin h) i)) + g h)
      Set.univ h₁)
    (hmin₂ : IsMinOn (fun h ↦ (∑ i : Fin n, ρ (y₂ i - (G.toEuclideanLin h) i)) + g h)
      Set.univ h₂) :
    ‖vecMap (deriv ρ) (y₁ - G.toEuclideanLin h₁) -
        vecMap (deriv ρ) (y₂ - G.toEuclideanLin h₂)‖ ≤
      (L : ℝ) * ‖y₁ - y₂‖ := by
  set ψ₁ := vecMap (deriv ρ) (y₁ - G.toEuclideanLin h₁)
  set ψ₂ := vecMap (deriv ρ) (y₂ - G.toEuclideanLin h₂)
  have hv₁ := variational_penalized_le hdiff hg hmin₁ h₂
  have hv₂ := variational_penalized_le hdiff hg hmin₂ h₁
  have hcross : 0 ≤ ⟪ψ₁ - ψ₂, G.toEuclideanLin (h₁ - h₂)⟫_ℝ := by
    rw [inner_toEuclideanLin_transpose, map_sub, inner_sub_left]
    have hneg : ⟪Gᵀ.toEuclideanLin ψ₁, h₁ - h₂⟫_ℝ = -⟪Gᵀ.toEuclideanLin ψ₁, h₂ - h₁⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hbh := norm_vecMap_sub_sq_le_inner
    (monotone_deriv_of_convexOn_differentiable hconv hdiff) hlip
    (y₁ - G.toEuclideanLin h₁) (y₂ - G.toEuclideanLin h₂)
  have hdecomp : (y₁ - G.toEuclideanLin h₁) - (y₂ - G.toEuclideanLin h₂) =
      (y₁ - y₂) - G.toEuclideanLin (h₁ - h₂) := by
    rw [map_sub]
    abel
  rw [hdecomp, inner_sub_right] at hbh
  have hle_inner : ⟪ψ₁ - ψ₂, y₁ - y₂⟫_ℝ - ⟪ψ₁ - ψ₂, G.toEuclideanLin (h₁ - h₂)⟫_ℝ ≤
      ‖ψ₁ - ψ₂‖ * ‖y₁ - y₂‖ - 0 :=
    sub_le_sub (real_inner_le_norm _ _) hcross
  have hsq : ‖ψ₁ - ψ₂‖ ^ 2 ≤ (L : ℝ) * (‖ψ₁ - ψ₂‖ * ‖y₁ - y₂‖) :=
    hbh.trans (mul_le_mul_of_nonneg_left (by simpa using hle_inner) (NNReal.coe_nonneg L))
  by_cases h0 : ‖ψ₁ - ψ₂‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖ψ₁ - ψ₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_left (by linarith [sq (‖ψ₁ - ψ₂‖)]) hpos

/-- Unit-Lipschitz specialization of `norm_vecMap_sub_le_of_isMinOn_penalized` (`L = 1`). -/
theorem norm_vecMap_sub_le_of_isMinOn_penalized_one {n p : ℕ} {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ))
    {g : EuclideanSpace ℝ (Fin p) → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (G : Matrix (Fin n) (Fin p) ℝ) {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    {h₁ h₂ : EuclideanSpace ℝ (Fin p)}
    (hmin₁ : IsMinOn (fun h ↦ (∑ i : Fin n, ρ (y₁ i - (G.toEuclideanLin h) i)) + g h)
      Set.univ h₁)
    (hmin₂ : IsMinOn (fun h ↦ (∑ i : Fin n, ρ (y₂ i - (G.toEuclideanLin h) i)) + g h)
      Set.univ h₂) :
    ‖vecMap (deriv ρ) (y₁ - G.toEuclideanLin h₁) -
        vecMap (deriv ρ) (y₂ - G.toEuclideanLin h₂)‖ ≤ ‖y₁ - y₂‖ := by
  simpa using norm_vecMap_sub_le_of_isMinOn_penalized hconv hdiff hlip hg G hmin₁ hmin₂

/-- Specialization of Proposition 4.1 to `ridgeMEstimatorObj` for any `μ ≥ 0` and `0 < n`
(including `μ = 0`). -/
theorem norm_vecMap_sub_le_of_isMinOn_ridgeMEstimatorObj {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    {L : ℝ≥0} {μ : ℝ} (hμ : 0 ≤ μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith L (deriv ρ))
    (G : Matrix (Fin n) (Fin p) ℝ) {ε₁ ε₂ : EuclideanSpace ℝ (Fin n)}
    {h₁ h₂ : EuclideanSpace ℝ (Fin p)}
    (hmin₁ : IsMinOn (ridgeMEstimatorObj ρ μ G ε₁) Set.univ h₁)
    (hmin₂ : IsMinOn (ridgeMEstimatorObj ρ μ G ε₂) Set.univ h₂) :
    ‖vecMap (deriv ρ) (ε₁ - G.toEuclideanLin h₁) -
        vecMap (deriv ρ) (ε₂ - G.toEuclideanLin h₂)‖ ≤ (L : ℝ) * ‖ε₁ - ε₂‖ := by
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun h ↦ ((n : ℝ) * (μ / 2)) * ‖h‖ ^ 2
  have hg : ConvexOn ℝ Set.univ g := by
    have h1 := (strictConvexOn_mul_norm_sq (E := EuclideanSpace ℝ (Fin p)) zero_lt_one).convexOn
    simpa [g, one_mul, smul_eq_mul] using ConvexOn.smul (c := (n : ℝ) * (μ / 2)) (by positivity) h1
  have hscale : ∀ (ε : EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin p)),
      IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h₀ →
        IsMinOn (fun h ↦ (∑ i : Fin n, ρ (ε i - (G.toEuclideanLin h) i)) + g h) Set.univ h₀ := by
    intro ε h₀ hm h hh
    have hle : ridgeMEstimatorObj ρ μ G ε h₀ ≤ ridgeMEstimatorObj ρ μ G ε h := hm hh
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_mul := mul_le_mul_of_nonneg_left hle hn_pos.le
    have hrew : ∀ u : EuclideanSpace ℝ (Fin p),
        (n : ℝ) * ridgeMEstimatorObj ρ μ G ε u =
          (∑ i : Fin n, ρ (ε i - (G.toEuclideanLin u) i)) + g u := by
      intro u
      rw [ridgeMEstimatorObj_def, mEstimatorObj_def]
      dsimp [g]
      field_simp [hn_pos.ne']
    simpa [hrew] using hm_mul
  exact norm_vecMap_sub_le_of_isMinOn_penalized hconv hdiff hlip hg G
    (hscale ε₁ h₁ hmin₁) (hscale ε₂ h₂ hmin₂)

/-- Specialization of Proposition 4.1 to unregularized `mEstimatorObj` (`μ = 0`). -/
theorem norm_vecMap_sub_le_of_isMinOn_mEstimatorObj {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ}
    {L : ℝ≥0} (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith L (deriv ρ))
    (G : Matrix (Fin n) (Fin p) ℝ) {ε₁ ε₂ : EuclideanSpace ℝ (Fin n)}
    {h₁ h₂ : EuclideanSpace ℝ (Fin p)}
    (hmin₁ : IsMinOn (mEstimatorObj ρ G ε₁) Set.univ h₁)
    (hmin₂ : IsMinOn (mEstimatorObj ρ G ε₂) Set.univ h₂) :
    ‖vecMap (deriv ρ) (ε₁ - G.toEuclideanLin h₁) -
        vecMap (deriv ρ) (ε₂ - G.toEuclideanLin h₂)‖ ≤ (L : ℝ) * ‖ε₁ - ε₂‖ := by
  have hm₁ : IsMinOn (ridgeMEstimatorObj ρ 0 G ε₁) Set.univ h₁ := by
    simpa [show ridgeMEstimatorObj ρ 0 G ε₁ = mEstimatorObj ρ G ε₁ from
      funext (ridgeMEstimatorObj_zero_mu ρ G ε₁)] using hmin₁
  have hm₂ : IsMinOn (ridgeMEstimatorObj ρ 0 G ε₂) Set.univ h₂ := by
    simpa [show ridgeMEstimatorObj ρ 0 G ε₂ = mEstimatorObj ρ G ε₂ from
      funext (ridgeMEstimatorObj_zero_mu ρ G ε₂)] using hmin₂
  exact norm_vecMap_sub_le_of_isMinOn_ridgeMEstimatorObj hn le_rfl hconv hdiff hlip G hm₁ hm₂

/-- Score-residual uniqueness: for any `μ ≥ 0` and `0 < n`, `vecMap (deriv ρ) (ε - G ĥ)` is
independent of the choice of minimizer `ĥ` of `ridgeMEstimatorObj ρ μ G ε`. -/
theorem vecMap_eq_of_isMinOn_ridgeMEstimatorObj {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {L : ℝ≥0}
    {μ : ℝ} (hμ : 0 ≤ μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith L (deriv ρ)) (G : Matrix (Fin n) (Fin p) ℝ)
    {ε : EuclideanSpace ℝ (Fin n)} {h₁ h₂ : EuclideanSpace ℝ (Fin p)}
    (hmin₁ : IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h₁)
    (hmin₂ : IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ h₂) :
    vecMap (deriv ρ) (ε - G.toEuclideanLin h₁) = vecMap (deriv ρ) (ε - G.toEuclideanLin h₂) := by
  have hle := norm_vecMap_sub_le_of_isMinOn_ridgeMEstimatorObj hn hμ hconv hdiff hlip G hmin₁ hmin₂
  simp only [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Unregularized score-residual uniqueness: `vecMap (deriv ρ) (ε - G ĥ)` is independent of the
choice of minimizer `ĥ` of `mEstimatorObj ρ G ε`. -/
theorem vecMap_eq_of_isMinOn_mEstimatorObj {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {L : ℝ≥0}
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith L (deriv ρ)) (G : Matrix (Fin n) (Fin p) ℝ)
    {ε : EuclideanSpace ℝ (Fin n)} {h₁ h₂ : EuclideanSpace ℝ (Fin p)}
    (hmin₁ : IsMinOn (mEstimatorObj ρ G ε) Set.univ h₁)
    (hmin₂ : IsMinOn (mEstimatorObj ρ G ε) Set.univ h₂) :
    vecMap (deriv ρ) (ε - G.toEuclideanLin h₁) = vecMap (deriv ρ) (ε - G.toEuclideanLin h₂) := by
  have hle := norm_vecMap_sub_le_of_isMinOn_mEstimatorObj hn hconv hdiff hlip G hmin₁ hmin₂
  simp only [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- For `0 < n`, `0 < μ`, and convex differentiable `ρ` with `1`-Lipschitz `deriv ρ`, the map
`ε ↦ vecMap (deriv ρ) (ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε))` is `1`-Lipschitz. -/
theorem lipschitzWith_vecMap_ridge {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ)) (G : Matrix (Fin n) (Fin p) ℝ) :
    LipschitzWith 1 (fun ε : EuclideanSpace ℝ (Fin n) ↦
      vecMap (deriv ρ) (ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε))) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro ε₁ ε₂
  simpa using norm_vecMap_sub_le_of_isMinOn_ridgeMEstimatorObj hn hμ.le hconv hdiff hlip G
    (isMinOn_ridgeMEstimator hμ hconv hdiff G ε₁)
    (isMinOn_ridgeMEstimator hμ hconv hdiff G ε₂)

/-- Rademacher almost-everywhere Fréchet differentiability (`eq:df_Vmu`) of
`ε ↦ vecMap (deriv ρ) (ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε))`. -/
theorem ae_differentiableAt_vecMap_ridge {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ)) (G : Matrix (Fin n) (Fin p) ℝ) :
    ∀ᵐ ε : EuclideanSpace ℝ (Fin n) ∂volume,
      DifferentiableAt ℝ (fun ε' ↦
        vecMap (deriv ρ) (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))) ε :=
  (lipschitzWith_vecMap_ridge hn hμ hconv hdiff hlip G).ae_differentiableAt

/-- Operator norm bound `‖V_μ‖_op ≤ 1` (`eq:df_Vmu`) for the Fréchet derivative of
`ε ↦ vecMap (deriv ρ) (ε - G.toEuclideanLin (ridgeMEstimator ρ μ G ε))` at every `ε`. -/
theorem norm_fderiv_vecMap_ridge_le_one {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ)) (G : Matrix (Fin n) (Fin p) ℝ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fun ε' ↦
      vecMap (deriv ρ) (ε' - G.toEuclideanLin (ridgeMEstimator ρ μ G ε'))) ε‖ ≤ 1 := by
  simpa using norm_fderiv_le_of_lipschitz ℝ
    (lipschitzWith_vecMap_ridge hn hμ hconv hdiff hlip G) (x₀ := ε)

/-- General unregularized/penalized Rademacher consequence (`eq:df_Vmu` including `μ = 0`): for
any family `hHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)` of minimizers of
`ridgeMEstimatorObj ρ μ G ε` (`μ ≥ 0`), `ε ↦ vecMap (deriv ρ) (ε - G (hHat ε))` is `1`-Lipschitz,
almost everywhere differentiable, and has Fréchet derivative operator norm at most `1`. -/
theorem ae_differentiableAt_and_norm_fderiv_le_one_of_isMinOn {n p : ℕ} (hn : 0 < n)
    {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hconv : ConvexOn ℝ Set.univ ρ)
    (hdiff : Differentiable ℝ ρ) (hlip : LipschitzWith 1 (deriv ρ))
    (G : Matrix (Fin n) (Fin p) ℝ)
    {hHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ε, IsMinOn (ridgeMEstimatorObj ρ μ G ε) Set.univ (hHat ε)) :
    LipschitzWith 1 (fun ε ↦ vecMap (deriv ρ) (ε - G.toEuclideanLin (hHat ε))) ∧
      (∀ᵐ ε : EuclideanSpace ℝ (Fin n) ∂volume,
        DifferentiableAt ℝ (fun ε' ↦ vecMap (deriv ρ) (ε' - G.toEuclideanLin (hHat ε'))) ε) ∧
      ∀ ε, ‖fderiv ℝ (fun ε' ↦ vecMap (deriv ρ) (ε' - G.toEuclideanLin (hHat ε'))) ε‖ ≤ 1 := by
  have hL : LipschitzWith 1 (fun ε ↦ vecMap (deriv ρ) (ε - G.toEuclideanLin (hHat ε))) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro ε₁ ε₂
    simpa using norm_vecMap_sub_le_of_isMinOn_ridgeMEstimatorObj hn hμ hconv hdiff hlip G
      (hmin ε₁) (hmin ε₂)
  exact ⟨hL, hL.ae_differentiableAt, fun ε ↦ by simpa using norm_fderiv_le_of_lipschitz ℝ hL⟩

end PsiLipschitz

/-! ### 4. Matrix Bounds for `A_μ`, `H_μ`, `V_μ` and Deterministic Trace Lower Bound -/

section MatrixAndTraceBounds

private lemma psd_and_opNorm_of_quad_bounds {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hsym : S.IsHermitian)
    (hquad : ∀ x : EuclideanSpace ℝ (Fin k),
      0 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ ∧ ⟪x, S.toEuclideanLin x⟫_ℝ ≤ ‖x‖ ^ 2) :
    S.PosSemidef ∧ (∀ i : Fin k, 0 ≤ S i i ∧ S i i ≤ 1) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ ≤ 1 := by
  have hpsd : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsym, fun x ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
    have hdot : star x ⬝ᵥ S *ᵥ x = ⟪u, S.toEuclideanLin u⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine sum_congr rfl fun i _ ↦ ?_
      simp [u, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hdot]
    exact (hquad u).1
  have hdiag : ∀ i : Fin k, 0 ≤ S i i ∧ S i i ≤ 1 := by
    intro i
    let ei : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i 1
    have hei_norm : ‖ei‖ ^ 2 = 1 := by simp [ei]
    have hei_val : ⟪ei, S.toEuclideanLin ei⟫_ℝ = S i i := by
      rw [EuclideanSpace.inner_single_left]
      simp [ei, Matrix.toLpLin_apply, Matrix.mulVec_single]
    obtain ⟨hq0, hq1⟩ := hquad ei
    exact ⟨hei_val ▸ hq0, (hei_val ▸ hq1).trans_eq hei_norm⟩
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ ≤ 1 := by
    open scoped Matrix.Norms.L2Operator in
    have hclm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ = ‖S‖ :=
      (Matrix.l2_opNorm_toEuclideanCLM S).symm
    rw [hclm]
    by_cases hk : Nonempty (Fin k)
    · rw [hpsd.l2_opNorm_eq_eigenvalues₀_zero]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
      let idx := e ⟨0, Fintype.card_pos⟩
      let u := hsym.eigenvectorBasis idx
      have hu1 : ‖u‖ = 1 := hsym.eigenvectorBasis.norm_eq_one idx
      have hu_eig : S.toEuclideanLin u = (hsym.eigenvalues idx) • u := by
        apply WithLp.ofLp_injective 2
        simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, u] using
          hsym.mulVec_eigenvectorBasis idx
      have he0 : hsym.eigenvalues idx = hsym.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
        simp [Matrix.IsHermitian.eigenvalues, idx, e]
      have hq := (hquad u).2
      rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one,
        he0] at hq
      exact hq
    · have : IsEmpty (Fin k) := not_nonempty_iff.mp hk
      rw [← hclm]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero, norm_zero, mul_zero]
  exact ⟨hpsd, hdiag, hop⟩

/-- Symmetric positive definiteness, invertibility, and inverse operator norm bound for
`Gᵀ * diagonal d * G + c • 1` when `0 ≤ d i` and `0 < c`. -/
theorem posDef_gram_add_smul {n p : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {c : ℝ} (hc : 0 < c) (G : Matrix (Fin n) (Fin p) ℝ) :
    let M := Gᵀ * Matrix.diagonal d * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)
    M.IsHermitian ∧ M.PosDef ∧ IsUnit M ∧
      (∀ u : EuclideanSpace ℝ (Fin p), c * ‖u‖ ^ 2 ≤ ⟪u, M.toEuclideanLin u⟫_ℝ) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ ≤ c⁻¹ := by
  intro M
  have hsym : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [M, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul, Matrix.mul_assoc]
  have hgram0 : ∀ v : EuclideanSpace ℝ (Fin p),
      0 ≤ ⟪v, (Gᵀ * Matrix.diagonal d * G).toEuclideanLin v⟫_ℝ := by
    intro v
    have hmul : (Gᵀ * Matrix.diagonal d * G).toEuclideanLin v =
        Gᵀ.toEuclideanLin ((Matrix.diagonal d).toEuclideanLin (G.toEuclideanLin v)) := by
      ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, real_inner_comm, ← inner_toEuclideanLin_transpose, PiLp.inner_apply]
    refine sum_nonneg fun i _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial]
    nlinarith [hd i, sq_nonneg ((G *ᵥ v.ofLp) i)]
  have hcoerc : ∀ u : EuclideanSpace ℝ (Fin p), c * ‖u‖ ^ 2 ≤ ⟪u, M.toEuclideanLin u⟫_ℝ := by
    intro u
    have hadd : M.toEuclideanLin u =
        (Gᵀ * Matrix.diagonal d * G).toEuclideanLin u + c • u := by
      ext j; simp [M, Matrix.toLpLin_apply]
    rw [hadd, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [hgram0 u]
  have hpos : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hsym, fun x hx ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 x
    have hu_ne : u ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hdot : star x ⬝ᵥ M *ᵥ x = ⟪u, M.toEuclideanLin u⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [u, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hdot]
    exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))).trans_le (hcoerc u)
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y ↦ ?_
    set u := (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹) y
    have hMu : M.toEuclideanLin u = y := by
      rw [← Matrix.toEuclideanCLM_apply]
      exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hpos.det_pos.ne' y
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg y)
    · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hle : c * ‖u‖ ^ 2 ≤ ‖u‖ * ‖y‖ :=
        (hcoerc u).trans ((congrArg (⟪u, ·⟫_ℝ) hMu).le.trans (real_inner_le_norm u y))
      exact (le_inv_mul_iff₀ hc).mpr (le_of_mul_le_mul_left (by linarith [sq ‖u‖]) hupos)
  exact ⟨hsym, hpos, hpos.isUnit, hcoerc, hop⟩

/-- Smoothed inverse Hessian matrix
`smoothedInvHessian G d c = (Gᵀ * diagonal d * G + c • 1)⁻¹`. -/
noncomputable def smoothedInvHessian {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin n → ℝ) (c : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Gᵀ * Matrix.diagonal d * G + c • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹

theorem smoothedInvHessian_def {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin n → ℝ) (c : ℝ) :
    smoothedInvHessian G d c =
      (Gᵀ * Matrix.diagonal d * G + c • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ := rfl

/-- Smoothed residual Jacobian matrix
`smoothedJacobianMatrix G d c = D - D * G * (Gᵀ * D * G + c • 1)⁻¹ * Gᵀ * D`
where `D = Matrix.diagonal d`. -/
noncomputable def smoothedJacobianMatrix {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin n → ℝ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal d -
    Matrix.diagonal d * G * smoothedInvHessian G d c * Gᵀ * Matrix.diagonal d

theorem smoothedJacobianMatrix_def {n p : ℕ} (G : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin n → ℝ) (c : ℝ) :
    smoothedJacobianMatrix G d c =
      Matrix.diagonal d -
        Matrix.diagonal d * G * smoothedInvHessian G d c * Gᵀ * Matrix.diagonal d := rfl

/-- Auxiliary projection-like matrix
`H_μ = 1 - D^{1/2} G (Gᵀ D G + c • 1)⁻¹ Gᵀ D^{1/2}` from the proof of `lm:lb_trace`,
with `0 ≤ ⟪x, H_μ x⟫ ≤ ‖x‖^2`, `‖H_μ‖_op ≤ 1`, and `trace H_μ ≥ n - p`. -/
theorem smoothedAuxProjection_bounds {n p : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {c : ℝ} (hc : 0 < c) (G : Matrix (Fin n) (Fin p) ℝ) :
    let Dsqrt := Matrix.diagonal (fun i ↦ Real.sqrt (d i))
    let A := smoothedInvHessian G d c
    let H := (1 : Matrix (Fin n) (Fin n) ℝ) - Dsqrt * G * A * Gᵀ * Dsqrt
    H.IsHermitian ∧ H.PosSemidef ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        0 ≤ ⟪x, H.toEuclideanLin x⟫_ℝ ∧ ⟪x, H.toEuclideanLin x⟫_ℝ ≤ ‖x‖ ^ 2) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H‖ ≤ 1 ∧
      (n : ℝ) - (p : ℝ) ≤ H.trace := by
  intro Dsqrt A H
  let B : Matrix (Fin n) (Fin p) ℝ := Dsqrt * G
  have hBTB : Bᵀ * B = Gᵀ * Matrix.diagonal d * G := by
    have hd_sq : Dsqrtᵀ * Dsqrt = Matrix.diagonal d := by
      ext i j; by_cases hij : i = j <;> simp [Dsqrt, hij, Real.mul_self_sqrt (hd _)]
    calc Bᵀ * B = Gᵀ * (Dsqrtᵀ * Dsqrt) * G := by simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Gᵀ * Matrix.diagonal d * G := by rw [hd_sq]
  have hH_eq : H = 1 - B * A * Bᵀ := by
    have hDs : Dsqrtᵀ = Dsqrt := Matrix.diagonal_transpose _
    calc H = 1 - (Dsqrt * G) * A * (Gᵀ * Dsqrtᵀ) := by rw [hDs]; simp [H, Matrix.mul_assoc]
      _ = 1 - B * A * Bᵀ := by simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
  have hM := posDef_gram_add_smul hd hc G
  set M := Gᵀ * Matrix.diagonal d * G + c • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hA_sym : Aᵀ = A := by
    have hMsym : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.eq
    dsimp [A]
    rw [smoothedInvHessian_def, Matrix.transpose_nonsing_inv, hMsym]
  have hBAB_sym : (B * A * Bᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, hA_sym, Matrix.mul_assoc]
  have hHsym : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hH_eq]
    simp [Matrix.transpose_sub, Matrix.transpose_mul, hA_sym, Matrix.mul_assoc]
  have hquad_BAB : ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪x, (B * A * Bᵀ).toEuclideanLin x⟫_ℝ ∧
        ⟪x, (B * A * Bᵀ).toEuclideanLin x⟫_ℝ ≤ ‖x‖ ^ 2 := by
    intro x
    set w : EuclideanSpace ℝ (Fin p) := A.toEuclideanLin (Bᵀ.toEuclideanLin x)
    have hMw : M.toEuclideanLin w = Bᵀ.toEuclideanLin x := by
      rw [← Matrix.toEuclideanCLM_apply]
      exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
        hM.2.1.det_pos.ne' (Bᵀ.toEuclideanLin x)
    have hval : ⟪x, (B * A * Bᵀ).toEuclideanLin x⟫_ℝ = ⟪w, M.toEuclideanLin w⟫_ℝ := by
      have hlin : (B * A * Bᵀ).toEuclideanLin x = B.toEuclideanLin w := by
        ext i; simp [w, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hlin, inner_toEuclideanLin_transpose, hMw, real_inner_comm]
    have hge0 : 0 ≤ ⟪w, M.toEuclideanLin w⟫_ℝ :=
      (mul_nonneg hc.le (sq_nonneg ‖w‖)).trans (hM.2.2.2.1 w)
    have hMw_decomp : ⟪w, M.toEuclideanLin w⟫_ℝ =
        ‖B.toEuclideanLin w‖ ^ 2 + c * ‖w‖ ^ 2 := by
      have hlinM : M.toEuclideanLin w = (Bᵀ * B).toEuclideanLin w + c • w := by
        rw [hBTB]; ext j; simp [M, Matrix.toLpLin_apply]
      have hBB : ⟪w, (Bᵀ * B).toEuclideanLin w⟫_ℝ = ‖B.toEuclideanLin w‖ ^ 2 := by
        have hl : (Bᵀ * B).toEuclideanLin w = Bᵀ.toEuclideanLin (B.toEuclideanLin w) := by
          ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hl, real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_self_eq_norm_sq]
      rw [hlinM, inner_add_right, hBB, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcs : ⟪w, M.toEuclideanLin w⟫_ℝ ≤ ‖B.toEuclideanLin w‖ * ‖x‖ := by
      calc ⟪w, M.toEuclideanLin w⟫_ℝ = ⟪w, Bᵀ.toEuclideanLin x⟫_ℝ := by rw [hMw]
        _ = ⟪B.toEuclideanLin w, x⟫_ℝ := by
            rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm]
        _ ≤ ‖B.toEuclideanLin w‖ * ‖x‖ := real_inner_le_norm _ _
    have hle_norm : ⟪w, M.toEuclideanLin w⟫_ℝ ≤ ‖x‖ ^ 2 := by
      have hc0 : 0 ≤ c * ‖w‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
      have hnorm_le : ‖B.toEuclideanLin w‖ ≤ ‖x‖ := by
        by_cases hb0 : ‖B.toEuclideanLin w‖ = 0
        · rw [hb0]; exact norm_nonneg x
        · exact le_of_mul_le_mul_left (by linarith [sq ‖B.toEuclideanLin w‖])
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0))
      exact hcs.trans ((mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg x)).trans_eq (sq ‖x‖).symm)
    rw [hval]
    exact ⟨hge0, hle_norm⟩
  have hquad_H : ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪x, H.toEuclideanLin x⟫_ℝ ∧ ⟪x, H.toEuclideanLin x⟫_ℝ ≤ ‖x‖ ^ 2 := by
    intro x
    have hlin : H.toEuclideanLin x = x - (B * A * Bᵀ).toEuclideanLin x := by
      rw [hH_eq]; ext i; simp [Matrix.toLpLin_apply]
    rw [hlin, inner_sub_right, real_inner_self_eq_norm_sq]
    obtain ⟨h1, h2⟩ := hquad_BAB x
    exact ⟨by linarith, by linarith⟩
  obtain ⟨hHpsd, _, hopH⟩ := psd_and_opNorm_of_quad_bounds hHsym hquad_H
  obtain ⟨_, _, hop_BAB⟩ := psd_and_opNorm_of_quad_bounds hBAB_sym hquad_BAB
  have htr_BAB : (B * A * Bᵀ).trace ≤ (p : ℝ) := by
    open scoped Matrix.Norms.L2Operator in
    have hrank : (B * A * Bᵀ).rank ≤ p := by
      calc (B * A * Bᵀ).rank ≤ (B * A).rank := Matrix.rank_mul_le_left _ _
        _ ≤ A.rank := Matrix.rank_mul_le_right _ _
        _ ≤ Fintype.card (Fin p) := Matrix.rank_le_card_height A
        _ = p := Fintype.card_fin p
    have hop_l2 : ‖B * A * Bᵀ‖ ≤ 1 := by
      simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hop_BAB
    have htr_abs := Matrix.norm_trace_le_rank_mul_l2_opNorm (B * A * Bᵀ)
    rw [Real.norm_eq_abs] at htr_abs
    calc (B * A * Bᵀ).trace ≤ |(B * A * Bᵀ).trace| := le_abs_self _
      _ ≤ ((B * A * Bᵀ).rank : ℝ) * ‖B * A * Bᵀ‖ := htr_abs
      _ ≤ (p : ℝ) * 1 := mul_le_mul (Nat.cast_le.mpr hrank) hop_l2 (norm_nonneg _)
          (Nat.cast_nonneg p)
      _ = (p : ℝ) := mul_one _
  have htr_H : (n : ℝ) - (p : ℝ) ≤ H.trace := by
    rw [hH_eq, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    linarith
  exact ⟨hHsym, hHpsd, hquad_H, hopH, htr_H⟩

/-- Matrix bounds for `V_μ = smoothedJacobianMatrix G d c`: symmetric positive semidefinite,
`0 ≤ trace V_μ ≤ n`, and `‖V_μ‖_op ≤ 1` whenever `0 ≤ d i ≤ 1` and `0 < c`. -/
theorem smoothedJacobianMatrix_bounds {n p : ℕ} {d : Fin n → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) {c : ℝ} (hc : 0 < c)
    (G : Matrix (Fin n) (Fin p) ℝ) :
    let V := smoothedJacobianMatrix G d c
    V.IsHermitian ∧ V.PosSemidef ∧ 0 ≤ V.trace ∧ V.trace ≤ (n : ℝ) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) V‖ ≤ 1 := by
  intro V
  let Dsqrt := Matrix.diagonal (fun i ↦ Real.sqrt (d i))
  let H := (1 : Matrix (Fin n) (Fin n) ℝ) - Dsqrt * G * smoothedInvHessian G d c * Gᵀ * Dsqrt
  obtain ⟨hHsym, _, hquad_H, _, _⟩ := smoothedAuxProjection_bounds hd0 hc G
  have hDsqrt_sq : Dsqrt * Dsqrt = Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [Dsqrt, hij, Real.mul_self_sqrt (hd0 _)]
  have hV_eq : V = Dsqrt * H * Dsqrt := by
    dsimp [V, H]
    rw [smoothedJacobianMatrix_def, ← hDsqrt_sq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hDsqrt_sym : Dsqrtᵀ = Dsqrt := Matrix.diagonal_transpose _
  have hVsym : V.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hV_eq]
    have hHt : Hᵀ = H := by
      have hh := hHsym.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    simp [Matrix.transpose_mul, hDsqrt_sym, hHt, Matrix.mul_assoc]
  have hquad_V : ∀ x : EuclideanSpace ℝ (Fin n),
      0 ≤ ⟪x, V.toEuclideanLin x⟫_ℝ ∧ ⟪x, V.toEuclideanLin x⟫_ℝ ≤ ‖x‖ ^ 2 := by
    intro x
    have hlin : V.toEuclideanLin x =
        Dsqrt.toEuclideanLin (H.toEuclideanLin (Dsqrt.toEuclideanLin x)) := by
      rw [hV_eq]; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hlin, inner_toEuclideanLin_transpose, hDsqrt_sym]
    obtain ⟨hq0, hq1⟩ := hquad_H (Dsqrt.toEuclideanLin x)
    have hnorm_D : ‖Dsqrt.toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine sum_le_sum fun i _ ↦ ?_
      simp only [Dsqrt, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs,
        mul_pow, Real.sq_sqrt (hd0 i)]
      exact mul_le_of_le_one_left (sq_nonneg (x i)) (hd1 i)
    exact ⟨hq0, hq1.trans hnorm_D⟩
  obtain ⟨hVpsd, hVii, hopV⟩ := psd_and_opNorm_of_quad_bounds hVsym hquad_V
  have htr0 : 0 ≤ V.trace := sum_nonneg fun i _ ↦ (hVii i).1
  have htrn : V.trace ≤ (n : ℝ) :=
    (sum_le_sum (s := Finset.univ) fun i _ ↦ (hVii i).2).trans_eq (by simp)
  exact ⟨hVsym, hVpsd, htr0, htrn, hopV⟩

/-- Deterministic trace lower bound in `lm:lb_trace` (lines 1764–1790):
if `0 ≤ d i`, `0 < c`, `0 < M`, and `∀ i, (ψ (r i)) ^ 2 / M ^ 2 + d i ≥ η ^ 2`, then
`η ^ 2 * (n - p) - M ^ (-2 : ℤ) * ‖vecMap ψ r‖ ^ 2 ≤ (smoothedJacobianMatrix G d c).trace`. -/
theorem trace_smoothedJacobianMatrix_ge {n p : ℕ} {d : Fin n → ℝ} (hd0 : ∀ i, 0 ≤ d i)
    {c : ℝ} (hc : 0 < c) {M η : ℝ} (hM : 0 < M) {ψ : ℝ → ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hcurv : ∀ i : Fin n, (ψ (r i)) ^ 2 / M ^ 2 + d i ≥ η ^ 2)
    (G : Matrix (Fin n) (Fin p) ℝ) :
    η ^ 2 * ((n : ℝ) - (p : ℝ)) - M ^ (-2 : ℤ) * ‖vecMap ψ r‖ ^ 2 ≤
      (smoothedJacobianMatrix G d c).trace := by
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  let Dsqrt := Matrix.diagonal (fun i ↦ Real.sqrt (d i))
  let H := (1 : Matrix (Fin n) (Fin n) ℝ) - Dsqrt * G * smoothedInvHessian G d c * Gᵀ * Dsqrt
  obtain ⟨hHsym, _, hquad_H, _, htr_H⟩ := smoothedAuxProjection_bounds hd0 hc G
  obtain ⟨_, hHii, _⟩ := psd_and_opNorm_of_quad_bounds hHsym hquad_H
  have hDsqrt_sq : Dsqrt * Dsqrt = Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [Dsqrt, hij, Real.mul_self_sqrt (hd0 _)]
  have hV_eq : smoothedJacobianMatrix G d c = Dsqrt * H * Dsqrt := by
    dsimp [H]
    rw [smoothedJacobianMatrix_def, ← hDsqrt_sq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have htr_V : (smoothedJacobianMatrix G d c).trace = ∑ i : Fin n, d i * H i i := by
    rw [hV_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hDsqrt_sq]
    simp [Matrix.trace, Matrix.diagonal_mul]
  have hsum_ge : ∑ i : Fin n, (η ^ 2 - (ψ (r i)) ^ 2 / M ^ 2) * H i i ≤
      ∑ i : Fin n, d i * H i i :=
    sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by linarith [hcurv i]) (hHii i).1
  have hsplit : ∑ i : Fin n, (η ^ 2 - (ψ (r i)) ^ 2 / M ^ 2) * H i i =
      η ^ 2 * H.trace - ∑ i : Fin n, ((ψ (r i)) ^ 2 / M ^ 2) * H i i := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, Matrix.trace, Matrix.diag_apply]
  have hpsi_le : ∑ i : Fin n, ((ψ (r i)) ^ 2 / M ^ 2) * H i i ≤
      M ^ (-2 : ℤ) * ‖vecMap ψ r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have h1 : ((ψ (r i)) ^ 2 / M ^ 2) * H i i ≤ ((ψ (r i)) ^ 2 / M ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (hHii i).2 (div_nonneg (sq_nonneg _) hM2_pos.le)
    have h2 : ((ψ (r i)) ^ 2 / M ^ 2) * 1 = M ^ (-2 : ℤ) * ‖vecMap ψ r i‖ ^ 2 := by
      rw [mul_one, zpow_neg, zpow_two, vecMap_apply, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
      ring
    exact h1.trans_eq h2
  have hηH : η ^ 2 * ((n : ℝ) - (p : ℝ)) ≤ η ^ 2 * H.trace :=
    mul_le_mul_of_nonneg_left htr_H (sq_nonneg η)
  rw [htr_V]
  linarith

end MatrixAndTraceBounds

/-! ### 5. Bellec–Shen (2022) Theorem 1 (`th:diff_smoothed`) -/

section BellecShenDifferentiability

private lemma frobenius_opNorm_le {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    open scoped Matrix.Norms.Frobenius in
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, EuclideanSpace.norm_sq_eq, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, toEuclideanLin_coord]
  simpa [Real.norm_eq_abs, sq_abs, sq] using
    sum_mul_sq_le_sq_mul_sq univ (fun j : Fin k ↦ A i j) (fun j : Fin k ↦ x j)

private lemma frobenius_transpose_norm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖Aᵀ‖ = ‖A‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  rfl

private lemma norm_vecMap_le_sqrt_mul {n : ℕ} {ψ : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |ψ x| ≤ M) (r : EuclideanSpace ℝ (Fin n)) :
    ‖vecMap ψ r‖ ≤ Real.sqrt (n : ℝ) * M := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hle : ∑ i : Fin n, ‖vecMap ψ r i‖ ^ 2 ≤ ∑ _ : Fin n, M ^ 2 :=
    sum_le_sum fun i _ ↦ by
      rw [vecMap_apply, Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [hM (r i), abs_nonneg (ψ (r i))]) (hM (r i))
  exact hle.trans_eq (by simp)

/-- Bound on the Euclidean norm of `ridgeMEstimator ρ μ G ε` under a uniform score bound
`∀ x, |deriv ρ x| ≤ M` (`0 < n`, `0 < μ`). -/
theorem norm_ridgeMEstimator_le_of_bounded_deriv {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ M : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hM : ∀ x, |deriv ρ x| ≤ M)
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)) :
    open scoped Matrix.Norms.Frobenius in
    ‖ridgeMEstimator ρ μ G ε‖ ≤ (Real.sqrt (n : ℝ) * M / ((n : ℝ) * μ)) * ‖G‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hM0 : 0 ≤ M := (abs_nonneg (deriv ρ 0)).trans (hM 0)
  have hnμ : 0 < (n : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hn) hμ
  set h_μ := ridgeMEstimator ρ μ G ε
  have hkkt := kkt_ridgeMEstimatorObj hn hdiff (isMinOn_ridgeMEstimator hμ hconv hdiff G ε)
  set ψ_μ := vecMap (deriv ρ) (ε - G.toEuclideanLin h_μ)
  have hnorm_eq : ((n : ℝ) * μ) * ‖h_μ‖ = ‖Gᵀ.toEuclideanLin ψ_μ‖ := by
    calc ((n : ℝ) * μ) * ‖h_μ‖ = ‖((n : ℝ) * μ) • h_μ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnμ]
      _ = ‖Gᵀ.toEuclideanLin ψ_μ‖ := by rw [hkkt]
  rw [div_mul_eq_mul_div, le_div_iff₀ hnμ, mul_comm _ ((n : ℝ) * μ), hnorm_eq]
  calc ‖Gᵀ.toEuclideanLin ψ_μ‖ ≤ ‖Gᵀ‖ * ‖ψ_μ‖ := frobenius_opNorm_le _ _
    _ = ‖G‖ * ‖ψ_μ‖ := by rw [frobenius_transpose_norm]
    _ ≤ ‖G‖ * (Real.sqrt (n : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (norm_vecMap_le_sqrt_mul hM0 hM _) (norm_nonneg G)
    _ = Real.sqrt (n : ℝ) * M * ‖G‖ := by ring

/-- `(ε, G) ↦ ridgeMEstimator ρ μ G ε` is locally Lipschitz on
`EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ` when `0 < n`, `0 < μ`, and `deriv ρ` is
bounded and `1`-Lipschitz. -/
theorem locallyLipschitz_ridgeMEstimator {n p : ℕ} (hn : 0 < n) {ρ : ℝ → ℝ} {μ M : ℝ}
    (hμ : 0 < μ) (hconv : ConvexOn ℝ Set.univ ρ) (hdiff : Differentiable ℝ ρ)
    (hlip : LipschitzWith 1 (deriv ρ)) (hM : ∀ x, |deriv ρ x| ≤ M) :
    open scoped Matrix.Norms.Frobenius in
    LocallyLipschitz (fun z : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin p) ℝ ↦
      ridgeMEstimator ρ μ z.2 z.1) := by
  open scoped Matrix.Norms.Frobenius in
  have hM0 : 0 ≤ M := (abs_nonneg (deriv ρ 0)).trans (hM 0)
  have hnμ : 0 < (n : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hn) hμ
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let C_h : ℝ := (Real.sqrt (n : ℝ) * M / ((n : ℝ) * μ)) * R
  let C_ψ : ℝ := Real.sqrt (n : ℝ) * M
  let K_ε : ℝ := ((n : ℝ) * μ)⁻¹ * R
  let K_G : ℝ := ((n : ℝ) * μ)⁻¹ * (R * C_h + C_ψ)
  let K_real : ℝ := K_ε + K_G
  have hK0 : 0 ≤ K_real := by positivity
  refine ⟨Real.toNNReal K_real, ball z₀ 1, ball_mem_nhds z₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le]
  rintro ⟨ε₁, G₁⟩ hz₁ ⟨ε₂, G₂⟩ hz₂
  have hG₁R : ‖G₁‖ ≤ R := by
    have hd : ‖(ε₁, G₁) - z₀‖ < 1 := by simpa [dist_eq_norm] using hz₁
    exact (norm_snd_le (ε₁, G₁)).trans (by linarith [norm_sub_norm_le (ε₁, G₁) z₀])
  have hG₂R : ‖G₂‖ ≤ R := by
    have hd : ‖(ε₂, G₂) - z₀‖ < 1 := by simpa [dist_eq_norm] using hz₂
    exact (norm_snd_le (ε₂, G₂)).trans (by linarith [norm_sub_norm_le (ε₂, G₂) z₀])
  have hstep_ε : ‖ridgeMEstimator ρ μ G₁ ε₁ - ridgeMEstimator ρ μ G₁ ε₂‖ ≤
      K_ε * ‖ε₁ - ε₂‖ := by
    set h₁ := ridgeMEstimator ρ μ G₁ ε₁
    set h_mid := ridgeMEstimator ρ μ G₁ ε₂
    have hk₁ := kkt_ridgeMEstimatorObj hn hdiff (isMinOn_ridgeMEstimator hμ hconv hdiff G₁ ε₁)
    have hk_mid := kkt_ridgeMEstimatorObj hn hdiff (isMinOn_ridgeMEstimator hμ hconv hdiff G₁ ε₂)
    have hsub : ((n : ℝ) * μ) • (h₁ - h_mid) =
        G₁ᵀ.toEuclideanLin (vecMap (deriv ρ) (ε₁ - G₁.toEuclideanLin h₁) -
          vecMap (deriv ρ) (ε₂ - G₁.toEuclideanLin h_mid)) := by
      rw [smul_sub, ← hk₁, ← hk_mid, ← map_sub]
    have hnorm_eq : ((n : ℝ) * μ) * ‖h₁ - h_mid‖ =
        ‖G₁ᵀ.toEuclideanLin (vecMap (deriv ρ) (ε₁ - G₁.toEuclideanLin h₁) -
          vecMap (deriv ρ) (ε₂ - G₁.toEuclideanLin h_mid))‖ := by
      calc ((n : ℝ) * μ) * ‖h₁ - h_mid‖ = ‖((n : ℝ) * μ) • (h₁ - h_mid)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnμ]
        _ = _ := by rw [hsub]
    have hψ_le := (lipschitzWith_iff_norm_sub_le.mp
      (lipschitzWith_vecMap_ridge hn hμ hconv hdiff hlip G₁)) ε₁ ε₂
    simp only [NNReal.coe_one, one_mul] at hψ_le
    have hop : ((n : ℝ) * μ) * ‖h₁ - h_mid‖ ≤ R * ‖ε₁ - ε₂‖ := by
      rw [hnorm_eq]
      exact (frobenius_opNorm_le _ _).trans (by
        rw [frobenius_transpose_norm]
        exact mul_le_mul hG₁R hψ_le (norm_nonneg _) hR)
    simpa [K_ε, mul_assoc] using (le_inv_mul_iff₀ hnμ).mpr hop
  have hstep_G : ‖ridgeMEstimator ρ μ G₁ ε₂ - ridgeMEstimator ρ μ G₂ ε₂‖ ≤
      K_G * ‖G₁ - G₂‖ := by
    set h₁ := ridgeMEstimator ρ μ G₁ ε₂
    set h₂ := ridgeMEstimator ρ μ G₂ ε₂
    set r₁ := ε₂ - G₁.toEuclideanLin h₁
    set r₂ := ε₂ - G₂.toEuclideanLin h₂
    set ψ₁ := vecMap (deriv ρ) r₁
    set ψ₂ := vecMap (deriv ρ) r₂
    have hk₁ : G₁ᵀ.toEuclideanLin ψ₁ = ((n : ℝ) * μ) • h₁ :=
      kkt_ridgeMEstimatorObj hn hdiff (isMinOn_ridgeMEstimator hμ hconv hdiff G₁ ε₂)
    have hk₂ : G₂ᵀ.toEuclideanLin ψ₂ = ((n : ℝ) * μ) • h₂ :=
      kkt_ridgeMEstimatorObj hn hdiff (isMinOn_ridgeMEstimator hμ hconv hdiff G₂ ε₂)
    have hr_diff : r₁ - r₂ = -(G₁ - G₂).toEuclideanLin h₂ - G₁.toEuclideanLin (h₁ - h₂) := by
      ext i; simp [r₁, r₂, Matrix.toLpLin_apply, Matrix.mulVec_sub]
    have hkkt_sub : ((n : ℝ) * μ) • (h₁ - h₂) =
        G₁ᵀ.toEuclideanLin (ψ₁ - ψ₂) + (G₁ - G₂)ᵀ.toEuclideanLin ψ₂ := by
      rw [smul_sub, ← hk₁, ← hk₂]
      ext j
      simp [Matrix.toLpLin_apply, Matrix.mulVec_sub, Matrix.transpose_sub]
    have hbh := norm_vecMap_sub_sq_le_inner_one
      (monotone_deriv_of_convexOn_differentiable hconv hdiff) hlip r₁ r₂
    rw [hr_diff, inner_sub_right] at hbh
    have h1 : ⟪ψ₁ - ψ₂, -(G₁ - G₂).toEuclideanLin h₂⟫_ℝ ≤
        ‖ψ₁ - ψ₂‖ * (‖G₁ - G₂‖ * ‖h₂‖) :=
      (real_inner_le_norm _ _).trans (by
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_left (frobenius_opNorm_le _ _) (norm_nonneg _))
    have h2 : ((n : ℝ) * μ) * ‖h₁ - h₂‖ ^ 2 =
        ⟪ψ₁ - ψ₂, G₁.toEuclideanLin (h₁ - h₂)⟫_ℝ +
          ⟪(G₁ - G₂)ᵀ.toEuclideanLin ψ₂, h₁ - h₂⟫_ℝ := by
      calc ((n : ℝ) * μ) * ‖h₁ - h₂‖ ^ 2 = ⟪((n : ℝ) * μ) • (h₁ - h₂), h₁ - h₂⟫_ℝ := by
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        _ = _ := by rw [hkkt_sub, inner_add_left, inner_toEuclideanLin_transpose]
    have h3 : ⟪(G₁ - G₂)ᵀ.toEuclideanLin ψ₂, h₁ - h₂⟫_ℝ ≤
        ‖G₁ - G₂‖ * ‖ψ₂‖ * ‖h₁ - h₂‖ := by
      calc ⟪(G₁ - G₂)ᵀ.toEuclideanLin ψ₂, h₁ - h₂⟫_ℝ
          ≤ ‖(G₁ - G₂)ᵀ.toEuclideanLin ψ₂‖ * ‖h₁ - h₂‖ := real_inner_le_norm _ _
        _ ≤ (‖(G₁ - G₂)ᵀ‖ * ‖ψ₂‖) * ‖h₁ - h₂‖ :=
            mul_le_mul_of_nonneg_right (frobenius_opNorm_le _ _) (norm_nonneg _)
        _ = ‖G₁ - G₂‖ * ‖ψ₂‖ * ‖h₁ - h₂‖ := by rw [frobenius_transpose_norm, mul_assoc]
    have hsum_ineq : ‖ψ₁ - ψ₂‖ ^ 2 + ((n : ℝ) * μ) * ‖h₁ - h₂‖ ^ 2 ≤
        ‖ψ₁ - ψ₂‖ * (‖G₁ - G₂‖ * ‖h₂‖) + ‖G₁ - G₂‖ * ‖ψ₂‖ * ‖h₁ - h₂‖ := by linarith
    have hψ₂_le : ‖ψ₂‖ ≤ C_ψ := norm_vecMap_le_sqrt_mul hM0 hM r₂
    have hh₂_le : ‖h₂‖ ≤ C_h :=
      (norm_ridgeMEstimator_le_of_bounded_deriv hn hμ hconv hdiff hM G₂ ε₂).trans
        (mul_le_mul_of_nonneg_left hG₂R (by positivity))
    rcases le_or_gt ‖ψ₁ - ψ₂‖ (‖G₁ - G₂‖ * ‖h₂‖) with hcase | hcase
    · have hψ_b : ‖ψ₁ - ψ₂‖ ≤ C_h * ‖G₁ - G₂‖ :=
        hcase.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hh₂_le (norm_nonneg _))
      have hnorm_sub : ((n : ℝ) * μ) * ‖h₁ - h₂‖ ≤ (R * C_h + C_ψ) * ‖G₁ - G₂‖ := by
        calc ((n : ℝ) * μ) * ‖h₁ - h₂‖
            = ‖((n : ℝ) * μ) • (h₁ - h₂)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hnμ]
          _ = ‖G₁ᵀ.toEuclideanLin (ψ₁ - ψ₂) + (G₁ - G₂)ᵀ.toEuclideanLin ψ₂‖ := by rw [hkkt_sub]
          _ ≤ ‖G₁ᵀ.toEuclideanLin (ψ₁ - ψ₂)‖ + ‖(G₁ - G₂)ᵀ.toEuclideanLin ψ₂‖ := norm_add_le _ _
          _ ≤ ‖G₁ᵀ‖ * ‖ψ₁ - ψ₂‖ + ‖(G₁ - G₂)ᵀ‖ * ‖ψ₂‖ :=
              add_le_add (frobenius_opNorm_le _ _) (frobenius_opNorm_le _ _)
          _ = ‖G₁‖ * ‖ψ₁ - ψ₂‖ + ‖G₁ - G₂‖ * ‖ψ₂‖ := by
              rw [frobenius_transpose_norm, frobenius_transpose_norm]
          _ ≤ R * (C_h * ‖G₁ - G₂‖) + ‖G₁ - G₂‖ * C_ψ :=
              add_le_add (mul_le_mul hG₁R hψ_b (norm_nonneg _) hR)
                (mul_le_mul_of_nonneg_left hψ₂_le (norm_nonneg _))
          _ = (R * C_h + C_ψ) * ‖G₁ - G₂‖ := by ring
      simpa [K_G, mul_assoc] using (le_inv_mul_iff₀ hnμ).mpr hnorm_sub
    · have hpos_ψ : 0 < ‖ψ₁ - ψ₂‖ * (‖ψ₁ - ψ₂‖ - ‖G₁ - G₂‖ * ‖h₂‖) :=
        mul_pos (lt_of_le_of_lt (by positivity) hcase) (sub_pos.mpr hcase)
      have hh_sq : ((n : ℝ) * μ) * ‖h₁ - h₂‖ ^ 2 ≤ ‖G₁ - G₂‖ * ‖ψ₂‖ * ‖h₁ - h₂‖ := by nlinarith
      have hnorm_sub : ((n : ℝ) * μ) * ‖h₁ - h₂‖ ≤ (R * C_h + C_ψ) * ‖G₁ - G₂‖ := by
        by_cases hh0 : ‖h₁ - h₂‖ = 0
        · rw [hh0, mul_zero]; positivity
        · have hhpos : 0 < ‖h₁ - h₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh0)
          have h1' : ((n : ℝ) * μ) * ‖h₁ - h₂‖ ≤ ‖G₁ - G₂‖ * ‖ψ₂‖ :=
            le_of_mul_le_mul_right (by linarith [sq ‖h₁ - h₂‖]) hhpos
          have hRC : 0 ≤ R * C_h * ‖G₁ - G₂‖ := by positivity
          have h2' : ‖G₁ - G₂‖ * ‖ψ₂‖ ≤ C_ψ * ‖G₁ - G₂‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hψ₂_le (norm_nonneg _)
          linarith
      simpa [K_G, mul_assoc] using (le_inv_mul_iff₀ hnμ).mpr hnorm_sub
  have hε_le : ‖ε₁ - ε₂‖ ≤ ‖(ε₁, G₁) - (ε₂, G₂)‖ := norm_fst_le ((ε₁, G₁) - (ε₂, G₂))
  have hG_le : ‖G₁ - G₂‖ ≤ ‖(ε₁, G₁) - (ε₂, G₂)‖ := norm_snd_le ((ε₁, G₁) - (ε₂, G₂))
  rw [Real.coe_toNNReal K_real hK0]
  calc ‖ridgeMEstimator ρ μ G₁ ε₁ - ridgeMEstimator ρ μ G₂ ε₂‖
      ≤ ‖ridgeMEstimator ρ μ G₁ ε₁ - ridgeMEstimator ρ μ G₁ ε₂‖ +
          ‖ridgeMEstimator ρ μ G₁ ε₂ - ridgeMEstimator ρ μ G₂ ε₂‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K_ε * ‖ε₁ - ε₂‖ + K_G * ‖G₁ - G₂‖ := add_le_add hstep_ε hstep_G
    _ ≤ K_ε * ‖(ε₁, G₁) - (ε₂, G₂)‖ + K_G * ‖(ε₁, G₁) - (ε₂, G₂)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hε_le (by positivity))
          (mul_le_mul_of_nonneg_left hG_le (by positivity))
    _ = K_real * ‖(ε₁, G₁) - (ε₂, G₂)‖ := by dsimp [K_real]; ring

end BellecShenDifferentiability

end ProbabilityTheory
