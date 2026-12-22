module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Jacobi Measures, Orthogonal Polynomial Submodules, and Paraboloid Lifts on the Unit Ball

This module constructs the classical Jacobi-type radial weight functions, probability
normalization constants, probability measures, and Fubini slice formulas on the $d$-dimensional
Euclidean unit ball $\mathbb{B}^d \subset \mathbb{R}^d$, together with the exact-degree orthogonal
polynomial submodules $\mathcal{V}_n(\mathbb{B}^d, \varpi_\mu)$, their orthogonal direct-sum
decomposition and dimension formula, automatic central parity, and the $(d + 1)$-variate
paraboloid homogenization lift under standard Lean axioms.

## Main declarations

* `UnitBallJacobi.ballJacobiWeight`, `UnitBallJacobi.ballJacobiNormConst`,
  `UnitBallJacobi.ballJacobiMeasure`, `UnitBallJacobi.integral_ballJacobiMeasure_eq_closedBall`,
  `UnitBallJacobi.isProbabilityMeasure_ballJacobiMeasure`,
  `UnitBallJacobi.ballCons`, `UnitBallJacobi.integral_ballJacobiMeasure_slice_lift`,
  `UnitBallJacobi.integral_ballJacobiMeasure_slice_marginal`.
* `UnitBallJacobi.polyLeSubmodule`, `UnitBallJacobi.toBallLp`,
  `UnitBallJacobi.integral_eval_sq_ballJacobiMeasure_eq_zero_iff`,
  `UnitBallJacobi.ballOrthogonalSubmodule`, `UnitBallJacobi.ballOrthogonalLpSubmodule`,
  `UnitBallJacobi.ballOrthogonalEquivLp`,
  `UnitBallJacobi.polyLeSubmodule_eq_biSup_ballOrthogonalSubmodule`,
  `UnitBallJacobi.finrank_ballOrthogonalSubmodule`.
* `UnitBallJacobi.aeval_neg_X_of_mem_ballOrthogonalSubmodule`,
  `UnitBallJacobi.eval_neg_of_mem_ballOrthogonalSubmodule`,
  `UnitBallJacobi.paraboloidBallLift`, `UnitBallJacobi.eval_paraboloidBallLift`,
  `UnitBallJacobi.sliceMarginalPoly`, `UnitBallJacobi.eval_sliceMarginalPoly`.

## References

* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

namespace UnitBallJacobi

/-! ### Section 1: Unit ball weight, normalization constant, probability measure, and slices -/

section WeightAndMeasure

/-- Classical Jacobi-type radial weight `(1 - ‖x‖^2)^(μ - 1/2)` on `EuclideanSpace ℝ (Fin d)`. -/
def ballJacobiWeight (d : ℕ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ 2) ^ (μ - 1 / 2)

/-- Unapplied definitional unfolding of `ballJacobiWeight`. -/
theorem ballJacobiWeight_def (d : ℕ) (μ : ℝ) :
    ballJacobiWeight d μ = fun x ↦ (1 - ‖x‖ ^ 2) ^ (μ - 1 / 2) := by rfl

@[simp, grind =] theorem ballJacobiWeight_apply (d : ℕ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballJacobiWeight d μ x = (1 - ‖x‖ ^ 2) ^ (μ - 1 / 2) := by rfl

/-- At the origin `x = 0`, `ballJacobiWeight d μ 0 = 1`. -/
theorem ballJacobiWeight_zero (d : ℕ) (μ : ℝ) : ballJacobiWeight d μ 0 = 1 := by
  simp [ballJacobiWeight_apply]

/-- Central symmetry `ballJacobiWeight d μ (-x) = ballJacobiWeight d μ x`. -/
theorem ballJacobiWeight_neg (d : ℕ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballJacobiWeight d μ (-x) = ballJacobiWeight d μ x := by simp [ballJacobiWeight_apply]

/-- Orthogonal invariance of `ballJacobiWeight` under any linear isometry equivalence. -/
theorem ballJacobiWeight_map_linearIsometryEquiv {d : ℕ} (μ : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ballJacobiWeight d μ (U x) = ballJacobiWeight d μ x := by
  simp [ballJacobiWeight_apply]

/-- Strict positivity of `ballJacobiWeight d μ` on the open unit ball `Metric.ball 0 1`. -/
theorem ballJacobiWeight_pos {d : ℕ} {μ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) : 0 < ballJacobiWeight d μ x := by
  rw [mem_ball_zero_iff] at hx; exact Real.rpow_pos_of_pos (by nlinarith [norm_nonneg x]) _

/-- Nonnegativity of `ballJacobiWeight d μ` on the closed unit ball `Metric.closedBall 0 1`. -/
theorem ballJacobiWeight_nonneg {d : ℕ} {μ : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : 0 ≤ ballJacobiWeight d μ x := by
  rw [mem_closedBall_zero_iff] at hx; exact Real.rpow_nonneg (by nlinarith [norm_nonneg x]) _

/-- Probability normalization constant `Γ(μ + (d + 1)/2) / (π^(d/2) * Γ(μ + 1/2))`. -/
def ballJacobiNormConst (d : ℕ) (μ : ℝ) : ℝ :=
  Real.Gamma (μ + ((d : ℝ) + 1) / 2) / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (μ + 1 / 2))

/-- Definitional unfolding of `ballJacobiNormConst`. -/
theorem ballJacobiNormConst_def (d : ℕ) (μ : ℝ) :
    ballJacobiNormConst d μ = Real.Gamma (μ + ((d : ℝ) + 1) / 2) /
      (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (μ + 1 / 2)) := by rfl

/-- Strict positivity of `ballJacobiNormConst d μ` for `-1 / 2 < μ`. -/
theorem ballJacobiNormConst_pos {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) :
    0 < ballJacobiNormConst d μ := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith)))

/-- Nonvanishing of `ballJacobiNormConst d μ` for `-1 / 2 < μ`. -/
theorem ballJacobiNormConst_ne_zero {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) :
    ballJacobiNormConst d μ ≠ 0 := (ballJacobiNormConst_pos hμ).ne'

/-- In dimension `d = 1`, `ballJacobiNormConst 1 μ = Polynomial.gegenbauerWeightConst μ`. -/
theorem ballJacobiNormConst_one (μ : ℝ) :
    ballJacobiNormConst 1 μ = Polynomial.gegenbauerWeightConst μ := by
  rw [ballJacobiNormConst_def, Polynomial.gegenbauerWeightConst_def]
  norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]

/-- Dimension-stepping identity relating `ballJacobiNormConst d μ` and
`ballJacobiNormConst (d + 1) (μ - 1 / 2)`. -/
theorem ballJacobiNormConst_mul_gegenbauerWeightConst (d : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ) :
    ballJacobiNormConst d μ * Polynomial.gegenbauerWeightConst (μ - 1 / 2) =
      ballJacobiNormConst (d + 1) (μ - 1 / 2) := by
  rw [ballJacobiNormConst_def, Polynomial.gegenbauerWeightConst_def, ballJacobiNormConst_def]
  push_cast
  rw [show μ - 1 / 2 + 1 = μ + 1 / 2 by ring, show μ - 1 / 2 + (1 : ℝ) / 2 = μ by ring,
    show μ - 1 / 2 + ((d : ℝ) + 1 + 1) / 2 = μ + ((d : ℝ) + 1) / 2 by ring,
    show ((d : ℝ) + 1) / 2 = (d : ℝ) / 2 + 1 / 2 by ring,
    Real.rpow_add Real.pi_pos, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hG : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [div_mul_div_comm, show Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (μ + 1 / 2) *
        (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma μ) =
      (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma μ) *
        Real.Gamma (μ + 1 / 2) by ring,
    mul_div_mul_right _ _ hG]

/-- Marginal-slice ratio `ballJacobiNormConst (d + 1) ν` in terms of `ballJacobiNormConst d ν`. -/
theorem ballJacobiNormConst_succ_eq_mul (d : ℕ) {ν : ℝ} (hν : -1 / 2 < ν) : ballJacobiNormConst (d
    + 1) ν = ballJacobiNormConst d ν * Polynomial.gegenbauerWeightConst (ν + (d : ℝ) / 2) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [ballJacobiNormConst_def, ballJacobiNormConst_def, Polynomial.gegenbauerWeightConst_def]
  rw [show ν + (((d + 1 : ℕ) : ℝ) + 1) / 2 = ν + (d : ℝ) / 2 + 1 by push_cast; ring,
    show ν + (d : ℝ) / 2 + 1 / 2 = ν + ((d : ℝ) + 1) / 2 by ring,
    show (((d + 1 : ℕ) : ℝ)) / 2 = (d : ℝ) / 2 + 1 / 2 by push_cast; ring,
    Real.rpow_add Real.pi_pos, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hG2 : Real.Gamma (ν + ((d : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [div_mul_div_comm,
    show Real.Gamma (ν + ((d : ℝ) + 1) / 2) * Real.Gamma (ν + (d : ℝ) / 2 + 1) =
      Real.Gamma (ν + (d : ℝ) / 2 + 1) * Real.Gamma (ν + ((d : ℝ) + 1) / 2) by ring,
    show Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (ν + 1 / 2) *
        (Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (ν + ((d : ℝ) + 1) / 2)) =
      (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((1 : ℝ) / 2) * Real.Gamma (ν + 1 / 2)) *
        Real.Gamma (ν + ((d : ℝ) + 1) / 2) by ring,
    mul_div_mul_right _ _ hG2]

/-- Probability-normalized Jacobi measure on the open unit ball in `EuclideanSpace ℝ (Fin d)`. -/
def ballJacobiMeasure (d : ℕ) (μ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).withDensity
    (fun x ↦ ENNReal.ofReal (ballJacobiNormConst d μ * ballJacobiWeight d μ x))

/-- Definitional unfolding of `ballJacobiMeasure`. -/
theorem ballJacobiMeasure_def (d : ℕ) (μ : ℝ) : ballJacobiMeasure d μ =
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (ballJacobiNormConst d μ * ballJacobiWeight d μ x)) := by rfl

private lemma measurable_ballJacobiWeight (d : ℕ) (μ : ℝ) :
    Measurable (ballJacobiWeight d μ) := by
  rw [ballJacobiWeight_def]
  exact ((continuous_const.sub (continuous_norm.pow 2)).measurable).pow_const _

/-- Integral with respect to `ballJacobiMeasure d μ` written over `Metric.ball 0 1`. -/
theorem integral_ballJacobiMeasure {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (f : EuclideanSpace ℝ (Fin d)
    → ℝ) : ∫ x, f x ∂(ballJacobiMeasure d μ) = ballJacobiNormConst d μ * ∫ x in Metric.ball (0 :
    EuclideanSpace ℝ (Fin d)) 1, f x * ballJacobiWeight d μ x := by
  rw [ballJacobiMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (((measurable_ballJacobiWeight d μ).const_mul _).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (ballJacobiNormConst_pos hμ).le
    (ballJacobiWeight_pos hx).le), smul_eq_mul]; ring

private lemma restrict_ball_eq_restrict_closedBall {d : ℕ} (hd : 1 ≤ d) : (volume : Measure
    (EuclideanSpace ℝ (Fin d))).restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = (volume
    : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin
    d)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h; simp at this⟩
  refine Measure.restrict_congr_set ?_; rw [← Metric.ball_union_sphere]
  have h0 : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 : Set _) =ᵐ[volume] (∅ : Set _) :=
    ae_eq_empty.mpr (Measure.addHaar_sphere volume 0 1)
  exact ((Filter.EventuallyEqSet.union Filter.EventuallyEqSet.rfl h0).trans (by simp)).symm

/-- Integral with respect to `ballJacobiMeasure d μ` equals the weighted Lebesgue integral over
`Metric.closedBall 0 1` for `1 ≤ d`. -/
theorem integral_ballJacobiMeasure_eq_closedBall {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : -1 / 2 < μ) (f
    : EuclideanSpace ℝ (Fin d) → ℝ) : ∫ x, f x ∂(ballJacobiMeasure d μ) = ballJacobiNormConst d μ
    * ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f x * ballJacobiWeight d μ x :=
    by
  rw [integral_ballJacobiMeasure hμ, restrict_ball_eq_restrict_closedBall hd]

/-- Orthogonal invariance of `ballJacobiMeasure d μ` under any `LinearIsometryEquiv`. -/
theorem measurePreserving_linearIsometryEquiv_ballJacobiMeasure {d : ℕ} (μ : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving U (ballJacobiMeasure d μ) (ballJacobiMeasure d μ) := by
  refine ⟨U.continuous.measurable, ?_⟩; ext s hs
  rw [Measure.map_apply U.continuous.measurable hs, ballJacobiMeasure_def,
    withDensity_apply _ (U.continuous.measurable hs), withDensity_apply _ hs,
    Measure.restrict_restrict (U.continuous.measurable hs), Measure.restrict_restrict hs]
  have hsub : (U ⁻¹' s) ∩ Metric.ball 0 1 = U ⁻¹' (s ∩ Metric.ball 0 1) := by
    rw [preimage_inter, show U ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 by ext x; simp]
  have hmeas_inter : MeasurableSet (s ∩ Metric.ball 0 1) := hs.inter measurableSet_ball
  rw [hsub, ← lintegral_indicator (U.continuous.measurable hmeas_inter),
    ← lintegral_indicator hmeas_inter]; symm
  rw [← U.measurePreserving.lintegral_comp_emb
    U.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : U x ∈ s ∩ Metric.ball 0 1
  · have hx' : x ∈ U ⁻¹' (s ∩ Metric.ball 0 1) := hx
    rw [indicator_of_mem hx, indicator_of_mem hx', ballJacobiWeight_map_linearIsometryEquiv]
  · have hx' : x ∉ U ⁻¹' (s ∩ Metric.ball 0 1) := hx
    rw [indicator_of_notMem hx, indicator_of_notMem hx']

private def consLinearIsometryEquiv (d : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.ofLp.1 p.ofLp.2.ofLp)
  map_add' p q := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c p := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  invFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (Fin.tail x.ofLp))
  left_inv p := by apply WithLp.ofLp_injective 2; ext <;> simp [Fin.tail]
  right_inv x := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.tail]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_succ, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp

/-- Isometric coordinate concatenation `(t, u) ↦ (t, u_0, …, u_{d-1})` into
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def ballCons (d : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  consLinearIsometryEquiv d (WithLp.toLp 2 p)

/-- Definitional unfolding of `ballCons` on coordinates. -/
theorem ballCons_def (d : ℕ) (t : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ballCons d (t, u) = WithLp.toLp 2 (Fin.cons t u.ofLp) := by rfl

@[simp, grind =] theorem ballCons_zero (d : ℕ) (t : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ballCons d (t, u) 0 = t := by rfl

@[simp, grind =] theorem ballCons_succ (d : ℕ) (t : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : ballCons d (t, u) j.succ = u j := by rfl

theorem norm_sq_ballCons (d : ℕ) (t : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ‖ballCons d (t, u)‖ ^ 2 = t ^ 2 + ‖u‖ ^ 2 := by
  dsimp [ballCons]; rw [(consLinearIsometryEquiv d).norm_map, WithLp.prod_norm_sq_eq_of_L2]; simp

theorem inner_ballCons (d : ℕ) (t s : ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪ballCons d (t, u), ballCons d (s, v)⟫ = t * s + ⟪u, v⟫ := by
  dsimp [ballCons]; rw [(consLinearIsometryEquiv d).inner_map_map]; simp [mul_comm t s]

@[simp] theorem ballCons_one_zero (d : ℕ) : ballCons d (1, 0) = EuclideanSpace.single 0 1 := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [ballCons_zero, ballCons_succ]

private lemma measurePreserving_ballCons (d : ℕ) :
    MeasurePreserving (ballCons d) (volume.prod volume) volume :=
  (consLinearIsometryEquiv d).measurePreserving.comp
    (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin d)))

private lemma ballCons_mem_ball_iff (d : ℕ) (t : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ballCons d
    (t, u) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↔ t ^ 2 + ‖u‖ ^ 2 < 1 := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_ballCons]

private lemma measurableEmbedding_ballCons (d : ℕ) : MeasurableEmbedding (ballCons d) :=
  (consLinearIsometryEquiv d).toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin d))).measurableEmbedding

private lemma isProbabilityMeasure_volume_fin_zero :
    IsProbabilityMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) := by
  refine ⟨?_⟩
  rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq,
    Measure.map_apply (PiLp.volume_preserving_toLp (Fin 0)).measurable MeasurableSet.univ,
    preimage_univ, MeasureTheory.volume_pi, Measure.pi_univ]; simp

/-- Radial moment weight `r^m * (1 - r^2)^(μ - 1/2)` is integrable on `(0, 1)` (`-1 / 2 < μ`). -/
theorem integrableOn_Ioo_pow_mul_one_sub_sq_rpow (m : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ) :
    IntegrableOn (fun r : ℝ ↦ r ^ m * (1 - r ^ 2) ^ (μ - 1 / 2)) (Set.Ioo 0 1) volume := by
  have h1 := Polynomial.intervalIntegrable_jacobiWeight_mul
    (α := μ - 1 / 2) (β := μ - 1 / 2) (by linarith) (by linarith)
    (f := fun _ : ℝ ↦ (1 : ℝ)) continuousOn_const
  have h2 : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (μ - 1 / 2)) volume (-1) 1 :=
    h1.congr fun r hr ↦ by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
      rw [mul_one, ← Real.mul_rpow (by linarith [hr.2]) (by linarith [hr.1])]; congr 1; ring
  have hIoo : IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (μ - 1 / 2)) (Set.Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp h2).mono_set
      fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩
  exact Integrable.bdd_mul (c := 1) hIoo (continuous_pow m).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le m)]
      exact pow_le_one₀ hr.1.le hr.2.le))

/-- `ballJacobiWeight d μ` is Lebesgue-integrable on `Metric.ball 0 1` for `-1 / 2 < μ`. -/
theorem integrableOn_ballJacobiWeight (d : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ) : IntegrableOn
    (ballJacobiWeight d μ) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
  cases d with
  | zero =>
    have := isProbabilityMeasure_volume_fin_zero
    rw [show Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ by
        ext x; simp [Subsingleton.elim x 0],
      show ballJacobiWeight 0 μ = fun _ ↦ (1 : ℝ) by ext x; simp [Subsingleton.elim x 0]]
    exact integrableOn_const (measure_ne_top _ _)
  | succ d =>
    have : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) :=
      ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v 0) h; simp at this⟩
    rw [show ballJacobiWeight (d + 1) μ =
        fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (1 - ‖x - 0‖ ^ 2) ^ (μ - 1 / 2) by
        ext x; simp [ballJacobiWeight_apply],
      TauCeti.integrableOn_fun_norm_sub_addHaar (f := fun r : ℝ ↦ (1 - r ^ 2) ^ (μ - 1 / 2)),
      finrank_euclideanSpace_fin, Nat.add_sub_cancel]
    simpa only [smul_eq_mul] using integrableOn_Ioo_pow_mul_one_sub_sq_rpow d hμ

/-- Total integral of `ballJacobiWeight d μ` on `Metric.ball 0 1` for `-1 / 2 < μ`. -/
theorem setIntegral_ball_ballJacobiWeight (d : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ) : ∫ x in Metric.ball
    (0 : EuclideanSpace ℝ (Fin d)) 1, ballJacobiWeight d μ x = (ballJacobiNormConst d μ)⁻¹ := by
  classical
  induction d generalizing μ with
  | zero =>
    have := isProbabilityMeasure_volume_fin_zero
    have hc : ballJacobiNormConst 0 μ = 1 := by
      rw [ballJacobiNormConst_def, Nat.cast_zero, zero_add, zero_div, Real.rpow_zero, one_mul,
        div_self (Real.Gamma_pos_of_pos (by linarith)).ne']
    rw [show Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ by
        ext x; simp [Subsingleton.elim x 0],
      show ballJacobiWeight 0 μ = fun _ ↦ (1 : ℝ) by ext x; simp [Subsingleton.elim x 0],
      hc, inv_one]; simp [measureReal_def]
  | succ d ih =>
    have hval_d := ih (μ := μ + 1 / 2) (by linarith)
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).indicator
        (ballJacobiWeight (d + 1) μ)) ∘ ballCons d
    have hint_g : Integrable g (volume.prod volume) :=
      ((measurePreserving_ballCons d).integrable_comp_emb (measurableEmbedding_ballCons d)).mpr
        ((integrable_indicator_iff measurableSet_ball).mpr
          (integrableOn_ballJacobiWeight (d + 1) hμ))
    have hslice (u : EuclideanSpace ℝ (Fin d)) : ∫ z : ℝ, g (z, u) = if u ∈ Metric.ball (0 :
        EuclideanSpace ℝ (Fin d)) 1 then ballJacobiWeight d (μ + 1 / 2) u *
        (Polynomial.gegenbauerWeightConst μ)⁻¹ else 0 := by
      split_ifs with hu
      · rw [mem_ball_zero_iff] at hu
        have hu2 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
        set R := Real.sqrt (1 - ‖u‖ ^ 2)
        have hR : 0 < R := Real.sqrt_pos.mpr hu2
        have hRsq : R ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt hu2.le
        have hsupp : (fun z : ℝ ↦ g (z, u)) =
            (Set.Ioo (-R) R).indicator (fun z ↦ (R ^ 2 - z ^ 2) ^ (μ - 1 / 2)) := by
          ext z; dsimp only [g, Function.comp_apply]
          have hiff : ballCons d (z, u) ∈ Metric.ball 0 1 ↔ z ∈ Set.Ioo (-R) R := by
            rw [ballCons_mem_ball_iff, mem_Ioo, ← abs_lt,
              ← sq_lt_sq₀ (abs_nonneg z) hR.le, sq_abs, hRsq]
            constructor <;> intro h <;> linarith
          by_cases hz : z ∈ Set.Ioo (-R) R
          · rw [indicator_of_mem (hiff.mpr hz), indicator_of_mem hz, ballJacobiWeight_apply,
              norm_sq_ballCons]; congr 1; linarith
          · rw [indicator_of_notMem (mt hiff.mp hz), indicator_of_notMem hz]
        rw [hsupp, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
        have hsub := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
          (f := fun z : ℝ ↦ (R ^ 2 - z ^ 2) ^ (μ - 1 / 2)) hR.ne'
        simp only [mul_neg, mul_one, smul_eq_mul] at hsub
        have hcongr : ∫ r in (-1 : ℝ)..1, (R ^ 2 - (R * r) ^ 2) ^ (μ - 1 / 2) =
            (1 - ‖u‖ ^ 2) ^ (μ - 1 / 2) * ∫ r in (-1 : ℝ)..1, (1 - r ^ 2) ^ (μ - 1 / 2) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
          rw [show R ^ 2 - (R * r) ^ 2 = R ^ 2 * (1 - r ^ 2) by ring, hRsq,
            Real.mul_rpow hu2.le (by nlinarith [hr.1, hr.2])]
        have hcalc : ∫ z in (-R)..R, (R ^ 2 - z ^ 2) ^ (μ - 1 / 2) =
            R * ((1 - ‖u‖ ^ 2) ^ (μ - 1 / 2) * (Polynomial.gegenbauerWeightConst μ)⁻¹) := by
          rw [← Polynomial.intervalIntegral_one_sub_sq_rpow hμ, ← hcongr]
          have := congrArg (R * ·) hsub
          rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at this; exact this.symm
        rw [hcalc, show R = (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
          ← mul_assoc, ← Real.rpow_add hu2, ballJacobiWeight_apply]; congr 2; ring
      · have hzero : ∀ z : ℝ, g (z, u) = 0 := fun z ↦ by
          dsimp only [g, Function.comp_apply]; refine indicator_of_notMem (fun h ↦ ?_) _
          rw [ballCons_mem_ball_iff] at h; rw [mem_ball_zero_iff, not_lt] at hu
          have : 1 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
          nlinarith [sq_nonneg z]
        simp [hzero]
    rw [← integral_indicator measurableSet_ball,
      ← (measurePreserving_ballCons d).integral_comp (measurableEmbedding_ballCons d),
      show (fun x ↦ (Metric.ball 0 1).indicator (ballJacobiWeight (d + 1) μ) (ballCons d x)) = g
        from rfl, integral_prod_symm _ hint_g]
    simp_rw [hslice]
    have hite : (fun y : EuclideanSpace ℝ (Fin d) ↦ if y ∈ Metric.ball 0 1 then ballJacobiWeight d
        (μ + 1 / 2) y * (Polynomial.gegenbauerWeightConst μ)⁻¹ else 0) = (Metric.ball 0
        1).indicator (fun y ↦ ballJacobiWeight d (μ + 1 / 2) y * (Polynomial.gegenbauerWeightConst
        μ)⁻¹) := by
      ext y; by_cases hy : y ∈ Metric.ball 0 1 <;> simp [hy]
    have hstep := ballJacobiNormConst_mul_gegenbauerWeightConst d
      (by linarith : -1 / 2 < μ + 1 / 2)
    simp only [add_sub_cancel_right] at hstep
    rw [hite, integral_indicator measurableSet_ball, integral_mul_const, hval_d, ← mul_inv, hstep]

/-- `ballJacobiMeasure d μ` is a probability measure for `-1 / 2 < μ`. -/
theorem isProbabilityMeasure_ballJacobiMeasure (d : ℕ) {μ : ℝ} (hμ : -1 / 2 < μ) :
    IsProbabilityMeasure (ballJacobiMeasure d μ) := by
  refine ⟨?_⟩
  rw [ballJacobiMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_ballJacobiWeight d hμ).const_mul (ballJacobiNormConst d μ))
      (ae_restrict_iff' measurableSet_ball |>.mpr (ae_of_all _ fun x hx ↦
        mul_nonneg (ballJacobiNormConst_pos hμ).le (ballJacobiWeight_pos hx).le)),
    integral_const_mul, setIntegral_ball_ballJacobiWeight d hμ,
    mul_inv_cancel₀ (ballJacobiNormConst_ne_zero hμ), ENNReal.ofReal_one]

/-- Every function continuous on `Metric.closedBall 0 1` is integrable with respect to
`ballJacobiMeasure d μ` for `-1 / 2 < μ`. -/
theorem continuousOn_integrable_ballJacobiMeasure {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {f :
    EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (Metric.closedBall (0 : EuclideanSpace ℝ
    (Fin d)) 1)) : Integrable f (ballJacobiMeasure d μ) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn hf
  rw [ballJacobiMeasure_def, integrable_withDensity_iff
    (((measurable_ballJacobiWeight d μ).const_mul _).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (Integrable.bdd_mul (c := C)
    ((integrableOn_ballJacobiWeight d hμ).const_mul (ballJacobiNormConst d μ))
    ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x hx ↦
      hC x (ball_subset_closedBall hx)))).congr ?_
  refine (ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x hx ↦ ?_); dsimp only
  have hpos : 0 ≤ ballJacobiNormConst d μ * ballJacobiWeight d μ x :=
    mul_nonneg (ballJacobiNormConst_pos hμ).le (ballJacobiWeight_pos hx).le
  rw [ENNReal.toReal_ofReal hpos]

/-- Every continuous function on `EuclideanSpace ℝ (Fin d)` is integrable with respect to
`ballJacobiMeasure d μ` for `-1 / 2 < μ`. -/
theorem continuous_integrable_ballJacobiMeasure {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {f :
    EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) : Integrable f (ballJacobiMeasure d μ) :=
  continuousOn_integrable_ballJacobiMeasure hμ hf.continuousOn

private lemma integrableOn_ball_of_integrable_ballJacobiMeasure {d : ℕ} {ν : ℝ} (hν : -1 / 2 < ν)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Integrable F (ballJacobiMeasure d ν)) :
    IntegrableOn (fun x ↦ F x * ballJacobiWeight d ν x) (Metric.ball 0 1) volume := by
  rw [ballJacobiMeasure_def, integrable_withDensity_iff
    (((measurable_ballJacobiWeight d ν).const_mul _).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hF
  refine (hF.const_mul (ballJacobiNormConst d ν)⁻¹).congr
    ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x hx ↦ ?_)); dsimp only
  have hpos : 0 ≤ ballJacobiNormConst d ν * ballJacobiWeight d ν x :=
    mul_nonneg (ballJacobiNormConst_pos hν).le (ballJacobiWeight_pos hx).le
  rw [ENNReal.toReal_ofReal hpos]; field_simp [ballJacobiNormConst_ne_zero hν]

/-- Fubini lift slice formula expressing an integral over `ballJacobiMeasure (d + 1) (μ - 1 / 2)`
(`0 < μ`) as an integral over `ballJacobiMeasure d μ` and `r ∈ [-1, 1]`. -/
theorem integral_ballJacobiMeasure_slice_lift {d : ℕ} {μ : ℝ} (hμ : 0 < μ) {F : EuclideanSpace ℝ
    (Fin (d + 1)) → ℝ} (hF : Integrable F (ballJacobiMeasure (d + 1) (μ - 1 / 2))) : ∫ w, F w
    ∂(ballJacobiMeasure (d + 1) (μ - 1 / 2)) = Polynomial.gegenbauerWeightConst (μ - 1 / 2) * ∫ u,
    (∫ r in (-1 : ℝ)..1, F (ballCons d (Real.sqrt (1 - ‖u‖ ^ 2) * r, u)) * (1 - r ^ 2) ^ (μ - 1))
    ∂(ballJacobiMeasure d μ) := by
  classical
  have hν : -1 / 2 < μ - 1 / 2 := by linarith
  have hμ' : -1 / 2 < μ := by linarith
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).indicator
      (fun w ↦ F w * ballJacobiWeight (d + 1) (μ - 1 / 2) w)) ∘ ballCons d
  have hint_g : Integrable g (volume.prod volume) :=
    ((measurePreserving_ballCons d).integrable_comp_emb (measurableEmbedding_ballCons d)).mpr
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_ball_of_integrable_ballJacobiMeasure hν hF))
  have hslice (u : EuclideanSpace ℝ (Fin d)) : ∫ z : ℝ, g (z, u) = if u ∈ Metric.ball (0 :
      EuclideanSpace ℝ (Fin d)) 1 then (∫ r in (-1 : ℝ)..1, F (ballCons d (Real.sqrt (1 - ‖u‖ ^ 2)
      * r, u)) * (1 - r ^ 2) ^ (μ - 1)) * ballJacobiWeight d μ u else 0 := by
    split_ifs with hu
    · rw [mem_ball_zero_iff] at hu
      have hu2 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      set R := Real.sqrt (1 - ‖u‖ ^ 2)
      have hR : 0 < R := Real.sqrt_pos.mpr hu2
      have hRsq : R ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt hu2.le
      have hsupp : (fun z : ℝ ↦ g (z, u)) = (Set.Ioo (-R) R).indicator
          (fun z ↦ F (ballCons d (z, u)) * (R ^ 2 - z ^ 2) ^ (μ - 1)) := by
        ext z; dsimp only [g, Function.comp_apply]
        have hiff : ballCons d (z, u) ∈ Metric.ball 0 1 ↔ z ∈ Set.Ioo (-R) R := by
          rw [ballCons_mem_ball_iff, mem_Ioo, ← abs_lt, ← sq_lt_sq₀ (abs_nonneg z) hR.le,
            sq_abs, hRsq]; constructor <;> intro h <;> linarith
        by_cases hz : z ∈ Set.Ioo (-R) R
        · rw [indicator_of_mem (hiff.mpr hz), indicator_of_mem hz, ballJacobiWeight_apply,
            norm_sq_ballCons]; congr 2 <;> linarith
        · rw [indicator_of_notMem (mt hiff.mp hz), indicator_of_notMem hz]
      rw [hsupp, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      have hsub := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
        (f := fun z : ℝ ↦ F (ballCons d (z, u)) * (R ^ 2 - z ^ 2) ^ (μ - 1)) hR.ne'
      simp only [mul_neg, mul_one, smul_eq_mul] at hsub
      have hmul := congrArg (R * ·) hsub
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hmul; rw [← hmul]
      have hcongr : ∫ r in (-1 : ℝ)..1, F (ballCons d (R * r, u)) * (R ^ 2 - (R * r) ^ 2) ^ (μ -
          1) = (1 - ‖u‖ ^ 2) ^ (μ - 1) * ∫ r in (-1 : ℝ)..1, F (ballCons d (R * r, u)) * (1 - r ^
          2) ^ (μ - 1) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hr
        rw [show R ^ 2 - (R * r) ^ 2 = R ^ 2 * (1 - r ^ 2) by ring, hRsq,
          Real.mul_rpow hu2.le (by nlinarith [hr.1, hr.2])]; ring
      rw [hcongr, show R = (1 - ‖u‖ ^ 2) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
        ← mul_assoc, ← Real.rpow_add hu2, show (1 : ℝ) / 2 + (μ - 1) = μ - 1 / 2 by ring,
        ← ballJacobiWeight_apply, mul_comm]
    · have hzero : ∀ z : ℝ, g (z, u) = 0 := fun z ↦ by
        dsimp only [g, Function.comp_apply]; refine indicator_of_notMem (fun h ↦ ?_) _
        rw [ballCons_mem_ball_iff] at h; rw [mem_ball_zero_iff, not_lt] at hu
        have : 1 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
        nlinarith [sq_nonneg z]
      simp_rw [hzero]; simp
  rw [integral_ballJacobiMeasure hν, ← integral_indicator measurableSet_ball,
    ← (measurePreserving_ballCons d).integral_comp (measurableEmbedding_ballCons d),
    show (fun x ↦ (Metric.ball 0 1).indicator
      (fun w ↦ F w * ballJacobiWeight (d + 1) (μ - 1 / 2) w) (ballCons d x)) = g from rfl,
    integral_prod_symm _ hint_g]; simp_rw [hslice]
  have hite : (fun u : EuclideanSpace ℝ (Fin d) ↦ if u ∈ Metric.ball 0 1 then
      (∫ r in (-1 : ℝ)..1, F (ballCons d (Real.sqrt (1 - ‖u‖ ^ 2) * r, u)) *
        (1 - r ^ 2) ^ (μ - 1)) * ballJacobiWeight d μ u else 0) =
      (Metric.ball 0 1).indicator (fun u ↦ (∫ r in (-1 : ℝ)..1,
        F (ballCons d (Real.sqrt (1 - ‖u‖ ^ 2) * r, u)) * (1 - r ^ 2) ^ (μ - 1)) *
        ballJacobiWeight d μ u) := by ext u; by_cases hu : u ∈ Metric.ball 0 1 <;> simp [hu]
  rw [hite, integral_indicator measurableSet_ball,
    ← ballJacobiNormConst_mul_gegenbauerWeightConst d hμ', integral_ballJacobiMeasure hμ']; ring

private lemma integral_volume_smul_euclidean (d : ℕ) {s : ℝ} (hs : 0 < s) (H : EuclideanSpace ℝ
    (Fin d) → ℝ) : ∫ z, H z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) = s ^ d * ∫ u, H (s •
    u) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hemb : MeasurableEmbedding (fun u : EuclideanSpace ℝ (Fin d) ↦ s • u) :=
    (Homeomorph.smulOfNeZero s hs.ne').toMeasurableEquiv.measurableEmbedding
  have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hs.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs d))] at hmap
  have hint := hemb.integral_map (μ := volume) H
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_pos hs d).le),
    smul_eq_mul] at hint
  simpa [← mul_assoc, mul_inv_cancel₀ (pow_pos hs d).ne'] using congrArg (s ^ d * ·) hint

private lemma integral_slice_marginal_z {d : ℕ} {ν : ℝ} (hν : -1 / 2 < ν) (F : EuclideanSpace ℝ
    (Fin (d + 1)) → ℝ) (t : ℝ) : (∫ z : EuclideanSpace ℝ (Fin d), (Metric.ball (0 : EuclideanSpace
    ℝ (Fin (d + 1))) 1).indicator (fun w ↦ F w * ballJacobiWeight (d + 1) ν w) (ballCons d (t,
    z))) = (Set.Ioo (-1 : ℝ) 1).indicator (fun t ↦ (ballJacobiNormConst d ν)⁻¹ * ((∫ u, F
    (ballCons d (t, Real.sqrt (1 - t ^ 2) • u)) ∂(ballJacobiMeasure d ν)) * (1 - t ^ 2) ^ (ν + ((d
    : ℝ) - 1) / 2))) t := by
  by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem ht]
    have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    set S := Real.sqrt (1 - t ^ 2)
    have hS : 0 < S := Real.sqrt_pos.mpr ht2
    have hSsq : S ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht2.le
    rw [integral_volume_smul_euclidean d hS]
    have hcongr (u : EuclideanSpace ℝ (Fin d)) : (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1)))
        1).indicator (fun w ↦ F w * ballJacobiWeight (d + 1) ν w) (ballCons d (t, S • u)) =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun u ↦ F (ballCons d (t, S •
        u)) * ((1 - t ^ 2) ^ (ν - 1 / 2) * ballJacobiWeight d ν u)) u := by
      have hiff : ballCons d (t, S • u) ∈ Metric.ball 0 1 ↔
          u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [ballCons_mem_ball_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hS, mul_pow, hSsq,
          mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg u)]
        constructor <;> intro h <;> nlinarith
      by_cases hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [indicator_of_mem (hiff.mpr hu), indicator_of_mem hu, ballJacobiWeight_apply,
          norm_sq_ballCons, norm_smul, Real.norm_eq_abs, abs_of_pos hS, mul_pow, hSsq]
        rw [mem_ball_zero_iff] at hu
        rw [show 1 - (t ^ 2 + (1 - t ^ 2) * ‖u‖ ^ 2) = (1 - t ^ 2) * (1 - ‖u‖ ^ 2) by ring,
          Real.mul_rpow ht2.le (by nlinarith [norm_nonneg u]), ballJacobiWeight_apply]
      · rw [indicator_of_notMem (mt hiff.mp hu), indicator_of_notMem hu]
    simp_rw [hcongr, integral_indicator measurableSet_ball]
    have hpull : (∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        F (ballCons d (t, S • u)) * ((1 - t ^ 2) ^ (ν - 1 / 2) * ballJacobiWeight d ν u)) =
        (1 - t ^ 2) ^ (ν - 1 / 2) * (ballJacobiNormConst d ν)⁻¹ *
          ∫ u, F (ballCons d (t, S • u)) ∂(ballJacobiMeasure d ν) := by
      have h1 : (∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          F (ballCons d (t, S • u)) * ((1 - t ^ 2) ^ (ν - 1 / 2) * ballJacobiWeight d ν u)) =
          (1 - t ^ 2) ^ (ν - 1 / 2) * ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            F (ballCons d (t, S • u)) * ballJacobiWeight d ν u := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by ring
      rw [integral_ballJacobiMeasure hν, h1]; field_simp [ballJacobiNormConst_ne_zero hν]
    rw [hpull, show S ^ d = (1 - t ^ 2) ^ ((d : ℝ) / 2) by
      rw [show S = (1 - t ^ 2) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
        ← Real.rpow_natCast _ d, ← Real.rpow_mul ht2.le]; congr 1; ring]
    have hrp : (1 - t ^ 2) ^ ((d : ℝ) / 2) * (1 - t ^ 2) ^ (ν - 1 / 2) =
        (1 - t ^ 2) ^ (ν + ((d : ℝ) - 1) / 2) := by rw [← Real.rpow_add ht2]; congr 1; ring
    linear_combination ((ballJacobiNormConst d ν)⁻¹ *
      ∫ u, F (ballCons d (t, S • u)) ∂(ballJacobiMeasure d ν)) * hrp
  · rw [indicator_of_notMem ht]
    have hzero : ∀ z : EuclideanSpace ℝ (Fin d),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).indicator
          (fun w ↦ F w * ballJacobiWeight (d + 1) ν w) (ballCons d (t, z)) = 0 := fun z ↦ by
      refine indicator_of_notMem (fun h ↦ ?_) _; rw [ballCons_mem_ball_iff] at h
      have ht1 : 1 ≤ t ^ 2 := by
        by_contra hlt; push Not at hlt
        exact ht (abs_lt.mp (by rwa [← sq_lt_one_iff₀ (abs_nonneg t), sq_abs]))
      nlinarith [sq_nonneg ‖z‖]
    simp_rw [hzero]; simp

/-- Fubini marginal slice formula expressing an integral over `ballJacobiMeasure (d + 1) ν`
(`-1 / 2 < ν`) as an integral over `t ∈ [-1, 1]` and `ballJacobiMeasure d ν`. -/
theorem integral_ballJacobiMeasure_slice_marginal {d : ℕ} {ν : ℝ} (hν : -1 / 2 < ν) {F :
    EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hF : Integrable F (ballJacobiMeasure (d + 1) ν)) : ∫ w, F
    w ∂(ballJacobiMeasure (d + 1) ν) = Polynomial.gegenbauerWeightConst (ν + (d : ℝ) / 2) * ∫ t in
    (-1 : ℝ)..1, (∫ u, F (ballCons d (t, Real.sqrt (1 - t ^ 2) • u)) ∂(ballJacobiMeasure d ν)) *
    (1 - t ^ 2) ^ (ν + ((d : ℝ) - 1) / 2) := by
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).indicator
      (fun w ↦ F w * ballJacobiWeight (d + 1) ν w)) ∘ ballCons d
  have hint_g : Integrable g (volume.prod volume) :=
    ((measurePreserving_ballCons d).integrable_comp_emb (measurableEmbedding_ballCons d)).mpr
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_ball_of_integrable_ballJacobiMeasure hν hF))
  rw [integral_ballJacobiMeasure hν, ← integral_indicator measurableSet_ball,
    ← (measurePreserving_ballCons d).integral_comp (measurableEmbedding_ballCons d),
    show (fun x ↦ (Metric.ball 0 1).indicator
      (fun w ↦ F w * ballJacobiWeight (d + 1) ν w) (ballCons d x)) = g from rfl,
    integral_prod _ hint_g]
  simp_rw [show ∀ t, (∫ z, g (t, z)) = _ from integral_slice_marginal_z hν F]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul, ballJacobiNormConst_succ_eq_mul d hν]
  field_simp [ballJacobiNormConst_ne_zero hν]

/-- First-coordinate pullback integrability on `ballJacobiMeasure (d + 1) ν` from univariate
`Polynomial.jacobiMeasure` integrability. -/
theorem integrable_coord_zero_ballJacobiMeasure {d : ℕ} {ν : ℝ} (hν : -1 / 2 < ν) {h : ℝ → ℝ} (hh
    : Integrable h (Polynomial.jacobiMeasure (ν + ((d : ℝ) - 1) / 2) (ν + ((d : ℝ) - 1) / 2))) :
    Integrable (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ h (w 0)) (ballJacobiMeasure (d + 1) ν) :=
    by
  have hprob : IsProbabilityMeasure (ballJacobiMeasure d ν) :=
    isProbabilityMeasure_ballJacobiMeasure d hν
  set α := ν + ((d : ℝ) - 1) / 2
  have hm_jw : Measurable (Polynomial.jacobiWeight α α) := by
    rw [show Polynomial.jacobiWeight α α = fun x ↦ (1 - x) ^ α * (1 + x) ^ α from
      funext (Polynomial.jacobiWeight_def α α)]
    exact ((continuous_const.sub continuous_id).measurable.pow_const α).mul
      ((continuous_const.add continuous_id).measurable.pow_const α)
  have hh_w : IntegrableOn (fun t : ℝ ↦ h t * (1 - t ^ 2) ^ α) (Set.Ioo (-1) 1) volume := by
    rw [Polynomial.jacobiMeasure_def, integrable_withDensity_iff hm_jw.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hh
    refine (hh.mono_measure (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)).congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)); dsimp only
    rw [ENNReal.toReal_ofReal (Polynomial.jacobiWeight_nonneg α α (Set.Ioo_subset_Icc_self ht)),
      Polynomial.jacobiWeight_def, ← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1]),
      show (1 - t) * (1 + t) = 1 - t ^ 2 by ring]
  have hh_aesm : AEStronglyMeasurable ((Set.Ioo (-1 : ℝ) 1).indicator h) volume := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ ((1 - t ^ 2) ^ α)⁻¹) (Set.Ioo (-1) 1) :=
      ContinuousOn.inv₀ ((ContinuousOn.sub continuousOn_const
        (continuous_pow 2).continuousOn).rpow_const
          fun t ht ↦ Or.inl (ne_of_gt (by change 0 < 1 - t ^ 2; nlinarith [ht.1, ht.2])))
        fun t ht ↦ (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) α).ne'
    exact (hh_w.aestronglyMeasurable.mul (hinv_cont.aestronglyMeasurable measurableSet_Ioo)).congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦
        mul_inv_cancel_right₀ (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) α).ne' (h t)))
  let wInd : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).indicator
      (ballJacobiWeight (d + 1) ν)) ∘ ballCons d
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).indicator
      (fun w ↦ h (w 0) * ballJacobiWeight (d + 1) ν w)) ∘ ballCons d
  have hg_eq : g = fun p ↦ (Set.Ioo (-1 : ℝ) 1).indicator h p.1 * wInd p := by
    ext ⟨t, z⟩; dsimp only [g, wInd, Function.comp_apply]
    by_cases hmem : ballCons d (t, z) ∈ Metric.ball 0 1
    · have ht : t ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [ballCons_mem_ball_iff] at hmem
        have hlt : |t| ^ 2 < 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ‖z‖]
        exact abs_lt.mp ((sq_lt_sq₀ (abs_nonneg t) zero_le_one).mp hlt)
      rw [indicator_of_mem hmem, indicator_of_mem ht, indicator_of_mem hmem, ballCons_zero]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
  have hmeas_w := measurable_ballJacobiWeight (d + 1) ν
  have hg_aesm : AEStronglyMeasurable g (volume.prod volume) := by
    rw [hg_eq]; exact (hh_aesm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (((hmeas_w.indicator measurableSet_ball).comp
        (measurableEmbedding_ballCons d).measurable).aestronglyMeasurable)
  have hw_prod : Integrable wInd (volume.prod volume) :=
    ((measurePreserving_ballCons d).integrable_comp_emb (measurableEmbedding_ballCons d)).mpr
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_ballJacobiWeight (d + 1) hν))
  have hint_g : Integrable g (volume.prod volume) := by
    rw [integrable_prod_iff hg_aesm]; refine ⟨?_, ?_⟩
    · filter_upwards [hw_prod.prod_right_ae] with t hwt
      rw [show (fun z ↦ g (t, z)) = fun z ↦ (Set.Ioo (-1 : ℝ) 1).indicator h t * wInd (t, z) by
        ext z; rw [hg_eq]]; exact hwt.const_mul _
    · have hnorm (t : ℝ) : (∫ z : EuclideanSpace ℝ (Fin d), ‖g (t, z)‖) =
          (Set.Ioo (-1 : ℝ) 1).indicator
            (fun t ↦ (ballJacobiNormConst d ν)⁻¹ * (‖h t‖ * (1 - t ^ 2) ^ α)) t := by
        have hcon (z : EuclideanSpace ℝ (Fin d)) :
            ‖g (t, z)‖ = ‖(Set.Ioo (-1 : ℝ) 1).indicator h t‖ * wInd (t, z) := by
          have hw_nn : 0 ≤ wInd (t, z) := by
            dsimp only [wInd, Function.comp_apply]
            by_cases hm : ballCons d (t, z) ∈ Metric.ball 0 1
            · rw [indicator_of_mem hm]; exact (ballJacobiWeight_pos hm).le
            · rw [indicator_of_notMem hm]
          rw [hg_eq, norm_mul, Real.norm_of_nonneg hw_nn]
        have h1 := integral_slice_marginal_z (d := d) hν (fun _ ↦ (1 : ℝ)) t
        simp only [one_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
          smul_eq_mul] at h1
        simp_rw [hcon, integral_const_mul]
        change _ * (∫ z, (Metric.ball 0 1).indicator
          (fun w ↦ ballJacobiWeight (d + 1) ν w) (ballCons d (t, z))) = _
        rw [h1]; by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
        · rw [indicator_of_mem ht, indicator_of_mem ht, indicator_of_mem ht]; dsimp [α]; ring
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
      simp_rw [hnorm]; rw [integrable_indicator_iff measurableSet_Ioo]
      exact (hh_w.norm.const_mul (ballJacobiNormConst d ν)⁻¹).congr
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ by
          dsimp only; rw [norm_mul,
            Real.norm_of_nonneg (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) α).le]))
  have hint_on : IntegrableOn (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦
      h (w 0) * ballJacobiWeight (d + 1) ν w) (Metric.ball 0 1) volume :=
    (integrable_indicator_iff measurableSet_ball).mp
      (((measurePreserving_ballCons d).integrable_comp_emb
        (measurableEmbedding_ballCons d)).mp hint_g)
  rw [ballJacobiMeasure_def, integrable_withDensity_iff
    ((hmeas_w.const_mul _).ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact (hint_on.const_mul (ballJacobiNormConst (d + 1) ν)).congr
    ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun w hw ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (mul_nonneg (ballJacobiNormConst_pos hν).le
        (ballJacobiWeight_pos hw).le)]; ring))
end WeightAndMeasure

/-! ### Section 2: Orthogonal polynomial submodules, parity, and paraboloid lift -/

section OrthogonalSubmodules

/-- Submodule of `d`-variate real polynomials of total degree at most `n`. -/
def polyLeSubmodule (d n : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin d) ℝ n

/-- Definitional identification of `polyLeSubmodule` with `MvPolynomial.restrictTotalDegree`. -/
theorem polyLeSubmodule_def (d n : ℕ) :
    polyLeSubmodule d n = MvPolynomial.restrictTotalDegree (Fin d) ℝ n := by rfl

@[simp, grind =] theorem mem_polyLeSubmodule {d n : ℕ} {p : MvPolynomial (Fin d) ℝ} :
    p ∈ polyLeSubmodule d n ↔ p.totalDegree ≤ n :=
  MvPolynomial.mem_restrictTotalDegree (Fin d) n p

/-- Monotonicity of `polyLeSubmodule d` in the degree bound `n`. -/
theorem polyLeSubmodule_mono {d : ℕ} : Monotone (polyLeSubmodule d) :=
  MvPolynomial.restrictTotalDegree_mono (Fin d) ℝ

/-- Exact dimension `((n + d).choose d)` of `polyLeSubmodule d n`. -/
theorem finrank_polyLeSubmodule (d n : ℕ) :
    Module.finrank ℝ (polyLeSubmodule d n) = (n + d).choose d := by
  rw [polyLeSubmodule_def, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

instance instFiniteDimensionalPolyLeSubmodule (d n : ℕ) :
    FiniteDimensional ℝ (polyLeSubmodule d n) :=
  Module.finite_of_finrank_pos (by
    rw [finrank_polyLeSubmodule]; exact Nat.choose_pos (Nat.le_add_left d n))

/-- Continuity of multivariate polynomial evaluation on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_eval_euclidean {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp_rw [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]; exact hp.mul (PiLp.continuous_apply 2 _ i)

private lemma memLp_eval_ballJacobiMeasure {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (p : MvPolynomial
    (Fin d) ℝ) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x p) 2
    (ballJacobiMeasure d μ) := by
  have hprob : IsProbabilityMeasure (ballJacobiMeasure d μ) :=
    isProbabilityMeasure_ballJacobiMeasure d hμ
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
      (continuous_eval_euclidean p).continuousOn
  have hae : ∀ᵐ x ∂(ballJacobiMeasure d μ), x ∈ Metric.ball 0 1 := by
    rw [ae_iff]; change ballJacobiMeasure d μ (Metric.ball 0 1)ᶜ = 0
    simp [ballJacobiMeasure_def, measurableSet_ball.compl]
  exact MemLp.of_bound (continuous_eval_euclidean p).aestronglyMeasurable C
    (by filter_upwards [hae] with x hx; exact hC x (ball_subset_closedBall hx))

/-- Canonical linear embedding of `MvPolynomial (Fin d) ℝ` into `L^2(ballJacobiMeasure d μ)` for
`-1 / 2 < μ` (and `0` outside that parameter range). -/
def toBallLp (d : ℕ) (μ : ℝ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] Lp ℝ 2 (ballJacobiMeasure d μ) where
  toFun p := by
    classical exact if hμ : -1 / 2 < μ then (memLp_eval_ballJacobiMeasure hμ p).toLp _ else 0
  map_add' p q := by
    classical split_ifs with hμ
    · ext1; filter_upwards [MemLp.coeFn_toLp (memLp_eval_ballJacobiMeasure hμ (p + q)),
        Lp.coeFn_add ((memLp_eval_ballJacobiMeasure hμ p).toLp _)
          ((memLp_eval_ballJacobiMeasure hμ q).toLp _),
        MemLp.coeFn_toLp (memLp_eval_ballJacobiMeasure hμ p),
        MemLp.coeFn_toLp (memLp_eval_ballJacobiMeasure hμ q)] with x hpq hadd hp hq
      rw [hpq, hadd, Pi.add_apply, hp, hq, map_add]
    · simp
  map_smul' c p := by
    classical split_ifs with hμ
    · ext1; filter_upwards [MemLp.coeFn_toLp (memLp_eval_ballJacobiMeasure hμ (c • p)),
        Lp.coeFn_smul c ((memLp_eval_ballJacobiMeasure hμ p).toLp _),
        MemLp.coeFn_toLp (memLp_eval_ballJacobiMeasure hμ p)] with x hcp hsm hp
      rw [hcp, RingHom.id_apply, hsm, Pi.smul_apply, hp, MvPolynomial.smul_eval, smul_eq_mul]
    · simp

theorem coeFn_toBallLp {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (p : MvPolynomial (Fin d) ℝ) :
    ⇑(toBallLp d μ p) =ᵐ[ballJacobiMeasure d μ] fun x ↦ MvPolynomial.eval x p := by
  dsimp [toBallLp]; split_ifs with h'
  · exact MemLp.coeFn_toLp (memLp_eval_ballJacobiMeasure h' p)
  · exact absurd hμ h'

/-- Inner product in `Lp ℝ 2 (ballJacobiMeasure d μ)` of `toBallLp d μ p` and `toBallLp d μ q`. -/
theorem inner_toBallLp_eq_integral {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (p q : MvPolynomial (Fin d)
    ℝ) : ⟪toBallLp d μ p, toBallLp d μ q⟫ = ∫ x, MvPolynomial.eval x p * MvPolynomial.eval x q
    ∂(ballJacobiMeasure d μ) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_toBallLp hμ p, coeFn_toBallLp hμ q] with x hp hq
  rw [hp, hq, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma eval_aeval_C_mul_X {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (y : Fin d → ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (y i) * Polynomial.X) p).eval t =
      MvPolynomial.eval (fun i ↦ y i * t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Positive-definiteness of the `ballJacobiMeasure d μ` inner product on
`MvPolynomial (Fin d) ℝ`: the squared $L^2$ integral vanishes iff the polynomial is zero. -/
theorem integral_eval_sq_ballJacobiMeasure_eq_zero_iff {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ)
    (p : MvPolynomial (Fin d) ℝ) :
    ∫ x, (MvPolynomial.eval x p) ^ 2 ∂(ballJacobiMeasure d μ) = 0 ↔ p = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hp ↦ by subst hp; simp⟩
  rw [integral_ballJacobiMeasure hμ, mul_eq_zero,
    or_iff_right (ballJacobiNormConst_ne_zero hμ)] at h0
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      (MvPolynomial.eval x p) ^ 2 * ballJacobiWeight d μ x) (Metric.ball 0 1) volume := by
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
        ((continuous_eval_euclidean p).pow 2).continuousOn
    exact Integrable.bdd_mul (c := C) (integrableOn_ballJacobiWeight d hμ)
      ((continuous_eval_euclidean p).pow 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x hx ↦
        hC x (ball_subset_closedBall hx)))
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun x hx ↦
      mul_nonneg (sq_nonneg _) (ballJacobiWeight_pos hx).le)) hint).mp h0
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at hae
  have hvan : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, MvPolynomial.eval x p = 0 := by
    have hop : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
        {x | MvPolynomial.eval x p ≠ 0}) :=
      isOpen_ball.inter (isOpen_ne_fun (continuous_eval_euclidean p) continuous_const)
    have hsub : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {x | MvPolynomial.eval x p ≠ 0} := by
      filter_upwards [hae] with x hx ⟨hxb, hne⟩
      exact hne (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hx hxb)).resolve_right
        (ballJacobiWeight_pos hxb).ne'))
    have hmeas0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
        {x | MvPolynomial.eval x p ≠ 0}) = 0 := by
      rw [← (Set.ext fun _ ↦ not_not : {x : EuclideanSpace ℝ (Fin d) |
        ¬ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩
          {x | MvPolynomial.eval x p ≠ 0}} = _)]
      exact ae_iff.mp hsub
    have hemp := hop.eq_empty_of_measure_zero hmeas0
    intro x hxb; by_contra hne
    exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxb, hne⟩
  rw [MvPolynomial.funext_iff]; intro y
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
  set r : ℝ := (‖v‖ + 1)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  set Q : ℝ[X] := MvPolynomial.aeval (fun i ↦ Polynomial.C (y i) * Polynomial.X) p
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.Ioo_infinite (by linarith : -r < r)).mono fun t ht ↦ ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_aeval_C_mul_X]
    have htv : t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      calc |t| * ‖v‖ ≤ r * ‖v‖ := mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (norm_nonneg v)
        _ < r * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hr
        _ = 1 := inv_mul_cancel₀ (by positivity)
    rw [show (fun i ↦ y i * t) = ⇑(t • v) by ext i; simp [v, mul_comm]]; exact hvan (t • v) htv
  simpa [Q, eval_aeval_C_mul_X] using congrArg (Polynomial.eval 1) hQ0

/-- Injectivity of `toBallLp d μ` for `-1 / 2 < μ`. -/
theorem toBallLp_injective {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) :
    Function.Injective (toBallLp d μ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro p hp; rw [LinearMap.mem_ker] at hp
  have h0 : ⟪toBallLp d μ p, toBallLp d μ p⟫ = 0 := by rw [hp, inner_zero_left]
  rw [inner_toBallLp_eq_integral hμ] at h0
  exact (integral_eval_sq_ballJacobiMeasure_eq_zero_iff hμ p).mp (by simpa only [sq] using h0)

/-- Submodule $\mathcal{V}_n(\mathbb{B}^d, \varpi_\mu)$ of orthogonal polynomials of exact degree
`n` on the unit ball with respect to `ballJacobiMeasure d μ`. -/
def ballOrthogonalSubmodule (d : ℕ) (μ : ℝ) (n : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  if n = 0 then polyLeSubmodule d 0
  else polyLeSubmodule d n ⊓
    ((polyLeSubmodule d (n - 1)).map (toBallLp d μ))ᗮ.comap (toBallLp d μ)

/-- Definitional unfolding of `ballOrthogonalSubmodule`. -/
theorem ballOrthogonalSubmodule_def (d : ℕ) (μ : ℝ) (n : ℕ) :
    ballOrthogonalSubmodule d μ n = if n = 0 then polyLeSubmodule d 0 else polyLeSubmodule d n ⊓
        ((polyLeSubmodule d (n - 1)).map (toBallLp d μ))ᗮ.comap (toBallLp d μ) := by rfl

@[simp] theorem ballOrthogonalSubmodule_zero (d : ℕ) (μ : ℝ) :
    ballOrthogonalSubmodule d μ 0 = polyLeSubmodule d 0 := by simp [ballOrthogonalSubmodule_def]

/-- Every polynomial in `ballOrthogonalSubmodule d μ n` has total degree at most `n`. -/
theorem ballOrthogonalSubmodule_le_polyLeSubmodule (d : ℕ) (μ : ℝ) (n : ℕ) :
    ballOrthogonalSubmodule d μ n ≤ polyLeSubmodule d n := by
  rw [ballOrthogonalSubmodule_def]; split_ifs with hn
  · subst hn; exact le_refl _
  · exact inf_le_left

/-- Membership characterization of `ballOrthogonalSubmodule d μ n` for `-1 / 2 < μ`. -/
@[simp] theorem mem_ballOrthogonalSubmodule_iff {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ}
    {p : MvPolynomial (Fin d) ℝ} :
    p ∈ ballOrthogonalSubmodule d μ n ↔ p ∈ polyLeSubmodule d n ∧
      ∀ q ∈ polyLeSubmodule d (n - 1), n ≠ 0 →
        ∫ x, MvPolynomial.eval x p * MvPolynomial.eval x q ∂(ballJacobiMeasure d μ) = 0 := by
  rw [ballOrthogonalSubmodule_def]; split_ifs with hn
  · subst hn; simp
  · rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_orthogonal]
    refine and_congr_right' ⟨fun h q hq _ ↦ ?_, fun h u hu ↦ ?_⟩
    · have h1 := h (toBallLp d μ q) (Submodule.mem_map_of_mem hq)
      rwa [real_inner_comm, inner_toBallLp_eq_integral hμ] at h1
    · rcases Submodule.mem_map.mp hu with ⟨q, hq, rfl⟩
      rw [real_inner_comm, inner_toBallLp_eq_integral hμ]; exact h q hq hn

/-- Orthogonality of `p ∈ ballOrthogonalSubmodule d μ n` against polynomials of degree `< n`. -/
theorem integral_eval_mul_eq_zero_of_mem_ballOrthogonalSubmodule_of_lt
    {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} {p q : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ ballOrthogonalSubmodule d μ n) (hq : q.totalDegree < n) :
    ∫ x, MvPolynomial.eval x p * MvPolynomial.eval x q ∂(ballJacobiMeasure d μ) = 0 :=
  (mem_ballOrthogonalSubmodule_iff hμ).mp hp |>.2 q
    (mem_polyLeSubmodule.mpr (by omega)) (by omega)

/-- Mutual orthogonality of `ballOrthogonalSubmodule d μ m` and `ballOrthogonalSubmodule d μ n`
for `m ≠ n`. -/
theorem integral_eval_mul_eq_zero_of_ne {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {m n : ℕ} (hmn : m ≠ n)
    {p q : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ ballOrthogonalSubmodule d μ m) (hq : q ∈ ballOrthogonalSubmodule d μ n) :
    ∫ x, MvPolynomial.eval x p * MvPolynomial.eval x q ∂(ballJacobiMeasure d μ) = 0 := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · simpa only [mul_comm] using
      integral_eval_mul_eq_zero_of_mem_ballOrthogonalSubmodule_of_lt hμ hq (lt_of_le_of_lt
          (mem_polyLeSubmodule.mp (ballOrthogonalSubmodule_le_polyLeSubmodule d μ m hp)) hlt)
  · exact absurd rfl hmn
  · exact integral_eval_mul_eq_zero_of_mem_ballOrthogonalSubmodule_of_lt hμ hp
      (lt_of_le_of_lt
        (mem_polyLeSubmodule.mp (ballOrthogonalSubmodule_le_polyLeSubmodule d μ n hq)) hgt)

instance instFiniteDimensionalBallOrthogonalSubmodule (d : ℕ) (μ : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (ballOrthogonalSubmodule d μ n) :=
  Submodule.finiteDimensional_of_le (ballOrthogonalSubmodule_le_polyLeSubmodule d μ n)

/-- Embedded copy of `ballOrthogonalSubmodule d μ n` inside `Lp ℝ 2 (ballJacobiMeasure d μ)`. -/
def ballOrthogonalLpSubmodule (d : ℕ) (μ : ℝ) (n : ℕ) :
    Submodule ℝ (Lp ℝ 2 (ballJacobiMeasure d μ)) :=
  (ballOrthogonalSubmodule d μ n).map (toBallLp d μ)

/-- Definitional unfolding of `ballOrthogonalLpSubmodule`. -/
theorem ballOrthogonalLpSubmodule_def (d : ℕ) (μ : ℝ) (n : ℕ) :
    ballOrthogonalLpSubmodule d μ n = (ballOrthogonalSubmodule d μ n).map (toBallLp d μ) := by rfl

instance instFiniteDimensionalBallOrthogonalLpSubmodule (d : ℕ) (μ : ℝ) (n : ℕ) :
    FiniteDimensional ℝ (ballOrthogonalLpSubmodule d μ n) := by
  rw [ballOrthogonalLpSubmodule_def]; infer_instance

instance instCompleteSpaceBallOrthogonalLpSubmodule (d : ℕ) (μ : ℝ) (n : ℕ) :
    CompleteSpace (ballOrthogonalLpSubmodule d μ n) :=
  FiniteDimensional.completeSpace ℝ (ballOrthogonalLpSubmodule d μ n)

/-- Canonical linear equivalence between `ballOrthogonalSubmodule d μ n` and its $L^2$ image
`ballOrthogonalLpSubmodule d μ n` for `-1 / 2 < μ`. -/
def ballOrthogonalEquivLp {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    ballOrthogonalSubmodule d μ n ≃ₗ[ℝ] ballOrthogonalLpSubmodule d μ n :=
  LinearEquiv.ofBijective ((toBallLp d μ).restrict (p := ballOrthogonalSubmodule d μ n)
      (q := ballOrthogonalLpSubmodule d μ n) fun _ hx ↦ Submodule.mem_map_of_mem hx)
    ⟨fun _ _ hpq ↦ Subtype.ext (toBallLp_injective hμ (congrArg Subtype.val hpq)), fun y ↦ by
        rcases Submodule.mem_map.mp y.property with ⟨p, hp, hpeq⟩; exact ⟨⟨p, hp⟩, Subtype.ext
            hpeq⟩⟩

@[simp] theorem coe_ballOrthogonalEquivLp_apply {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ)
    (p : ballOrthogonalSubmodule d μ n) :
    (ballOrthogonalEquivLp hμ n p : Lp ℝ 2 (ballJacobiMeasure d μ)) =
      toBallLp d μ (p : MvPolynomial (Fin d) ℝ) := by rfl

theorem inner_ballOrthogonalEquivLp_eq_integral {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) (p q :
    ballOrthogonalSubmodule d μ n) : ⟪ballOrthogonalEquivLp hμ n p, ballOrthogonalEquivLp hμ n q⟫
    = ∫ x, MvPolynomial.eval x (p : MvPolynomial (Fin d) ℝ) * MvPolynomial.eval x (q :
    MvPolynomial (Fin d) ℝ) ∂(ballJacobiMeasure d μ) := by
  rw [Submodule.coe_inner, coe_ballOrthogonalEquivLp_apply, coe_ballOrthogonalEquivLp_apply,
    inner_toBallLp_eq_integral hμ]

theorem finrank_ballOrthogonalLpSubmodule {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    Module.finrank ℝ (ballOrthogonalLpSubmodule d μ n) =
      Module.finrank ℝ (ballOrthogonalSubmodule d μ n) :=
  (ballOrthogonalEquivLp hμ n).symm.finrank_eq

/-- One-step orthogonal splitting `polyLeSubmodule d (k + 1) = polyLeSubmodule d k ⊔
ballOrthogonalSubmodule d μ (k + 1)` with trivial intersection. -/
theorem disjoint_and_sup_ballOrthogonalSubmodule_succ {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) :
    Disjoint (polyLeSubmodule d k) (ballOrthogonalSubmodule d μ (k + 1)) ∧
      polyLeSubmodule d k ⊔ ballOrthogonalSubmodule d μ (k + 1) = polyLeSubmodule d (k + 1) := by
  refine ⟨Submodule.disjoint_def.mpr fun p hp_le hp_orth ↦ ?_,
    le_antisymm (sup_le (polyLeSubmodule_mono (Nat.le_succ k))
      (ballOrthogonalSubmodule_le_polyLeSubmodule d μ (k + 1))) fun p hp ↦ ?_⟩
  · have h0 := (mem_ballOrthogonalSubmodule_iff hμ).mp hp_orth |>.2 p hp_le (Nat.succ_ne_zero k)
    exact (integral_eval_sq_ballJacobiMeasure_eq_zero_iff hμ p).mp (by simpa only [sq] using h0)
  · set Uk := (polyLeSubmodule d k).map (toBallLp d μ)
    have : FiniteDimensional ℝ Uk := inferInstance
    have : CompleteSpace Uk := FiniteDimensional.completeSpace ℝ Uk
    rcases Submodule.mem_map.mp (Uk.starProjection_apply_mem (toBallLp d μ p)) with ⟨q, hq, hq_eq⟩
    have hdiff : p - q ∈ ballOrthogonalSubmodule d μ (k + 1) := by
      rw [ballOrthogonalSubmodule_def,
        ite_eq_right_iff.mpr fun hk0 ↦ absurd hk0 (Nat.succ_ne_zero k),
        Nat.add_sub_cancel, Submodule.mem_inf, Submodule.mem_comap, map_sub, hq_eq]
      exact ⟨sub_mem hp (polyLeSubmodule_mono (Nat.le_succ k) hq),
        Submodule.sub_starProjection_mem_orthogonal (toBallLp d μ p)⟩
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hq hdiff

/-- Orthogonal direct-sum decomposition
`polyLeSubmodule d n = ⨆ m ≤ n, ballOrthogonalSubmodule d μ m`. -/
theorem polyLeSubmodule_eq_biSup_ballOrthogonalSubmodule {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ)
    (n : ℕ) : polyLeSubmodule d n = ⨆ m ≤ n, ballOrthogonalSubmodule d μ m := by
  induction n with
  | zero =>
    refine le_antisymm (le_iSup₂_of_le 0 (le_refl 0) (ballOrthogonalSubmodule_zero d μ).symm.le)
      (iSup₂_le fun m hm ↦ ?_)
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; exact (ballOrthogonalSubmodule_zero d μ).le
  | succ k ih =>
    rw [← (disjoint_and_sup_ballOrthogonalSubmodule_succ hμ k).2, ih]
    refine le_antisymm (sup_le
      (iSup₂_le fun m hm ↦ le_iSup₂_of_le m (Nat.le_succ_of_le hm) le_rfl)
      (le_iSup₂_of_le (k + 1) le_rfl le_rfl)) (iSup₂_le fun m hm ↦ ?_)
    rcases Nat.of_le_succ hm with hle | rfl
    · exact le_sup_of_le_left (le_iSup₂_of_le m hle le_rfl)
    · exact le_sup_right

/-- Exact dimension formula
`Module.finrank ℝ (ballOrthogonalSubmodule d μ n) = (n + d - 1).choose n`
for `1 ≤ d` and `-1 / 2 < μ`. -/
theorem finrank_ballOrthogonalSubmodule {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) :
    Module.finrank ℝ (ballOrthogonalSubmodule d μ n) = (n + d - 1).choose n := by
  cases n with
  | zero =>
    rw [ballOrthogonalSubmodule_zero, finrank_polyLeSubmodule, zero_add, Nat.choose_self,
      Nat.choose_zero_right]
  | succ k =>
    obtain ⟨hdisj, hsup⟩ := disjoint_and_sup_ballOrthogonalSubmodule_succ hμ k
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (polyLeSubmodule d k)
      (ballOrthogonalSubmodule d μ (k + 1))
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, finrank_polyLeSubmodule,
      finrank_polyLeSubmodule] at hdim
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hchoose : (k + 1 + (d' + 1)).choose (d' + 1) =
        (k + (d' + 1)).choose (d' + 1) + (k + 1 + d').choose (k + 1) := by
      rw [show k + 1 + (d' + 1) = (k + (d' + 1)) + 1 by omega, Nat.choose_succ_succ, add_comm]
      congr 1; rw [show k + (d' + 1) = (k + 1) + d' by omega, Nat.choose_symm_add]
    rw [show k + 1 + (d' + 1) - 1 = k + 1 + d' by omega]; omega

private lemma totalDegree_homogeneousComponent_le_self {d : ℕ} (m : ℕ) (p : MvPolynomial (Fin d)
    ℝ) : (MvPolynomial.homogeneousComponent m p).totalDegree ≤ m := by
  by_cases h0 : MvPolynomial.homogeneousComponent m p = 0
  · simp [h0]
  · exact ((MvPolynomial.homogeneousComponent_isHomogeneous m p).totalDegree h0).le

private lemma eval_aeval_neg_X {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval (fun i : Fin d ↦ (-MvPolynomial.X i : MvPolynomial
    (Fin d) ℝ)) p) = MvPolynomial.eval (-x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma aeval_neg_X_isHomogeneous {d m : ℕ} {q : MvPolynomial (Fin d) ℝ} (hq :
    q.IsHomogeneous m) : MvPolynomial.aeval (fun i : Fin d ↦ (-MvPolynomial.X i : MvPolynomial
    (Fin d) ℝ)) q = (-1 : ℝ) ^ m • q := by
  classical
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
  rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : (Finsupp.weight 1) s = m := hq (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq,
    MvPolynomial.smul_eq_C_mul]
  have hprod : ∏ i ∈ s.support, (-MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ s i =
      MvPolynomial.C ((-1 : ℝ) ^ m) * ∏ i ∈ s.support, MvPolynomial.X i ^ s i := by
    have h1 (i : Fin d) : (-MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ s i =
        MvPolynomial.C ((-1 : ℝ) ^ s i) * MvPolynomial.X i ^ s i := by
      rw [show (-MvPolynomial.X i : MvPolynomial (Fin d) ℝ) =
        MvPolynomial.C (-1 : ℝ) * MvPolynomial.X i by simp, mul_pow, ← map_pow]
    simp_rw [h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i ∈ s.support, s i = m := by
      rw [← hdeg, Finsupp.weight_apply, Finsupp.sum]; simp
    rw [hsum]
  rw [Finsupp.prod, Finsupp.prod, hprod]; simp only [← mul_assoc, ← map_mul]; ring_nf

/-- Automatic central parity: `p(-X) = (-1)^n • p(X)` for `p ∈ ballOrthogonalSubmodule d μ n`. -/
theorem aeval_neg_X_of_mem_ballOrthogonalSubmodule {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} {p :
    MvPolynomial (Fin d) ℝ} (hp : p ∈ ballOrthogonalSubmodule d μ n) : MvPolynomial.aeval (fun i :
    Fin d ↦ (-MvPolynomial.X i : MvPolynomial (Fin d) ℝ)) p = (-1 : ℝ) ^ n • p := by
  have hp_deg : p.totalDegree ≤ n :=
    mem_polyLeSubmodule.mp (ballOrthogonalSubmodule_le_polyLeSubmodule d μ n hp)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp_deg)]; simp
  · set negP :=
      MvPolynomial.aeval (fun i : Fin d ↦ (-MvPolynomial.X i : MvPolynomial (Fin d) ℝ)) p
    set pSame : MvPolynomial (Fin d) ℝ := (1 / 2 : ℝ) • (p + (-1 : ℝ) ^ n • negP)
    set pOpp : MvPolynomial (Fin d) ℝ := (1 / 2 : ℝ) • (p - (-1 : ℝ) ^ n • negP)
    have hp_sum : p = pSame + pOpp := by dsimp only [pSame, pOpp]; module
    have hpOpp_deg : pOpp ∈ polyLeSubmodule d (n - 1) := by
      have hdecomp : p = ∑ m ∈ Finset.range (n + 1), MvPolynomial.homogeneousComponent m p := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
        exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hp_deg 1)) fun m _ hm ↦
          MvPolynomial.homogeneousComponent_eq_zero m p
            (by simp only [Finset.mem_range, not_lt] at hm; omega)
      have hpOpp_eq : pOpp = (1 / 2 : ℝ) • ∑ m ∈ Finset.range n,
          (MvPolynomial.homogeneousComponent m p -
            (-1 : ℝ) ^ n • ((-1 : ℝ) ^ m • MvPolynomial.homogeneousComponent m p)) := by
        dsimp only [pOpp, negP]; conv_lhs => rw [hdecomp]
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
        simp_rw [aeval_neg_X_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ p)]
        rw [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow ⟨n, two_mul n⟩, one_smul,
          sub_self, add_zero]
      rw [hpOpp_eq]; refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm
      have hm_mem : MvPolynomial.homogeneousComponent m p ∈ polyLeSubmodule d (n - 1) :=
        mem_polyLeSubmodule.mpr ((totalDegree_homogeneousComponent_le_self m p).trans (by omega))
      exact sub_mem hm_mem (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hm_mem))
    have heval_negP (x : EuclideanSpace ℝ (Fin d)) :
        MvPolynomial.eval x negP = MvPolynomial.eval (-x) p := by
      dsimp only [negP]; rw [eval_aeval_neg_X]; rfl
    have horth_p := (mem_ballOrthogonalSubmodule_iff hμ).mp hp |>.2 pOpp hpOpp_deg hn
    have horth_same : ∫ x, MvPolynomial.eval x pSame * MvPolynomial.eval x pOpp
        ∂(ballJacobiMeasure d μ) = 0 := by
      have hmp := measurePreserving_linearIsometryEquiv_ballJacobiMeasure μ
        (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      have hanti (x : EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval (-x) pSame * MvPolynomial.eval
          (-x) pOpp = -(MvPolynomial.eval x pSame * MvPolynomial.eval x pOpp) := by
        dsimp only [pSame, pOpp]
        simp only [MvPolynomial.smul_eval, map_add, map_sub, heval_negP, neg_neg]
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> simp [pow_add, pow_mul] <;> ring
      have hemb := (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] _).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      have hint := hmp.integral_comp hemb
        (fun x ↦ MvPolynomial.eval x pSame * MvPolynomial.eval x pOpp)
      change (∫ x, MvPolynomial.eval (-x) pSame * MvPolynomial.eval (-x) pOpp
        ∂(ballJacobiMeasure d μ)) = _ at hint
      simp_rw [hanti, integral_neg] at hint; linarith
    have hsq0 : ∫ x, (MvPolynomial.eval x pOpp) ^ 2 ∂(ballJacobiMeasure d μ) = 0 := by
      have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦
          MvPolynomial.eval x p * MvPolynomial.eval x pOpp) =
          fun x : EuclideanSpace ℝ (Fin d) ↦
            MvPolynomial.eval x pSame * MvPolynomial.eval x pOpp +
              (MvPolynomial.eval x pOpp) ^ 2 := by ext x; rw [hp_sum, map_add]; ring
      have hi1 := continuous_integrable_ballJacobiMeasure hμ
        (continuous_eval_euclidean (pSame * pOpp) |>.congr fun x ↦ map_mul _ _ _)
      have hi2 := continuous_integrable_ballJacobiMeasure hμ
        (continuous_eval_euclidean (pOpp ^ 2) |>.congr fun x ↦ map_pow _ _ _)
      rw [h1, integral_add hi1 hi2, horth_same, zero_add] at horth_p; exact horth_p
    have hpOpp0 : pOpp = 0 := (integral_eval_sq_ballJacobiMeasure_eq_zero_iff hμ pOpp).mp hsq0
    have hsub0 : p - (-1 : ℝ) ^ n • negP = 0 := by
      have := congrArg ((2 : ℝ) • ·) hpOpp0; dsimp only [pOpp] at this
      rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by ring, one_smul, smul_zero] at this
    have := congrArg (((-1 : ℝ) ^ n) • ·) (sub_eq_zero.mp hsub0)
    rw [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow ⟨n, two_mul n⟩, one_smul] at this
    exact this.symm

/-- **Automatic central parity**: `eval (-x) p = (-1)^n * eval x p` for
`p ∈ ballOrthogonalSubmodule d μ n`. -/
theorem eval_neg_of_mem_ballOrthogonalSubmodule {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} {p :
    MvPolynomial (Fin d) ℝ} (hp : p ∈ ballOrthogonalSubmodule d μ n) (x : EuclideanSpace ℝ (Fin
    d)) : MvPolynomial.eval (-x) p = (-1 : ℝ) ^ n * MvPolynomial.eval x p := by
  have h := congrArg (MvPolynomial.eval x) (aeval_neg_X_of_mem_ballOrthogonalSubmodule hμ hp)
  rwa [MvPolynomial.smul_eval, eval_aeval_neg_X] at h

/-- `(d + 1)`-variate paraboloid lift of `p` at degree `n`. -/
def paraboloidBallLift {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    MvPolynomial (Fin d ⊕ Unit) ℝ :=
  ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ Even (n - m)),
    MvPolynomial.rename Sum.inl (MvPolynomial.homogeneousComponent m p) *
      (MvPolynomial.X (Sum.inr ())) ^ ((n - m) / 2)

/-- Definitional unfolding of `paraboloidBallLift`. -/
theorem paraboloidBallLift_def {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    paraboloidBallLift p n = ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ Even (n - m)),
      MvPolynomial.rename Sum.inl (MvPolynomial.homogeneousComponent m p) *
        (MvPolynomial.X (Sum.inr ())) ^ ((n - m) / 2) := by rfl

@[simp] theorem paraboloidBallLift_zero {d : ℕ} (n : ℕ) :
    paraboloidBallLift (0 : MvPolynomial (Fin d) ℝ) n = 0 := by simp [paraboloidBallLift_def]

theorem paraboloidBallLift_add {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    paraboloidBallLift (p + q) n = paraboloidBallLift p n + paraboloidBallLift q n := by
  simp only [paraboloidBallLift_def, map_add, add_mul, Finset.sum_add_distrib]

theorem paraboloidBallLift_smul {d : ℕ} (c : ℝ) (p : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    paraboloidBallLift (c • p) n = c • paraboloidBallLift p n := by
  simp only [paraboloidBallLift_def, map_smul, Algebra.smul_mul_assoc, Finset.smul_sum]

/-- Total degree bound `(paraboloidBallLift p n).totalDegree ≤ n`. -/
theorem totalDegree_paraboloidBallLift_le {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    (paraboloidBallLift p n).totalDegree ≤ n := by
  rw [paraboloidBallLift_def, ← MvPolynomial.mem_restrictTotalDegree]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [MvPolynomial.mem_restrictTotalDegree]; rw [Finset.mem_filter, Finset.mem_range] at hm
  have h1 := (MvPolynomial.totalDegree_rename_le (Sum.inl : Fin d → Fin d ⊕ Unit) _).trans
    (totalDegree_homogeneousComponent_le_self m p)
  have h2 : ((MvPolynomial.X (Sum.inr ()) : MvPolynomial (Fin d ⊕ Unit) ℝ) ^
      ((n - m) / 2)).totalDegree ≤ (n - m) / 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-- Substituting `X (Sum.inr ()) ↦ X (Sum.inr ()) ^ 2` into `paraboloidBallLift p n` yields a
degree-`n` homogeneous polynomial. -/
theorem isHomogeneous_aeval_sq_paraboloidBallLift {d : ℕ} (p : MvPolynomial (Fin d) ℝ) (n : ℕ) :
    (MvPolynomial.aeval (Sum.elim (fun i : Fin d ↦ (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin
    d ⊕ Unit) ℝ)) (fun u : Unit ↦ MvPolynomial.X (Sum.inr u) ^ 2)) (paraboloidBallLift p
    n)).IsHomogeneous n := by
  rw [paraboloidBallLift_def, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hm; obtain ⟨k, hk⟩ := hm.2
  rw [map_mul, map_pow, MvPolynomial.aeval_X, Sum.elim_inr, ← pow_mul,
    show (n - m) / 2 = k by omega, show 2 * k = n - m by omega]
  rw [MvPolynomial.aeval_rename, show (Sum.elim (fun i : Fin d ↦ (MvPolynomial.X (Sum.inl i) :
      MvPolynomial (Fin d ⊕ Unit) ℝ)) (fun u : Unit ↦ MvPolynomial.X (Sum.inr u) ^ 2) ∘
      Sum.inl) = MvPolynomial.X ∘ Sum.inl by ext i; rfl, ← MvPolynomial.rename_eq_aeval]
  have hhom1 := (MvPolynomial.homogeneousComponent_isHomogeneous m p).rename_isHomogeneous
    (f := (Sum.inl : Fin d → Fin d ⊕ Unit))
  have hhom2 : ((MvPolynomial.X (Sum.inr ()) : MvPolynomial (Fin d ⊕ Unit) ℝ) ^
      (n - m)).IsHomogeneous (n - m) := by
    simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℝ (Sum.inr ())).pow (n - m)
  simpa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm.1)] using hhom1.mul hhom2

private lemma homogeneousComponent_eq_zero_of_odd_sub {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ)
    {n m : ℕ} (hm : m ≤ n) (hodd : ¬ Even (n - m)) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ ballOrthogonalSubmodule d μ n) : MvPolynomial.homogeneousComponent m p = 0 := by
  have hc := congrArg (MvPolynomial.homogeneousComponent m)
    (aeval_neg_X_of_mem_ballOrthogonalSubmodule hμ hp)
  have hdec := (MvPolynomial.sum_homogeneousComponent p).symm
  have hlhs : MvPolynomial.homogeneousComponent m
      (MvPolynomial.aeval (fun i : Fin d ↦ (-MvPolynomial.X i : MvPolynomial (Fin d) ℝ)) p) =
      (-1 : ℝ) ^ m • MvPolynomial.homogeneousComponent m p := by
    conv_lhs => rw [hdec, map_sum, map_sum]
    simp_rw [aeval_neg_X_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ p),
      LinearMap.map_smul,
      MvPolynomial.homogeneousComponent_of_mem
        (MvPolynomial.homogeneousComponent_isHomogeneous _ p)]
    by_cases hlt : m < p.totalDegree + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · rw [MvPolynomial.homogeneousComponent_eq_zero m p (by omega), smul_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; simp [show m ≠ k by omega]
  rw [hlhs, LinearMap.map_smul, show (-1 : ℝ) ^ m = -((-1 : ℝ) ^ n) by
      rw [(Nat.add_sub_of_le hm).symm, pow_add, (Nat.not_even_iff_odd.mp hodd).neg_one_pow]; ring,
    neg_smul] at hc
  have hc2 := congrArg (((-1 : ℝ) ^ n) • ·) hc
  simp only [smul_neg, smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow ⟨n, two_mul n⟩,
    one_smul] at hc2
  have htwo : (2 : ℝ) • MvPolynomial.homogeneousComponent m p = 0 := by
    rw [two_smul]; nth_rw 1 [← hc2]; exact neg_add_cancel _
  simpa [smul_smul] using congrArg ((2⁻¹ : ℝ) • ·) htwo

/-- Evaluation of `paraboloidBallLift p n` at `(x, s^2)` (`s ≠ 0`). -/
theorem eval_paraboloidBallLift_sq {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} {p : MvPolynomial
    (Fin d) ℝ} (hp : p ∈ ballOrthogonalSubmodule d μ n) (x : EuclideanSpace ℝ (Fin d)) {s : ℝ} (hs
    : s ≠ 0) : MvPolynomial.eval (Sum.elim (⇑x) (fun _ : Unit ↦ s ^ 2)) (paraboloidBallLift p n) =
    s ^ n * MvPolynomial.eval (⇑(s⁻¹ • x)) p := by
  have hp_deg := mem_polyLeSubmodule.mp (ballOrthogonalSubmodule_le_polyLeSubmodule d μ n hp)
  have hsum_p : p = ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ Even (n - m)),
      MvPolynomial.homogeneousComponent m p := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [Finset.sum_filter, Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hp_deg 1))
      fun m _ hm ↦ MvPolynomial.homogeneousComponent_eq_zero m p
        (by simp only [Finset.mem_range, not_lt] at hm; omega)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; split_ifs with hev
    · rfl
    · exact homogeneousComponent_eq_zero_of_odd_sub hμ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hev hp
  rw [paraboloidBallLift_def, map_sum]; conv_rhs => rw [hsum_p, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hm; obtain ⟨k, hk⟩ := hm.2
  rw [map_mul, map_pow, MvPolynomial.eval_X, Sum.elim_inr, MvPolynomial.eval_rename,
    show (Sum.elim (⇑x) (fun _ : Unit ↦ s ^ 2) ∘ Sum.inl) = ⇑x by ext i; rfl,
    show ⇑(s⁻¹ • x) = s⁻¹ • ⇑x from rfl,
    (MvPolynomial.homogeneousComponent_isHomogeneous m p).eval_smul,
    show (n - m) / 2 = k by omega, ← pow_mul, ← (by omega : m + 2 * k = n), pow_add, inv_pow]
  field_simp [hs]

/-- Evaluation of `paraboloidBallLift p n` on the paraboloid interior (`0 < t`). -/
theorem eval_paraboloidBallLift {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ} {p : MvPolynomial (Fin
    d) ℝ} (hp : p ∈ ballOrthogonalSubmodule d μ n) (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0
    < t) : MvPolynomial.eval (Sum.elim (⇑x) (fun _ : Unit ↦ t)) (paraboloidBallLift p n) = t ^ ((n
    : ℝ) / 2) * MvPolynomial.eval (⇑((Real.sqrt t)⁻¹ • x)) p := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [← hsq]; (conv_lhs => rw [eval_paraboloidBallLift_sq hμ hp x hs]); rw [hsq]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ n, ← Real.rpow_mul ht.le]; congr 1; ring

/-- At `t = 1`, `paraboloidBallLift p n` evaluates to `eval x p`. -/
@[simp] theorem eval_paraboloidBallLift_one {d : ℕ} {μ : ℝ} (hμ : -1 / 2 < μ) {n : ℕ}
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ ballOrthogonalSubmodule d μ n)
    (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval (Sum.elim (⇑x) (fun _ : Unit ↦ (1 : ℝ))) (paraboloidBallLift p n) =
      MvPolynomial.eval x p := by rw [eval_paraboloidBallLift hμ hp x zero_lt_one]; simp

private lemma integrable_finset_sum_real {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_real s hs), ih hs]

private lemma tailMom_of_not_even {d : ℕ} (ν : ℝ) {s : Fin (d + 1) →₀ ℕ} (hodd : ¬ Even (∑ j : Fin
    d, s j.succ)) : (∫ u : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, (u j) ^ (s j.succ))
    ∂(ballJacobiMeasure d ν)) = 0 := by
  let N : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
  have hmp := measurePreserving_linearIsometryEquiv_ballJacobiMeasure ν N
  have hint := hmp.integral_comp N.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun u : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (u j) ^ (s j.succ))
  change (∫ u : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, ((-u) j) ^ (s j.succ))
    ∂(ballJacobiMeasure d ν)) = _ at hint
  have hanti (u : EuclideanSpace ℝ (Fin d)) :
      (∏ j : Fin d, ((-u) j) ^ (s j.succ)) = -(∏ j : Fin d, (u j) ^ (s j.succ)) := by
    have h1 : (∏ j : Fin d, ((-u) j) ^ (s j.succ)) =
        ∏ j : Fin d, (-1 : ℝ) ^ (s j.succ) * (u j) ^ (s j.succ) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [show (-u) j = (-1 : ℝ) * u j by simp, mul_pow]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      (Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_one_mul]
  simp_rw [hanti, integral_neg] at hint; linarith

/-- Univariate polynomial representing the perpendicular unit-ball slice average of `P`. -/
def sliceMarginalPoly {d : ℕ} (ν : ℝ) (P : MvPolynomial (Fin (d + 1)) ℝ) : ℝ[X] := by
  classical
  exact ∑ s ∈ P.support, if Even (∑ j : Fin d, s j.succ) then
    Polynomial.C (P.coeff s * ∫ u : EuclideanSpace ℝ (Fin d),
      (∏ j : Fin d, (u j) ^ (s j.succ)) ∂(ballJacobiMeasure d ν)) * Polynomial.X ^ (s 0) *
      (1 - Polynomial.X ^ 2) ^ ((∑ j : Fin d, s j.succ) / 2)
  else 0

/-- Definitional unfolding of `sliceMarginalPoly`. -/
theorem sliceMarginalPoly_def {d : ℕ} (ν : ℝ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    sliceMarginalPoly ν P = by
      classical
      exact ∑ s ∈ P.support, if Even (∑ j : Fin d, s j.succ) then
        Polynomial.C (P.coeff s * ∫ u : EuclideanSpace ℝ (Fin d),
          (∏ j : Fin d, (u j) ^ (s j.succ)) ∂(ballJacobiMeasure d ν)) * Polynomial.X ^ (s 0) *
          (1 - Polynomial.X ^ 2) ^ ((∑ j : Fin d, s j.succ) / 2)
      else 0 := by rfl

/-- Degree bound `(sliceMarginalPoly ν P).natDegree ≤ P.totalDegree`. -/
theorem natDegree_sliceMarginalPoly_le {d : ℕ} (ν : ℝ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    (sliceMarginalPoly ν P).natDegree ≤ P.totalDegree := by
  classical
  rw [sliceMarginalPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]; split_ifs with hev
  · obtain ⟨l, hl⟩ := hev
    have h12 : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hpow : ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ ((∑ j : Fin d, s j.succ) / 2)).natDegree ≤
        2 * ((∑ j : Fin d, s j.succ) / 2) := (Polynomial.natDegree_pow_le).trans
          (by simpa [mul_comm] using Nat.mul_le_mul_left ((∑ j : Fin d, s j.succ) / 2) h12)
    have hcx : (Polynomial.C (P.coeff s * ∫ u : EuclideanSpace ℝ (Fin d), (∏ j : Fin d, (u j) ^ (s
        j.succ)) ∂(ballJacobiMeasure d ν)) * Polynomial.X ^ (s 0)).natDegree ≤ s 0 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
    have hsum_deg : s 0 + ∑ j : Fin d, s j.succ ≤ P.totalDegree := by
      have htot : s.sum (fun _ e ↦ e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun t : Fin (d + 1) →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
      rwa [Finsupp.sum_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ rfl),
        Fin.sum_univ_succ] at htot
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  · simp

/-- Evaluation of `sliceMarginalPoly ν P` at `t ∈ [-1, 1]` equals the slice integral of `P`. -/
theorem eval_sliceMarginalPoly {d : ℕ} {ν : ℝ} (hν : -1 / 2 < ν) (P : MvPolynomial (Fin (d + 1))
    ℝ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : (sliceMarginalPoly ν P).eval t = ∫ u,
    MvPolynomial.eval (ballCons d (t, Real.sqrt (1 - t ^ 2) • u)) P ∂(ballJacobiMeasure d ν) := by
  classical
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  set S := Real.sqrt (1 - t ^ 2)
  have hSsq : S ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht2
  have hmon (s : Fin (d + 1) →₀ ℕ) (u : EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval (ballCons d
      (t, S • u)) (MvPolynomial.monomial s (P.coeff s)) = (P.coeff s * t ^ (s 0) * S ^ (∑ j : Fin
      d, s j.succ)) * (∏ j : Fin d, (u j) ^ (s j.succ)) := by
    rw [MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_succ, ballCons_zero]
    have htail : (∏ j : Fin d, (ballCons d (t, S • u) j.succ) ^ (s j.succ)) =
        S ^ (∑ j : Fin d, s j.succ) * ∏ j : Fin d, (u j) ^ (s j.succ) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [ballCons_succ, PiLp.smul_apply, smul_eq_mul, mul_pow]
    rw [htail]; ring
  have hint_tail (s : Fin (d + 1) →₀ ℕ) : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin
      d, (u j) ^ (s j.succ)) (ballJacobiMeasure d ν) := by
    refine (continuous_integrable_ballJacobiMeasure hν
      (continuous_eval_euclidean (∏ j : Fin d, MvPolynomial.X j ^ (s j.succ)))).congr
      (ae_of_all _ fun u ↦ ?_)
    simp [map_prod]
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  simp_rw [map_sum, hmon]; rw [integral_finset_sum_real _ fun s _ ↦ (hint_tail s).const_mul _]
  rw [sliceMarginalPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp_rw [Polynomial.coe_evalRingHom]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul]; split_ifs with hev
  · obtain ⟨l, hl⟩ := hev
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    rw [show (∑ j : Fin d, s j.succ) / 2 = l by omega,
      show ∑ j : Fin d, s j.succ = 2 * l by omega, pow_mul S 2 l, hSsq]; ring
  · rw [tailMom_of_not_even ν hev, mul_zero, Polynomial.eval_zero]

/-- At `t = 1`, `sliceMarginalPoly ν P` evaluates to `eval (EuclideanSpace.single 0 1) P`. -/
@[simp] theorem eval_one_sliceMarginalPoly {d : ℕ} {ν : ℝ} (hν : -1 / 2 < ν)
    (P : MvPolynomial (Fin (d + 1)) ℝ) :
    (sliceMarginalPoly ν P).eval 1 = MvPolynomial.eval (EuclideanSpace.single 0 1) P := by
  have : IsProbabilityMeasure (ballJacobiMeasure d ν) :=
    isProbabilityMeasure_ballJacobiMeasure d hν
  rw [eval_sliceMarginalPoly hν P ⟨by norm_num, le_rfl⟩]
  have h1 : ∀ u : EuclideanSpace ℝ (Fin d),
      ballCons d ((1 : ℝ), Real.sqrt (1 - (1 : ℝ) ^ 2) • u) = EuclideanSpace.single 0 1 :=
    fun u ↦ by rw [one_pow, sub_self, Real.sqrt_zero, zero_smul, ballCons_one_zero]
  simp_rw [h1]; rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
end OrthogonalSubmodules
end UnitBallJacobi
