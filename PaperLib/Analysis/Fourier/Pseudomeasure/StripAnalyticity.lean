/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Pseudomeasure.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Analytic.InfiniteSum
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Strip Analyticity and Exponential Fourier Decay on Tori

This module establishes the multidimensional periodic Paley--Wiener / Reed--Simon strip analyticity
equivalence for vector-valued periodic distributions `Fourier.PeriodicDist d E` on the
$2\pi$-periodic $d$-torus `Fourier.TwoPiTorus d`: exponential decay of Fourier coefficients at rate
$R > 0$ is equivalent to $2\pi\mathbb{Z}^d$-periodic holomorphic extendability on the open complex
Euclidean tube `Fourier.periodicStrip d R` of width $R$, with convergent Taylor power series on
complex and real Euclidean balls of full radius $R$ and sharpness at $\|\mathrm{Im}(z)\|_2 = R$.

## Main declarations

* `Fourier.imVec`, `Fourier.ofRealVec`, `Fourier.periodicStrip`, `Fourier.HasExpFourierDecay`,
  `Fourier.HasExpFourierDecay.mono`, `Fourier.hasExpFourierDecay_of_exp_mul_rpow_le`:
  imaginary-part projection on `CVec d`, isometric embedding of `EuclideanSpace ℝ (Fin d)`, open
  Euclidean tube $\mathcal{S}_R = \{z \in \mathbb{C}^d : \|\mathrm{Im}(z)\|_2 < R\}$, exponential
  Fourier decay predicate at rate $R > 0$, monotonicity, and weighted pseudomeasure bridge.
* `Fourier.evalTorus`, `Fourier.evalTorus_integrable`, `Fourier.fourierCoeffDist_evalTorus`,
  `Fourier.ofIntegrableFun_evalTorus`, `Fourier.holomorphicExt`,
  `Fourier.HasExpFourierDecay.exists_hasFPowerSeriesOnBall_holomorphicExt`,
  `Fourier.HasExpFourierDecay.analyticOnNhd_holomorphicExt`,
  `Fourier.HasExpFourierDecay.differentiableOn_holomorphicExt`,
  `Fourier.HasExpFourierDecay.exists_hasFPowerSeriesOnBall_evalTorus_twoPiQuot`,
  `Fourier.realEvalTorus`, `Fourier.ofRealVec_realEvalTorus`,
  `Fourier.HasExpFourierDecay.exists_hasFPowerSeriesOnBall_realEvalTorus_twoPiQuot`:
  classical Fourier synthesis, $2\pi\mathbb{Z}^d$-periodic holomorphic extension on
  `periodicStrip d R`, convergent Taylor series on complex/real balls of radius $R$, and
  real-analytic specialization under `IsRealVecDist`.
* `Fourier.twoPiLift`, `Fourier.norm_fourierCoeffDist_comp_twoPiLift_le`,
  `Fourier.hasExpFourierDecay_of_differentiableOn_periodicStrip`,
  `Fourier.hasExpFourierDecay_iff_exists_differentiableOn_periodicStrip`:
  periodic Cauchy contour-shift converse and full Reed--Simon equivalence.
* `Fourier.sharpStripDist`, `Fourier.hasExpFourierDecay_sharpStripDist`,
  `Fourier.not_hasExpFourierDecay_sharpStripDist_of_gt`,
  `Fourier.tendsto_norm_holomorphicExt_sharpStripDist_atTop`,
  `Fourier.not_bddAbove_norm_holomorphicExt_sharpStripDist`,
  `Fourier.not_exists_continuousOn_ext_sharpStripDist`:
  boundary-pole sharpness witness on `d ≥ 1` with blow-up at $z_* = -i R e_0 \in \partial
  \mathcal{S}_R$.

## References

* David M. Ambrose, Milton C. Lopes Filho, Helena J. Nussenzveig Lopes, *Improved regularity and
  analyticity of Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the
  torus*, arXiv:2402.01038 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace NNReal Real

namespace Fourier

/-! ### 1. Complex Periodic Tube Domain and Exponential Fourier Decay -/

section StripDefs

/-- Coordinatewise imaginary-part vector $\mathrm{Im}(z) \in \mathbb{R}^d$ of `z : CVec d`. -/
def imVec {d : ℕ} (z : CVec d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (z.ofLp j).im

theorem imVec_def {d : ℕ} (z : CVec d) :
    imVec z = WithLp.toLp 2 fun j : Fin d ↦ (z.ofLp j).im := rfl

@[simp, grind =] theorem imVec_apply {d : ℕ} (z : CVec d) (j : Fin d) :
    (imVec z).ofLp j = (z.ofLp j).im := rfl

@[simp] theorem imVec_zero {d : ℕ} : imVec (0 : CVec d) = 0 := by ext j; simp

@[simp] theorem imVec_add {d : ℕ} (z w : CVec d) : imVec (z + w) = imVec z + imVec w := by
  ext j; simp

@[simp] theorem imVec_neg {d : ℕ} (z : CVec d) : imVec (-z) = -imVec z := by ext j; simp

@[simp] theorem imVec_sub {d : ℕ} (z w : CVec d) : imVec (z - w) = imVec z - imVec w := by
  ext j; simp

/-- Isometric $\mathbb{R}$-linear embedding of `EuclideanSpace ℝ (Fin d)` into `CVec d`. -/
def ofRealVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : CVec d :=
  WithLp.toLp 2 fun j : Fin d ↦ (x.ofLp j : ℂ)

theorem ofRealVec_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ofRealVec x = WithLp.toLp 2 fun j : Fin d ↦ (x.ofLp j : ℂ) := rfl

@[simp, grind =] theorem ofRealVec_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (ofRealVec x).ofLp j = (x.ofLp j : ℂ) := rfl

@[simp] theorem ofRealVec_zero {d : ℕ} : ofRealVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext j; simp

@[simp] theorem ofRealVec_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ofRealVec (x + y) = ofRealVec x + ofRealVec y := by ext j; simp

@[simp] theorem ofRealVec_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ofRealVec (-x) = -ofRealVec x := by ext j; simp

@[simp] theorem ofRealVec_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ofRealVec (x - y) = ofRealVec x - ofRealVec y := by ext j; simp

@[simp] theorem ofRealVec_smul {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ofRealVec (r • x) = (r : ℂ) • ofRealVec x := by ext j; simp [Complex.real_smul]

@[simp] theorem imVec_ofRealVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    imVec (ofRealVec x) = 0 := by ext j; simp

@[simp] theorem imVec_smul_ofRealVec {d : ℕ} (ζ : ℂ) (y : EuclideanSpace ℝ (Fin d)) :
    imVec (ζ • ofRealVec y) = ζ.im • y := by ext j; simp

/-- `imVec` is a norm contraction on `CVec d`. -/
theorem norm_imVec_le {d : ℕ} (z : CVec d) : ‖imVec z‖ ≤ ‖z‖ := by
  have hsq : ‖imVec z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun j _ ↦ sq_le_sq.2 <| by
      rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_im_le_norm (z.ofLp j)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg z)).2

/-- `ofRealVec` preserves the Euclidean $\ell^2$ norm. -/
@[simp] theorem norm_ofRealVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ‖ofRealVec x‖ = ‖x‖ := by
  have hsq : ‖ofRealVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]; simp
  nlinarith [sq_abs (‖ofRealVec x‖), sq_abs (‖x‖), norm_nonneg (ofRealVec x), norm_nonneg x]

private def ofRealVecLI (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] CVec d :=
  { toFun := ofRealVec, map_add' := ofRealVec_add,
    map_smul' := fun r x ↦ by rw [ofRealVec_smul]; rfl, norm_map' := norm_ofRealVec }

private def rePartCLM (d : ℕ) : CVec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun j ↦ (z.ofLp j).re
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
    1 fun z ↦ by
      rw [one_mul]; refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg z)).2
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun j _ ↦ sq_le_sq.2 <| by
        rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm (z.ofLp j)

private def imVecCLM (d : ℕ) : CVec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := imVec, map_add' := imVec_add, map_smul' := fun _ _ ↦ by ext j; simp }
    1 fun z ↦ by simpa using norm_imVec_le z

@[fun_prop] theorem continuous_imVec {d : ℕ} : Continuous (imVec (d := d)) :=
  (imVecCLM d).continuous

@[fun_prop] theorem continuous_ofRealVec {d : ℕ} : Continuous (ofRealVec (d := d)) :=
  (ofRealVecLI d).continuous

/-- The open complex Euclidean tube domain (periodic strip)
$\mathcal{S}_R = \{z \in \mathbb{C}^d : \|\mathrm{Im}(z)\|_2 < R\}$ of width $R$. -/
def periodicStrip (d : ℕ) (R : ℝ) : Set (CVec d) := { z : CVec d | ‖imVec z‖ < R }

theorem periodicStrip_def (d : ℕ) (R : ℝ) : periodicStrip d R = { z : CVec d | ‖imVec z‖ < R } :=
  rfl

@[simp, grind =] theorem mem_periodicStrip_iff {d : ℕ} {R : ℝ} {z : CVec d} :
    z ∈ periodicStrip d R ↔ ‖imVec z‖ < R := Iff.rfl

theorem periodicStrip_mono {d : ℕ} {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    periodicStrip d R₁ ⊆ periodicStrip d R₂ := fun _ hz ↦ lt_of_lt_of_le hz h

/-- `periodicStrip d R` is an open subset of `CVec d`. -/
theorem isOpen_periodicStrip (d : ℕ) (R : ℝ) : IsOpen (periodicStrip d R) :=
  isOpen_lt (continuous_norm.comp continuous_imVec) continuous_const

/-- `periodicStrip d R` is a convex subset of `CVec d`. -/
theorem convex_periodicStrip (d : ℕ) (R : ℝ) : Convex ℝ (periodicStrip d R) := by
  have heq : periodicStrip d R = imVecCLM d ⁻¹' Metric.ball 0 R := by ext z; simp [imVecCLM]
  rw [heq]; exact (convex_ball 0 R).linear_preimage (imVecCLM d).toLinearMap

/-- Every real vector `ofRealVec x` belongs to `periodicStrip d R` when `0 < R`. -/
theorem ofRealVec_mem_periodicStrip {d : ℕ} {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin d)) : ofRealVec x ∈ periodicStrip d R := by simpa using hR

/-- Real translations preserve membership in `periodicStrip d R`. -/
theorem add_ofRealVec_mem_periodicStrip_iff {d : ℕ} {R : ℝ} (z : CVec d)
    (x : EuclideanSpace ℝ (Fin d)) :
    z + ofRealVec x ∈ periodicStrip d R ↔ z ∈ periodicStrip d R := by simp

/-- $2\pi\mathbb{Z}^d$ lattice translations preserve membership in `periodicStrip d R`. -/
theorem add_two_pi_intVec_mem_periodicStrip_iff {d : ℕ} {R : ℝ} (z : CVec d)
    (m : Fin d → ℤ) :
    z + (2 * π : ℂ) • ofRealVec (intVec m) ∈ periodicStrip d R ↔ z ∈ periodicStrip d R := by
  rw [show (2 * π : ℂ) • ofRealVec (intVec m) = ofRealVec ((2 * π) • intVec m) by simp,
    add_ofRealVec_mem_periodicStrip_iff]

/-- Every open complex Euclidean ball $B_{\mathbb{C}^d}(x_0, R)$ centered at a real vector lies
inside `periodicStrip d R`. -/
theorem ball_ofRealVec_subset_periodicStrip {d : ℕ} {R : ℝ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    Metric.ball (ofRealVec x₀) R ⊆ periodicStrip d R := fun z hz ↦ by
  rw [mem_ball, dist_eq_norm] at hz
  rw [mem_periodicStrip_iff, ← sub_zero (imVec z), ← imVec_ofRealVec x₀, ← imVec_sub]
  exact (norm_imVec_le _).trans_lt hz

end StripDefs

section DecayPredicate

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Exponential Fourier coefficient decay at rate $R > 0$ for `u : PeriodicDist d E`: $R > 0$ and
for every $0 < \rho < R$ there exists $C \ge 0$ with $\|\hat{u}(k)\|_E \le C e^{-\rho |k|}$ for all
$k \in \mathbb{Z}^d \setminus \{0\}$. -/
def HasExpFourierDecay (R : ℝ) (u : PeriodicDist d E) : Prop :=
  0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin d → ℤ, k ≠ 0 →
      ‖fourierCoeffDist u k‖ ≤ C * Real.exp (-ρ * ‖intVec k‖)

theorem hasExpFourierDecay_def (R : ℝ) (u : PeriodicDist d E) :
    HasExpFourierDecay R u = (0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin d → ℤ, k ≠ 0 →
        ‖fourierCoeffDist u k‖ ≤ C * Real.exp (-ρ * ‖intVec k‖)) := rfl

@[simp, grind =] theorem hasExpFourierDecay_iff {R : ℝ} {u : PeriodicDist d E} :
    HasExpFourierDecay R u ↔ 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin d → ℤ, k ≠ 0 →
        ‖fourierCoeffDist u k‖ ≤ C * Real.exp (-ρ * ‖intVec k‖) := Iff.rfl

theorem HasExpFourierDecay.pos {R : ℝ} {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) :
    0 < R := hu.1

theorem HasExpFourierDecay.exists_bound_forall {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) {ρ : ℝ} (hρ0 : 0 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin d → ℤ,
      ‖fourierCoeffDist u k‖ ≤ C * Real.exp (-ρ * ‖intVec k‖) := by
  obtain ⟨C, hC, hk⟩ := hu.2 ρ hρ0 hρR
  refine ⟨max C ‖fourierCoeffDist u 0‖, hC.trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp
  · exact (hk k hk0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

theorem hasExpFourierDecay_iff_forall {R : ℝ} {u : PeriodicDist d E} :
    HasExpFourierDecay R u ↔ 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin d → ℤ,
        ‖fourierCoeffDist u k‖ ≤ C * Real.exp (-ρ * ‖intVec k‖) :=
  ⟨fun hu ↦ ⟨hu.pos, fun _ hρ0 hρR ↦ hu.exists_bound_forall hρ0 hρR⟩,
    fun ⟨hR, h⟩ ↦ ⟨hR, fun ρ hρ0 hρR ↦ let ⟨C, hC, hk⟩ := h ρ hρ0 hρR; ⟨C, hC, fun k _ ↦ hk k⟩⟩⟩

/-- Monotonicity of `HasExpFourierDecay` with respect to $0 < R' \le R$. -/
theorem HasExpFourierDecay.mono {R R' : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) (hR'0 : 0 < R') (hR'R : R' ≤ R) :
    HasExpFourierDecay R' u :=
  ⟨hR'0, fun ρ hρ0 hρR' ↦ hu.2 ρ hρ0 (lt_of_lt_of_le hρR' hR'R)⟩

/-- **Pseudomeasure bridge to `HasExpFourierDecay`**: if $|k|^a e^{R|k|} \|\hat{u}(k)\|_E \le M$ for
all $k \neq 0$ with $R > 0$, $a \ge 0$, and $M \ge 0$, then `HasExpFourierDecay R u`. -/
theorem hasExpFourierDecay_of_exp_mul_rpow_le {R a M : ℝ} {u : PeriodicDist d E}
    (hR : 0 < R) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (h : ∀ k : Fin d → ℤ, k ≠ 0 →
      ‖intVec k‖ ^ a * Real.exp (R * ‖intVec k‖) * ‖fourierCoeffDist u k‖ ≤ M) :
    HasExpFourierDecay R u := by
  refine ⟨hR, fun ρ _ hρR ↦ ⟨M, hM, fun k hk ↦ ?_⟩⟩
  have h1 : 1 ≤ ‖intVec k‖ ^ a := Real.one_le_rpow (one_le_norm_intVec_of_ne_zero hk) ha
  have hexp : Real.exp (ρ * ‖intVec k‖) ≤ Real.exp (R * ‖intVec k‖) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hρR.le (norm_nonneg _))
  have hprod : Real.exp (ρ * ‖intVec k‖) * ‖fourierCoeffDist u k‖ ≤ M :=
    (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans <|
      (le_mul_of_one_le_left (by positivity) h1).trans
        ((mul_assoc (‖intVec k‖ ^ a) (Real.exp (R * ‖intVec k‖)) ‖fourierCoeffDist u k‖).symm ▸
          h k hk)
  calc ‖fourierCoeffDist u k‖
      = (Real.exp (ρ * ‖intVec k‖) * ‖fourierCoeffDist u k‖) * Real.exp (-ρ * ‖intVec k‖) := by
        rw [mul_right_comm, ← Real.exp_add]; simp
    _ ≤ M * Real.exp (-ρ * ‖intVec k‖) := mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le

/-- Applying the exponential Fourier multiplier $e^{-R|D|}$ to any zero-mean pseudomeasure in
$PM^a_0$ ($a \ge 0$, $R > 0$) yields a periodic distribution with `HasExpFourierDecay R`. -/
theorem hasExpFourierDecay_periodicExpNegAbsDDist [CompleteSpace E] {R a : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (f : ZeroMeanPM d E a) :
    HasExpFourierDecay R (periodicExpNegAbsDDist hR.le f.toDist) := by
  refine hasExpFourierDecay_of_exp_mul_rpow_le hR ha (norm_nonneg f) fun k hk ↦ ?_
  rw [fourierCoeffDist_periodicExpNegAbsDDist, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖intVec k‖ ^ a * Real.exp (R * ‖intVec k‖) *
        (Real.exp (-R * ‖intVec k‖) * ‖fourierCoeffDist f.toDist k‖)
      = ‖intVec k‖ ^ a * Real.exp (R * ‖intVec k‖ + -R * ‖intVec k‖) *
          ‖fourierCoeffDist f.toDist k‖ := by rw [Real.exp_add]; ring
    _ = ‖intVec k‖ ^ a * ‖fourierCoeffDist f.toDist k‖ := by simp
    _ ≤ ‖f‖ := mul_norm_fourierCoeff_le_norm f hk

end DecayPredicate

/-! ### 2. Forward Strip Analyticity, Classical Synthesis, and Radius-`R` Power Series -/

section ForwardAnalyticity

private theorem hasSum_pow_div_factorial (t : ℝ) :
    HasSum (fun n : ℕ ↦ t ^ n / n.factorial) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) t).congr_fun fun n ↦ by
    simp only [smul_eq_mul]; rw [div_eq_mul_inv]; ring

private theorem pow_mul_exp_neg_mul_le {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (p : ℕ) :
    s ^ p * Real.exp (-δ * s) ≤ (p.factorial : ℝ) * δ⁻¹ ^ p := by
  have hterm : (δ * s) ^ p / p.factorial ≤ Real.exp (δ * s) :=
    le_hasSum (hasSum_pow_div_factorial (δ * s)) p fun _ _ ↦ by positivity
  have hp_pos : (0 : ℝ) < p.factorial := Nat.cast_pos.2 p.factorial_pos
  have hpow : δ ^ p * (s ^ p * Real.exp (-δ * s)) ≤ p.factorial := by
    calc δ ^ p * (s ^ p * Real.exp (-δ * s))
        = (p.factorial : ℝ) * (((δ * s) ^ p / p.factorial) * Real.exp (-δ * s)) := by
          rw [mul_pow]; field_simp [hp_pos.ne']
      _ ≤ (p.factorial : ℝ) * (Real.exp (δ * s) * Real.exp (-δ * s)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le) hp_pos.le
      _ = p.factorial := by rw [← Real.exp_add]; simp
  calc s ^ p * Real.exp (-δ * s)
      = δ⁻¹ ^ p * (δ ^ p * (s ^ p * Real.exp (-δ * s))) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ.ne', one_pow, one_mul]
    _ ≤ δ⁻¹ ^ p * p.factorial := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (p.factorial : ℝ) * δ⁻¹ ^ p := mul_comm _ _

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Exponential-polynomial mode summability**: under `HasExpFourierDecay R u`, for every
$N \in \mathbb{N}$ and $r < R$,
$\sum_{k \in \mathbb{Z}^d} |k|^N e^{r|k|} \|\hat{u}(k)\|_E < \infty$. -/
theorem HasExpFourierDecay.summable_pow_mul_exp_mul_norm {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) (N : ℕ) {r : ℝ} (hr : r < R) :
    Summable fun k : Fin d → ℤ ↦
      ‖intVec k‖ ^ N * Real.exp (r * ‖intVec k‖) * ‖fourierCoeffDist u k‖ := by
  have hR : 0 < R := hu.pos
  set r₀ : ℝ := max r 0 with hr₀_def
  have hr₀R : r₀ < R := max_lt hr hR
  have hr₀_nonneg : 0 ≤ r₀ := le_max_right r 0
  set ρ : ℝ := (r₀ + R) / 2 with hρ_def
  have hρ0 : 0 < ρ := by linarith
  have hρR : ρ < R := by linarith
  set δ : ℝ := (ρ - r₀) / 2 with hδ_def
  have hδ : 0 < δ := by linarith
  obtain ⟨C, hC, hck⟩ := hu.exists_bound_forall hρ0 hρR
  set M₁ : ℝ := (N.factorial : ℝ) * δ⁻¹ ^ N
  set M₂ : ℝ := Real.exp δ * (((d + 1).factorial : ℝ) * δ⁻¹ ^ (d + 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((TauCeti.summable_pi_int_one_add_norm_pow_inv
      (d := Fin d) (Nat.lt_succ_self _)).mul_left (C * M₁ * M₂))
  have hb1 : ‖intVec k‖ ^ N * Real.exp (-δ * ‖intVec k‖) ≤ M₁ :=
    pow_mul_exp_neg_mul_le hδ (norm_nonneg _) N
  have hb2 : (1 + ‖k‖) ^ (Fintype.card (Fin d) + 1) * Real.exp (-δ * ‖intVec k‖) ≤ M₂ := by
    rw [Fintype.card_fin]
    have hle : 1 + ‖k‖ ≤ 1 + ‖intVec k‖ := by linarith [norm_pi_le_norm_intVec k]
    calc (1 + ‖k‖) ^ (d + 1) * Real.exp (-δ * ‖intVec k‖)
        ≤ (1 + ‖intVec k‖) ^ (d + 1) * (Real.exp δ * Real.exp (-δ * (1 + ‖intVec k‖))) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hle _) ?_ (Real.exp_pos _).le
            (by positivity)
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ = Real.exp δ * ((1 + ‖intVec k‖) ^ (d + 1) * Real.exp (-δ * (1 + ‖intVec k‖))) := by ring
      _ ≤ M₂ := mul_le_mul_of_nonneg_left
          (pow_mul_exp_neg_mul_le hδ (by positivity) (d + 1)) (Real.exp_pos _).le
  have hb2' : Real.exp (-δ * ‖intVec k‖) ≤ M₂ * ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have hexp_le : Real.exp (r * ‖intVec k‖) * Real.exp (-ρ * ‖intVec k‖) ≤
      Real.exp (-δ * ‖intVec k‖) * Real.exp (-δ * ‖intVec k‖) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have hrr₀ : r * ‖intVec k‖ ≤ r₀ * ‖intVec k‖ :=
      mul_le_mul_of_nonneg_right (le_max_left r 0) (norm_nonneg _)
    have hrel : r₀ - ρ = -2 * δ := by rw [hδ_def]; ring
    nlinarith [norm_nonneg (intVec k)]
  calc ‖intVec k‖ ^ N * Real.exp (r * ‖intVec k‖) * ‖fourierCoeffDist u k‖
      ≤ ‖intVec k‖ ^ N * Real.exp (r * ‖intVec k‖) * (C * Real.exp (-ρ * ‖intVec k‖)) :=
        mul_le_mul_of_nonneg_left (hck k) (by positivity)
    _ = C * ‖intVec k‖ ^ N * (Real.exp (r * ‖intVec k‖) * Real.exp (-ρ * ‖intVec k‖)) := by ring
    _ ≤ C * ‖intVec k‖ ^ N * (Real.exp (-δ * ‖intVec k‖) * Real.exp (-δ * ‖intVec k‖)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = C * (‖intVec k‖ ^ N * Real.exp (-δ * ‖intVec k‖)) * Real.exp (-δ * ‖intVec k‖) := by ring
    _ ≤ C * M₁ * (M₂ * ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb1 hC) hb2' (Real.exp_pos _).le
          (mul_nonneg hC (by positivity))
    _ = C * M₁ * M₂ * ((1 + ‖k‖) ^ (Fintype.card (Fin d) + 1))⁻¹ := by ring

theorem HasExpFourierDecay.summable_exp_mul_norm {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) {r : ℝ} (hr : r < R) :
    Summable fun k : Fin d → ℤ ↦ Real.exp (r * ‖intVec k‖) * ‖fourierCoeffDist u k‖ := by
  simpa using hu.summable_pow_mul_exp_mul_norm 0 hr

theorem HasExpFourierDecay.summable_pow_mul_norm {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) (N : ℕ) :
    Summable fun k : Fin d → ℤ ↦ ‖intVec k‖ ^ N * ‖fourierCoeffDist u k‖ := by
  simpa using hu.summable_pow_mul_exp_mul_norm N hu.pos

/-- Exponential Fourier decay implies Wiener ($\ell^1$) summability of the Fourier coefficients. -/
theorem HasExpFourierDecay.summable_norm_fourierCoeffDist {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) :
    Summable fun k : Fin d → ℤ ↦ ‖fourierCoeffDist u k‖ := by
  simpa using hu.summable_pow_mul_norm 0

/-- Classical pointwise Fourier series synthesis
$f_{\mathbb{T}}(x) = \sum_{k \in \mathbb{Z}^d} e_k(x)\,\hat{u}(k)$ on `TwoPiTorus d`. -/
def evalTorus (u : PeriodicDist d E) (x : TwoPiTorus d) : E :=
  ∑' k : Fin d → ℤ, twoPiChar k x • fourierCoeffDist u k

theorem evalTorus_def (u : PeriodicDist d E) (x : TwoPiTorus d) :
    evalTorus u x = ∑' k : Fin d → ℤ, twoPiChar k x • fourierCoeffDist u k := rfl

/-- Holomorphic Fourier-Laplace extension
$F(z) = \sum_{k \in \mathbb{Z}^d} e^{i \sum_j k_j z_j}\,\hat{u}(k)$ on `CVec d`. -/
def holomorphicExt (u : PeriodicDist d E) (z : CVec d) : E :=
  ∑' k : Fin d → ℤ, cexp (I * ∑ j : Fin d, (k j : ℂ) * z.ofLp j) • fourierCoeffDist u k

theorem holomorphicExt_def (u : PeriodicDist d E) (z : CVec d) :
    holomorphicExt u z =
      ∑' k : Fin d → ℤ, cexp (I * ∑ j : Fin d, (k j : ℂ) * z.ofLp j) • fourierCoeffDist u k := rfl

/-- On $\mathbb{R}^d$, `holomorphicExt u` agrees with the periodic lift of `evalTorus u`. -/
theorem holomorphicExt_ofRealVec (u : PeriodicDist d E) (x : EuclideanSpace ℝ (Fin d)) :
    holomorphicExt u (ofRealVec x) = evalTorus u (twoPiQuot x) := by
  rw [holomorphicExt_def, evalTorus_def]
  exact tsum_congr fun k ↦ by rw [twoPiChar_twoPiQuot, inner_intVec]; push_cast; rfl

/-- $2\pi\mathbb{Z}^d$-periodicity of `holomorphicExt u` across all of `CVec d`. -/
theorem holomorphicExt_add_two_pi_intVec (u : PeriodicDist d E) (z : CVec d) (m : Fin d → ℤ) :
    holomorphicExt u (z + (2 * π : ℂ) • ofRealVec (intVec m)) = holomorphicExt u z := by
  rw [holomorphicExt_def, holomorphicExt_def]; refine tsum_congr fun k ↦ ?_
  have hphase : I * (∑ j : Fin d, (k j : ℂ) * (z + (2 * π : ℂ) • ofRealVec (intVec m)).ofLp j) =
      (I * ∑ j : Fin d, (k j : ℂ) * z.ofLp j) +
        ((∑ j : Fin d, k j * m j : ℤ) : ℂ) * (2 * π * I) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, ofRealVec_apply, intVec_apply, Int.cast_sum,
      Int.cast_mul, Complex.ofReal_intCast, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Real-vector-valued torus synthesis taking the real part of each component of `evalTorus u`. -/
def realEvalTorus {m : ℕ} (u : PeriodicDist d (CVec m)) (x : TwoPiTorus d) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ ((evalTorus u x).ofLp j).re

theorem realEvalTorus_def {m : ℕ} (u : PeriodicDist d (CVec m)) (x : TwoPiTorus d) :
    realEvalTorus u x = WithLp.toLp 2 fun j ↦ ((evalTorus u x).ofLp j).re := rfl

@[simp, grind =] theorem realEvalTorus_apply {m : ℕ} (u : PeriodicDist d (CVec m))
    (x : TwoPiTorus d) (j : Fin m) :
    (realEvalTorus u x).ofLp j = ((evalTorus u x).ofLp j).re := rfl

private def modePhaseCLM {d : ℕ} (k : Fin d → ℤ) : CVec d →L[ℂ] ℂ :=
  I • innerSL ℂ (ofRealVec (intVec k))

private theorem modePhaseCLM_apply {d : ℕ} (k : Fin d → ℤ) (w : CVec d) :
    modePhaseCLM k w = I * ∑ j : Fin d, (k j : ℂ) * w.ofLp j := by
  simp only [modePhaseCLM, smul_apply, innerSL_apply_apply, PiLp.inner_apply, ofRealVec_apply,
    intVec_apply, Complex.ofReal_intCast, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private theorem norm_modePhaseCLM_le {d : ℕ} (k : Fin d → ℤ) : ‖modePhaseCLM k‖ ≤ ‖intVec k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ by
    simp only [modePhaseCLM, smul_apply, innerSL_apply_apply, norm_smul, norm_I, one_mul]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_ofRealVec])

private theorem norm_cexp_modePhaseCLM_le {d : ℕ} (k : Fin d → ℤ) (z : CVec d) :
    ‖cexp (modePhaseCLM k z)‖ ≤ Real.exp (‖intVec k‖ * ‖imVec z‖) := by
  have hre : (modePhaseCLM k z).re = -⟪intVec k, imVec z⟫_ℝ := by
    rw [modePhaseCLM_apply, inner_intVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show I * ((k j : ℂ) * z.ofLp j) = ((k j : ℝ) : ℂ) * (I * z.ofLp j) by push_cast; ring,
      Complex.re_ofReal_mul, imVec_apply]; simp
  rw [Complex.norm_exp, hre]
  exact Real.exp_le_exp.2 (by
    linarith [abs_real_inner_le_norm (intVec k) (imVec z), neg_abs_le ⟪intVec k, imVec z⟫_ℝ])

private def singleModeSeries {d : ℕ} (k : Fin d → ℤ) (c : E) (z₀ : CVec d) :
    FormalMultilinearSeries ℂ (CVec d) E :=
  fun n ↦ ContinuousMultilinearMap.smulRight
    ((n.factorial : ℂ)⁻¹ •
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).compContinuousLinearMap
        fun _ ↦ modePhaseCLM k))
    (cexp (modePhaseCLM k z₀) • c)

private theorem norm_singleModeSeries_le {d : ℕ} (k : Fin d → ℤ) (c : E) (z₀ : CVec d) (n : ℕ) :
    ‖singleModeSeries k c z₀ n‖ ≤
      (‖intVec k‖ ^ n / n.factorial) * (Real.exp (‖intVec k‖ * ‖imVec z₀‖) * ‖c‖) := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  simp only [singleModeSeries, ContinuousMultilinearMap.smulRight_apply, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul]
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_prod, norm_smul]
  have hprod : (∏ i : Fin n, ‖modePhaseCLM k (m i)‖) ≤ ‖intVec k‖ ^ n * ∏ i : Fin n, ‖m i‖ := by
    calc (∏ i : Fin n, ‖modePhaseCLM k (m i)‖)
        ≤ ∏ i : Fin n, (‖intVec k‖ * ‖m i‖) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
            ((modePhaseCLM k).le_opNorm (m i)).trans
              (mul_le_mul_of_nonneg_right (norm_modePhaseCLM_le k) (norm_nonneg _))
      _ = ‖intVec k‖ ^ n * ∏ i : Fin n, ‖m i‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbase := mul_le_mul_of_nonneg_right (norm_cexp_modePhaseCLM_le k z₀) (norm_nonneg c)
  calc (n.factorial : ℝ)⁻¹ * (∏ i : Fin n, ‖modePhaseCLM k (m i)‖) *
        (‖cexp (modePhaseCLM k z₀)‖ * ‖c‖)
      ≤ (n.factorial : ℝ)⁻¹ * (‖intVec k‖ ^ n * ∏ i : Fin n, ‖m i‖) *
          (Real.exp (‖intVec k‖ * ‖imVec z₀‖) * ‖c‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hbase
          (by positivity) (by positivity)
    _ = (‖intVec k‖ ^ n / n.factorial) * (Real.exp (‖intVec k‖ * ‖imVec z₀‖) * ‖c‖) *
          ∏ i : Fin n, ‖m i‖ := by rw [div_eq_mul_inv]; ring

private theorem hasFPowerSeriesOnBall_singleMode {d : ℕ} (k : Fin d → ℤ) (c : E) (z₀ : CVec d)
    {r : ℝ≥0} (hr : 0 < r) :
    HasFPowerSeriesOnBall
      (fun z ↦ cexp (I * ∑ j : Fin d, (k j : ℂ) * z.ofLp j) • c)
      (singleModeSeries k c z₀) z₀ r where
  r_le := FormalMultilinearSeries.le_radius_of_summable _ (r := r) <|
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_right (norm_singleModeSeries_le k c z₀ n) (by positivity))
      (((hasSum_pow_div_factorial (‖intVec k‖ * (r : ℝ))).summable.mul_right
        (Real.exp (‖intVec k‖ * ‖imVec z₀‖) * ‖c‖)).congr fun n ↦ by rw [mul_pow]; ring)
  r_pos := ENNReal.coe_pos.2 hr
  hasSum := fun {y} _ ↦ by
    have hexp : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (modePhaseCLM k y) ^ n)
        (cexp (modePhaseCLM k y)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.exp_series_hasSum_exp' _
    have hval : cexp (I * ∑ j : Fin d, (k j : ℂ) * (z₀ + y).ofLp j) • c =
        cexp (modePhaseCLM k y) • (cexp (modePhaseCLM k z₀) • c) := by
      rw [← modePhaseCLM_apply, map_add, add_comm, Complex.exp_add, smul_smul]
    rw [hval]
    exact (hexp.smul_const (cexp (modePhaseCLM k z₀) • c)).congr_fun fun n ↦ by
      simp [singleModeSeries, smul_eq_mul]

private def holomorphicExtSeries (u : PeriodicDist d E) (z₀ : CVec d) :
    FormalMultilinearSeries ℂ (CVec d) E :=
  fun n ↦ ∑' k : Fin d → ℤ, singleModeSeries k (fourierCoeffDist u k) z₀ n

end ForwardAnalyticity

section ForwardComplete

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Under `HasExpFourierDecay R u`, `evalTorus u` is continuous on `TwoPiTorus d`. -/
theorem continuous_evalTorus {R : ℝ} {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) :
    Continuous (evalTorus u) :=
  continuous_tsum (fun k ↦ (twoPiChar k).continuous.smul continuous_const)
    hu.summable_norm_fourierCoeffDist fun k x ↦ by rw [norm_smul, norm_twoPiChar_apply, one_mul]

/-- Under `HasExpFourierDecay R u`, `evalTorus u` is Bochner-integrable on `TwoPiTorus d`. -/
theorem evalTorus_integrable {R : ℝ} {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) :
    Integrable (evalTorus u) (twoPiHaarMeasure d) :=
  (continuous_evalTorus hu).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integral_twoPiChar {d : ℕ} (n : Fin d → ℤ) :
    (∫ x, twoPiChar n x ∂(twoPiHaarMeasure d)) = if n = 0 then 1 else 0 := by
  classical
  have hcomp := (measurePreserving_twoPiToUnit d).integral_comp
    (twoPiToUnit d).toHomeomorph.measurableEmbedding (UnitAddTorus.mFourier n)
  simp_rw [← twoPiChar_eq_mFourier_comp n] at hcomp
  have h0 : (∫ y : UnitAddTorus (Fin d), UnitAddTorus.mFourier n y) =
      UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier n) 0 := by
    simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, UnitAddTorus.mFourier_zero]
  rw [hcomp, h0, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  by_cases hn : n = 0 <;> simp [hn]

/-- The classical Fourier coefficients of `evalTorus u` recover `fourierCoeffDist u`. -/
theorem fourierCoeffDist_evalTorus {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) (k : Fin d → ℤ) :
    fourierCoeffDist (PeriodicDist.ofIntegrableFun (evalTorus_integrable hu)) k =
      fourierCoeffDist u k := by
  classical
  rw [fourierCoeffDist_ofIntegrableFun]
  have hsum_pt (x : TwoPiTorus d) :
      Summable fun m : Fin d → ℤ ↦ twoPiChar m x • fourierCoeffDist u m :=
    Summable.of_norm <| by
      simpa [norm_smul, norm_twoPiChar_apply] using hu.summable_norm_fourierCoeffDist
  have hint (m : Fin d → ℤ) : Integrable
      (fun x : TwoPiTorus d ↦ twoPiChar (-k) x • (twoPiChar m x • fourierCoeffDist u m))
      (twoPiHaarMeasure d) :=
    ((twoPiChar (-k)).continuous.smul ((twoPiChar m).continuous.smul continuous_const))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm (m : Fin d → ℤ) :
      (∫ x, ‖twoPiChar (-k) x • (twoPiChar m x • fourierCoeffDist u m)‖ ∂(twoPiHaarMeasure d)) =
        ‖fourierCoeffDist u m‖ := by simp_rw [norm_smul, norm_twoPiChar_apply, one_mul]; simp
  simp_rw [evalTorus_def]
  rw [integral_congr_ae (.of_forall fun x ↦ ((hsum_pt x).tsum_const_smul (twoPiChar (-k) x)).symm),
    ← integral_tsum_of_summable_integral_norm hint
      (by simpa only [hnorm] using hu.summable_norm_fourierCoeffDist)]
  have hterm (m : Fin d → ℤ) :
      (∫ x, twoPiChar (-k) x • (twoPiChar m x • fourierCoeffDist u m) ∂(twoPiHaarMeasure d)) =
        if m = k then fourierCoeffDist u k else 0 := by
    have hsmul : (fun x : TwoPiTorus d ↦
        twoPiChar (-k) x • (twoPiChar m x • fourierCoeffDist u m)) =
        fun x ↦ twoPiChar (-k + m) x • fourierCoeffDist u m :=
      funext fun x ↦ by rw [smul_smul, ← twoPiChar_add]
    rw [hsmul, integral_smul_const, integral_twoPiChar]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hne : -k + m ≠ 0 := fun h ↦ hmk (by
        have := congrArg (· + k) h; simpa [add_comm, neg_add_cancel] using this)
      simp [hmk, hne]
  simp_rw [hterm]; rw [tsum_eq_single k fun m hmk ↦ by simp [hmk]]; simp

/-- Under `HasExpFourierDecay R u`, the smooth classical function `evalTorus u` represents `u` as
an $L^1$ periodic distribution. -/
theorem ofIntegrableFun_evalTorus {R : ℝ} {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) :
    PeriodicDist.ofIntegrableFun (evalTorus_integrable hu) = u :=
  PeriodicDist.ext_fourierCoeff (fourierCoeffDist_evalTorus hu)

/-- Uniform convergence on closed substrips $\{z \in \mathbb{C}^d : \|\mathrm{Im}(z)\|_2 \le r\}$
($r < R$) of the Fourier-Laplace partial sums to `holomorphicExt u`. -/
theorem HasExpFourierDecay.tendstoUniformlyOn_holomorphicExt {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) {r : ℝ} (hr : r < R) :
    TendstoUniformlyOn
      (fun (s : Finset (Fin d → ℤ)) (z : CVec d) ↦
        ∑ k ∈ s, cexp (I * ∑ j : Fin d, (k j : ℂ) * z.ofLp j) • fourierCoeffDist u k)
      (holomorphicExt u) atTop { z : CVec d | ‖imVec z‖ ≤ r } := by
  refine tendstoUniformlyOn_tsum (hu.summable_exp_mul_norm hr) fun k z hz ↦ ?_
  rw [← modePhaseCLM_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right ((norm_cexp_modePhaseCLM_le k z).trans
    (Real.exp_le_exp.2 (by have : ‖imVec z‖ ≤ r := hz; nlinarith [norm_nonneg (intVec k)])))
    (norm_nonneg _)

private theorem hasFPowerSeriesOnBall_holomorphicExt_series {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) {z₀ : CVec d} (hz₀ : z₀ ∈ periodicStrip d R) :
    HasFPowerSeriesOnBall (holomorphicExt u) (holomorphicExtSeries u z₀) z₀
      (ENNReal.ofReal (R - ‖imVec z₀‖)) := by
  have hsub_pos : 0 < R - ‖imVec z₀‖ := sub_pos.2 hz₀
  have hsubball {r : ℝ≥0} (hr0 : 0 < r) (hr : (r : ℝ) < R - ‖imVec z₀‖) :
      HasFPowerSeriesOnBall (holomorphicExt u) (holomorphicExtSeries u z₀) z₀ r := by
    refine TauCeti.hasFPowerSeriesOnBall_tsum hr0
      (fun k ↦ hasFPowerSeriesOnBall_singleMode k (fourierCoeffDist u k) z₀ hr0) ?_
    set B : (Fin d → ℤ) × ℕ → ℝ := fun kn ↦
      ((‖intVec kn.1‖ * (r : ℝ)) ^ kn.2 / kn.2.factorial) *
        (Real.exp (‖intVec kn.1‖ * ‖imVec z₀‖) * ‖fourierCoeffDist u kn.1‖)
    have hB_sum : Summable B := by
      refine (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨fun k ↦ ?_, ?_⟩
      · exact ((hasSum_pow_div_factorial (‖intVec k‖ * (r : ℝ))).summable.mul_right
          (Real.exp (‖intVec k‖ * ‖imVec z₀‖) * ‖fourierCoeffDist u k‖)).congr fun _ ↦ rfl
      · have htsum (k : Fin d → ℤ) : (∑' n : ℕ, B (k, n)) =
            Real.exp ((‖imVec z₀‖ + (r : ℝ)) * ‖intVec k‖) * ‖fourierCoeffDist u k‖ := by
          simp only [B, tsum_mul_right, (hasSum_pow_div_factorial _).tsum_eq, ← mul_assoc,
            ← Real.exp_add]
          congr 2; ring
        simp_rw [htsum]; exact hu.summable_exp_mul_norm (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ki ↦ ?_)
      ((Equiv.prodComm ℕ (Fin d → ℤ)).summable_iff.2 hB_sum)
    exact (mul_le_mul_of_nonneg_right (norm_singleModeSeries_le _ _ _ _) (by positivity)).trans_eq
      (by
        dsimp only [B, Function.comp_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        rw [mul_pow]; ring)
  refine ⟨ENNReal.le_of_forall_pos_nnreal_lt fun r hr0 hrlt ↦
      (hsubball hr0 ((ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hrlt)).r_le,
    ENNReal.ofReal_pos.2 hsub_pos, fun {y} hy ↦ ?_⟩
  have hynorm : ‖y‖ < R - ‖imVec z₀‖ := by
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hsub_pos.le,
      ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hy
    exact hy
  set mid : ℝ := (‖y‖ + (R - ‖imVec z₀‖)) / 2 with hmid_def
  have hmid_pos : 0 < mid := by linarith [norm_nonneg y]
  let r : ℝ≥0 := ⟨mid, hmid_pos.le⟩
  have hyr : y ∈ Metric.eball 0 (r : ℝ≥0∞) := by
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    change ‖y‖ < mid; linarith
  exact (hsubball hmid_pos (by change mid < _; linarith)).hasSum hyr

/-- **Convergent complex Euclidean ball expansion on `periodicStrip d R`**: for every
`z₀ ∈ periodicStrip d R`, `holomorphicExt u` has a convergent Taylor series on the open complex
Euclidean ball of exact radius `R - ‖imVec z₀‖`. -/
theorem HasExpFourierDecay.exists_hasFPowerSeriesOnBall_holomorphicExt {R : ℝ}
    {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) {z₀ : CVec d}
    (hz₀ : z₀ ∈ periodicStrip d R) :
    ∃ p : FormalMultilinearSeries ℂ (CVec d) E,
      HasFPowerSeriesOnBall (holomorphicExt u) p z₀ (ENNReal.ofReal (R - ‖imVec z₀‖)) :=
  ⟨holomorphicExtSeries u z₀, hasFPowerSeriesOnBall_holomorphicExt_series hu hz₀⟩

/-- `holomorphicExt u` is $\mathbb{C}$-analytic on `periodicStrip d R`. -/
theorem HasExpFourierDecay.analyticOnNhd_holomorphicExt {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) :
    AnalyticOnNhd ℂ (holomorphicExt u) (periodicStrip d R) :=
  fun _ hz₀ ↦ (hasFPowerSeriesOnBall_holomorphicExt_series hu hz₀).analyticAt

/-- `holomorphicExt u` is holomorphic ($\mathbb{C}$-differentiable) on `periodicStrip d R`. -/
theorem HasExpFourierDecay.differentiableOn_holomorphicExt {R : ℝ} {u : PeriodicDist d E}
    (hu : HasExpFourierDecay R u) :
    DifferentiableOn ℂ (holomorphicExt u) (periodicStrip d R) :=
  hu.analyticOnNhd_holomorphicExt.differentiableOn

/-- At every real center `x₀ : EuclideanSpace ℝ (Fin d)`, `holomorphicExt u` has a convergent
complex Taylor power series on the open Euclidean ball $B_{\mathbb{C}^d}(x_0, R)$ of radius `R`. -/
theorem HasExpFourierDecay.exists_hasFPowerSeriesOnBall_holomorphicExt_ofRealVec {R : ℝ}
    {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ p : FormalMultilinearSeries ℂ (CVec d) E,
      HasFPowerSeriesOnBall (holomorphicExt u) p (ofRealVec x₀) (ENNReal.ofReal R) :=
  ⟨holomorphicExtSeries u (ofRealVec x₀), by
    simpa using hasFPowerSeriesOnBall_holomorphicExt_series hu
      (ofRealVec_mem_periodicStrip hu.pos x₀)⟩

/-- Explicit iterated complex Fréchet Taylor expansion
$F(x_0 + w) = \sum_{n=0}^\infty \frac{1}{n!} D^n F(x_0)[w, \dots, w]$ on $\|w\|_2 < R$. -/
theorem HasExpFourierDecay.hasSum_taylor_holomorphicExt_ofRealVec {R : ℝ}
    {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) (x₀ : EuclideanSpace ℝ (Fin d))
    {w : CVec d} (hw : ‖w‖ < R) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ n (holomorphicExt u) (ofRealVec x₀) fun _ ↦ w)
      (holomorphicExt u (ofRealVec x₀ + w)) := by
  obtain ⟨p, hp⟩ := hu.exists_hasFPowerSeriesOnBall_holomorphicExt_ofRealVec x₀
  have hw' : w ∈ Metric.eball (0 : CVec d) (ENNReal.ofReal R) := by
    rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal hu.pos.le,
      ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; exact hw
  refine (hp.hasSum hw').congr_fun fun n ↦ ?_
  have hfact := hp.factorial_smul w n
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hfact
  rw [← hfact, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]

/-- At every `x₀ : EuclideanSpace ℝ (Fin d)`, `x ↦ evalTorus u (twoPiQuot x)` has a convergent real
power series on the open real Euclidean ball $B_{\mathbb{R}^d}(x_0, R)$ of radius `R`. -/
theorem HasExpFourierDecay.exists_hasFPowerSeriesOnBall_evalTorus_twoPiQuot {R : ℝ}
    {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ q : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) E,
      HasFPowerSeriesOnBall (fun x ↦ evalTorus u (twoPiQuot x)) q x₀ (ENNReal.ofReal R) := by
  obtain ⟨p, hp0⟩ := hu.exists_hasFPowerSeriesOnBall_holomorphicExt_ofRealVec x₀
  have hp := hp0.restrictScalars (𝕜 := ℝ)
  let q := (p.restrictScalars ℝ).compContinuousLinearMap (ofRealVecLI d).toContinuousLinearMap
  refine ⟨q, ⟨hp.r_le.trans
    (FormalMultilinearSeries.le_radius_compContinuousLinearMap _ (ofRealVecLI d)),
    hp.r_pos, fun {y} hy ↦ ?_⟩⟩
  have hyC : ofRealVec y ∈ Metric.eball (0 : CVec d) (ENNReal.ofReal R) := by
    simpa [mem_eball_zero_iff, eNorm_eq_nnNorm, ofRealVecLI] using hy
  rw [show evalTorus u (twoPiQuot (x₀ + y)) = holomorphicExt u (ofRealVec x₀ + ofRealVec y) by
    rw [← ofRealVec_add, holomorphicExt_ofRealVec]]
  exact (hp.hasSum hyC).congr_fun fun _ ↦ rfl

/-- Global real-analyticity of `x ↦ evalTorus u (twoPiQuot x)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem HasExpFourierDecay.analyticOnNhd_evalTorus_twoPiQuot {R : ℝ}
    {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) :
    AnalyticOnNhd ℝ (fun x ↦ evalTorus u (twoPiQuot x)) Set.univ :=
  fun x₀ _ ↦ let ⟨q, hq⟩ := hu.exists_hasFPowerSeriesOnBall_evalTorus_twoPiQuot x₀; ⟨q, ⟨_, hq⟩⟩

/-- Smoothness ($C^\infty$) of `x ↦ evalTorus u (twoPiQuot x)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem HasExpFourierDecay.contDiff_evalTorus_twoPiQuot {R : ℝ}
    {u : PeriodicDist d E} (hu : HasExpFourierDecay R u) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin d) ↦ evalTorus u (twoPiQuot x) :=
  contDiff_iff_contDiffAt.2 fun x ↦ (hu.analyticOnNhd_evalTorus_twoPiQuot x (mem_univ x)).contDiffAt

end ForwardComplete

section RealVecSpecialization

variable {d m : ℕ} {R : ℝ}

/-- Under `IsRealVecDist u` and `HasExpFourierDecay R u`, `evalTorus u` takes purely real vector
values at every point of `TwoPiTorus d`. -/
theorem ofRealVec_realEvalTorus {u : PeriodicDist d (CVec m)}
    (hreal : IsRealVecDist u) (hu : HasExpFourierDecay R u) (x : TwoPiTorus d) :
    ofRealVec (realEvalTorus u x) = evalTorus u x := by
  ext j; rw [ofRealVec_apply, realEvalTorus_apply]
  refine Complex.conj_eq_iff_re.1 ?_
  have hsum : Summable fun k : Fin d → ℤ ↦ twoPiChar k x • fourierCoeffDist u k :=
    Summable.of_norm <| by
      simpa [norm_smul, norm_twoPiChar_apply] using hu.summable_norm_fourierCoeffDist
  have hproj : (evalTorus u x).ofLp j =
      ∑' k : Fin d → ℤ, twoPiChar k x * (fourierCoeffDist u k).ofLp j := by
    simpa [evalTorus_def] using (EuclideanSpace.proj j).map_tsum hsum
  rw [hproj, ← star_def, tsum_star]
  simp_rw [show ∀ k : Fin d → ℤ, star (twoPiChar k x * (fourierCoeffDist u k).ofLp j) =
      twoPiChar (-k) x * (fourierCoeffDist u (-k)).ofLp j from fun k ↦ by
    change conj (twoPiChar k x * (fourierCoeffDist u k).ofLp j) = _
    rw [map_mul, ← twoPiChar_neg, ← hreal k j]]
  exact (Equiv.neg (Fin d → ℤ)).tsum_eq (fun k ↦ twoPiChar k x * (fourierCoeffDist u k).ofLp j)

/-- Convergent real power-series expansion of `x ↦ realEvalTorus u (twoPiQuot x)` on the open real
Euclidean ball $B_{\mathbb{R}^d}(x_0, R)$ of radius `R`. -/
theorem HasExpFourierDecay.exists_hasFPowerSeriesOnBall_realEvalTorus_twoPiQuot
    {u : PeriodicDist d (CVec m)} (hu : HasExpFourierDecay R u)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ q : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)),
      HasFPowerSeriesOnBall (fun x ↦ realEvalTorus u (twoPiQuot x)) q x₀ (ENNReal.ofReal R) := by
  obtain ⟨p, hp⟩ := hu.exists_hasFPowerSeriesOnBall_evalTorus_twoPiQuot x₀
  exact ⟨(rePartCLM m).compFormalMultilinearSeries p, (rePartCLM m).comp_hasFPowerSeriesOnBall hp⟩

/-- Global real-analyticity of `x ↦ realEvalTorus u (twoPiQuot x)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem HasExpFourierDecay.analyticOnNhd_realEvalTorus_twoPiQuot
    {u : PeriodicDist d (CVec m)} (hu : HasExpFourierDecay R u) :
    AnalyticOnNhd ℝ (fun x ↦ realEvalTorus u (twoPiQuot x)) Set.univ :=
  fun x₀ _ ↦ let ⟨q, hq⟩ := hu.exists_hasFPowerSeriesOnBall_realEvalTorus_twoPiQuot x₀
    ⟨q, ⟨_, hq⟩⟩

/-- Combined real-vector-valued strip analyticity theorem under `IsRealVecDist u` and
`HasExpFourierDecay R u`. -/
theorem HasExpFourierDecay.real_analytic_of_isRealVecDist
    {u : PeriodicDist d (CVec m)} (hreal : IsRealVecDist u) (hu : HasExpFourierDecay R u) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      ofRealVec (realEvalTorus u (twoPiQuot x)) = holomorphicExt u (ofRealVec x)) ∧
    AnalyticOnNhd ℝ (fun x ↦ realEvalTorus u (twoPiQuot x)) Set.univ ∧
    ∀ x₀ : EuclideanSpace ℝ (Fin d),
      ∃ q : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)),
        HasFPowerSeriesOnBall (fun x ↦ realEvalTorus u (twoPiQuot x)) q x₀ (ENNReal.ofReal R) :=
  ⟨fun x ↦ (ofRealVec_realEvalTorus hreal hu (twoPiQuot x)).trans
      (holomorphicExt_ofRealVec u x).symm,
    hu.analyticOnNhd_realEvalTorus_twoPiQuot,
    hu.exists_hasFPowerSeriesOnBall_realEvalTorus_twoPiQuot⟩

end RealVecSpecialization

/-! ### 3. Converse Strip Analyticity via Periodic Cauchy Contour Shift -/

section ConverseContourShift

/-- Fundamental-domain lift of `x : TwoPiTorus d` into $[0, 2\pi)^d \subseteq \mathbb{C}^d$. -/
def twoPiLift {d : ℕ} (x : TwoPiTorus d) : CVec d :=
  ofRealVec (WithLp.toLp 2 fun j : Fin d ↦ (AddCircle.equivIco (2 * π) 0 (x j) : ℝ))

theorem twoPiLift_def {d : ℕ} (x : TwoPiTorus d) :
    twoPiLift x =
      ofRealVec (WithLp.toLp 2 fun j : Fin d ↦ (AddCircle.equivIco (2 * π) 0 (x j) : ℝ)) := rfl

@[simp, grind =] theorem twoPiLift_apply {d : ℕ} (x : TwoPiTorus d) (j : Fin d) :
    (twoPiLift x).ofLp j = ((AddCircle.equivIco (2 * π) 0 (x j) : ℝ) : ℂ) := rfl

@[simp] theorem imVec_twoPiLift {d : ℕ} (x : TwoPiTorus d) : imVec (twoPiLift x) = 0 := by
  ext j; simp

theorem twoPiLift_mem_periodicStrip {d : ℕ} {R : ℝ} (hR : 0 < R) (x : TwoPiTorus d) :
    twoPiLift x ∈ periodicStrip d R := by simpa using hR

private def twoPiRealLift {d : ℕ} (x : TwoPiTorus d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (AddCircle.equivIco (2 * π) 0 (x j) : ℝ)

private theorem ofRealVec_twoPiRealLift {d : ℕ} (x : TwoPiTorus d) :
    ofRealVec (twoPiRealLift x) = twoPiLift x := rfl

private theorem twoPiQuot_twoPiRealLift {d : ℕ} (x : TwoPiTorus d) :
    twoPiQuot (twoPiRealLift x) = x := by ext j; simp [twoPiRealLift, AddCircle.coe_equivIco]

private theorem twoPiRealLift_mem_Icc {d : ℕ} (x : TwoPiTorus d) (j : Fin d) :
    (twoPiRealLift x).ofLp j ∈ Set.Icc 0 (2 * π) := by
  have h := (AddCircle.equivIco (2 * π) 0 (x j)).property
  exact ⟨h.1, h.2.le.trans_eq (zero_add _)⟩

private theorem twoPiChar_apply_add {d : ℕ} (n : Fin d → ℤ) (x y : TwoPiTorus d) :
    twoPiChar n (x + y) = twoPiChar n x * twoPiChar n y := by
  simp_rw [twoPiChar_apply, Pi.add_apply, AddCircle.fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem isOpenQuotientMap_twoPiQuot (d : ℕ) :
    IsOpenQuotientMap (twoPiQuot (d := d)) := by
  change IsOpenQuotientMap ((fun u : Fin d → ℝ ↦ fun j ↦ (u j : AddCircle (2 * π))) ∘
    (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ))
  exact (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).comp
    (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).isOpenQuotientMap

private theorem twoPiQuot_eq_iff {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} :
    twoPiQuot x = twoPiQuot y ↔ ∃ m : Fin d → ℤ, y = x + (2 * π) • intVec m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · choose m hm using fun j : Fin d ↦ AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congrFun h j).symm)
    refine ⟨m, ?_⟩; ext j
    have hmj := hm j; simp only [zsmul_eq_mul] at hmj
    simp only [PiLp.add_apply, PiLp.smul_apply, intVec_apply, smul_eq_mul]; linarith
  · subst hm; ext j
    simp only [twoPiQuot_apply, PiLp.add_apply, PiLp.smul_apply, intVec_apply, smul_eq_mul,
      QuotientAddGroup.mk_add]
    rw [show (2 * π) * (m j : ℝ) = m j • (2 * π) by simp [zsmul_eq_mul, mul_comm],
      AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]

theorem apply_twoPiLift_twoPiQuot_add {d : ℕ} {α : Type*} {R : ℝ} {F : CVec d → α}
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z)
    (x : EuclideanSpace ℝ (Fin d)) {w : CVec d} (hw : w ∈ periodicStrip d R) :
    F (twoPiLift (twoPiQuot x) + w) = F (ofRealVec x + w) := by
  obtain ⟨m, hm⟩ := twoPiQuot_eq_iff.1 (twoPiQuot_twoPiRealLift (twoPiQuot x)).symm
  rw [← ofRealVec_twoPiRealLift, hm, ofRealVec_add, ofRealVec_smul]
  push_cast
  rw [show ofRealVec x + (2 * π : ℂ) • ofRealVec (intVec m) + w =
      (ofRealVec x + w) + (2 * π : ℂ) • ofRealVec (intVec m) by abel]
  exact hper (ofRealVec x + w) (by simpa [add_comm] using hw) m

theorem apply_twoPiLift_twoPiQuot {d : ℕ} {α : Type*} {R : ℝ} {F : CVec d → α} (hR : 0 < R)
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z)
    (x : EuclideanSpace ℝ (Fin d)) :
    F (twoPiLift (twoPiQuot x)) = F (ofRealVec x) := by
  simpa using apply_twoPiLift_twoPiQuot_add hper x (w := 0) (by simpa using hR)

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Continuity on `TwoPiTorus d` of the shifted slice `q ↦ F (twoPiLift q + w)`. -/
theorem continuous_comp_twoPiLift_add {R : ℝ} {F : CVec d → E}
    (hF : DifferentiableOn ℂ F (periodicStrip d R))
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z)
    {w : CVec d} (hw : w ∈ periodicStrip d R) :
    Continuous fun q : TwoPiTorus d ↦ F (twoPiLift q + w) := by
  rw [(isOpenQuotientMap_twoPiQuot d).isQuotientMap.continuous_iff]
  rw [show ((fun q : TwoPiTorus d ↦ F (twoPiLift q + w)) ∘ twoPiQuot) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ F (ofRealVec x + w) from
    funext fun x ↦ apply_twoPiLift_twoPiQuot_add hper x hw]
  exact hF.continuousOn.comp_continuous (continuous_ofRealVec.add continuous_const) fun _ ↦ by
    simpa [add_comm] using hw

/-- Continuity on `TwoPiTorus d` of `q ↦ F (twoPiLift q)`. -/
theorem continuous_comp_twoPiLift {R : ℝ} {F : CVec d → E} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (periodicStrip d R))
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z) :
    Continuous fun q : TwoPiTorus d ↦ F (twoPiLift q) := by
  simpa using continuous_comp_twoPiLift_add hF hper (w := 0) (by simpa using hR)

/-- Bochner integrability on `TwoPiTorus d` of `q ↦ F (twoPiLift q)`. -/
theorem integrable_comp_twoPiLift {R : ℝ} {F : CVec d → E} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (periodicStrip d R))
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z) :
    Integrable (fun q : TwoPiTorus d ↦ F (twoPiLift q)) (twoPiHaarMeasure d) :=
  (continuous_comp_twoPiLift hR hF hper).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integral_twoPiTorus_add_right {d : ℕ} {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (g : TwoPiTorus d → F') (v : TwoPiTorus d) :
    (∫ q, g (q + v) ∂(twoPiHaarMeasure d)) = ∫ q, g q ∂(twoPiHaarMeasure d) := by
  have hmp := measurePreserving_twoPiToUnit d
  let gU : UnitAddTorus (Fin d) → F' := g ∘ (twoPiToUnit d).symm
  calc (∫ q, g (q + v) ∂(twoPiHaarMeasure d))
      = ∫ q, gU (twoPiToUnit d q + twoPiToUnit d v) ∂(twoPiHaarMeasure d) := by
        simp [gU, ← map_add]
    _ = ∫ u, gU (u + twoPiToUnit d v) :=
        hmp.integral_comp (twoPiToUnit d).toHomeomorph.measurableEmbedding
          (fun u ↦ gU (u + twoPiToUnit d v))
    _ = ∫ u, gU u := integral_add_right_eq_self gU (twoPiToUnit d v)
    _ = ∫ q, gU (twoPiToUnit d q) ∂(twoPiHaarMeasure d) :=
        (hmp.integral_comp (twoPiToUnit d).toHomeomorph.measurableEmbedding gU).symm
    _ = ∫ q, g q ∂(twoPiHaarMeasure d) := by simp [gU]

private theorem differentiableOn_shiftedFourierIntegral {R : ℝ} {F : CVec d → E}
    (hF : DifferentiableOn ℂ F (periodicStrip d R))
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z)
    (k : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    DifferentiableOn ℂ
      (fun ζ : ℂ ↦ ∫ q, twoPiChar (-k) q • F (twoPiLift q + ζ • ofRealVec y) ∂(twoPiHaarMeasure d))
      { ζ : ℂ | |ζ.im| * ‖y‖ < R } := fun ζ₀ hζ₀ ↦ by
  set U : Set ℂ := { ζ : ℂ | |ζ.im| * ‖y‖ < R }
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_abs.comp Complex.continuous_im).mul continuous_const) continuous_const
  have hmem_strip {ζ : ℂ} (hζ : ζ ∈ U) : ζ • ofRealVec y ∈ periodicStrip d R := by
    rw [mem_periodicStrip_iff, imVec_smul_ofRealVec, norm_smul, Real.norm_eq_abs]; exact hζ
  let G : ℂ → TwoPiTorus d → E := fun ζ q ↦ twoPiChar (-k) q • F (twoPiLift q + ζ • ofRealVec y)
  have hG_diff (q : TwoPiTorus d) {ζ : ℂ} (hζ : ζ ∈ U) :
      DifferentiableAt ℂ (fun w ↦ G w q) ζ := by
    have hmem : twoPiLift q + ζ • ofRealVec y ∈ periodicStrip d R := by simpa using hmem_strip hζ
    exact ((hF.differentiableAt ((isOpen_periodicStrip d R).mem_nhds hmem)).comp ζ
      ((differentiableAt_const _).add (differentiableAt_id.smul_const _))).const_smul _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open ζ₀ hζ₀
  set δ : ℝ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  have hcb2 : Metric.closedBall ζ₀ (2 * δ) ⊆ U := fun w hw ↦
    hball (lt_of_le_of_lt (mem_closedBall.1 hw) (by linarith))
  let Box : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 (2 * π)
  let φ : (Fin d → ℝ) × ℂ → CVec d := fun p ↦ ofRealVec (WithLp.toLp 2 p.1) + p.2 • ofRealVec y
  have hK_comp : IsCompact (φ '' (Box ×ˢ Metric.closedBall ζ₀ (2 * δ))) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_closedBall ζ₀ (2 * δ))).image
      ((continuous_ofRealVec.comp (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).symm.continuous
        |>.comp continuous_fst).add (continuous_snd.smul continuous_const))
  have hK_sub : φ '' (Box ×ˢ Metric.closedBall ζ₀ (2 * δ)) ⊆ periodicStrip d R := by
    rintro _ ⟨⟨_, w⟩, ⟨_, hw⟩, rfl⟩; simpa [φ] using hmem_strip (hcb2 hw)
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn (hF.continuousOn.mono hK_sub)
  have hG_bound (q : TwoPiTorus d) {w : ℂ} (hw : w ∈ Metric.closedBall ζ₀ (2 * δ)) :
      ‖G w q‖ ≤ B := by
    dsimp only [G]; rw [norm_smul, norm_twoPiChar_apply, one_mul]
    have hφ_eq : φ ((twoPiRealLift q).ofLp, w) = twoPiLift q + w • ofRealVec y := by
      ext j; simp [φ, twoPiRealLift]
    exact hφ_eq ▸ hB _ ⟨(_, w), ⟨fun j _ ↦ twoPiRealLift_mem_Icc q j, hw⟩, rfl⟩
  let G' : ℂ → TwoPiTorus d → E := fun w q ↦ deriv (fun z ↦ G z q) w
  have hderiv_bound (q : TwoPiTorus d) {w : ℂ} (hw : w ∈ Metric.ball ζ₀ δ) : ‖G' w q‖ ≤ B / δ := by
    have hsub2 : Metric.closedBall w δ ⊆ Metric.closedBall ζ₀ (2 * δ) := fun z hz ↦
      mem_closedBall.2 ((dist_triangle z w ζ₀).trans
        ((add_le_add (mem_closedBall.1 hz) (mem_ball.1 hw).le).trans_eq (by ring)))
    have hdcc : DiffContOnCl ℂ (fun z ↦ G z q) (Metric.ball w δ) :=
      ⟨fun z hz ↦ (hG_diff q (hcb2 (hsub2 (ball_subset_closedBall hz)))).differentiableWithinAt,
        (DifferentiableOn.continuousOn fun z hz ↦
          (hG_diff q (hcb2 (hsub2 hz))).differentiableWithinAt).mono closure_ball_subset_closedBall⟩
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdcc fun z hz ↦
      hG_bound q (hsub2 (sphere_subset_closedBall hz))
  have hG_cont {w : ℂ} (hw : w ∈ U) : Continuous (G w) :=
    (twoPiChar (-k)).continuous.smul (continuous_comp_twoPiLift_add hF hper (hmem_strip hw))
  have hG'_meas : AEStronglyMeasurable (G' ζ₀) (twoPiHaarMeasure d) := by
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ((N₀ + 1 : ℝ))⁻¹ < δ := by
      simpa [one_div] using exists_nat_one_div_lt hδ
    let hn : ℕ → ℂ := fun n ↦ (((n + N₀ + 1 : ℕ) : ℝ) : ℂ)⁻¹
    have hmemN (n : ℕ) : ζ₀ + hn n ∈ U := hcb2 <| mem_closedBall.2 <| by
      rw [dist_self_add_left, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hle : (N₀ + 1 : ℝ) ≤ (n + N₀ + 1 : ℕ) := by push_cast; linarith
      exact ((inv_anti₀ (by positivity) hle).trans_lt hN₀).le.trans (by linarith)
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) (q : TwoPiTorus d) ↦ (hn n)⁻¹ • (G (ζ₀ + hn n) q - G ζ₀ q))
      (fun n ↦ (((hG_cont (hmemN n)).sub (hG_cont hζ₀)).const_smul _).aestronglyMeasurable)
      (.of_forall fun q ↦ ?_)
    have hreal : Tendsto (fun n : ℕ ↦ (((n + N₀ + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N₀ + 1)))
    have htn : Tendsto hn atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((Complex.continuous_ofReal.tendsto 0).comp hreal).congr fun n ↦ by simp [hn])
        (Eventually.of_forall fun _ ↦ inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)))
    exact (hasDerivAt_iff_tendsto_slope_zero.1 (hG_diff q hζ₀).hasDerivAt).comp htn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ζ₀ hδ)
    (Filter.eventually_of_mem (hU_open.mem_nhds hζ₀) fun _ hw ↦ (hG_cont hw).aestronglyMeasurable)
    ((hG_cont hζ₀).integrable_of_hasCompactSupport (.of_compactSpace _))
    hG'_meas (.of_forall fun q _ hw ↦ hderiv_bound q hw) (integrable_const (B / δ))
    (.of_forall fun q w hw ↦ (hG_diff q (hcb2 (closedBall_subset_closedBall (by linarith)
      (ball_subset_closedBall hw)))).hasDerivAt)).2.differentiableAt.differentiableWithinAt

private theorem fourier_integral_contour_shift [CompleteSpace E] {R : ℝ} {F : CVec d → E}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F (periodicStrip d R))
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z)
    (k : Fin d → ℤ) {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ < R) :
    (∫ q, twoPiChar (-k) q • F (twoPiLift q) ∂(twoPiHaarMeasure d)) =
      (Real.exp ⟪intVec k, y⟫_ℝ : ℂ) •
        ∫ q, twoPiChar (-k) q • F (twoPiLift q + I • ofRealVec y) ∂(twoPiHaarMeasure d) := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set U : Set ℂ := { ζ : ℂ | |ζ.im| * ‖y‖ < R }
  have hU_open : IsOpen U :=
    isOpen_lt ((continuous_abs.comp Complex.continuous_im).mul continuous_const) continuous_const
  have hU_conv : Convex ℝ U := by
    rw [show U = Complex.imCLM ⁻¹' Metric.ball (0 : ℝ) (R / ‖y‖) by
      ext ζ; simp [U, Real.norm_eq_abs, lt_div_iff₀ hy_pos]]
    exact (convex_ball 0 _).linear_preimage Complex.imCLM.toLinearMap
  let G : ℂ → TwoPiTorus d → E := fun ζ q ↦ twoPiChar (-k) q • F (twoPiLift q + ζ • ofRealVec y)
  let I_int : ℂ → E := fun ζ ↦ ∫ q, G ζ q ∂(twoPiHaarMeasure d)
  let H : ℂ → E := fun ζ ↦ cexp (-I * (⟪intVec k, y⟫_ℝ : ℂ) * ζ) • I_int ζ
  have hH_anal : AnalyticOnNhd ℂ H U :=
    DifferentiableOn.analyticOnNhd
      (((Complex.differentiable_exp.comp ((differentiable_const _).mul
        differentiable_id)).differentiableOn).smul
        (differentiableOn_shiftedFourierIntegral hF hper k y)) hU_open
  have hH_real (t : ℝ) : H (t : ℂ) = I_int 0 := by
    have htrans (q : TwoPiTorus d) :
        F (twoPiLift q + (t : ℂ) • ofRealVec y) = F (twoPiLift (q + twoPiQuot (t • y))) := by
      obtain ⟨x, rfl⟩ : ∃ x : EuclideanSpace ℝ (Fin d), twoPiQuot x = q :=
        ⟨twoPiRealLift q, twoPiQuot_twoPiRealLift q⟩
      have htw : ((t : ℂ) • ofRealVec y) ∈ periodicStrip d R := by
        rw [← ofRealVec_smul]; exact ofRealVec_mem_periodicStrip hR _
      rw [← twoPiQuot_add, apply_twoPiLift_twoPiQuot hR hper,
        apply_twoPiLift_twoPiQuot_add hper x htw, ofRealVec_add, ofRealVec_smul]
    have hchar (q : TwoPiTorus d) :
        twoPiChar (-k) (q - twoPiQuot (t • y)) =
          cexp (I * (⟪intVec k, y⟫_ℝ : ℂ) * (t : ℂ)) * twoPiChar (-k) q := by
      rw [sub_eq_add_neg, ← twoPiQuot_neg, twoPiChar_apply_add, mul_comm, twoPiChar_twoPiQuot]
      congr 2; rw [intVec_neg, inner_neg_right, inner_neg_left, neg_neg, real_inner_smul_right]
      push_cast; ring
    have hI_t : I_int (t : ℂ) = cexp (I * (⟪intVec k, y⟫_ℝ : ℂ) * (t : ℂ)) • I_int 0 := by
      calc I_int (t : ℂ)
          = ∫ q, twoPiChar (-k) q • F (twoPiLift (q + twoPiQuot (t • y))) ∂(twoPiHaarMeasure d) :=
            integral_congr_ae (.of_forall fun q ↦ congrArg (twoPiChar (-k) q • ·) (htrans q))
        _ = ∫ q, twoPiChar (-k) (q - twoPiQuot (t • y)) • F (twoPiLift q) ∂(twoPiHaarMeasure d) :=
            by
            rw [← integral_twoPiTorus_add_right
              (fun q ↦ twoPiChar (-k) (q - twoPiQuot (t • y)) • F (twoPiLift q))
              (twoPiQuot (t • y))]; simp
        _ = cexp (I * (⟪intVec k, y⟫_ℝ : ℂ) * (t : ℂ)) • I_int 0 := by
            simp_rw [hchar, mul_smul]; rw [integral_smul]
            congr 1; exact integral_congr_ae (.of_forall fun q ↦ by simp [G])
    dsimp only [H]; rw [hI_t, smul_smul, ← Complex.exp_add]
    rw [show -I * (⟪intVec k, y⟫_ℝ : ℂ) * (t : ℂ) + I * (⟪intVec k, y⟫_ℝ : ℂ) * (t : ℂ) = 0 by ring,
      Complex.exp_zero, one_smul]
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ), H ζ - I_int 0 = 0 :=
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun (t : ℝ) (ht : t ∈ ({0}ᶜ : Set ℝ)) ↦
        Complex.ofReal_ne_zero.2 ht)).frequently
      (Frequently.of_forall fun t ↦ sub_eq_zero.2 (hH_real t))
  have hHi : I_int 0 = H I := (sub_eq_zero.1 <|
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (hH_anal.sub analyticOnNhd_const)
      hU_conv.isPreconnected (by simpa [U] using hR) hfreq (by simpa [U] using hy)).symm
  have hexpI : cexp (-I * (⟪intVec k, y⟫_ℝ : ℂ) * I) = (Real.exp ⟪intVec k, y⟫_ℝ : ℂ) := by
    rw [show -I * (⟪intVec k, y⟫_ℝ : ℂ) * I = -(I * I) * (⟪intVec k, y⟫_ℝ : ℂ) by ring, I_mul_I,
      neg_neg, one_mul, Complex.ofReal_exp]
  rw [show (∫ q, twoPiChar (-k) q • F (twoPiLift q) ∂(twoPiHaarMeasure d)) = I_int 0 from
    integral_congr_ae (.of_forall fun q ↦ by simp [G]), hHi]
  dsimp only [H, I_int, G]; rw [hexpI]

/-- **Quantitative periodic Cauchy contour-shift estimate**: if `F` is holomorphic and
$2\pi\mathbb{Z}^d$-periodic on `periodicStrip d R` ($0 \le r < R$) and bounded in norm by `M` on
$\{x + i y : x \in [0, 2\pi]^d,\; |y| \le r\}$, then $\|\hat{f}(k)\|_E \le M e^{-r|k|}$. -/
theorem norm_fourierCoeffDist_comp_twoPiLift_le [CompleteSpace E] {R r M : ℝ} {F : CVec d → E}
    (hr0 : 0 ≤ r) (hrR : r < R) (hF : DifferentiableOn ℂ F (periodicStrip d R))
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z)
    (hM : ∀ (x y : EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin d, x.ofLp j ∈ Set.Icc 0 (2 * π)) → ‖y‖ ≤ r →
        ‖F (ofRealVec x + I • ofRealVec y)‖ ≤ M)
    (k : Fin d → ℤ) :
    ‖fourierCoeffDist (PeriodicDist.ofIntegrableFun
      (integrable_comp_twoPiLift (lt_of_le_of_lt hr0 hrR) hF hper)) k‖ ≤
      M * Real.exp (-r * ‖intVec k‖) := by
  have hR : 0 < R := lt_of_le_of_lt hr0 hrR
  rw [fourierCoeffDist_ofIntegrableFun]
  let y : EuclideanSpace ℝ (Fin d) := if k = 0 then 0 else (-(r / ‖intVec k‖)) • intVec k
  have hy_norm : ‖y‖ ≤ r := by
    dsimp only [y]; split_ifs with hk; · simpa using hr0
    have hkpos := norm_intVec_pos_of_ne_zero hk
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hr0 hkpos.le),
      div_mul_cancel₀ _ hkpos.ne']
  have hy_inner : ⟪intVec k, y⟫_ℝ = -r * ‖intVec k‖ := by
    dsimp only [y]; split_ifs with hk; · subst hk; simp
    have hkpos := norm_intVec_pos_of_ne_zero hk
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, neg_mul, ← mul_assoc,
      div_mul_cancel₀ _ hkpos.ne', neg_mul]
  rw [fourier_integral_contour_shift hR hF hper k (lt_of_le_of_lt hy_norm hrR), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hy_inner, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine (norm_integral_le_of_norm_le_const (C := M) (.of_forall fun q ↦ ?_)).trans_eq (by simp)
  rw [norm_smul, norm_twoPiChar_apply, one_mul, ← ofRealVec_twoPiRealLift]
  exact hM (twoPiRealLift q) y (twoPiRealLift_mem_Icc q) hy_norm

/-- Compactness of the substrip period slice gives a finite supremum $M_r \ge 0$ bounding every
Fourier coefficient by $M_r e^{-r|k|}$. -/
theorem exists_sSup_norm_fourierCoeffDist_comp_twoPiLift_le [CompleteSpace E] {R r : ℝ}
    {F : CVec d → E} (hr0 : 0 ≤ r) (hrR : r < R)
    (hF : DifferentiableOn ℂ F (periodicStrip d R))
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z) :
    let S : Set ℝ :=
      { t : ℝ | ∃ (x y : EuclideanSpace ℝ (Fin d)),
        (∀ j : Fin d, x.ofLp j ∈ Set.Icc 0 (2 * π)) ∧ ‖y‖ ≤ r ∧
          t = ‖F (ofRealVec x + I • ofRealVec y)‖ }
    BddAbove S ∧ 0 ≤ sSup S ∧
      ∀ k : Fin d → ℤ,
        ‖fourierCoeffDist (PeriodicDist.ofIntegrableFun
          (integrable_comp_twoPiLift (lt_of_le_of_lt hr0 hrR) hF hper)) k‖ ≤
          sSup S * Real.exp (-r * ‖intVec k‖) := by
  intro S
  let Box : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 (2 * π)
  let φ : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) → CVec d :=
    fun p ↦ ofRealVec (WithLp.toLp 2 p.1) + I • ofRealVec p.2
  have hφ_cont : Continuous φ :=
    (continuous_ofRealVec.comp (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).symm.continuous
      |>.comp continuous_fst).add
      ((continuous_const (y := I)).smul (continuous_ofRealVec.comp continuous_snd))
  have hK : IsCompact (φ '' (Box ×ˢ Metric.closedBall 0 r)) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_closedBall 0 r)).image hφ_cont
  have hsub : φ '' (Box ×ˢ Metric.closedBall 0 r) ⊆ periodicStrip d R := by
    rintro _ ⟨⟨_, y⟩, ⟨_, hy⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hy; simpa [φ] using lt_of_le_of_lt hy hrR
  have hS_eq : S = (fun z ↦ ‖F z‖) '' (φ '' (Box ×ˢ Metric.closedBall 0 r)) := by
    ext t; constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact ⟨_, ⟨(x.ofLp, y), ⟨fun j _ ↦ hx j, mem_closedBall_zero_iff.2 hy⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 x, y, fun j ↦ hx j (mem_univ j), mem_closedBall_zero_iff.1 hy, rfl⟩
  have hS_bdd : BddAbove S := hS_eq ▸
    (hK.image_of_continuousOn (continuous_norm.comp_continuousOn
      (hF.continuousOn.mono hsub))).bddAbove
  have h0_mem : ‖F 0‖ ∈ S :=
    ⟨0, 0, fun _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩, by simpa using hr0, by simp⟩
  exact ⟨hS_bdd, (norm_nonneg _).trans (le_csSup hS_bdd h0_mem), fun k ↦
    norm_fourierCoeffDist_comp_twoPiLift_le hr0 hrR hF hper
      (fun x y hx hy ↦ le_csSup hS_bdd ⟨x, y, hx, hy, rfl⟩) k⟩

/-- **Converse strip analyticity (`HasExpFourierDecay` form)**: every $2\pi\mathbb{Z}^d$-periodic
holomorphic map `F` on `periodicStrip d R` ($R > 0$) into a Banach space `E` induces a periodic
distribution on `TwoPiTorus d` satisfying `HasExpFourierDecay R`. -/
theorem hasExpFourierDecay_of_differentiableOn_periodicStrip [CompleteSpace E] {R : ℝ}
    {F : CVec d → E} (hR : 0 < R) (hF : DifferentiableOn ℂ F (periodicStrip d R))
    (hper : ∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
      F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z) :
    HasExpFourierDecay R (PeriodicDist.ofIntegrableFun (integrable_comp_twoPiLift hR hF hper)) := by
  refine ⟨hR, fun ρ hρ0 hρR ↦ ?_⟩
  obtain ⟨_, hS_nonneg, hbound⟩ :=
    exists_sSup_norm_fourierCoeffDist_comp_twoPiLift_le hρ0.le hρR hF hper
  exact ⟨_, hS_nonneg, fun k _ ↦ hbound k⟩

/-- **Multidimensional Periodic Reed--Simon Theorem IX.13 (Full Equivalence)**: for `0 < R` and
complete `E`, `HasExpFourierDecay R u` holds if and only if `u` is represented by the torus
restriction of a $2\pi\mathbb{Z}^d$-periodic holomorphic map on `periodicStrip d R`. -/
theorem hasExpFourierDecay_iff_exists_differentiableOn_periodicStrip [CompleteSpace E] {R : ℝ}
    (hR : 0 < R) (u : PeriodicDist d E) :
    HasExpFourierDecay R u ↔
      ∃ (F : CVec d → E)
        (hf : Integrable (fun q : TwoPiTorus d ↦ F (twoPiLift q)) (twoPiHaarMeasure d)),
        DifferentiableOn ℂ F (periodicStrip d R) ∧
        (∀ z ∈ periodicStrip d R, ∀ m : Fin d → ℤ,
          F (z + (2 * π : ℂ) • ofRealVec (intVec m)) = F z) ∧
        PeriodicDist.ofIntegrableFun hf = u := by
  refine ⟨fun hu ↦ ?_, fun ⟨F, hf, hF, hper, hfu⟩ ↦ ?_⟩
  · have hfeq : (fun q : TwoPiTorus d ↦ holomorphicExt u (twoPiLift q)) = evalTorus u :=
      funext fun q ↦ by
        rw [← ofRealVec_twoPiRealLift, holomorphicExt_ofRealVec, twoPiQuot_twoPiRealLift]
    refine ⟨holomorphicExt u, hfeq ▸ evalTorus_integrable hu, hu.differentiableOn_holomorphicExt,
      fun z _ m ↦ holomorphicExt_add_two_pi_intVec u z m, ?_⟩
    ext φ
    simpa [hfeq] using congrArg (fun v : PeriodicDist d E ↦ v φ) (ofIntegrableFun_evalTorus hu)
  · subst hfu
    have heq : PeriodicDist.ofIntegrableFun hf =
        PeriodicDist.ofIntegrableFun (integrable_comp_twoPiLift hR hF hper) := by ext φ; rfl
    rw [heq]; exact hasExpFourierDecay_of_differentiableOn_periodicStrip hR hF hper

end ConverseContourShift

/-! ### 4. Sharpness of the Strip Width `R` via Boundary Pole -/

section Sharpness

private theorem norm_intVec_single_nat (d : ℕ) [NeZero d] (n : ℕ) :
    ‖intVec (Pi.single 0 (n : ℤ) : Fin d → ℤ)‖ = n := by
  have hsq : ‖intVec (Pi.single 0 (n : ℤ) : Fin d → ℤ)‖ ^ 2 = (n : ℝ) ^ 2 := by
    rw [norm_intVec_sq, Finset.sum_eq_single (0 : Fin d) (fun _ _ hj ↦ by simp [hj]) (by simp)]
    simp
  nlinarith [sq_abs (‖intVec (Pi.single 0 (n : ℤ) : Fin d → ℤ)‖), sq_abs (n : ℝ),
    norm_nonneg (intVec (Pi.single 0 (n : ℤ) : Fin d → ℤ)), Nat.cast_nonneg (α := ℝ) n]

private theorem norm_sharpStripCoeff_le (d : ℕ) [NeZero d] (R : ℝ) (k : Fin d → ℤ) :
    ‖(if k = Pi.single 0 ((k 0).toNat : ℤ) then (Real.exp (-R * (k 0 : ℝ)) : ℂ) else 0)‖ ≤
      Real.exp (-R * ‖intVec k‖) := by
  split_ifs with h
  · conv_lhs => rw [h]
    conv_rhs => rw [h]
    rw [norm_intVec_single_nat, Pi.single_eq_same, Int.cast_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  · simp [(Real.exp_pos _).le]

/-- Boundary-pole sharpness distribution on `TwoPiTorus d` (`[NeZero d]`, $R > 0$) with Fourier
coefficients $\hat{u}(n e_0) = e^{-R n}$ ($n \in \mathbb{N}$) and $\hat{u}(k) = 0$ otherwise. -/
def sharpStripDist (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R) : PeriodicDist d ℂ :=
  PeriodicDist.ofFourierCoeffs
    (fun k : Fin d → ℤ ↦
      if k = Pi.single 0 ((k 0).toNat : ℤ) then (Real.exp (-R * (k 0 : ℝ)) : ℂ) else 0)
    (show IsTemperateFourier _ from ⟨1, 0, zero_le_one, fun k ↦ by
      rw [pow_zero, mul_one]
      exact (norm_sharpStripCoeff_le d R k).trans
        (Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (intVec k)]))⟩)

/-- Along $k = n e_0$ ($n \in \mathbb{N}$), the Fourier coefficients of `sharpStripDist d hR` equal
$e^{-R n}$. -/
@[simp] theorem fourierCoeffDist_sharpStripDist_single (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R)
    (n : ℕ) :
    fourierCoeffDist (sharpStripDist d hR) (Pi.single 0 (n : ℤ)) = (Real.exp (-R * n) : ℂ) := by
  simp [sharpStripDist]

theorem fourierCoeffDist_sharpStripDist_of_not_exists (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R)
    {k : Fin d → ℤ} (hk : ¬ ∃ n : ℕ, k = Pi.single 0 (n : ℤ)) :
    fourierCoeffDist (sharpStripDist d hR) k = 0 := by
  rw [sharpStripDist, fourierCoeffDist_ofFourierCoeffs]
  exact ite_eq_right_iff.2 fun h ↦ (hk ⟨(k 0).toNat, h⟩).elim

/-- Every Fourier coefficient of `sharpStripDist d hR` satisfies $|\hat{u}(k)| \le e^{-R|k|}$. -/
theorem norm_fourierCoeffDist_sharpStripDist_le (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R)
    (k : Fin d → ℤ) :
    ‖fourierCoeffDist (sharpStripDist d hR) k‖ ≤ Real.exp (-R * ‖intVec k‖) := by
  rw [sharpStripDist, fourierCoeffDist_ofFourierCoeffs]; exact norm_sharpStripCoeff_le d R k

/-- `sharpStripDist d hR` satisfies `HasExpFourierDecay R`. -/
theorem hasExpFourierDecay_sharpStripDist (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R) :
    HasExpFourierDecay R (sharpStripDist d hR) := by
  refine hasExpFourierDecay_of_exp_mul_rpow_le hR le_rfl zero_le_one fun k _ ↦ ?_
  rw [Real.rpow_zero, one_mul]
  exact (mul_le_mul_of_nonneg_left (norm_fourierCoeffDist_sharpStripDist_le d hR k)
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)

/-- **Sharpness in the decay rate**: `sharpStripDist d hR` fails `HasExpFourierDecay R'` for every
$R' > R$. -/
theorem not_hasExpFourierDecay_sharpStripDist_of_gt (d : ℕ) [NeZero d] {R R' : ℝ}
    (hR : 0 < R) (hRR' : R < R') :
    ¬ HasExpFourierDecay R' (sharpStripDist d hR) := by
  intro hu'
  set ρ : ℝ := (R + R') / 2 with hρ_def
  obtain ⟨C, _, hk⟩ := hu'.2 ρ (by linarith) (by linarith)
  set δ : ℝ := ρ - R with hδ_def
  have hδ : 0 < δ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / δ)
  let kN : Fin d → ℤ := Pi.single 0 ((N + 1 : ℕ) : ℤ)
  have hkN_ne : kN ≠ 0 := fun h ↦ by have := congrFun h 0; simp [kN] at this; omega
  have hbound := hk kN hkN_ne
  rw [fourierCoeffDist_sharpStripDist_single, norm_intVec_single_nat, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hbound
  have hexp_gt : C < Real.exp (δ * ((N + 1 : ℕ) : ℝ)) := by
    have hlt : max C 0 < (N : ℝ) * δ := (div_lt_iff₀ hδ).1 hN
    have h1 : max C 0 < δ * ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (le_max_left C 0).trans_lt
      (h1.trans (by linarith [Real.add_one_le_exp (δ * ((N + 1 : ℕ) : ℝ))]))
  have hmul : Real.exp (-R * ((N + 1 : ℕ) : ℝ)) =
      Real.exp (δ * ((N + 1 : ℕ) : ℝ)) * Real.exp (-ρ * ((N + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; rw [hδ_def]; ring
  rw [hmul] at hbound
  linarith [mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos (-ρ * ((N + 1 : ℕ) : ℝ)))]

/-- Closed rational-exponential formula $(1 - e^{i z_0 - R})^{-1}$ for `holomorphicExt` of
`sharpStripDist d hR` throughout `periodicStrip d R`. -/
theorem holomorphicExt_sharpStripDist_eq (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R)
    {z : CVec d} (hz : z ∈ periodicStrip d R) :
    holomorphicExt (sharpStripDist d hR) z = (1 - cexp (I * z.ofLp 0 - R))⁻¹ := by
  rw [holomorphicExt_def]
  have him0 : |(z.ofLp 0).im| < R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (imVec z) 0 :
      |(z.ofLp 0).im| ≤ ‖imVec z‖).trans_lt hz
  have hre : (I * z.ofLp 0 - (R : ℂ)).re < 0 := by
    have h := (abs_lt.1 him0).1
    simp only [sub_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, ofReal_re]; linarith
  let ι : ℕ → (Fin d → ℤ) := fun n ↦ Pi.single 0 (n : ℤ)
  have hι_inj : Function.Injective ι := fun _ _ h ↦ by have := congrFun h 0; simpa [ι] using this
  have hgeom := hasSum_geometric_of_norm_lt_one (ξ := cexp (I * z.ofLp 0 - R))
    (by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hre)
  refine ((hι_inj.hasSum_iff ?_).1 (hgeom.congr_fun fun n ↦ ?_)).tsum_eq
  · intro k hk
    rw [fourierCoeffDist_sharpStripDist_of_not_exists d hR (fun ⟨n, hn⟩ ↦ hk ⟨n, hn.symm⟩),
      smul_zero]
  · simp only [Function.comp_apply, ι, fourierCoeffDist_sharpStripDist_single, smul_eq_mul]
    rw [Finset.sum_eq_single (0 : Fin d) (fun _ _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp only [Pi.single_eq_same, Int.cast_natCast, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      Complex.ofReal_exp]
    congr 1; push_cast; ring

/-- Interior ray $z(t) = -i t e_0 \in \mathcal{S}_R$ ($0 \le t < R$) approaching the boundary pole
$z_* = -i R e_0 \in \partial \mathcal{S}_R$. -/
def sharpStripRay (d : ℕ) [NeZero d] (t : ℝ) : CVec d :=
  (-I * (t : ℂ)) • EuclideanSpace.single 0 1

@[simp] theorem sharpStripRay_apply_zero (d : ℕ) [NeZero d] (t : ℝ) :
    (sharpStripRay d t).ofLp 0 = -I * (t : ℂ) := by simp [sharpStripRay]

private theorem continuous_sharpStripRay (d : ℕ) [NeZero d] : Continuous (sharpStripRay d) := by
  unfold sharpStripRay; exact (continuous_const.mul Complex.continuous_ofReal).smul continuous_const

theorem norm_imVec_sharpStripRay (d : ℕ) [NeZero d] {t : ℝ} (ht0 : 0 ≤ t) :
    ‖imVec (sharpStripRay d t)‖ = t := by
  have him : imVec (sharpStripRay d t) = (-t) • EuclideanSpace.single 0 (1 : ℝ) := by
    ext j; by_cases hj : j = 0 <;> simp [sharpStripRay, hj]
  rw [him, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]; simp

theorem sharpStripRay_mem_periodicStrip (d : ℕ) [NeZero d] {R t : ℝ} (ht0 : 0 ≤ t) (htR : t < R) :
    sharpStripRay d t ∈ periodicStrip d R := by
  rw [mem_periodicStrip_iff, norm_imVec_sharpStripRay d ht0]; exact htR

/-- **Boundary blow-up at $z_* = -i R e_0$**: as $t \uparrow R^-$, the norm of `holomorphicExt` of
`sharpStripDist d hR` along `sharpStripRay d t` diverges to $+\infty$. -/
theorem tendsto_norm_holomorphicExt_sharpStripDist_atTop (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ ↦ ‖holomorphicExt (sharpStripDist d hR) (sharpStripRay d t)‖)
      (𝓝[<] R) atTop := by
  have hlow : ∀ᶠ t in 𝓝[<] R,
      (R - t)⁻¹ ≤ ‖holomorphicExt (sharpStripDist d hR) (sharpStripRay d t)‖ := by
    filter_upwards [Ioo_mem_nhdsLT hR] with t ⟨ht0, htR⟩
    rw [holomorphicExt_sharpStripDist_eq d hR (sharpStripRay_mem_periodicStrip d ht0.le htR),
      sharpStripRay_apply_zero,
      show I * (-I * (t : ℂ)) - (R : ℂ) = ((t - R : ℝ) : ℂ) by
        push_cast; rw [show I * (-I * (t : ℂ)) = -(I * I) * (t : ℂ) by ring, I_mul_I]; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      Complex.norm_real]
    have hexp_lt : Real.exp (t - R) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hexp_ge : 1 + (t - R) ≤ Real.exp (t - R) := by linarith [Real.add_one_le_exp (t - R)]
    rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
    exact inv_anti₀ (by linarith) (by linarith)
  have hsub0 : Tendsto (fun t : ℝ ↦ R - t) (𝓝[<] R) (𝓝 0) := by
    rw [← sub_self R]
    exact ((tendsto_const_nhds (x := R)).sub tendsto_id).mono_left nhdsWithin_le_nhds
  exact tendsto_atTop_mono' _ hlow <| Tendsto.inv_tendsto_nhdsGT_zero <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub0
      (eventually_nhdsWithin_of_forall fun _ (ht : _ < R) ↦ sub_pos.2 ht)

/-- `holomorphicExt (sharpStripDist d hR)` is unbounded on the intersection of `periodicStrip d R`
with every open ball around the boundary point `sharpStripRay d R`. -/
theorem not_bddAbove_norm_holomorphicExt_sharpStripDist (d : ℕ) [NeZero d] {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    ¬ BddAbove ((fun z ↦ ‖holomorphicExt (sharpStripDist d hR) z‖) ''
      (Metric.ball (sharpStripRay d R) ε ∩ periodicStrip d R)) := by
  rintro ⟨M, hM⟩
  have htend := tendsto_atTop.1 (tendsto_norm_holomorphicExt_sharpStripDist_atTop d hR) (M + 1)
  have hnear : ∀ᶠ t : ℝ in 𝓝[<] R, sharpStripRay d t ∈ Metric.ball (sharpStripRay d R) ε :=
    ((continuous_sharpStripRay d).tendsto R).mono_left nhdsWithin_le_nhds
      (Metric.ball_mem_nhds _ hε)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] R, (t ∈ Set.Ioo 0 R ∧
      sharpStripRay d t ∈ Metric.ball (sharpStripRay d R) ε) ∧
      M + 1 ≤ ‖holomorphicExt (sharpStripDist d hR) (sharpStripRay d t)‖ := by
    filter_upwards [Ioo_mem_nhdsLT hR, hnear, htend] with t ht1 ht2 ht3 using ⟨⟨ht1, ht2⟩, ht3⟩
  obtain ⟨t, ⟨⟨ht0, htR⟩, ht_ball⟩, ht_gt⟩ := hev.exists
  linarith [hM ⟨sharpStripRay d t, ⟨ht_ball, sharpStripRay_mem_periodicStrip d ht0.le htR⟩, rfl⟩]

/-- **Non-extendability past $\partial \mathcal{S}_R$**: `holomorphicExt (sharpStripDist d hR)`
admits no continuous extension from `periodicStrip d R` to any open set `U ⊆ CVec d` containing the
boundary point `sharpStripRay d R`. -/
theorem not_exists_continuousOn_ext_sharpStripDist (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R)
    {U : Set (CVec d)} (hU : IsOpen U) (hzR : sharpStripRay d R ∈ U) :
    ¬ ∃ G : CVec d → ℂ, ContinuousOn G U ∧
      EqOn G (holomorphicExt (sharpStripDist d hR)) (periodicStrip d R) := by
  rintro ⟨G, hG_cont, hG_eq⟩
  have hfin : Tendsto (fun t : ℝ ↦ ‖G (sharpStripRay d t)‖) (𝓝[<] R) (𝓝 ‖G (sharpStripRay d R)‖) :=
    ((continuous_norm.continuousAt.comp (hG_cont.continuousAt (hU.mem_nhds hzR))).comp
      (continuous_sharpStripRay d).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun t : ℝ ↦ ‖G (sharpStripRay d t)‖) =ᶠ[𝓝[<] R]
      fun t : ℝ ↦ ‖holomorphicExt (sharpStripDist d hR) (sharpStripRay d t)‖ := by
    filter_upwards [Ioo_mem_nhdsLT hR] with t ⟨ht0, htR⟩
    rw [hG_eq (sharpStripRay_mem_periodicStrip d ht0.le htR)]
  exact not_tendsto_atTop_of_tendsto_nhds (hfin.congr' heq)
    (tendsto_norm_holomorphicExt_sharpStripDist_atTop d hR)

end Sharpness

end Fourier
