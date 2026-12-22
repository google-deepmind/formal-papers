module

public import PaperLib.Probability.SublinearExpectation.Basic

import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Sublinear Convex Jensen, Hölder, Cauchy–Schwarz, Minkowski, and Moment Inequalities

This module develops the convex and moment inequality calculus for sublinear expectations on
preordered and partially ordered real vector spaces, arbitrary real-valued function spaces `Ω → ℝ`,
and bounded continuous function spaces `Ω →ᵇ ℝ`, proving unconditional convex Jensen, Hölder,
Cauchy–Schwarz, Minkowski, and Lyapunov moment inequalities alongside the exact Steiner variance
identity for mean-certain observables and explicit finite-space counterexamples under Knightian
ambiguity.

## Main declarations

* `ProbabilityTheory.sublinearLpNorm`, `ProbabilityTheory.bcfCompContinuous`,
  `ProbabilityTheory.bcfAbsRpow`, `ProbabilityTheory.bcfSublinearLpNorm`,
  `ProbabilityTheory.sublinearAmbiguousVar`, `ProbabilityTheory.bcfSublinearAmbiguousVar`.
* `ProbabilityTheory.exists_affine_minorant_of_convexOn`,
  `ProbabilityTheory.IsSublinearExpectation.jensen_comp_le`,
  `ProbabilityTheory.IsSublinearExpectation.concave_lowerExpectation_comp_le`,
  `ProbabilityTheory.IsSublinearExpectation.bcf_jensen_comp_le`,
  `ProbabilityTheory.simultaneous_jensen_counterexample_fin3`.
* `ProbabilityTheory.sublinear_holder_le`, `ProbabilityTheory.bcf_sublinear_holder_le`,
  `ProbabilityTheory.sublinear_cauchy_schwarz_le`, `ProbabilityTheory.sublinearLpNorm_add_le`,
  `ProbabilityTheory.bcfSublinearLpNorm_add_le`, `ProbabilityTheory.sublinearLpNorm_mono_exponent`.
* `ProbabilityTheory.IsSublinearExpectation.apply_sub_const_sq_of_map_neg`,
  `ProbabilityTheory.IsSublinearExpectation.sublinearAmbiguousVar_eq_of_map_neg`,
  `ProbabilityTheory.IsSublinearExpectation.bcf_sublinearAmbiguousVar_eq_of_map_neg`,
  `ProbabilityTheory.sublinearAmbiguousVar_max_fin2_zero_one`.
-/

public section

open Set
open scoped BoundedContinuousFunction NNReal

namespace ProbabilityTheory

/-! ### 1. Sublinear `L^p`-moment seminorms and bounded continuous postcomposition -/

section SublinearLpNormDefs
variable {Ω : Type*}
/-- **Sublinear `L^p`-moment functional** `(ε (fun ω ↦ |X ω| ^ p)) ^ (1 / p)` on `Ω → ℝ`. -/
noncomputable def sublinearLpNorm (ε : (Ω → ℝ) → ℝ) (p : ℝ) (X : Ω → ℝ) : ℝ :=
  (ε (fun ω ↦ |X ω| ^ p)) ^ (1 / p)

/-- Function-level unfolding of `sublinearLpNorm ε p`. -/
theorem sublinearLpNorm_def (ε : (Ω → ℝ) → ℝ) (p : ℝ) :
    sublinearLpNorm ε p = fun X : Ω → ℝ ↦ (ε (fun ω ↦ |X ω| ^ p)) ^ (1 / p) := by rfl

/-- Pointwise evaluation `sublinearLpNorm ε p X = (ε (fun ω ↦ |X ω| ^ p)) ^ (1 / p)`. -/
@[simp, grind =] theorem sublinearLpNorm_apply (ε : (Ω → ℝ) → ℝ) (p : ℝ) (X : Ω → ℝ) :
    sublinearLpNorm ε p X = (ε (fun ω ↦ |X ω| ^ p)) ^ (1 / p) := by rfl

/-- Nonnegativity of `ε (fun ω ↦ |X ω| ^ p)` when `Monotone ε` and `ε 0 = 0`. -/
theorem apply_abs_rpow_nonneg {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (p : ℝ) (X : Ω → ℝ) : 0 ≤ ε (fun ω ↦ |X ω| ^ p) := by
  have h0 : (0 : Ω → ℝ) ≤ fun ω ↦ |X ω| ^ p := fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω)) p
  simpa only [hzero] using hmono h0

/-- Nonnegativity `0 ≤ sublinearLpNorm ε p X` whenever `Monotone ε` and `ε 0 = 0`. -/
theorem sublinearLpNorm_nonneg {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (p : ℝ) (X : Ω → ℝ) : 0 ≤ sublinearLpNorm ε p X := by
  rw [sublinearLpNorm_apply]; exact Real.rpow_nonneg (apply_abs_rpow_nonneg hmono hzero p X) _

/-- At `X = 0` and `0 < p`, `sublinearLpNorm ε p 0 = 0` whenever `ε 0 = 0`. -/
theorem sublinearLpNorm_zero {ε : (Ω → ℝ) → ℝ} (hzero : ε 0 = 0) {p : ℝ} (hp : 0 < p) :
    sublinearLpNorm ε p 0 = 0 := by
  have hfun : (fun ω : Ω ↦ |(0 : Ω → ℝ) ω| ^ p) = 0 := by ext ω; simp [Real.zero_rpow hp.ne']
  rw [sublinearLpNorm_apply, hfun, hzero, Real.zero_rpow (one_div_pos.mpr hp).ne']

/-- Unit normalization `sublinearLpNorm ε p 1 = 1` under `IsNonlinearExpectation 1 ε`. -/
theorem sublinearLpNorm_one {ε : (Ω → ℝ) → ℝ} (hε : IsNonlinearExpectation 1 ε) (p : ℝ) :
    sublinearLpNorm ε p 1 = 1 := by
  have hfun : (fun ω : Ω ↦ |(1 : Ω → ℝ) ω| ^ p) = 1 := by ext ω; simp
  rw [sublinearLpNorm_apply, hfun, hε.map_unit, Real.one_rpow]

/-- Constant observables satisfy `sublinearLpNorm ε p (c • 1) = |c|` for `0 < p`. -/
theorem sublinearLpNorm_const {ε : (Ω → ℝ) → ℝ} (hε : IsNonlinearExpectation 1 ε)
    {p : ℝ} (hp : 0 < p) (c : ℝ) : sublinearLpNorm ε p (c • (1 : Ω → ℝ)) = |c| := by
  have hfun : (fun ω : Ω ↦ |(c • (1 : Ω → ℝ)) ω| ^ p) = (|c| ^ p) • (1 : Ω → ℝ) := by ext ω; simp
  rw [sublinearLpNorm_apply, hfun, hε.map_smul_unit, ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Negation invariance `sublinearLpNorm ε p (-X) = sublinearLpNorm ε p X`. -/
theorem sublinearLpNorm_neg (ε : (Ω → ℝ) → ℝ) (p : ℝ) (X : Ω → ℝ) :
    sublinearLpNorm ε p (-X) = sublinearLpNorm ε p X := by
  simp only [sublinearLpNorm_apply, Pi.neg_apply, abs_neg]

/-- Absolute-value idempotence `sublinearLpNorm ε p |X| = sublinearLpNorm ε p X`. -/
theorem sublinearLpNorm_abs (ε : (Ω → ℝ) → ℝ) (p : ℝ) (X : Ω → ℝ) :
    sublinearLpNorm ε p |X| = sublinearLpNorm ε p X := by
  simp only [sublinearLpNorm_apply, Pi.abs_apply, abs_abs]

/-- **Absolute homogeneity** of `sublinearLpNorm` for `0 < p`. -/
theorem sublinearLpNorm_smul {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) {p : ℝ} (hp : 0 < p) (c : ℝ) (X : Ω → ℝ) :
    sublinearLpNorm ε p (c • X) = |c| * sublinearLpNorm ε p X := by
  have hfun : (fun ω : Ω ↦ |(c • X) ω| ^ p) = (|c| ^ p) • (fun ω ↦ |X ω| ^ p) := by
    ext ω; simp [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (X ω))]
  have hnn : 0 ≤ ε (fun ω ↦ |X ω| ^ p) := apply_abs_rpow_nonneg hmono hsub.map_zero p X
  rw [sublinearLpNorm_apply, hfun, hsub.map_smul_of_nonneg (Real.rpow_nonneg (abs_nonneg c) p),
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hnn, ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one, sublinearLpNorm_apply]

/-- Pointwise modulus monotonicity `|X| ≤ |Y| → sublinearLpNorm ε p X ≤ sublinearLpNorm ε p Y`. -/
theorem sublinearLpNorm_mono_abs {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    {p : ℝ} (hp : 0 ≤ p) {X Y : Ω → ℝ} (hXY : ∀ ω, |X ω| ≤ |Y ω|) :
    sublinearLpNorm ε p X ≤ sublinearLpNorm ε p Y := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [sublinearLpNorm_apply]
  · rw [sublinearLpNorm_apply, sublinearLpNorm_apply]
    exact Real.rpow_le_rpow (apply_abs_rpow_nonneg hmono hzero p X)
      (hmono fun ω ↦ Real.rpow_le_rpow (abs_nonneg (X ω)) (hXY ω) hp_pos.le)
      (one_div_nonneg.mpr hp_pos.le)

/-- At exponent `p = 1`, `sublinearLpNorm ε 1 X = ε (fun ω ↦ |X ω|)`. -/
theorem sublinearLpNorm_one_exp (ε : (Ω → ℝ) → ℝ) (X : Ω → ℝ) :
    sublinearLpNorm ε 1 X = ε (fun ω ↦ |X ω|) := by simp [sublinearLpNorm_apply]
end SublinearLpNormDefs
section BoundedContinuousHelpers
variable {Ω : Type*} [TopologicalSpace Ω]
/-- Postcomposition `Φ ∘ f : Ω →ᵇ ℝ` of `f : Ω →ᵇ ℝ` with `Continuous Φ` via `[-‖f‖, ‖f‖]`. -/
noncomputable def bcfCompContinuous (Φ : ℝ → ℝ) (hΦ : Continuous Φ) (f : Ω →ᵇ ℝ) : Ω →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact
    ⟨fun x : Icc (-‖f‖) ‖f‖ ↦ Φ x.val, hΦ.comp continuous_subtypeVal⟩).compContinuous
    ⟨fun ω ↦ ⟨f ω, mem_Icc.mpr (abs_le.mp (Real.norm_eq_abs (f ω) ▸ f.norm_coe_le_norm ω))⟩,
      f.continuous.subtype_mk _⟩

/-- Definitional unfolding of `bcfCompContinuous Φ hΦ f`. -/
theorem bcfCompContinuous_def (Φ : ℝ → ℝ) (hΦ : Continuous Φ) (f : Ω →ᵇ ℝ) :
    bcfCompContinuous Φ hΦ f = (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc (-‖f‖) ‖f‖ ↦ Φ x.val, hΦ.comp continuous_subtypeVal⟩).compContinuous
      ⟨fun ω ↦ ⟨f ω, mem_Icc.mpr (abs_le.mp (Real.norm_eq_abs (f ω) ▸ f.norm_coe_le_norm ω))⟩,
        f.continuous.subtype_mk _⟩ := by rfl

/-- Pointwise evaluation `bcfCompContinuous Φ hΦ f ω = Φ (f ω)`. -/
@[simp, grind =] theorem bcfCompContinuous_apply (Φ : ℝ → ℝ) (hΦ : Continuous Φ)
    (f : Ω →ᵇ ℝ) (ω : Ω) : bcfCompContinuous Φ hΦ f ω = Φ (f ω) := by rfl

/-- Bounded continuous power-modulus map `ω ↦ |f ω| ^ p` on `Ω →ᵇ ℝ` for `0 ≤ p`. -/
noncomputable def bcfAbsRpow (p : ℝ) (hp : 0 ≤ p) (f : Ω →ᵇ ℝ) : Ω →ᵇ ℝ :=
  bcfCompContinuous (fun x ↦ |x| ^ p) (continuous_abs.rpow_const fun _ ↦ Or.inr hp) f

/-- Definitional unfolding of `bcfAbsRpow p hp f`. -/
theorem bcfAbsRpow_def (p : ℝ) (hp : 0 ≤ p) (f : Ω →ᵇ ℝ) :
    bcfAbsRpow p hp f =
      bcfCompContinuous (fun x ↦ |x| ^ p) (continuous_abs.rpow_const fun _ ↦ Or.inr hp) f := by
  rfl

/-- Pointwise evaluation `bcfAbsRpow p hp f ω = |f ω| ^ p`. -/
@[simp, grind =] theorem bcfAbsRpow_apply (p : ℝ) (hp : 0 ≤ p) (f : Ω →ᵇ ℝ) (ω : Ω) :
    bcfAbsRpow p hp f ω = |f ω| ^ p := by rfl

/-- `0 ≤ bcfAbsRpow p hp f` in the pointwise order on `Ω →ᵇ ℝ`. -/
theorem bcfAbsRpow_nonneg (p : ℝ) (hp : 0 ≤ p) (f : Ω →ᵇ ℝ) : 0 ≤ bcfAbsRpow p hp f := fun ω ↦ by
  change (0 : Ω →ᵇ ℝ) ω ≤ bcfAbsRpow p hp f ω
  rw [zero_apply, bcfAbsRpow_apply]; exact Real.rpow_nonneg (abs_nonneg (f ω)) p

/-- **Sublinear `L^p`-moment functional** on `Ω →ᵇ ℝ` (`0 ≤ p`). -/
noncomputable def bcfSublinearLpNorm (ε : (Ω →ᵇ ℝ) → ℝ) (p : ℝ) (hp : 0 ≤ p) (f : Ω →ᵇ ℝ) : ℝ :=
  (ε (bcfAbsRpow p hp f)) ^ (1 / p)

/-- Function-level unfolding of `bcfSublinearLpNorm ε p hp`. -/
theorem bcfSublinearLpNorm_def (ε : (Ω →ᵇ ℝ) → ℝ) (p : ℝ) (hp : 0 ≤ p) :
    bcfSublinearLpNorm ε p hp = fun f : Ω →ᵇ ℝ ↦ (ε (bcfAbsRpow p hp f)) ^ (1 / p) := by rfl

/-- Pointwise evaluation `bcfSublinearLpNorm ε p hp f = (ε (bcfAbsRpow p hp f)) ^ (1 / p)`. -/
@[simp, grind =] theorem bcfSublinearLpNorm_apply (ε : (Ω →ᵇ ℝ) → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (f : Ω →ᵇ ℝ) : bcfSublinearLpNorm ε p hp f = (ε (bcfAbsRpow p hp f)) ^ (1 / p) := by rfl

/-- Compatibility when `ε` on `Ω →ᵇ ℝ` factors through `ε₀ : (Ω → ℝ) → ℝ`. -/
theorem bcfSublinearLpNorm_eq_sublinearLpNorm (ε₀ : (Ω → ℝ) → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (f : Ω →ᵇ ℝ) : bcfSublinearLpNorm (fun g ↦ ε₀ g) p hp f = sublinearLpNorm ε₀ p f := by
  rw [bcfSublinearLpNorm_apply, sublinearLpNorm_apply]; rfl

/-- Nonnegativity of `ε (bcfAbsRpow p hp f)` when `Monotone ε` and `ε 0 = 0`. -/
theorem apply_bcfAbsRpow_nonneg {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (p : ℝ) (hp : 0 ≤ p) (f : Ω →ᵇ ℝ) : 0 ≤ ε (bcfAbsRpow p hp f) := by
  simpa only [hzero] using hmono (bcfAbsRpow_nonneg p hp f)

/-- Nonnegativity `0 ≤ bcfSublinearLpNorm ε p hp f` when `Monotone ε` and `ε 0 = 0`. -/
theorem bcfSublinearLpNorm_nonneg {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (p : ℝ) (hp : 0 ≤ p) (f : Ω →ᵇ ℝ) : 0 ≤ bcfSublinearLpNorm ε p hp f := by
  rw [bcfSublinearLpNorm_apply]
  exact Real.rpow_nonneg (apply_bcfAbsRpow_nonneg hmono hzero p hp f) (1 / p)

/-- At `f = 0` and `0 < p`, `bcfSublinearLpNorm ε p hp.le 0 = 0` when `ε 0 = 0`. -/
theorem bcfSublinearLpNorm_zero {ε : (Ω →ᵇ ℝ) → ℝ} (hzero : ε 0 = 0) {p : ℝ} (hp : 0 < p) :
    bcfSublinearLpNorm ε p hp.le 0 = 0 := by
  have hfun : bcfAbsRpow p hp.le (0 : Ω →ᵇ ℝ) = 0 := by ext ω; simp [Real.zero_rpow hp.ne']
  rw [bcfSublinearLpNorm_apply, hfun, hzero, Real.zero_rpow (one_div_pos.mpr hp).ne']

/-- Unit normalization `bcfSublinearLpNorm ε p hp 1 = 1` for `0 ≤ p`. -/
theorem bcfSublinearLpNorm_one {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsNonlinearExpectation 1 ε)
    (p : ℝ) (hp : 0 ≤ p) : bcfSublinearLpNorm ε p hp 1 = 1 := by
  have hfun : bcfAbsRpow p hp (1 : Ω →ᵇ ℝ) = 1 := by ext ω; simp
  rw [bcfSublinearLpNorm_apply, hfun, hε.map_unit, Real.one_rpow]

/-- Constant observables satisfy `bcfSublinearLpNorm ε p hp.le (c • 1) = |c|` for `0 < p`. -/
theorem bcfSublinearLpNorm_const {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsNonlinearExpectation 1 ε)
    {p : ℝ} (hp : 0 < p) (c : ℝ) : bcfSublinearLpNorm ε p hp.le (c • (1 : Ω →ᵇ ℝ)) = |c| := by
  have hfun : bcfAbsRpow p hp.le (c • (1 : Ω →ᵇ ℝ)) = (|c| ^ p) • (1 : Ω →ᵇ ℝ) := by ext ω; simp
  rw [bcfSublinearLpNorm_apply, hfun, hε.map_smul_unit, ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Absolute homogeneity** of `bcfSublinearLpNorm` for `0 < p`. -/
theorem bcfSublinearLpNorm_smul {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) {p : ℝ} (hp : 0 < p) (c : ℝ) (f : Ω →ᵇ ℝ) :
    bcfSublinearLpNorm ε p hp.le (c • f) = |c| * bcfSublinearLpNorm ε p hp.le f := by
  have hfun : bcfAbsRpow p hp.le (c • f) = (|c| ^ p) • bcfAbsRpow p hp.le f := by
    ext ω; simp [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f ω))]
  have hnn : 0 ≤ ε (bcfAbsRpow p hp.le f) := apply_bcfAbsRpow_nonneg hmono hsub.map_zero p hp.le f
  rw [bcfSublinearLpNorm_apply, hfun, hsub.map_smul_of_nonneg (Real.rpow_nonneg (abs_nonneg c) p),
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hnn, ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hp.ne', Real.rpow_one, bcfSublinearLpNorm_apply]

/-- Pointwise modulus monotonicity for `bcfSublinearLpNorm` (`0 ≤ p`). -/
theorem bcfSublinearLpNorm_mono_abs {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    {p : ℝ} (hp : 0 ≤ p) {f g : Ω →ᵇ ℝ} (hfg : ∀ ω, |f ω| ≤ |g ω|) :
    bcfSublinearLpNorm ε p hp f ≤ bcfSublinearLpNorm ε p hp g := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · have h1 : bcfAbsRpow 0 le_rfl f = 1 := by ext ω; simp
    have h2 : bcfAbsRpow 0 le_rfl g = 1 := by ext ω; simp
    simp [bcfSublinearLpNorm_apply, h1, h2]
  · rw [bcfSublinearLpNorm_apply, bcfSublinearLpNorm_apply]
    refine Real.rpow_le_rpow (apply_bcfAbsRpow_nonneg hmono hzero p hp f) (hmono fun ω ↦ ?_)
      (one_div_nonneg.mpr hp)
    change bcfAbsRpow p hp f ω ≤ bcfAbsRpow p hp g ω
    rw [bcfAbsRpow_apply, bcfAbsRpow_apply]
    exact Real.rpow_le_rpow (abs_nonneg (f ω)) (hfg ω) hp
end BoundedContinuousHelpers

/-! ### 2. Ambiguous variance envelopes on `Ω → ℝ` and `Ω →ᵇ ℝ` -/

section AmbiguousVarianceDefs
variable {Ω : Type*}
/-- **Ambiguous variance envelope** `sInf {ε ((X - μ)^2) | μ : ℝ}` of `X : Ω → ℝ` under `ε`. -/
noncomputable def sublinearAmbiguousVar (ε : (Ω → ℝ) → ℝ) (X : Ω → ℝ) : ℝ :=
  sInf (Set.range fun μ : ℝ ↦ ε (fun ω ↦ (X ω - μ) ^ 2))

/-- Function-level unfolding of `sublinearAmbiguousVar ε`. -/
theorem sublinearAmbiguousVar_def (ε : (Ω → ℝ) → ℝ) : sublinearAmbiguousVar ε =
    fun X ↦ sInf (Set.range fun μ : ℝ ↦ ε (fun ω ↦ (X ω - μ) ^ 2)) := by rfl

/-- Pointwise evaluation of `sublinearAmbiguousVar ε` at `X : Ω → ℝ`. -/
@[simp, grind =] theorem sublinearAmbiguousVar_apply (ε : (Ω → ℝ) → ℝ) (X : Ω → ℝ) :
    sublinearAmbiguousVar ε X = sInf (Set.range fun μ : ℝ ↦ ε (fun ω ↦ (X ω - μ) ^ 2)) := by rfl

/-- `{ε ((X - μ)^2) | μ : ℝ}` is bounded below by `0` whenever `Monotone ε` and `ε 0 = 0`. -/
theorem bddBelow_range_sub_const_sq {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (X : Ω → ℝ) : BddBelow (Set.range fun μ : ℝ ↦ ε (fun ω ↦ (X ω - μ) ^ 2)) := by
  refine ⟨0, fun _ ⟨μ, hμ⟩ ↦ ?_⟩
  have h0 : (0 : Ω → ℝ) ≤ fun ω ↦ (X ω - μ) ^ 2 := fun ω ↦ sq_nonneg (X ω - μ)
  rw [← hμ, ← hzero]; exact hmono h0

/-- Nonnegativity `0 ≤ sublinearAmbiguousVar ε X` whenever `Monotone ε` and `ε 0 = 0`. -/
theorem sublinearAmbiguousVar_nonneg {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (X : Ω → ℝ) : 0 ≤ sublinearAmbiguousVar ε X := by
  rw [sublinearAmbiguousVar_apply]; refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨μ, rfl⟩
  have h0 : (0 : Ω → ℝ) ≤ fun ω ↦ (X ω - μ) ^ 2 := fun ω ↦ sq_nonneg (X ω - μ)
  simpa only [hzero] using hmono h0

/-- Upper bound `sublinearAmbiguousVar ε X ≤ ε (fun ω ↦ (X ω - μ) ^ 2)` at every `μ : ℝ`. -/
theorem sublinearAmbiguousVar_le {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (X : Ω → ℝ) (μ : ℝ) : sublinearAmbiguousVar ε X ≤ ε (fun ω ↦ (X ω - μ) ^ 2) := by
  rw [sublinearAmbiguousVar_apply]
  exact csInf_le (bddBelow_range_sub_const_sq hmono hzero X) ⟨μ, rfl⟩

/-- Every constant observable `c • 1` has `sublinearAmbiguousVar ε (c • 1) = 0`. -/
theorem sublinearAmbiguousVar_const {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (c : ℝ) : sublinearAmbiguousVar ε (c • (1 : Ω → ℝ)) = 0 := by
  apply le_antisymm _ (sublinearAmbiguousVar_nonneg hmono hzero _)
  have hc := sublinearAmbiguousVar_le hmono hzero (c • (1 : Ω → ℝ)) c
  rwa [show (fun ω : Ω ↦ ((c • (1 : Ω → ℝ)) ω - c) ^ 2) = 0 by ext ω; simp, hzero] at hc

/-- At `X = 0`, `sublinearAmbiguousVar ε 0 = 0` when `Monotone ε` and `ε 0 = 0`. -/
theorem sublinearAmbiguousVar_zero {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0) :
    sublinearAmbiguousVar ε 0 = 0 := by
  simpa only [zero_smul] using sublinearAmbiguousVar_const hmono hzero 0

/-- Translation invariance `sublinearAmbiguousVar ε (X + c • 1) = sublinearAmbiguousVar ε X`. -/
theorem sublinearAmbiguousVar_add_const (ε : (Ω → ℝ) → ℝ) (X : Ω → ℝ) (c : ℝ) :
    sublinearAmbiguousVar ε (X + c • (1 : Ω → ℝ)) = sublinearAmbiguousVar ε X := by
  simp only [sublinearAmbiguousVar_apply]; congr 1; ext y
  refine ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ - c, ?_⟩, fun ⟨μ, hμ⟩ ↦ ⟨μ + c, ?_⟩⟩ <;> rw [← hμ] <;>
    exact congrArg ε (funext fun ω ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring)

/-- Quadratic scaling `sublinearAmbiguousVar ε (c • X) = c ^ 2 * sublinearAmbiguousVar ε X`. -/
theorem sublinearAmbiguousVar_smul {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) (c : ℝ) (X : Ω → ℝ) :
    sublinearAmbiguousVar ε (c • X) = c ^ 2 * sublinearAmbiguousVar ε X := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_pow two_ne_zero, zero_mul, sublinearAmbiguousVar_zero hmono hsub.map_zero]
  · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    apply le_antisymm
    · rw [← div_le_iff₀' hc2, sublinearAmbiguousVar_apply]
      refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨μ, rfl⟩; dsimp only
      rw [div_le_iff₀' hc2, ← hsub.map_smul_of_nonneg (sq_nonneg c),
        show (c ^ 2) • (fun ω : Ω ↦ (X ω - μ) ^ 2) = fun ω ↦ ((c • X) ω - (c * μ)) ^ 2 by
          ext ω; simp; ring]
      exact sublinearAmbiguousVar_le hmono hsub.map_zero (c • X) (c * μ)
    · rw [sublinearAmbiguousVar_apply]
      refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨μ, rfl⟩; dsimp only
      rw [show (fun ω : Ω ↦ ((c • X) ω - μ) ^ 2) = (c ^ 2) • fun ω ↦ (X ω - μ / c) ^ 2 by
          ext ω; simp; field_simp [hc], hsub.map_smul_of_nonneg (sq_nonneg c)]
      exact mul_le_mul_of_nonneg_left
        (sublinearAmbiguousVar_le hmono hsub.map_zero X (μ / c)) hc2.le
end AmbiguousVarianceDefs
section BcfAmbiguousVarianceDefs
variable {Ω : Type*} [TopologicalSpace Ω]
/-- **Ambiguous variance envelope on `Ω →ᵇ ℝ`**: `sInf {ε ((f - μ • 1)^2) | μ : ℝ}`. -/
noncomputable def bcfSublinearAmbiguousVar (ε : (Ω →ᵇ ℝ) → ℝ) (f : Ω →ᵇ ℝ) : ℝ :=
  sInf (Set.range fun μ : ℝ ↦ ε ((f - μ • (1 : Ω →ᵇ ℝ)) ^ 2))

/-- Function-level unfolding of `bcfSublinearAmbiguousVar ε`. -/
theorem bcfSublinearAmbiguousVar_def (ε : (Ω →ᵇ ℝ) → ℝ) : bcfSublinearAmbiguousVar ε =
    fun f ↦ sInf (Set.range fun μ : ℝ ↦ ε ((f - μ • (1 : Ω →ᵇ ℝ)) ^ 2)) := by rfl

/-- Pointwise evaluation of `bcfSublinearAmbiguousVar ε` at `f : Ω →ᵇ ℝ`. -/
@[simp, grind =] theorem bcfSublinearAmbiguousVar_apply (ε : (Ω →ᵇ ℝ) → ℝ) (f : Ω →ᵇ ℝ) :
    bcfSublinearAmbiguousVar ε f = sInf (Set.range fun μ : ℝ ↦ ε ((f - μ • 1) ^ 2)) := by rfl

/-- `{ε ((f - μ • 1)^2) | μ : ℝ}` is bounded below by `0` when `Monotone ε` and `ε 0 = 0`. -/
theorem bddBelow_range_bcf_sub_const_sq {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε)
    (hzero : ε 0 = 0) (f : Ω →ᵇ ℝ) :
    BddBelow (Set.range fun μ : ℝ ↦ ε ((f - μ • (1 : Ω →ᵇ ℝ)) ^ 2)) := by
  refine ⟨0, fun _ ⟨μ, hμ⟩ ↦ ?_⟩
  rw [← hμ, ← hzero]; exact hmono fun ω ↦ by change 0 ≤ (f ω - μ * 1) ^ 2; positivity

/-- Nonnegativity `0 ≤ bcfSublinearAmbiguousVar ε f` when `Monotone ε` and `ε 0 = 0`. -/
theorem bcfSublinearAmbiguousVar_nonneg {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε)
    (hzero : ε 0 = 0) (f : Ω →ᵇ ℝ) : 0 ≤ bcfSublinearAmbiguousVar ε f := by
  rw [bcfSublinearAmbiguousVar_apply]; refine le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨μ, hμ⟩ ↦ ?_
  rw [← hμ, ← hzero]; exact hmono fun ω ↦ by change 0 ≤ (f ω - μ * 1) ^ 2; positivity

/-- Upper bound `bcfSublinearAmbiguousVar ε f ≤ ε ((f - μ • 1) ^ 2)` at every `μ : ℝ`. -/
theorem bcfSublinearAmbiguousVar_le {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (f : Ω →ᵇ ℝ) (μ : ℝ) : bcfSublinearAmbiguousVar ε f ≤ ε ((f - μ • (1 : Ω →ᵇ ℝ)) ^ 2) := by
  rw [bcfSublinearAmbiguousVar_apply]
  exact csInf_le (bddBelow_range_bcf_sub_const_sq hmono hzero f) ⟨μ, rfl⟩

/-- Every constant `c • 1 : Ω →ᵇ ℝ` has `bcfSublinearAmbiguousVar ε (c • 1) = 0`. -/
theorem bcfSublinearAmbiguousVar_const {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0)
    (c : ℝ) : bcfSublinearAmbiguousVar ε (c • (1 : Ω →ᵇ ℝ)) = 0 := by
  apply le_antisymm _ (bcfSublinearAmbiguousVar_nonneg hmono hzero _)
  have hc := bcfSublinearAmbiguousVar_le hmono hzero (c • (1 : Ω →ᵇ ℝ)) c
  rwa [show (c • (1 : Ω →ᵇ ℝ) - c • (1 : Ω →ᵇ ℝ)) ^ 2 = 0 by ext ω; simp, hzero] at hc

/-- `bcfSublinearAmbiguousVar ε 0 = 0` when `Monotone ε` and `ε 0 = 0`. -/
theorem bcfSublinearAmbiguousVar_zero {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε) (hzero : ε 0 = 0) :
    bcfSublinearAmbiguousVar ε 0 = 0 := by
  simpa only [zero_smul] using bcfSublinearAmbiguousVar_const hmono hzero 0
end BcfAmbiguousVarianceDefs

/-! ### 3. Sublinear Jensen inequality and asymmetric finite-space counterexamples -/

section ConvexMinorantAndContinuity

/-- **Supporting affine minorant on `ℝ`**: `ConvexOn ℝ univ Φ` gives `Φ m + a * (t - m) ≤ Φ t`. -/
theorem exists_affine_minorant_of_convexOn {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) (m : ℝ) :
    ∃ a : ℝ, ∀ t : ℝ, Φ m + a * (t - m) ≤ Φ t := by
  have hbelow : BddBelow ((fun s : ℝ ↦ (Φ s - Φ m) / (s - m)) '' Set.Ioi m) :=
    ⟨(Φ (m - 1) - Φ m) / ((m - 1) - m), fun _ ⟨s, hs, h⟩ ↦ h ▸
      hΦ.secant_mono trivial trivial trivial (by linarith) (ne_of_gt hs)
        (by linarith [Set.mem_Ioi.mp hs])⟩
  refine ⟨sInf ((fun s : ℝ ↦ (Φ s - Φ m) / (s - m)) '' Set.Ioi m), fun t ↦ ?_⟩
  rcases lt_trichotomy t m with htm | rfl | hmt
  · have hle : (Φ t - Φ m) / (t - m) ≤
        sInf ((fun s : ℝ ↦ (Φ s - Φ m) / (s - m)) '' Set.Ioi m) :=
      le_csInf ⟨_, ⟨m + 1, by simp, rfl⟩⟩ fun _ ⟨s, hs, h⟩ ↦ h ▸
        hΦ.secant_mono trivial trivial trivial (ne_of_lt htm) (ne_of_gt hs) (htm.trans hs).le
    have hneg : t - m < 0 := sub_neg.mpr htm
    have hmul := mul_le_mul_of_nonpos_right hle hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at hmul; linarith
  · simp
  · have hpos : 0 < t - m := sub_pos.mpr hmt
    have hmul := mul_le_mul_of_nonneg_right (csInf_le hbelow ⟨t, hmt, rfl⟩) hpos.le
    rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
end ConvexMinorantAndContinuity
section AbstractJensen
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Preorder E]
/-- **Abstract order-minorant sublinear Jensen inequality**: affine-minorant order transfer gives
`Φ (ε x) ≤ ε y` for `ConvexOn ℝ Set.univ Φ`. -/
theorem IsSublinearExpectation.jensen_le_of_forall_affine_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) {x y : E}
    (hmin : ∀ a b : ℝ, (∀ t : ℝ, a * t + b ≤ Φ t) → a • x + b • u ≤ y) :
    Φ (ε x) ≤ ε y := by
  obtain ⟨a, ha⟩ := exists_affine_minorant_of_convexOn hΦ (ε x)
  set b : ℝ := Φ (ε x) - a * ε x
  calc Φ (ε x) = a * ε x + b := by simp [b]
    _ ≤ ε (a • x) + b := add_le_add_left (hε.mul_le_map_smul a x) b
    _ = ε (a • x + b • u) := (hε.map_add_smul (a • x) b).symm
    _ ≤ ε y := hε.monotone (hmin a b fun t ↦ by linarith [ha t])
end AbstractJensen
section AbstractConcaveJensen
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
/-- **Abstract order-majorant concave lower-expectation Jensen inequality**: affine-majorant
transfer gives `lowerExpectation ε y ≤ G (lowerExpectation ε x)` for `ConcaveOn ℝ Set.univ G`. -/
theorem IsSublinearExpectation.concave_lowerExpectation_le_of_le_affine
    {u : F} {ε : F → ℝ} (hε : IsSublinearExpectation u ε) {G : ℝ → ℝ}
    (hG : ConcaveOn ℝ Set.univ G) {x y : F}
    (hmaj : ∀ a b : ℝ, (∀ t : ℝ, G t ≤ a * t + b) → y ≤ a • x + b • u) :
    lowerExpectation ε y ≤ G (lowerExpectation ε x) := by
  set Φ : ℝ → ℝ := fun t ↦ -G (-t)
  have hΦ : ConvexOn ℝ Set.univ Φ := ⟨convex_univ, fun s _ t _ α β hα hβ hαβ ↦ by
    simp only [Φ, smul_eq_mul]
    have hconc := hG.2 (mem_univ (-s)) (mem_univ (-t)) hα hβ hαβ
    simp only [smul_eq_mul] at hconc
    rw [show α * -s + β * -t = -(α * s + β * t) by ring] at hconc; linarith⟩
  have hmin : ∀ a b : ℝ, (∀ t : ℝ, a * t + b ≤ Φ t) → a • (-x) + b • u ≤ -y := fun a b hab ↦ by
    have hle : y ≤ a • x + (-b) • u := hmaj a (-b) fun t ↦ by
      have h := hab (-t); simp only [Φ, neg_neg] at h; linarith
    calc a • (-x) + b • u = -(a • x + (-b) • u) := by
          rw [smul_neg, neg_smul, neg_add_rev, neg_neg, add_comm]
      _ ≤ -y := neg_le_neg hle
  have hj := hε.jensen_le_of_forall_affine_le hΦ hmin
  simp only [Φ] at hj; rw [lowerExpectation_apply, lowerExpectation_apply]; linarith
end AbstractConcaveJensen
section FunctionalJensen
variable {Ω : Type*}
/-- **Functional sublinear Jensen inequality** on `Ω → ℝ`: `Φ (ε X) ≤ ε (Φ ∘ X)`. -/
theorem IsSublinearExpectation.jensen_comp_le {ε : (Ω → ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) (X : Ω → ℝ) :
    Φ (ε X) ≤ ε (Φ ∘ X) :=
  hε.jensen_le_of_forall_affine_le hΦ fun a b hab ω ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Function.comp_apply] using hab (X ω)

/-- **Concave lower-expectation Jensen inequality** on `Ω → ℝ`: `ℰ(G ∘ X) ≤ G(ℰ X)`. -/
theorem IsSublinearExpectation.concave_lowerExpectation_comp_le {ε : (Ω → ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {G : ℝ → ℝ} (hG : ConcaveOn ℝ Set.univ G) (X : Ω → ℝ) :
    lowerExpectation ε (G ∘ X) ≤ G (lowerExpectation ε X) :=
  hε.concave_lowerExpectation_le_of_le_affine hG fun a b hab ω ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Function.comp_apply] using hab (X ω)

/-- Quadratic specialization `(ε X) ^ 2 ≤ ε (fun ω ↦ X ω ^ 2)` on `Ω → ℝ`. -/
theorem IsSublinearExpectation.sq_apply_le_apply_sq {ε : (Ω → ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) (X : Ω → ℝ) : (ε X) ^ 2 ≤ ε (fun ω ↦ X ω ^ 2) :=
  hε.jensen_comp_le (Even.convexOn_pow (n := 2) (by decide)) X

/-- Modulus specialization `|ε X| ≤ ε (fun ω ↦ |X ω|)` on `Ω → ℝ`. -/
theorem IsSublinearExpectation.abs_apply_le_apply_abs {ε : (Ω → ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) (X : Ω → ℝ) : |ε X| ≤ ε (fun ω ↦ |X ω|) := by
  simpa only [Real.norm_eq_abs, Function.comp_def] using
    hε.jensen_comp_le (convexOn_univ_norm (E := ℝ)) X
end FunctionalJensen
section BcfJensen
variable {Ω : Type*} [TopologicalSpace Ω]
/-- **Sublinear Jensen inequality on `Ω →ᵇ ℝ`** for `ConvexOn ℝ Set.univ Φ`. -/
theorem IsSublinearExpectation.bcf_jensen_comp_le {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {Φ : ℝ → ℝ} (hΦ : ConvexOn ℝ Set.univ Φ) (f : Ω →ᵇ ℝ) :
    Φ (ε f) ≤ ε (bcfCompContinuous Φ hΦ.locallyLipschitz.continuous f) :=
  hε.jensen_le_of_forall_affine_le hΦ fun a b hab ω ↦ by
    change (a • f + b • (1 : Ω →ᵇ ℝ)) ω ≤ bcfCompContinuous Φ hΦ.locallyLipschitz.continuous f ω
    simpa only [add_apply, smul_apply, one_apply, smul_eq_mul, mul_one, bcfCompContinuous_apply]
      using hab (f ω)

/-- **Concave lower-expectation Jensen inequality on `Ω →ᵇ ℝ`** for `ConcaveOn ℝ Set.univ G`. -/
theorem IsSublinearExpectation.bcf_concave_lowerExpectation_comp_le {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {G : ℝ → ℝ} (hG : ConcaveOn ℝ Set.univ G) (f : Ω →ᵇ ℝ) :
    lowerExpectation ε (bcfCompContinuous G hG.locallyLipschitz.continuous f) ≤
      G (lowerExpectation ε f) :=
  hε.concave_lowerExpectation_le_of_le_affine hG fun a b hab ω ↦ by
    change bcfCompContinuous G hG.locallyLipschitz.continuous f ω ≤ (a • f + b • (1 : Ω →ᵇ ℝ)) ω
    simpa only [add_apply, smul_apply, one_apply, smul_eq_mul, mul_one, bcfCompContinuous_apply]
      using hab (f ω)

/-- Quadratic specialization `(ε f) ^ 2 ≤ ε (f ^ 2)` on `Ω →ᵇ ℝ`. -/
theorem IsSublinearExpectation.bcf_sq_apply_le_apply_sq {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) (f : Ω →ᵇ ℝ) :
    (ε f) ^ 2 ≤ ε (f ^ 2) := by
  have hΦ : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (n := 2) (by decide)
  have heq : bcfCompContinuous (fun t : ℝ ↦ t ^ 2) hΦ.locallyLipschitz.continuous f = f ^ 2 := by
    ext ω; simp
  simpa only [heq] using hε.bcf_jensen_comp_le hΦ f

/-- Modulus specialization `|ε f| ≤ ε (bcfAbsRpow 1 zero_le_one f)` on `Ω →ᵇ ℝ`. -/
theorem IsSublinearExpectation.bcf_abs_apply_le_apply_abs {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) (f : Ω →ᵇ ℝ) :
    |ε f| ≤ ε (bcfAbsRpow 1 zero_le_one f) := by
  have heq : bcfCompContinuous norm continuous_norm f =
      bcfAbsRpow 1 zero_le_one f := by ext ω; simp
  simpa only [Real.norm_eq_abs, heq] using
    hε.bcf_jensen_comp_le (convexOn_univ_norm (E := ℝ)) f
end BcfJensen
section JensenCounterexamples

/-- Concrete failure of concave upper-Jensen on `Fin 2 → ℝ` at `G(t) = -t^2` and `X = ![0, 2]`. -/
theorem concave_gt_jensen_max_fin2 :
    let ε : (Fin 2 → ℝ) → ℝ := fun x ↦ max (x 0) (x 1); let G : ℝ → ℝ := fun t ↦ -t ^ 2
    G (ε ![0, 2]) < ε (G ∘ ![0, 2]) := by simp

/-- **Existential counterexample** on `Fin 2 → ℝ`: `G (ε X) < ε (G ∘ X)` for concave `G`. -/
theorem exists_concave_gt_jensen_fin2 :
    ∃ (ε : (Fin 2 → ℝ) → ℝ) (G : ℝ → ℝ) (X : Fin 2 → ℝ),
      IsSublinearExpectation 1 ε ∧ ConcaveOn ℝ Set.univ G ∧ G (ε X) < ε (G ∘ X) :=
  ⟨fun x ↦ max (x 0) (x 1), fun t ↦ -t ^ 2, ![0, 2], isSublinearExpectation_max_fin2,
    (Even.convexOn_pow (n := 2) (by decide)).neg, concave_gt_jensen_max_fin2⟩

/-- Concrete failure of convex lower-Jensen on `Fin 2 → ℝ` at `X = ![-2, 0]` under `max`. -/
theorem lowerExpectation_lt_convex_max_fin2 :
    let ε : (Fin 2 → ℝ) → ℝ := fun x ↦ max (x 0) (x 1); let Φ : ℝ → ℝ := fun t ↦ t ^ 2
    lowerExpectation ε (Φ ∘ ![-2, 0]) < Φ (lowerExpectation ε ![-2, 0]) := by
  simp [lowerExpectation_apply]

/-- Worst-case functional `max (x 0) (max (x 1) (x 2))` on `Fin 3 → ℝ` is sublinear. -/
theorem isSublinearExpectation_max_fin3 :
    IsSublinearExpectation (1 : Fin 3 → ℝ) (fun x ↦ max (x 0) (max (x 1) (x 2))) := by
  have hcoord : ∀ i : Fin 3, IsSublinearExpectation (1 : Fin 3 → ℝ) (fun x ↦ x i) := fun i ↦
    isSublinearExpectation_iff.mpr
      ⟨isNonlinearExpectation_iff.mpr ⟨fun _ _ h ↦ h i, fun _ ↦ by simp⟩,
       Subadditive.isSublinear_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩⟩
  exact (hcoord 0).max ((hcoord 1).max (hcoord 2))

/-- **Simultaneous three-state Jensen counterexample** on `Fin 3 → ℝ` at `X = ![-2, 0, 2]`. -/
theorem simultaneous_jensen_counterexample_fin3 :
    let ε : (Fin 3 → ℝ) → ℝ := fun x ↦ max (x 0) (max (x 1) (x 2))
    let Φ : ℝ → ℝ := fun t ↦ t ^ 2; let G : ℝ → ℝ := fun t ↦ -t ^ 2
    let X : Fin 3 → ℝ := ![-2, 0, 2]
    G (ε X) < ε (G ∘ X) ∧ lowerExpectation ε (Φ ∘ X) < Φ (lowerExpectation ε X) := by
  simp [lowerExpectation_apply]

/-- Two-model credal expectation `max (x 0) ((x 1 + x 2) / 2)` on `Fin 3 → ℝ` is sublinear. -/
theorem isSublinearExpectation_max_avg_fin3 :
    IsSublinearExpectation (1 : Fin 3 → ℝ) (fun x ↦ max (x 0) ((x 1 + x 2) / 2)) := by
  have h0 : IsSublinearExpectation (1 : Fin 3 → ℝ) (fun x ↦ x 0) :=
    isSublinearExpectation_iff.mpr
      ⟨isNonlinearExpectation_iff.mpr ⟨fun _ _ h ↦ h 0, fun _ ↦ by simp⟩,
       Subadditive.isSublinear_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩⟩
  have havg : IsSublinearExpectation (1 : Fin 3 → ℝ) (fun x ↦ (x 1 + x 2) / 2) :=
    isSublinearExpectation_iff.mpr
      ⟨isNonlinearExpectation_iff.mpr ⟨fun x y h ↦ by linarith [h 1, h 2], fun c ↦ by simp⟩,
       Subadditive.isSublinear_iff.mpr ⟨fun x y ↦ by simp; linarith, fun c x _ ↦ by simp; ring⟩⟩
  exact h0.max havg

/-- Strict convex lower-Jensen failure `1 < 4` on `Fin 3 → ℝ` at `X = ![-2, -1, 1]`. -/
theorem lowerExpectation_lt_convex_max_avg_fin3 :
    let ε : (Fin 3 → ℝ) → ℝ := fun x ↦ max (x 0) ((x 1 + x 2) / 2); let Φ : ℝ → ℝ := fun t ↦ t ^ 2
    lowerExpectation ε (Φ ∘ ![-2, -1, 1]) < Φ (lowerExpectation ε ![-2, -1, 1]) := by
  simp [lowerExpectation_apply]

/-- **Existential counterexample** on `Fin 3 → ℝ`: `ℰ(Φ ∘ X) < Φ(ℰ X)` for convex `Φ`. -/
theorem exists_convex_lowerExpectation_lt_fin3 :
    ∃ (ε : (Fin 3 → ℝ) → ℝ) (Φ : ℝ → ℝ) (X : Fin 3 → ℝ),
      IsSublinearExpectation 1 ε ∧ ConvexOn ℝ Set.univ Φ ∧
        lowerExpectation ε (Φ ∘ X) < Φ (lowerExpectation ε X) :=
  ⟨fun x ↦ max (x 0) ((x 1 + x 2) / 2), fun t ↦ t ^ 2, ![-2, -1, 1],
    isSublinearExpectation_max_avg_fin3, Even.convexOn_pow (n := 2) (by decide),
    lowerExpectation_lt_convex_max_avg_fin3⟩
end JensenCounterexamples

/-! ### 4. Sublinear Hölder, Cauchy–Schwarz, Minkowski, and Lyapunov inequalities -/

section AbstractYoungHolder
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder E]
/-- **Abstract one-parameter Young–Hölder inequality**: scale-free Young domination implies
`ε xy ≤ (ε xp) ^ (1 / p) * (ε yq) ^ (1 / q)` unconditionally (including zero moments). -/
theorem sublinear_young_holder_le {ε : E → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) {xy xp yq : E}
    (hx : 0 ≤ xp) (hy : 0 ≤ yq) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hyoung : ∀ c : ℝ, 0 < c → xy ≤ (c ^ (-p) / p) • xp + (c ^ q / q) • yq) :
    ε xy ≤ (ε xp) ^ (1 / p) * (ε yq) ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hxp_nn : 0 ≤ ε xp := by simpa only [hsub.map_zero] using hmono hx
  have hyq_nn : 0 ≤ ε yq := by simpa only [hsub.map_zero] using hmono hy
  set A : ℝ := (ε xp) ^ (1 / p); set B : ℝ := (ε yq) ^ (1 / q)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hxp_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hyq_nn _
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set η : ℝ := min (δ / (2 * (A + B + 1))) 1
  have hη_pos : 0 < η := by positivity
  set Aη : ℝ := A + η; set Bη : ℝ := B + η
  have hAη_pos : 0 < Aη := by positivity
  have hBη_pos : 0 < Bη := by positivity
  set c : ℝ := Aη ^ (1 / q) * Bη ^ (-1 / p)
  have hcp : c ^ (-p) = Aη ^ (1 - p) * Bη := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hAη_pos.le,
      ← Real.rpow_mul hBη_pos.le]
    have e1 : 1 / q * -p = 1 - p := by
      linarith [hpq.div_conj_eq_sub_one, show 1 / q * -p = -(p / q) by ring]
    rw [e1, show -1 / p * -p = 1 by field_simp [hp_pos.ne'], Real.rpow_one]
  have hcq : c ^ q = Aη * Bη ^ (1 - q) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hAη_pos.le,
      ← Real.rpow_mul hBη_pos.le]
    have e2 : -1 / p * q = 1 - q := by
      linarith [hpq.symm.div_conj_eq_sub_one, show -1 / p * q = -(q / p) by ring]
    rw [one_div_mul_cancel hq_pos.ne', e2, Real.rpow_one]
  have hxp_le : ε xp ≤ Aη ^ p := by
    calc ε xp = A ^ p := by
          rw [← Real.rpow_mul hxp_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ Aη ^ p := Real.rpow_le_rpow hA_nn (by linarith) hp_pos.le
  have hyq_le : ε yq ≤ Bη ^ q := by
    calc ε yq = B ^ q := by
          rw [← Real.rpow_mul hyq_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ Bη ^ q := Real.rpow_le_rpow hB_nn (by linarith) hq_pos.le
  have h1 : ε xy ≤ (c ^ (-p) / p) * ε xp + (c ^ q / q) * ε yq :=
    (hmono (hyoung c (by positivity))).trans <| (hsub.subadditive _ _).trans_eq <| by
      rw [hsub.map_smul_of_nonneg (by positivity), hsub.map_smul_of_nonneg (by positivity)]
  have h2 : (c ^ (-p) / p) * ε xp + (c ^ q / q) * ε yq ≤ Aη * Bη := by
    calc (c ^ (-p) / p) * ε xp + (c ^ q / q) * ε yq
        ≤ (c ^ (-p) / p) * Aη ^ p + (c ^ q / q) * Bη ^ q := by gcongr
      _ = (Aη ^ (1 - p) * Aη ^ p) * Bη / p + Aη * (Bη ^ (1 - q) * Bη ^ q) / q := by
          rw [hcp, hcq]; ring
      _ = Aη * Bη * (p⁻¹ + q⁻¹) := by
          rw [← Real.rpow_add hAη_pos, ← Real.rpow_add hBη_pos, show 1 - p + p = 1 by ring,
            show 1 - q + q = 1 by ring, Real.rpow_one, Real.rpow_one]; ring
      _ = Aη * Bη := by rw [hpq.inv_add_inv_eq_one, mul_one]
  have h3 : Aη * Bη ≤ A * B + δ := by
    have hmul_η : η * (A + B + 1) ≤ δ / 2 := by
      have hpos_den : 0 < 2 * (A + B + 1) := by positivity
      linarith [(le_div_iff₀ hpos_den).mp (min_le_left (δ / (2 * (A + B + 1))) 1)]
    have hη_sq : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left (min_le_right _ 1) hη_pos.le
    nlinarith
  exact (h1.trans h2).trans h3

/-- Scale-symmetric specialization of `sublinear_young_holder_le` for `IsSublinearExpectation u ε`
under `z ≤ (α ^ p / p) • xp + (α ^ (-q) / q) • yq` (`∀ α > 0`). -/
theorem IsSublinearExpectation.young_holder_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {z xp yq : E}
    (hx : 0 ≤ xp) (hy : 0 ≤ yq) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hyoung : ∀ α : ℝ, 0 < α → z ≤ (α ^ p / p) • xp + (α ^ (-q) / q) • yq) :
    ε z ≤ (ε xp) ^ (1 / p) * (ε yq) ^ (1 / q) := by
  refine sublinear_young_holder_le hε.monotone hε.isSublinear hx hy hpq fun c hc ↦ ?_
  have hinv := hyoung c⁻¹ (inv_pos.mpr hc)
  rwa [Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, Real.rpow_neg (inv_nonneg.mpr hc.le),
    Real.inv_rpow hc.le, inv_inv] at hinv
end AbstractYoungHolder
section ScalarYoungAndRpowHelpers

private lemma abs_mul_le_young_scaled {p q : ℝ} (hpq : p.HolderConjugate q)
    (x y : ℝ) {c : ℝ} (hc : 0 < c) :
    |x * y| ≤ (c ^ (-p) / p) * |x| ^ p + (c ^ q / q) * |y| ^ q := by
  have hy := Real.young_inequality_of_nonneg (a := c⁻¹ * |x|) (b := c * |y|)
    (by positivity) (by positivity) hpq
  rw [show |x * y| = (c⁻¹ * |x|) * (c * |y|) by rw [abs_mul]; field_simp [hc.ne']]
  refine hy.trans_eq ?_
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (abs_nonneg x),
    Real.mul_rpow hc.le (abs_nonneg y), Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]; ring

private lemma abs_add_rpow_le_sum_mul {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |x + y| ^ p ≤ |x * |x + y| ^ (p - 1)| + |y * |x + y| ^ (p - 1)| := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpow : |x + y| ^ p = |x + y| * |x + y| ^ (p - 1) := by
    rcases eq_or_lt_of_le (abs_nonneg (x + y)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hp_pos.ne', zero_mul]
    · conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [hpow, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (x + y)) _), ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le x y) (Real.rpow_nonneg (abs_nonneg (x + y)) (p - 1))

private lemma rpow_div_rpow_conj_le {S K p q : ℝ} (hpq : p.HolderConjugate q)
    (hS : 0 ≤ S) (hK : 0 ≤ K) (hle : S ≤ K * S ^ (1 / q)) : S ^ (1 / p) ≤ K := by
  rcases eq_or_lt_of_le hS with rfl | hS_pos
  · rwa [Real.zero_rpow (one_div_pos.mpr hpq.pos).ne']
  · have hmul : S ^ (1 / p) * S ^ (1 / q) = S := by
      rw [← Real.rpow_add hS_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    exact le_of_mul_le_mul_right (hmul.trans_le hle) (Real.rpow_pos_of_pos hS_pos _)
end ScalarYoungAndRpowHelpers
section FunctionalHolderMinkowskiLyapunov
variable {Ω : Type*}
/-- **Sublinear Hölder inequality** on `Ω → ℝ` for `p.HolderConjugate q`. -/
theorem sublinear_holder_le {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) {p q : ℝ} (hpq : p.HolderConjugate q) (X Y : Ω → ℝ) :
    ε (fun ω ↦ |X ω * Y ω|) ≤ sublinearLpNorm ε p X * sublinearLpNorm ε q Y := by
  rw [sublinearLpNorm_apply, sublinearLpNorm_apply]
  exact sublinear_young_holder_le hmono hsub (fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω)) p)
    (fun ω ↦ Real.rpow_nonneg (abs_nonneg (Y ω)) q) hpq
    fun _ hc ω ↦ abs_mul_le_young_scaled hpq (X ω) (Y ω) hc

/-- Signed Hölder bound `|ε (X * Y)| ≤ sublinearLpNorm ε p X * sublinearLpNorm ε q Y`. -/
theorem abs_apply_mul_le_sublinearLpNorm_mul {ε : (Ω → ℝ) → ℝ} (hε : IsSublinearExpectation 1 ε)
    {p q : ℝ} (hpq : p.HolderConjugate q) (X Y : Ω → ℝ) :
    |ε (X * Y)| ≤ sublinearLpNorm ε p X * sublinearLpNorm ε q Y :=
  (hε.abs_apply_le_apply_abs _).trans (sublinear_holder_le hε.monotone hε.isSublinear hpq X Y)

/-- **Sublinear Cauchy–Schwarz inequality** on `Ω → ℝ`: `ε |X * Y| ≤ √(ε (X^2)) * √(ε (Y^2))`. -/
theorem sublinear_cauchy_schwarz_le {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) (X Y : Ω → ℝ) :
    ε (fun ω ↦ |X ω * Y ω|) ≤
      Real.sqrt (ε (fun ω ↦ X ω ^ 2)) * Real.sqrt (ε (fun ω ↦ Y ω ^ 2)) := by
  have h := sublinear_holder_le hmono hsub Real.HolderConjugate.two_two X Y
  have hsq : ∀ Z : Ω → ℝ, (fun ω ↦ |Z ω| ^ (2 : ℝ)) = fun ω ↦ Z ω ^ 2 := fun Z ↦ by
    ext ω; rw [Real.rpow_two, sq_abs]
  simpa only [sublinearLpNorm_apply, hsq, Real.sqrt_eq_rpow] using h

/-- Signed expectation Cauchy–Schwarz inequality `|ε (X * Y)| ≤ √(ε (X^2)) * √(ε (Y^2))`. -/
theorem abs_apply_mul_le_sqrt_mul_sqrt {ε : (Ω → ℝ) → ℝ} (hε : IsSublinearExpectation 1 ε)
    (X Y : Ω → ℝ) :
    |ε (X * Y)| ≤ Real.sqrt (ε (fun ω ↦ X ω ^ 2)) * Real.sqrt (ε (fun ω ↦ Y ω ^ 2)) :=
  (hε.abs_apply_le_apply_abs _).trans (sublinear_cauchy_schwarz_le hε.monotone hε.isSublinear X Y)

/-- **Sublinear Minkowski triangle inequality** on `Ω → ℝ` for all `1 ≤ p`. -/
theorem sublinearLpNorm_add_le {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) {p : ℝ} (hp : 1 ≤ p) (X Y : Ω → ℝ) :
    sublinearLpNorm ε p (X + Y) ≤ sublinearLpNorm ε p X + sublinearLpNorm ε p Y := by
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp only [sublinearLpNorm_one_exp, Pi.add_apply]
    exact (hmono fun ω ↦ abs_add_le (X ω) (Y ω)).trans (hsub.subadditive _ _)
  · set q : ℝ := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp_gt
    set Z : Ω → ℝ := fun ω ↦ |X ω + Y ω| ^ (p - 1)
    have hZ_pow : (fun ω ↦ |Z ω| ^ q) = fun ω ↦ |(X + Y) ω| ^ p := by
      ext ω; simp only [Z, Pi.add_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj]
    have hstep : ε (fun ω ↦ |(X + Y) ω| ^ p) ≤
        (sublinearLpNorm ε p X + sublinearLpNorm ε p Y) *
          (ε (fun ω ↦ |(X + Y) ω| ^ p)) ^ (1 / q) := by
      calc ε (fun ω ↦ |(X + Y) ω| ^ p)
          ≤ ε (fun ω ↦ |X ω * Z ω|) + ε (fun ω ↦ |Y ω * Z ω|) :=
            (hmono fun ω ↦ abs_add_rpow_le_sum_mul hp_gt (X ω) (Y ω)).trans (hsub.subadditive _ _)
        _ ≤ sublinearLpNorm ε p X * sublinearLpNorm ε q Z +
              sublinearLpNorm ε p Y * sublinearLpNorm ε q Z :=
            add_le_add (sublinear_holder_le hmono hsub hpq X Z)
              (sublinear_holder_le hmono hsub hpq Y Z)
        _ = (sublinearLpNorm ε p X + sublinearLpNorm ε p Y) *
              (ε (fun ω ↦ |(X + Y) ω| ^ p)) ^ (1 / q) := by
            rw [← add_mul, sublinearLpNorm_apply ε q Z, hZ_pow]
    rw [sublinearLpNorm_apply]
    exact rpow_div_rpow_conj_le hpq (apply_abs_rpow_nonneg hmono hsub.map_zero p (X + Y))
      (add_nonneg (sublinearLpNorm_nonneg hmono hsub.map_zero p X)
        (sublinearLpNorm_nonneg hmono hsub.map_zero p Y)) hstep

/-- Bundled `Seminorm ℝ (Ω → ℝ)` induced by `sublinearLpNorm ε p` for `1 ≤ p`. -/
noncomputable def sublinearLpNormSeminorm {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (Ω → ℝ) :=
  Seminorm.ofSMulLE (sublinearLpNorm ε p) (sublinearLpNorm_zero hsub.map_zero (by linarith))
    (sublinearLpNorm_add_le hmono hsub hp) fun c X ↦
      (sublinearLpNorm_smul hmono hsub (by linarith) c X).le

/-- Underlying function unfolding of `sublinearLpNormSeminorm hmono hsub p hp`. -/
theorem sublinearLpNormSeminorm_def {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) (p : ℝ) (hp : 1 ≤ p) :
    (sublinearLpNormSeminorm hmono hsub p hp : (Ω → ℝ) → ℝ) = sublinearLpNorm ε p := by rfl

/-- Pointwise evaluation of `sublinearLpNormSeminorm hmono hsub p hp` at `X : Ω → ℝ`. -/
@[simp, grind =] theorem sublinearLpNormSeminorm_apply {ε : (Ω → ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) (p : ℝ) (hp : 1 ≤ p) (X : Ω → ℝ) :
    sublinearLpNormSeminorm hmono hsub p hp X = sublinearLpNorm ε p X := by rfl

/-- First-moment sandwich `|ε X| ≤ sublinearLpNorm ε 1 X` for any `IsSublinearExpectation 1 ε`. -/
theorem sublinearLpNorm_one_le {ε : (Ω → ℝ) → ℝ} (hε : IsSublinearExpectation 1 ε) (X : Ω → ℝ) :
    |ε X| ≤ sublinearLpNorm ε 1 X := by
  simpa only [sublinearLpNorm_one_exp] using hε.abs_apply_le_apply_abs X

/-- **Sublinear Lyapunov moment monotonicity** on `Ω → ℝ` (`0 < r ≤ s`). -/
theorem sublinearLpNorm_mono_exponent {ε : (Ω → ℝ) → ℝ} (hε : IsSublinearExpectation 1 ε)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (X : Ω → ℝ) :
    sublinearLpNorm ε r X ≤ sublinearLpNorm ε s X := by
  have hs_pos : 0 < s := hr.trans_le hrs
  set Y : Ω → ℝ := fun ω ↦ |X ω| ^ r
  have hj := hε.jensen_comp_le (by
    simpa only [Real.norm_eq_abs] using
      TauCeti.convexOn_norm_rpow (E := ℝ) ((one_le_div hr).mpr hrs)) Y
  have hY_nn : 0 ≤ ε Y := apply_abs_rpow_nonneg hε.monotone hε.map_zero r X
  have hrhs : ((fun t : ℝ ↦ |t| ^ (s / r)) ∘ Y) = fun ω ↦ |X ω| ^ s := by
    ext ω; simp only [Function.comp_apply, Y, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r),
      ← Real.rpow_mul (abs_nonneg (X ω)), mul_div_cancel₀ _ hr.ne']
  rw [abs_of_nonneg hY_nn, hrhs] at hj
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hY_nn _) hj (one_div_nonneg.mpr hs_pos.le)
  rw [← Real.rpow_mul hY_nn, show s / r * (1 / s) = 1 / r by field_simp [hs_pos.ne', hr.ne']]
    at hpow
  simpa only [sublinearLpNorm_apply, Y] using hpow
end FunctionalHolderMinkowskiLyapunov
section BcfHolderMinkowskiLyapunov
variable {Ω : Type*} [TopologicalSpace Ω]
/-- **Sublinear Hölder inequality on `Ω →ᵇ ℝ`** for `p.HolderConjugate q`. -/
theorem bcf_sublinear_holder_le {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) {p q : ℝ} (hpq : p.HolderConjugate q) (f g : Ω →ᵇ ℝ) :
    ε (bcfAbsRpow 1 zero_le_one (f * g)) ≤
      bcfSublinearLpNorm ε p hpq.nonneg f * bcfSublinearLpNorm ε q hpq.symm.nonneg g := by
  rw [bcfSublinearLpNorm_apply, bcfSublinearLpNorm_apply]
  refine sublinear_young_holder_le hmono hsub (bcfAbsRpow_nonneg p hpq.nonneg f)
    (bcfAbsRpow_nonneg q hpq.symm.nonneg g) hpq fun c hc ω ↦ ?_
  change bcfAbsRpow 1 zero_le_one (f * g) ω ≤
    ((c ^ (-p) / p) • bcfAbsRpow p hpq.nonneg f + (c ^ q / q) • bcfAbsRpow q hpq.symm.nonneg g) ω
  simpa only [bcfAbsRpow_apply, Real.rpow_one, mul_apply, add_apply, smul_apply, smul_eq_mul]
    using abs_mul_le_young_scaled hpq (f ω) (g ω) hc

/-- Signed expectation Hölder bound on `Ω →ᵇ ℝ`. -/
theorem bcf_abs_apply_mul_le_bcfSublinearLpNorm_mul {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {p q : ℝ} (hpq : p.HolderConjugate q) (f g : Ω →ᵇ ℝ) :
    |ε (f * g)| ≤
      bcfSublinearLpNorm ε p hpq.nonneg f * bcfSublinearLpNorm ε q hpq.symm.nonneg g :=
  (hε.bcf_abs_apply_le_apply_abs (f * g)).trans
    (bcf_sublinear_holder_le hε.monotone hε.isSublinear hpq f g)

/-- **Sublinear Cauchy–Schwarz inequality on `Ω →ᵇ ℝ`**. -/
theorem bcf_sublinear_cauchy_schwarz_le {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) (f g : Ω →ᵇ ℝ) :
    ε (bcfAbsRpow 1 zero_le_one (f * g)) ≤ Real.sqrt (ε (f ^ 2)) * Real.sqrt (ε (g ^ 2)) := by
  have h := bcf_sublinear_holder_le hmono hsub Real.HolderConjugate.two_two f g
  have hsq : ∀ h : Ω →ᵇ ℝ, bcfAbsRpow 2 Real.HolderConjugate.two_two.nonneg h = h ^ 2 :=
    fun h ↦ by ext ω; simp [sq_abs]
  simpa only [bcfSublinearLpNorm_apply, hsq, Real.sqrt_eq_rpow] using h

/-- Signed expectation Cauchy–Schwarz inequality on `Ω →ᵇ ℝ`. -/
theorem bcf_abs_apply_mul_le_sqrt_mul_sqrt {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation 1 ε)
    (f g : Ω →ᵇ ℝ) : |ε (f * g)| ≤ Real.sqrt (ε (f ^ 2)) * Real.sqrt (ε (g ^ 2)) :=
  (hε.bcf_abs_apply_le_apply_abs _).trans
    (bcf_sublinear_cauchy_schwarz_le hε.monotone hε.isSublinear f g)

/-- **Sublinear Minkowski triangle inequality on `Ω →ᵇ ℝ`** for all `1 ≤ p`. -/
theorem bcfSublinearLpNorm_add_le {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) {p : ℝ} (hp : 1 ≤ p) (f g : Ω →ᵇ ℝ) :
    bcfSublinearLpNorm ε p (zero_le_one.trans hp) (f + g) ≤
      bcfSublinearLpNorm ε p (zero_le_one.trans hp) f +
        bcfSublinearLpNorm ε p (zero_le_one.trans hp) g := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · have hle : bcfAbsRpow 1 zero_le_one (f + g) ≤
        bcfAbsRpow 1 zero_le_one f + bcfAbsRpow 1 zero_le_one g := fun ω ↦ by
      change bcfAbsRpow 1 zero_le_one (f + g) ω ≤
        (bcfAbsRpow 1 zero_le_one f + bcfAbsRpow 1 zero_le_one g) ω
      simpa only [bcfAbsRpow_apply, Real.rpow_one, add_apply] using abs_add_le (f ω) (g ω)
    simpa only [bcfSublinearLpNorm_apply, div_one, Real.rpow_one] using
      (hmono hle).trans (hsub.subadditive _ _)
  · set q : ℝ := Real.conjExponent p
    have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp_gt
    set Z : Ω →ᵇ ℝ := bcfAbsRpow (p - 1) (by linarith) (f + g)
    have hZ_pow : bcfAbsRpow q hpq.symm.nonneg Z = bcfAbsRpow p hp0 (f + g) := by
      ext ω; simp only [Z, bcfAbsRpow_apply, add_apply,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj]
    have hpt : bcfAbsRpow p hp0 (f + g) ≤
        bcfAbsRpow 1 zero_le_one (f * Z) + bcfAbsRpow 1 zero_le_one (g * Z) := fun ω ↦ by
      change bcfAbsRpow p hp0 (f + g) ω ≤
        (bcfAbsRpow 1 zero_le_one (f * Z) + bcfAbsRpow 1 zero_le_one (g * Z)) ω
      simpa only [Z, bcfAbsRpow_apply, Real.rpow_one, add_apply, mul_apply]
        using abs_add_rpow_le_sum_mul hp_gt (f ω) (g ω)
    have hstep : ε (bcfAbsRpow p hp0 (f + g)) ≤
        (bcfSublinearLpNorm ε p hp0 f + bcfSublinearLpNorm ε p hp0 g) *
          (ε (bcfAbsRpow p hp0 (f + g))) ^ (1 / q) := by
      calc ε (bcfAbsRpow p hp0 (f + g))
          ≤ ε (bcfAbsRpow 1 zero_le_one (f * Z)) + ε (bcfAbsRpow 1 zero_le_one (g * Z)) :=
            (hmono hpt).trans (hsub.subadditive _ _)
        _ ≤ bcfSublinearLpNorm ε p hp0 f * bcfSublinearLpNorm ε q hpq.symm.nonneg Z +
              bcfSublinearLpNorm ε p hp0 g * bcfSublinearLpNorm ε q hpq.symm.nonneg Z :=
            add_le_add (bcf_sublinear_holder_le hmono hsub hpq f Z)
              (bcf_sublinear_holder_le hmono hsub hpq g Z)
        _ = (bcfSublinearLpNorm ε p hp0 f + bcfSublinearLpNorm ε p hp0 g) *
              (ε (bcfAbsRpow p hp0 (f + g))) ^ (1 / q) := by
            rw [← add_mul, bcfSublinearLpNorm_apply ε q hpq.symm.nonneg Z, hZ_pow]
    rw [bcfSublinearLpNorm_apply]
    exact rpow_div_rpow_conj_le hpq (apply_bcfAbsRpow_nonneg hmono hsub.map_zero p hp0 (f + g))
      (add_nonneg (bcfSublinearLpNorm_nonneg hmono hsub.map_zero p hp0 f)
        (bcfSublinearLpNorm_nonneg hmono hsub.map_zero p hp0 g)) hstep

/-- Bundled `Seminorm ℝ (Ω →ᵇ ℝ)` induced by `bcfSublinearLpNorm ε p` for `1 ≤ p`. -/
noncomputable def bcfSublinearLpNormSeminorm {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (Ω →ᵇ ℝ) :=
  Seminorm.ofSMulLE (bcfSublinearLpNorm ε p (zero_le_one.trans hp))
    (bcfSublinearLpNorm_zero hsub.map_zero (zero_lt_one.trans_le hp))
    (bcfSublinearLpNorm_add_le hmono hsub hp) fun c f ↦
      (bcfSublinearLpNorm_smul hmono hsub (zero_lt_one.trans_le hp) c f).le

/-- Underlying function unfolding of `bcfSublinearLpNormSeminorm hmono hsub p hp`. -/
theorem bcfSublinearLpNormSeminorm_def {ε : (Ω →ᵇ ℝ) → ℝ} (hmono : Monotone ε)
    (hsub : Subadditive.IsSublinear ε) (p : ℝ) (hp : 1 ≤ p) :
    (bcfSublinearLpNormSeminorm hmono hsub p hp : (Ω →ᵇ ℝ) → ℝ) =
      bcfSublinearLpNorm ε p (zero_le_one.trans hp) := by rfl

/-- Pointwise evaluation of `bcfSublinearLpNormSeminorm hmono hsub p hp` at `f : Ω →ᵇ ℝ`. -/
@[simp, grind =] theorem bcfSublinearLpNormSeminorm_apply {ε : (Ω →ᵇ ℝ) → ℝ}
    (hmono : Monotone ε) (hsub : Subadditive.IsSublinear ε) (p : ℝ) (hp : 1 ≤ p) (f : Ω →ᵇ ℝ) :
    bcfSublinearLpNormSeminorm hmono hsub p hp f =
      bcfSublinearLpNorm ε p (zero_le_one.trans hp) f := by rfl

/-- First-moment sandwich `|ε f| ≤ bcfSublinearLpNorm ε 1 zero_le_one f` on `Ω →ᵇ ℝ`. -/
theorem bcfSublinearLpNorm_one_le {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation 1 ε)
    (f : Ω →ᵇ ℝ) : |ε f| ≤ bcfSublinearLpNorm ε 1 zero_le_one f := by
  simpa only [bcfSublinearLpNorm_apply, div_one, Real.rpow_one]
    using hε.bcf_abs_apply_le_apply_abs f

/-- **Sublinear Lyapunov moment monotonicity on `Ω →ᵇ ℝ`** for `0 < r ≤ s`. -/
theorem bcfSublinearLpNorm_mono_exponent {ε : (Ω →ᵇ ℝ) → ℝ} (hε : IsSublinearExpectation 1 ε)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (f : Ω →ᵇ ℝ) :
    bcfSublinearLpNorm ε r hr.le f ≤ bcfSublinearLpNorm ε s (hr.trans_le hrs).le f := by
  have hs_pos : 0 < s := hr.trans_le hrs
  set Y : Ω →ᵇ ℝ := bcfAbsRpow r hr.le f
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ (s / r)) := by
    simpa only [Real.norm_eq_abs] using
      TauCeti.convexOn_norm_rpow (E := ℝ) ((one_le_div hr).mpr hrs)
  have hj := hε.bcf_jensen_comp_le hconv Y
  have hY_nn : 0 ≤ ε Y := apply_bcfAbsRpow_nonneg hε.monotone hε.map_zero r hr.le f
  have hrhs : bcfCompContinuous (fun t : ℝ ↦ |t| ^ (s / r)) hconv.locallyLipschitz.continuous Y =
      bcfAbsRpow s hs_pos.le f := by
    ext ω; simp only [bcfCompContinuous_apply, Y, bcfAbsRpow_apply,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f ω)) r), ← Real.rpow_mul (abs_nonneg (f ω)),
      mul_div_cancel₀ _ hr.ne']
  rw [abs_of_nonneg hY_nn, hrhs] at hj
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hY_nn _) hj (one_div_nonneg.mpr hs_pos.le)
  rw [← Real.rpow_mul hY_nn, show s / r * (1 / s) = 1 / r by field_simp [hs_pos.ne', hr.ne']]
    at hpow
  simpa only [bcfSublinearLpNorm_apply, Y] using hpow
end BcfHolderMinkowskiLyapunov

/-! ### 5. Mean-certain Steiner variance identity and ambiguous-mean separation -/

section MeanCertainVariance
variable {Ω : Type*}
/-- Nonnegativity `0 ≤ ε (fun ω ↦ X ω ^ 2) - (ε X) ^ 2` for any sublinear expectation on `Ω → ℝ`. -/
theorem IsSublinearExpectation.sub_sq_apply_nonneg {ε : (Ω → ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) (X : Ω → ℝ) :
    0 ≤ ε (fun ω ↦ X ω ^ 2) - (ε X) ^ 2 :=
  sub_nonneg.mpr (hε.sq_apply_le_apply_sq X)

/-- **Exact Steiner decomposition** when `ε (-X) = -ε X` on `Ω → ℝ`. -/
theorem IsSublinearExpectation.apply_sub_const_sq_of_map_neg {ε : (Ω → ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {X : Ω → ℝ} (hX : ε (-X) = -ε X) (μ : ℝ) :
    ε (fun ω ↦ (X ω - μ) ^ 2) = ε (fun ω ↦ (X ω - ε X) ^ 2) + (ε X - μ) ^ 2 := by
  set m : ℝ := ε X
  set Y : Ω → ℝ := X - m • (1 : Ω → ℝ)
  have hY_neg : ε (-Y) = -ε Y := (mem_meanCertainSubmodule_iff hε).mp <|
    (meanCertainSubmodule hε).sub_mem ((mem_meanCertainSubmodule_iff hε).mpr hX)
      (smul_unit_mem_meanCertainSubmodule hε m)
  have hY_zero : ε Y = 0 := by simp only [Y, hε.map_sub_smul, m, sub_self]
  have hexpand : (fun ω ↦ (X ω - μ) ^ 2) =
      ((fun ω ↦ (X ω - m) ^ 2) + (2 * (m - μ)) • Y) + ((m - μ) ^ 2) • (1 : Ω → ℝ) := by
    ext ω; simp only [Y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
  rw [hexpand, hε.map_add_smul, hε.map_add_smul_of_map_neg hY_neg, hY_zero, mul_zero, add_zero]

/-- **Mean-certain variance identity** when `ε (-X) = -ε X`: `ε((X - ε X)^2) = ε(X^2) - (ε X)^2`. -/
theorem IsSublinearExpectation.apply_sub_expectation_sq_of_map_neg {ε : (Ω → ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {X : Ω → ℝ} (hX : ε (-X) = -ε X) :
    ε (fun ω ↦ (X ω - ε X) ^ 2) = ε (fun ω ↦ X ω ^ 2) - (ε X) ^ 2 := by
  have h0 := hε.apply_sub_const_sq_of_map_neg hX 0; simp only [sub_zero] at h0; linarith

/-- When `ε (-X) = -ε X`, `sublinearAmbiguousVar ε X = ε (fun ω ↦ (X ω - ε X) ^ 2)`. -/
theorem IsSublinearExpectation.sublinearAmbiguousVar_eq_apply_of_map_neg
    {ε : (Ω → ℝ) → ℝ} (hε : IsSublinearExpectation 1 ε) {X : Ω → ℝ} (hX : ε (-X) = -ε X) :
    sublinearAmbiguousVar ε X = ε (fun ω ↦ (X ω - ε X) ^ 2) := by
  apply le_antisymm (sublinearAmbiguousVar_le hε.monotone hε.map_zero X (ε X))
  rw [sublinearAmbiguousVar_apply]; refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨μ, rfl⟩; dsimp only
  rw [hε.apply_sub_const_sq_of_map_neg hX μ]; linarith [sq_nonneg (ε X - μ)]

/-- **Mean-certain ambiguous variance formula**: `sublinearAmbiguousVar ε X = ε(X^2) - (ε X)^2`. -/
theorem IsSublinearExpectation.sublinearAmbiguousVar_eq_of_map_neg {ε : (Ω → ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {X : Ω → ℝ} (hX : ε (-X) = -ε X) :
    sublinearAmbiguousVar ε X = ε (fun ω ↦ X ω ^ 2) - (ε X) ^ 2 :=
  (hε.sublinearAmbiguousVar_eq_apply_of_map_neg hX).trans
    (hε.apply_sub_expectation_sq_of_map_neg hX)
end MeanCertainVariance
section BcfMeanCertainVariance
variable {Ω : Type*} [TopologicalSpace Ω]
/-- **Exact Steiner decomposition on `Ω →ᵇ ℝ`** for mean-certain `f` (`ε (-f) = -ε f`). -/
theorem IsSublinearExpectation.bcf_apply_sub_const_sq_of_map_neg {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {f : Ω →ᵇ ℝ} (hf : ε (-f) = -ε f) (μ : ℝ) :
    ε ((f - μ • (1 : Ω →ᵇ ℝ)) ^ 2) = ε ((f - (ε f) • (1 : Ω →ᵇ ℝ)) ^ 2) + (ε f - μ) ^ 2 := by
  set m : ℝ := ε f
  set g : Ω →ᵇ ℝ := f - m • (1 : Ω →ᵇ ℝ)
  have hg_neg : ε (-g) = -ε g := (mem_meanCertainSubmodule_iff hε).mp <|
    (meanCertainSubmodule hε).sub_mem ((mem_meanCertainSubmodule_iff hε).mpr hf)
      (smul_unit_mem_meanCertainSubmodule hε m)
  have hg_zero : ε g = 0 := by simp only [g, hε.map_sub_smul, m, sub_self]
  have hexpand : (f - μ • (1 : Ω →ᵇ ℝ)) ^ 2 =
      ((f - m • (1 : Ω →ᵇ ℝ)) ^ 2 + (2 * (m - μ)) • g) + ((m - μ) ^ 2) • (1 : Ω →ᵇ ℝ) := by
    ext ω; simp [g]; ring
  rw [hexpand, hε.map_add_smul, hε.map_add_smul_of_map_neg hg_neg, hg_zero, mul_zero, add_zero]

/-- **Mean-certain variance identity on `Ω →ᵇ ℝ`** when `ε (-f) = -ε f`. -/
theorem IsSublinearExpectation.bcf_apply_sub_expectation_sq_of_map_neg {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {f : Ω →ᵇ ℝ} (hf : ε (-f) = -ε f) :
    ε ((f - (ε f) • (1 : Ω →ᵇ ℝ)) ^ 2) = ε (f ^ 2) - (ε f) ^ 2 := by
  have h0 := hε.bcf_apply_sub_const_sq_of_map_neg hf 0; simp only [zero_smul, sub_zero] at h0
  linarith

/-- **Ambiguous variance formula on `Ω →ᵇ ℝ`** when `ε (-f) = -ε f`. -/
theorem IsSublinearExpectation.bcf_sublinearAmbiguousVar_eq_of_map_neg {ε : (Ω →ᵇ ℝ) → ℝ}
    (hε : IsSublinearExpectation 1 ε) {f : Ω →ᵇ ℝ} (hf : ε (-f) = -ε f) :
    bcfSublinearAmbiguousVar ε f = ε (f ^ 2) - (ε f) ^ 2 := by
  apply le_antisymm
  · exact (bcfSublinearAmbiguousVar_le hε.monotone hε.map_zero f (ε f)).trans_eq
      (hε.bcf_apply_sub_expectation_sq_of_map_neg hf)
  · rw [bcfSublinearAmbiguousVar_apply, ← hε.bcf_apply_sub_expectation_sq_of_map_neg hf]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨μ, rfl⟩; dsimp only
    rw [hε.bcf_apply_sub_const_sq_of_map_neg hf μ]; linarith [sq_nonneg (ε f - μ)]
end BcfMeanCertainVariance
section AmbiguousMeanCounterexamples

private lemma sInf_max_two_point_sq (a : ℝ) (ha : 0 ≤ a) :
    sInf (Set.range fun μ : ℝ ↦ max ((0 - μ) ^ 2) ((a - μ) ^ 2)) = (a / 2) ^ 2 := by
  apply le_antisymm
  · refine csInf_le ⟨0, fun _ ⟨μ, hμ⟩ ↦ by rw [← hμ]; positivity⟩ ⟨a / 2, ?_⟩
    dsimp only; rw [show (0 - a / 2) ^ 2 = (a / 2) ^ 2 by ring,
      show (a - a / 2) ^ 2 = (a / 2) ^ 2 by ring, max_self]
  · refine le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨μ, hμ⟩ ↦ ?_
    rw [← hμ]; rcases le_total μ (a / 2) with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

/-- **Strict three-way variance separation** on `Fin 2 → ℝ` at `X = ![0, 1]` (`0 < 1/4 < 1`). -/
theorem sublinearAmbiguousVar_max_fin2_zero_one :
    let ε : (Fin 2 → ℝ) → ℝ := fun x ↦ max (x 0) (x 1); let X : Fin 2 → ℝ := ![0, 1]
    sublinearAmbiguousVar ε X = 1 / 4 ∧ ε (fun ω ↦ X ω ^ 2) - (ε X) ^ 2 = 0 ∧
      ε (fun ω ↦ (X ω - ε X) ^ 2) = 1 := by
  refine ⟨?_, by simp, by simp⟩
  rw [sublinearAmbiguousVar_apply]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, one_div] using
    (sInf_max_two_point_sq 1 zero_le_one).trans (by norm_num)

/-- Explicit variance failure on `Fin 2 → ℝ` at `X = ![0, 2]` (`4 ≠ 0`, ambiguous variance `1`). -/
theorem variance_ne_max_fin2_zero_two :
    let ε : (Fin 2 → ℝ) → ℝ := fun x ↦ max (x 0) (x 1); let X : Fin 2 → ℝ := ![0, 2]
    ε (fun ω ↦ (X ω - ε X) ^ 2) = 4 ∧ ε (fun ω ↦ X ω ^ 2) - (ε X) ^ 2 = 0 ∧
      sublinearAmbiguousVar ε X = 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [sublinearAmbiguousVar_apply]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
    (sInf_max_two_point_sq 2 zero_le_two).trans (by norm_num)

/-- **Existential counterexample** on `Fin 2 → ℝ` separating all three variance quantities. -/
theorem exists_variance_ne_fin2 :
    ∃ (ε : (Fin 2 → ℝ) → ℝ) (X : Fin 2 → ℝ),
      IsSublinearExpectation 1 ε ∧
        ε (fun ω ↦ X ω ^ 2) - (ε X) ^ 2 < sublinearAmbiguousVar ε X ∧
        sublinearAmbiguousVar ε X < ε (fun ω ↦ (X ω - ε X) ^ 2) := by
  refine ⟨fun x ↦ max (x 0) (x 1), ![0, 1], isSublinearExpectation_max_fin2, ?_⟩
  obtain ⟨hvar, hdiff, hcent⟩ := sublinearAmbiguousVar_max_fin2_zero_one
  rw [hvar, hdiff, hcent]; norm_num
end AmbiguousMeanCounterexamples
end ProbabilityTheory
