module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smallest Singular Values, Local Error Bounds, and Differential Monotonicity

This module develops local error-bound theory and differential monotonicity characterizations for
nonlinear equations $E(x) = 0$ on real normed and inner product spaces:

1. **Smallest singular value of a continuous linear operator** (`minSingularValue`):
   defined as the infimum of $\|A v\|$ over the unit sphere $S(0, 1)$, with nonnegativity,
   scaling lower bound $\sigma_{\min}(A) \|v\| \le \|A v\|$, operator-norm comparison, universal
   lower-bound characterization under `[Nontrivial E]`, exact reciprocal formula
   $\sigma_{\min}(e) = \|e^{-1}\|^{-1}$ for continuous linear equivalences, and strict positivity
   for injective operators on nontrivial finite-dimensional spaces.
2. **Local and ball error bounds and Fréchet-derivative isolation**:
   local error bounds (`HasLocalErrorBound`) on neighborhoods of a solution set $X^*$ and ball
   error bounds (`HasBallErrorBound`) centered at $x^*$, the Fréchet remainder (`fderivRemainder`),
   local linear lower bounds, local solution isolation $B(x^*, r) \cap \{x : E(x) = 0\} = \{x^*\}$,
   exact point-to-set distance reduction on $B(x^*, r / 3)$, and existence of ball error bounds
   from Fréchet differentiability with positive smallest singular value.
3. **Differential monotonicity and symmetrized Jacobian coercivity**:
   symmetric and skew-symmetric parts (`symmPart`, `skewPart`) of bounded operators on real
   Hilbert spaces, positive semidefiniteness of the Fréchet derivative and its symmetric part
   for locally monotone operators, smallest-singular-value lower bounds from quadratic coercivity,
   and strong monotonicity on convex sets and balls from coercive continuous Fréchet derivatives.
4. **Nontrivial separation witnesses**:
   positive and negative error-bound witnesses on $\mathbb{R}$ (`id` vs. $x \mapsto x^2$), and the
   planar skew-symmetric rotation `skewRot` on `WithLp 2 (ℝ × ℝ)` satisfying
   $\sigma_{\min}(\mathrm{skewRot}) = 1$, vanishing symmetric part, global monotonicity, and a
   linear local error bound while failing strong monotonicity on every ball of positive radius.

## Main declarations

- Smallest singular value: `MonotoneEquation.minSingularValue`, `minSingularValue_def`,
  `bddBelow_image_norm_sphere`, `minSingularValue_nonneg`,
  `minSingularValue_le_apply_of_mem_sphere`, `minSingularValue_mul_norm_le`,
  `minSingularValue_le_opNorm`, `le_minSingularValue_iff`, `minSingularValue_zero`,
  `minSingularValue_id`, `minSingularValue_eq_one_of_norm_eq`,
  `injective_of_minSingularValue_pos`, `minSingularValue_pos_of_continuousLinearEquiv`,
  `minSingularValue_continuousLinearEquiv_eq_inv_opNorm_symm`,
  `minSingularValue_pos_of_injective`, `minSingularValue_pos_of_ker_eq_bot`,
  `minSingularValue_pos_iff_injective`.
- Error bounds and isolation: `MonotoneEquation.HasLocalErrorBound`, `hasLocalErrorBound_def`,
  `hasLocalErrorBound_iff`, `HasLocalErrorBound.theta_pos`, `HasLocalErrorBound.delta_pos`,
  `HasLocalErrorBound.bound`, `HasLocalErrorBound.mono`, `MonotoneEquation.HasBallErrorBound`,
  `hasBallErrorBound_def`, `hasBallErrorBound_iff`, `HasBallErrorBound.theta_pos`,
  `HasBallErrorBound.delta_pos`, `HasBallErrorBound.bound`, `HasBallErrorBound.mono`,
  `HasLocalErrorBound.hasBallErrorBound`, `MonotoneEquation.fderivRemainder`,
  `fderivRemainder_def`, `fderivRemainder_apply`, `isLittleO_fderivRemainder_of_hasFDerivAt`,
  `exists_ball_norm_sub_le_norm_of_hasFDerivAt`,
  `ball_inter_zeroSet_eq_singleton_of_norm_sub_le_norm`,
  `infDist_eq_norm_sub_of_mem_ball_div_three`,
  `exists_hasBallErrorBound_of_hasFDerivAt_of_forall_mul_norm_le`,
  `exists_hasBallErrorBound_of_hasFDerivAt_of_minSingularValue_pos`.
- Differential monotonicity and coercivity: `MonotoneEquation.symmPart`, `symmPart_def`,
  `symmPart_apply`, `adjoint_symmPart`, `MonotoneEquation.skewPart`, `skewPart_def`,
  `skewPart_apply`, `adjoint_skewPart`, `symmPart_add_skewPart`, `inner_symmPart_self`,
  `inner_skewPart_self`, `inner_fderiv_nonneg_of_eventually_inner_sub_nonneg`,
  `inner_fderiv_nonneg_of_isMonotoneOperatorOn_nhds`,
  `inner_symmPart_fderiv_nonneg_of_isMonotoneOperatorOn_nhds`,
  `le_minSingularValue_of_mul_norm_sq_le_inner`,
  `minSingularValue_pos_of_mul_norm_sq_le_inner`,
  `isStronglyMonotoneOperatorOn_of_convex_of_hasFDerivAt_of_coercive`,
  `isStronglyMonotoneOperatorOn_ball_of_hasFDerivAt_of_coercive`,
  `exists_ball_isStronglyMonotoneOperatorOn_of_continuousAt_fderiv`.
- Nontrivial witnesses: `hasLocalErrorBound_id_real`, `hasBallErrorBound_id_real`,
  `not_hasBallErrorBound_sq_real`, `not_hasLocalErrorBound_sq_real`,
  `MonotoneEquation.skewRot`, `skewRot_def`, `skewRot_apply`, `norm_skewRot`,
  `inner_skewRot_self`, `adjoint_skewRot`, `minSingularValue_skewRot`,
  `minSingularValue_skewRot_pos`, `symmPart_skewRot`, `isMonotoneOperator_skewRot`,
  `hasLocalErrorBound_skewRot`, `not_isStronglyMonotoneOperatorOn_ball_skewRot`.

## References

* Sucheol Lee, Donghwan Kim, *Semi-Anchored Multi-Step Gradient Descent Ascent Method for
  Structured Nonconvex-Nonconcave Composite Minimax Problems*, arXiv:2105.15042 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace MonotoneEquation

/-! ### Smallest Singular Value of a Continuous Linear Operator -/

section MinSingularValue

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The smallest singular value (minimum modulus) of a continuous linear operator `A : E →L[ℝ] F`,
defined as the infimum of `‖A v‖` over unit vectors `v ∈ Metric.sphere (0 : E) 1`. -/
noncomputable def minSingularValue (A : E →L[ℝ] F) : ℝ :=
  sInf ((fun v : E ↦ ‖A v‖) '' Metric.sphere (0 : E) 1)

/-- Definitional unfolding of `MonotoneEquation.minSingularValue`. -/
theorem minSingularValue_def (A : E →L[ℝ] F) :
    minSingularValue A = sInf ((fun v : E ↦ ‖A v‖) '' Metric.sphere (0 : E) 1) :=
  rfl

/-- The image of the unit sphere under `v ↦ ‖A v‖` is bounded below by `0`. -/
theorem bddBelow_image_norm_sphere (A : E →L[ℝ] F) :
    BddBelow ((fun v : E ↦ ‖A v‖) '' Metric.sphere (0 : E) 1) :=
  ⟨0, by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg (A v)⟩

/-- The smallest singular value of any continuous linear operator is nonnegative. -/
theorem minSingularValue_nonneg (A : E →L[ℝ] F) : 0 ≤ minSingularValue A :=
  Real.sInf_nonneg (by rintro _ ⟨v, _, rfl⟩; exact norm_nonneg (A v))

/-- On any unit vector `v ∈ Metric.sphere (0 : E) 1`, `minSingularValue A ≤ ‖A v‖`. -/
theorem minSingularValue_le_apply_of_mem_sphere (A : E →L[ℝ] F) {v : E}
    (hv : v ∈ Metric.sphere (0 : E) 1) :
    minSingularValue A ≤ ‖A v‖ :=
  csInf_le (bddBelow_image_norm_sphere A) ⟨v, hv, rfl⟩

/-- Scaling lower bound: `minSingularValue A * ‖v‖ ≤ ‖A v‖` holds for every vector `v : E`,
without assuming nontriviality of `E`. -/
theorem minSingularValue_mul_norm_le (A : E →L[ℝ] F) (v : E) :
    minSingularValue A * ‖v‖ ≤ ‖A v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle := minSingularValue_le_apply_of_mem_sphere A hu
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hpos.le
    rw [mul_inv_cancel_left₀ hpos.ne', mul_comm] at hmul
    exact hmul

/-- A continuous linear operator with positive smallest singular value is injective. -/
theorem injective_of_minSingularValue_pos {A : E →L[ℝ] F} (hpos : 0 < minSingularValue A) :
    Function.Injective A := by
  intro x y hxy
  have hle := minSingularValue_mul_norm_le A (x - y)
  rw [map_sub, hxy, sub_self, norm_zero] at hle
  have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hpos
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))

section Nontrivial

variable [Nontrivial E]

/-- On a nontrivial real normed space, the smallest singular value is bounded above by the
operator norm `‖A‖`. -/
theorem minSingularValue_le_opNorm (A : E →L[ℝ] F) : minSingularValue A ≤ ‖A‖ := by
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  have hvnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  calc
    minSingularValue A ≤ ‖A v‖ := minSingularValue_le_apply_of_mem_sphere A hv
    _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
    _ = ‖A‖ := by rw [hvnorm, mul_one]

/-- Universal characterization of `minSingularValue A` on a nontrivial real normed space:
`c ≤ minSingularValue A` if and only if `c * ‖v‖ ≤ ‖A v‖` for all `v : E`. -/
theorem le_minSingularValue_iff {A : E →L[ℝ] F} {c : ℝ} :
    c ≤ minSingularValue A ↔ ∀ v : E, c * ‖v‖ ≤ ‖A v‖ := by
  refine ⟨fun h v ↦ le_trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
      (minSingularValue_mul_norm_le A v), fun h ↦ ?_⟩
  have hne : ((fun v : E ↦ ‖A v‖) '' Metric.sphere (0 : E) 1).Nonempty :=
    ((NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one).image _
  refine le_csInf hne ?_
  rintro _ ⟨v, hv, rfl⟩
  have hvnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  simpa [hvnorm] using h v

/-- The smallest singular value of the zero operator on a nontrivial space is `0`. -/
@[simp]
theorem minSingularValue_zero : minSingularValue (0 : E →L[ℝ] F) = 0 := by
  refine le_antisymm ?_ (minSingularValue_nonneg _)
  simpa using minSingularValue_le_opNorm (0 : E →L[ℝ] F)

/-- The smallest singular value of the identity operator on a nontrivial space is `1`. -/
@[simp]
theorem minSingularValue_id : minSingularValue (ContinuousLinearMap.id ℝ E) = 1 := by
  refine le_antisymm ?_ (le_minSingularValue_iff.mpr fun v ↦ by simp)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  have hvnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  simpa [hvnorm] using minSingularValue_le_apply_of_mem_sphere (ContinuousLinearMap.id ℝ E) hv

/-- Any norm-preserving continuous linear operator on a nontrivial space has smallest singular
value equal to `1`. -/
theorem minSingularValue_eq_one_of_norm_eq {A : E →L[ℝ] F} (hnorm : ∀ v : E, ‖A v‖ = ‖v‖) :
    minSingularValue A = 1 := by
  refine le_antisymm ?_ (le_minSingularValue_iff.mpr fun v ↦ by simp [hnorm v])
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  have hvnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv
  calc
    minSingularValue A ≤ ‖A v‖ := minSingularValue_le_apply_of_mem_sphere A hv
    _ = 1 := by rw [hnorm v, hvnorm]

/-- For a continuous linear equivalence `e : E ≃L[ℝ] F` on a nontrivial space, the smallest
singular value of `e` equals `‖(e.symm : F →L[ℝ] E)‖⁻¹`. -/
theorem minSingularValue_continuousLinearEquiv_eq_inv_opNorm_symm (e : E ≃L[ℝ] F) :
    minSingularValue (e : E →L[ℝ] F) = ‖(e.symm : F →L[ℝ] E)‖⁻¹ := by
  have hsymm_ne : (e.symm : F →L[ℝ] E) ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hx0 : e.symm (e x) = 0 := by
      change (e.symm : F →L[ℝ] E) (e x) = 0
      simp [h0]
    exact hx (by simpa using hx0)
  have hsymm_pos : 0 < ‖(e.symm : F →L[ℝ] E)‖ := norm_pos_iff.mpr hsymm_ne
  have hge : ‖(e.symm : F →L[ℝ] E)‖⁻¹ ≤ minSingularValue (e : E →L[ℝ] F) := by
    refine le_minSingularValue_iff.mpr fun v ↦ ?_
    have hv : ‖v‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖e v‖ := by
      simpa using (e.symm : F →L[ℝ] E).le_opNorm (e v)
    exact (inv_mul_le_iff₀ hsymm_pos).mpr hv
  have hσ_pos : 0 < minSingularValue (e : E →L[ℝ] F) :=
    lt_of_lt_of_le (inv_pos.mpr hsymm_pos) hge
  have hle : minSingularValue (e : E →L[ℝ] F) ≤ ‖(e.symm : F →L[ℝ] E)‖⁻¹ := by
    have hop : ‖(e.symm : F →L[ℝ] E)‖ ≤ (minSingularValue (e : E →L[ℝ] F))⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun y ↦ ?_
      have hbound := minSingularValue_mul_norm_le (e : E →L[ℝ] F) (e.symm y)
      have hre : ‖(e : E →L[ℝ] F) (e.symm y)‖ = ‖y‖ := by simp
      rw [hre] at hbound
      exact (le_inv_mul_iff₀ hσ_pos).mpr hbound
    exact (le_inv_comm₀ hσ_pos hsymm_pos).mpr hop
  exact le_antisymm hle hge

/-- Every continuous linear equivalence on a nontrivial real normed space has strictly positive
smallest singular value. -/
theorem minSingularValue_pos_of_continuousLinearEquiv (e : E ≃L[ℝ] F) :
    0 < minSingularValue (e : E →L[ℝ] F) := by
  rw [minSingularValue_continuousLinearEquiv_eq_inv_opNorm_symm e, inv_pos, norm_pos_iff]
  intro h0
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx0 : e.symm (e x) = 0 := by
    change (e.symm : F →L[ℝ] E) (e x) = 0
    simp [h0]
  exact hx (by simpa using hx0)

end Nontrivial

section FiniteDimensional

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- On a nontrivial finite-dimensional real normed space, every injective continuous linear
operator has strictly positive smallest singular value. -/
theorem minSingularValue_pos_of_injective {A : E →L[ℝ] F} (hinj : Function.Injective A) :
    0 < minSingularValue A := by
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty :=
    (NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
  obtain ⟨v₀, hv₀, hmin⟩ := hcomp.exists_isMinOn hne A.continuous.norm.continuousOn
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    simp [h0] at hv₀
  have hAv₀_pos : 0 < ‖A v₀‖ := norm_pos_iff.mpr fun h0 ↦ hv₀_ne (hinj (by simpa using h0))
  have hle : ‖A v₀‖ ≤ minSingularValue A := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hmin hv
  exact lt_of_lt_of_le hAv₀_pos hle

/-- On a nontrivial finite-dimensional real normed space, a continuous linear operator with
trivial kernel has strictly positive smallest singular value. -/
theorem minSingularValue_pos_of_ker_eq_bot {A : E →L[ℝ] F} (hker : A.ker = ⊥) :
    0 < minSingularValue A :=
  minSingularValue_pos_of_injective (LinearMap.ker_eq_bot.mp hker)

/-- On a nontrivial finite-dimensional real normed space, a continuous linear operator has
strictly positive smallest singular value if and only if it is injective. -/
theorem minSingularValue_pos_iff_injective {A : E →L[ℝ] F} :
    0 < minSingularValue A ↔ Function.Injective A :=
  ⟨injective_of_minSingularValue_pos, minSingularValue_pos_of_injective⟩

end FiniteDimensional

end MinSingularValue

/-! ### Local and Ball Error Bounds and Fréchet-Derivative Isolation -/

section ErrorBoundDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- An operator `E : H → H` satisfies a *local error bound* with constant `ϑ > 0` and radius
`δ > 0` relative to `XStar : Set H` if `ϑ * Metric.infDist x XStar ≤ ‖E x‖` whenever
`Metric.infDist x XStar < δ`. -/
def HasLocalErrorBound (E : H → H) (XStar : Set H) (ϑ δ : ℝ) : Prop :=
  0 < ϑ ∧ 0 < δ ∧ ∀ x : H, Metric.infDist x XStar < δ → ϑ * Metric.infDist x XStar ≤ ‖E x‖

/-- Definitional equality for `MonotoneEquation.HasLocalErrorBound`. -/
theorem hasLocalErrorBound_def (E : H → H) (XStar : Set H) (ϑ δ : ℝ) :
    HasLocalErrorBound E XStar ϑ δ =
      (0 < ϑ ∧ 0 < δ ∧ ∀ x : H, Metric.infDist x XStar < δ → ϑ * Metric.infDist x XStar ≤ ‖E x‖) :=
  rfl

/-- Logical equivalence unfolding `MonotoneEquation.HasLocalErrorBound`. -/
@[simp, grind =]
theorem hasLocalErrorBound_iff {E : H → H} {XStar : Set H} {ϑ δ : ℝ} :
    HasLocalErrorBound E XStar ϑ δ ↔
      0 < ϑ ∧ 0 < δ ∧ ∀ x : H, Metric.infDist x XStar < δ → ϑ * Metric.infDist x XStar ≤ ‖E x‖ :=
  Iff.rfl

/-- Positivity of the error-bound constant `ϑ` in `HasLocalErrorBound`. -/
theorem HasLocalErrorBound.theta_pos {E : H → H} {XStar : Set H} {ϑ δ : ℝ}
    (h : HasLocalErrorBound E XStar ϑ δ) : 0 < ϑ :=
  h.1

/-- Positivity of the neighborhood radius `δ` in `HasLocalErrorBound`. -/
theorem HasLocalErrorBound.delta_pos {E : H → H} {XStar : Set H} {ϑ δ : ℝ}
    (h : HasLocalErrorBound E XStar ϑ δ) : 0 < δ :=
  h.2.1

/-- Quantitative error-bound inequality from `HasLocalErrorBound`. -/
theorem HasLocalErrorBound.bound {E : H → H} {XStar : Set H} {ϑ δ : ℝ}
    (h : HasLocalErrorBound E XStar ϑ δ) {x : H} (hx : Metric.infDist x XStar < δ) :
    ϑ * Metric.infDist x XStar ≤ ‖E x‖ :=
  h.2.2 x hx

/-- Monotonicity of `HasLocalErrorBound` in shrinking the constant `ϑ` and radius `δ`. -/
theorem HasLocalErrorBound.mono {E : H → H} {XStar : Set H} {ϑ ϑ' δ δ' : ℝ}
    (h : HasLocalErrorBound E XStar ϑ δ) (hϑ' : 0 < ϑ') (hϑle : ϑ' ≤ ϑ)
    (hδ' : 0 < δ') (hδle : δ' ≤ δ) :
    HasLocalErrorBound E XStar ϑ' δ' :=
  ⟨hϑ', hδ', fun _ hx ↦ le_trans (mul_le_mul_of_nonneg_right hϑle Metric.infDist_nonneg)
    (h.bound (lt_of_lt_of_le hx hδle))⟩

/-- An operator `E : H → H` satisfies a *ball error bound* centered at `xStar : H` with constant
`ϑ > 0` and radius `δ > 0` relative to `XStar : Set H` if `ϑ * Metric.infDist x XStar ≤ ‖E x‖`
for all `x ∈ Metric.ball xStar δ`. -/
def HasBallErrorBound (E : H → H) (XStar : Set H) (xStar : H) (ϑ δ : ℝ) : Prop :=
  0 < ϑ ∧ 0 < δ ∧ ∀ x ∈ Metric.ball xStar δ, ϑ * Metric.infDist x XStar ≤ ‖E x‖

/-- Definitional equality for `MonotoneEquation.HasBallErrorBound`. -/
theorem hasBallErrorBound_def (E : H → H) (XStar : Set H) (xStar : H) (ϑ δ : ℝ) :
    HasBallErrorBound E XStar xStar ϑ δ =
      (0 < ϑ ∧ 0 < δ ∧ ∀ x ∈ Metric.ball xStar δ, ϑ * Metric.infDist x XStar ≤ ‖E x‖) :=
  rfl

/-- Logical equivalence unfolding `MonotoneEquation.HasBallErrorBound`. -/
@[simp, grind =]
theorem hasBallErrorBound_iff {E : H → H} {XStar : Set H} {xStar : H} {ϑ δ : ℝ} :
    HasBallErrorBound E XStar xStar ϑ δ ↔
      0 < ϑ ∧ 0 < δ ∧ ∀ x ∈ Metric.ball xStar δ, ϑ * Metric.infDist x XStar ≤ ‖E x‖ :=
  Iff.rfl

/-- Positivity of the error-bound constant `ϑ` in `HasBallErrorBound`. -/
theorem HasBallErrorBound.theta_pos {E : H → H} {XStar : Set H} {xStar : H} {ϑ δ : ℝ}
    (h : HasBallErrorBound E XStar xStar ϑ δ) : 0 < ϑ :=
  h.1

/-- Positivity of the ball radius `δ` in `HasBallErrorBound`. -/
theorem HasBallErrorBound.delta_pos {E : H → H} {XStar : Set H} {xStar : H} {ϑ δ : ℝ}
    (h : HasBallErrorBound E XStar xStar ϑ δ) : 0 < δ :=
  h.2.1

/-- Quantitative error-bound inequality from `HasBallErrorBound`. -/
theorem HasBallErrorBound.bound {E : H → H} {XStar : Set H} {xStar : H} {ϑ δ : ℝ}
    (h : HasBallErrorBound E XStar xStar ϑ δ) {x : H} (hx : x ∈ Metric.ball xStar δ) :
    ϑ * Metric.infDist x XStar ≤ ‖E x‖ :=
  h.2.2 x hx

/-- Monotonicity of `HasBallErrorBound` in shrinking the constant `ϑ` and radius `δ`. -/
theorem HasBallErrorBound.mono {E : H → H} {XStar : Set H} {xStar : H} {ϑ ϑ' δ δ' : ℝ}
    (h : HasBallErrorBound E XStar xStar ϑ δ) (hϑ' : 0 < ϑ') (hϑle : ϑ' ≤ ϑ)
    (hδ' : 0 < δ') (hδle : δ' ≤ δ) :
    HasBallErrorBound E XStar xStar ϑ' δ' :=
  ⟨hϑ', hδ', fun _ hx ↦ le_trans (mul_le_mul_of_nonneg_right hϑle Metric.infDist_nonneg)
    (h.bound (Metric.ball_subset_ball hδle hx))⟩

/-- Any local error bound relative to `XStar` implies a ball error bound with the same constant
and radius centered at every point `xStar ∈ XStar`. -/
theorem HasLocalErrorBound.hasBallErrorBound {E : H → H} {XStar : Set H} {xStar : H} {ϑ δ : ℝ}
    (h : HasLocalErrorBound E XStar ϑ δ) (hxStar : xStar ∈ XStar) :
    HasBallErrorBound E XStar xStar ϑ δ :=
  ⟨h.theta_pos, h.delta_pos, fun _ hx ↦
    h.bound (lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hxStar) (Metric.mem_ball.mp hx))⟩

/-- Local isolation of zeros: if `E xStar = 0` and `c * ‖x - xStar‖ ≤ ‖E x‖` on
`Metric.ball xStar r` with `c > 0` and `r > 0`, then `xStar` is the unique zero of `E` in
`Metric.ball xStar r`. -/
theorem ball_inter_zeroSet_eq_singleton_of_norm_sub_le_norm {E : H → H} {xStar : H} {r c : ℝ}
    (hzero : E xStar = 0) (hr : 0 < r) (hc : 0 < c)
    (hbound : ∀ x ∈ Metric.ball xStar r, c * ‖x - xStar‖ ≤ ‖E x‖) :
    Metric.ball xStar r ∩ {x : H | E x = 0} = {xStar} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxball, hx0⟩ ↦ ?_, fun hxeq ↦ ?_⟩
  · have hle := hbound x hxball
    rw [hx0, norm_zero] at hle
    have hnorm : ‖x - xStar‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hc
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  · subst hxeq
    exact ⟨Metric.mem_ball_self hr, hzero⟩

/-- If `xStar ∈ XStar` is isolated in `XStar` inside `Metric.ball xStar r`, then for every
`x ∈ Metric.ball xStar (r / 3)`, the distance from `x` to `XStar` equals `‖x - xStar‖`. -/
theorem infDist_eq_norm_sub_of_mem_ball_div_three {XStar : Set H} {xStar x : H} {r : ℝ}
    (hxStar : xStar ∈ XStar) (hiso : ∀ z ∈ XStar, z ∈ Metric.ball xStar r → z = xStar)
    (hx : x ∈ Metric.ball xStar (r / 3)) :
    Metric.infDist x XStar = ‖x - xStar‖ := by
  have hxdist : dist x xStar < r / 3 := Metric.mem_ball.mp hx
  refine le_antisymm ?_ ?_
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hxStar
  · rw [Metric.le_infDist ⟨xStar, hxStar⟩]
    intro z hz
    by_cases hzb : z ∈ Metric.ball xStar r
    · rw [hiso z hz hzb, dist_eq_norm]
    · have hzr : r ≤ dist z xStar := not_lt.mp (by simpa [Metric.mem_ball] using hzb)
      have htri : dist z xStar ≤ dist z x + dist x xStar := dist_triangle z x xStar
      rw [dist_comm z x] at htri
      rw [← dist_eq_norm]
      linarith [dist_nonneg (x := x) (y := xStar)]

end ErrorBoundDefs

section FDerivErrorBound

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- First-order Fréchet remainder `E x - J (x - xStar)` of an operator `E : H → H` relative to a
linearization `J : H →L[ℝ] H` at `xStar : H`. -/
def fderivRemainder (E : H → H) (J : H →L[ℝ] H) (xStar x : H) : H :=
  E x - J (x - xStar)

/-- Definitional equality for `MonotoneEquation.fderivRemainder`. -/
theorem fderivRemainder_def (E : H → H) (J : H →L[ℝ] H) (xStar x : H) :
    fderivRemainder E J xStar x = E x - J (x - xStar) :=
  rfl

/-- Evaluation rule for `MonotoneEquation.fderivRemainder`. -/
@[simp, grind =]
theorem fderivRemainder_apply (E : H → H) (J : H →L[ℝ] H) (xStar x : H) :
    fderivRemainder E J xStar x = E x - J (x - xStar) :=
  rfl

/-- When `E xStar = 0` and `HasFDerivAt E J xStar`, the Fréchet remainder `fderivRemainder E J
xStar` is little-o of `x - xStar` as `x → xStar`. -/
theorem isLittleO_fderivRemainder_of_hasFDerivAt {E : H → H} {J : H →L[ℝ] H} {xStar : H}
    (hzero : E xStar = 0) (hderiv : HasFDerivAt E J xStar) :
    (fun x : H ↦ fderivRemainder E J xStar x) =o[𝓝 xStar] fun x : H ↦ x - xStar := by
  simpa [fderivRemainder_apply, hzero] using hderiv.isLittleO

/-- Local linear lower bound from Fréchet differentiability: if `E xStar = 0`,
`HasFDerivAt E J xStar`, and `c₀ * ‖v‖ ≤ ‖J v‖` with `c₀ > 0`, then there exists `r > 0` such that
`(c₀ / 2) * ‖x - xStar‖ ≤ ‖E x‖` on `Metric.ball xStar r`. -/
theorem exists_ball_norm_sub_le_norm_of_hasFDerivAt {E : H → H} {J : H →L[ℝ] H} {xStar : H}
    {c₀ : ℝ} (hzero : E xStar = 0) (hderiv : HasFDerivAt E J xStar) (hc : 0 < c₀)
    (hJ : ∀ v : H, c₀ * ‖v‖ ≤ ‖J v‖) :
    ∃ r > 0, ∀ x ∈ Metric.ball xStar r, (c₀ / 2) * ‖x - xStar‖ ≤ ‖E x‖ := by
  have hlittle := (isLittleO_fderivRemainder_of_hasFDerivAt hzero hderiv).bound (half_pos hc)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlittle
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  have hrem : ‖fderivRemainder E J xStar x‖ ≤ (c₀ / 2) * ‖x - xStar‖ :=
    hball (Metric.mem_ball.mp hx)
  have htri : ‖J (x - xStar)‖ ≤ ‖E x‖ + ‖fderivRemainder E J xStar x‖ := by
    have hsplit : J (x - xStar) = E x - fderivRemainder E J xStar x := by
      simp [fderivRemainder_apply]
    calc
      ‖J (x - xStar)‖ = ‖E x - fderivRemainder E J xStar x‖ := by rw [hsplit]
      _ ≤ ‖E x‖ + ‖fderivRemainder E J xStar x‖ := norm_sub_le _ _
  linarith [hJ (x - xStar)]

/-- Fréchet-derivative local error-bound and isolation theorem: if `E xStar = 0`,
`HasFDerivAt E J xStar`, and `c₀ * ‖v‖ ≤ ‖J v‖` with `c₀ > 0`, then there exists `δ > 0` such
that `E` satisfies a ball error bound with constant `c₀ / 2` on `Metric.ball xStar δ` relative to
the zero set `{x : H | E x = 0}`, the distance to the zero set equals `‖x - xStar‖` on that ball,
and `xStar` is the unique zero of `E` in `Metric.ball xStar δ`. -/
theorem exists_hasBallErrorBound_of_hasFDerivAt_of_forall_mul_norm_le {E : H → H} {J : H →L[ℝ] H}
    {xStar : H} {c₀ : ℝ} (hzero : E xStar = 0) (hderiv : HasFDerivAt E J xStar) (hc : 0 < c₀)
    (hJ : ∀ v : H, c₀ * ‖v‖ ≤ ‖J v‖) :
    ∃ δ > 0,
      HasBallErrorBound E {x : H | E x = 0} xStar (c₀ / 2) δ ∧
      (∀ x ∈ Metric.ball xStar δ, Metric.infDist x {x : H | E x = 0} = ‖x - xStar‖) ∧
      Metric.ball xStar δ ∩ {x : H | E x = 0} = {xStar} := by
  obtain ⟨r, hr, hbound⟩ := exists_ball_norm_sub_le_norm_of_hasFDerivAt hzero hderiv hc hJ
  have hiso_r : Metric.ball xStar r ∩ {x : H | E x = 0} = {xStar} :=
    ball_inter_zeroSet_eq_singleton_of_norm_sub_le_norm hzero hr (half_pos hc) hbound
  have hiso_pt : ∀ z ∈ {x : H | E x = 0}, z ∈ Metric.ball xStar r → z = xStar := by
    intro z hz hzb
    have hmem : z ∈ Metric.ball xStar r ∩ {x : H | E x = 0} := ⟨hzb, hz⟩
    rw [hiso_r] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hδ : 0 < r / 3 := by linarith
  have hsub : Metric.ball xStar (r / 3) ⊆ Metric.ball xStar r :=
    Metric.ball_subset_ball (by linarith)
  have hdist :
      ∀ x ∈ Metric.ball xStar (r / 3), Metric.infDist x {x : H | E x = 0} = ‖x - xStar‖ :=
    fun x hx ↦ infDist_eq_norm_sub_of_mem_ball_div_three hzero hiso_pt hx
  refine ⟨r / 3, hδ, ?_, hdist, ?_⟩
  · refine ⟨half_pos hc, hδ, fun x hx ↦ ?_⟩
    rw [hdist x hx]
    exact hbound x (hsub hx)
  · exact ball_inter_zeroSet_eq_singleton_of_norm_sub_le_norm hzero hδ (half_pos hc)
      (fun x hx ↦ hbound x (hsub hx))

/-- Fréchet-derivative local error-bound and isolation theorem via smallest singular value:
if `E xStar = 0`, `HasFDerivAt E J xStar`, and `0 < minSingularValue J`, then there exists `δ > 0`
such that `E` satisfies a ball error bound with constant `minSingularValue J / 2` on
`Metric.ball xStar δ`, exact distance reduction `Metric.infDist x {x | E x = 0} = ‖x - xStar‖`,
and local solution isolation on `Metric.ball xStar δ`. -/
theorem exists_hasBallErrorBound_of_hasFDerivAt_of_minSingularValue_pos {E : H → H}
    {J : H →L[ℝ] H} {xStar : H} (hzero : E xStar = 0) (hderiv : HasFDerivAt E J xStar)
    (hσ : 0 < minSingularValue J) :
    ∃ δ > 0,
      HasBallErrorBound E {x : H | E x = 0} xStar (minSingularValue J / 2) δ ∧
      (∀ x ∈ Metric.ball xStar δ, Metric.infDist x {x : H | E x = 0} = ‖x - xStar‖) ∧
      Metric.ball xStar δ ∩ {x : H | E x = 0} = {xStar} :=
  exists_hasBallErrorBound_of_hasFDerivAt_of_forall_mul_norm_le hzero hderiv hσ
    (minSingularValue_mul_norm_le J)

end FDerivErrorBound

/-! ### Differential Monotonicity and Symmetrized Jacobian Coercivity -/

section SymmSkewParts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The symmetric part `(1 / 2) • (A + A.adjoint)` of a bounded linear operator `A : H →L[ℝ] H`
on a real Hilbert space. -/
noncomputable def symmPart (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (1 / 2 : ℝ) • (A + A.adjoint)

/-- Definitional unfolding of `MonotoneEquation.symmPart`. -/
theorem symmPart_def (A : H →L[ℝ] H) :
    symmPart A = (1 / 2 : ℝ) • (A + A.adjoint) :=
  rfl

/-- Pointwise evaluation of `MonotoneEquation.symmPart`. -/
@[simp, grind =]
theorem symmPart_apply (A : H →L[ℝ] H) (v : H) :
    symmPart A v = (1 / 2 : ℝ) • (A v + A.adjoint v) :=
  rfl

/-- The symmetric part `symmPart A` is self-adjoint. -/
@[simp]
theorem adjoint_symmPart (A : H →L[ℝ] H) : (symmPart A).adjoint = symmPart A := by
  rw [symmPart_def, map_smul, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]

/-- The skew-symmetric part `(1 / 2) • (A - A.adjoint)` of a bounded linear operator
`A : H →L[ℝ] H` on a real Hilbert space. -/
noncomputable def skewPart (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (1 / 2 : ℝ) • (A - A.adjoint)

/-- Definitional unfolding of `MonotoneEquation.skewPart`. -/
theorem skewPart_def (A : H →L[ℝ] H) :
    skewPart A = (1 / 2 : ℝ) • (A - A.adjoint) :=
  rfl

/-- Pointwise evaluation of `MonotoneEquation.skewPart`. -/
@[simp, grind =]
theorem skewPart_apply (A : H →L[ℝ] H) (v : H) :
    skewPart A v = (1 / 2 : ℝ) • (A v - A.adjoint v) :=
  rfl

/-- The skew-symmetric part `skewPart A` is skew-adjoint. -/
@[simp]
theorem adjoint_skewPart (A : H →L[ℝ] H) : (skewPart A).adjoint = -skewPart A := by
  rw [skewPart_def, map_smul, map_sub, ContinuousLinearMap.adjoint_adjoint, ← smul_neg, neg_sub]

/-- Decomposition of a bounded linear operator into its symmetric and skew-symmetric parts:
`symmPart A + skewPart A = A`. -/
theorem symmPart_add_skewPart (A : H →L[ℝ] H) : symmPart A + skewPart A = A := by
  ext v
  simp only [add_apply, symmPart_apply, skewPart_apply]
  rw [← smul_add]
  have hsum : (A v + A.adjoint v) + (A v - A.adjoint v) = (2 : ℝ) • A v := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul]
  norm_num

/-- The quadratic form of `symmPart A` agrees with the quadratic form of `A`:
`⟪symmPart A v, v⟫_ℝ = ⟪A v, v⟫_ℝ`. -/
theorem inner_symmPart_self (A : H →L[ℝ] H) (v : H) :
    ⟪symmPart A v, v⟫_ℝ = ⟪A v, v⟫_ℝ := by
  rw [symmPart_apply, real_inner_smul_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm v (A v)]
  ring

/-- The quadratic form of `skewPart A` vanishes identically: `⟪skewPart A v, v⟫_ℝ = 0`. -/
theorem inner_skewPart_self (A : H →L[ℝ] H) (v : H) :
    ⟪skewPart A v, v⟫_ℝ = 0 := by
  rw [skewPart_apply, real_inner_smul_left, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm v (A v)]
  ring

end SymmSkewParts

section DifferentialMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local monotonicity at `x` implies positive semidefiniteness of the Fréchet derivative `J`:
if `HasFDerivAt E J x` and `0 ≤ ⟪E y - E x, y - x⟫_ℝ` eventually as `y → x`, then
`0 ≤ ⟪J v, v⟫_ℝ` for all `v : H`. -/
theorem inner_fderiv_nonneg_of_eventually_inner_sub_nonneg {E : H → H} {J : H →L[ℝ] H} {x : H}
    (hderiv : HasFDerivAt E J x) (hmono : ∀ᶠ y in 𝓝 x, 0 ≤ ⟪E y - E x, y - x⟫_ℝ) :
    ∀ v : H, 0 ≤ ⟪J v, v⟫_ℝ := by
  intro v
  let g : ℝ → H := fun t ↦ x + t • v
  have hg : HasDerivAt g v 0 := by
    simpa [g] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hg0 : g 0 = x := by simp [g]
  have hEg : HasDerivAt (fun t : ℝ ↦ E (g t)) (J v) 0 :=
    (by rwa [hg0] : HasFDerivAt E J (g 0)).comp_hasDerivAt 0 hg
  let φ : ℝ → ℝ := fun t ↦ ⟪E (g t) - E x, v⟫_ℝ
  have hφ : HasDerivAt φ ⟪J v, v⟫_ℝ 0 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ E (g t) - E x) (J v) 0 := hEg.sub_const (E x)
    simpa [φ] using hsub.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * φ t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪J v, v⟫_ℝ) := by
    simpa [φ, hg0, smul_eq_mul] using hφ.tendsto_slope_zero_right
  have hmono_t : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ ⟪E (g t) - E x, g t - x⟫_ℝ :=
    hg.continuousAt.tendsto.eventually (by simpa [hg0] using hmono)
  have hmono_right : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * φ t := by
    filter_upwards [nhdsWithin_le_nhds hmono_t, self_mem_nhdsWithin] with t ht htpos
    have hsub : g t - x = t • v := by simp [g]
    rw [hsub, real_inner_smul_right] at ht
    exact mul_nonneg (inv_nonneg.mpr htpos.le) (nonneg_of_mul_nonneg_right ht htpos)
  exact ge_of_tendsto hslope hmono_right

/-- If `E` is monotone on a neighborhood `U ∈ 𝓝 x` and has Fréchet derivative `J` at `x`, then
`0 ≤ ⟪J v, v⟫_ℝ` for all `v : H`. -/
theorem inner_fderiv_nonneg_of_isMonotoneOperatorOn_nhds {E : H → H} {J : H →L[ℝ] H} {x : H}
    {U : Set H} (hderiv : HasFDerivAt E J x) (hU : U ∈ 𝓝 x)
    (hmono : GameTheory.IsMonotoneOperatorOn U E) :
    ∀ v : H, 0 ≤ ⟪J v, v⟫_ℝ := by
  have hx : x ∈ U := mem_of_mem_nhds hU
  have hev : ∀ᶠ y in 𝓝 x, 0 ≤ ⟪E y - E x, y - x⟫_ℝ :=
    Filter.mem_of_superset hU fun y hy ↦ (GameTheory.isMonotoneOperatorOn_iff.mp hmono) y hy x hx
  exact inner_fderiv_nonneg_of_eventually_inner_sub_nonneg hderiv hev

/-- If `E` is monotone on a neighborhood `U ∈ 𝓝 x` in a real Hilbert space and has Fréchet
derivative `J` at `x`, then the symmetric part `symmPart J` is positive semidefinite. -/
theorem inner_symmPart_fderiv_nonneg_of_isMonotoneOperatorOn_nhds [CompleteSpace H] {E : H → H}
    {J : H →L[ℝ] H} {x : H} {U : Set H} (hderiv : HasFDerivAt E J x) (hU : U ∈ 𝓝 x)
    (hmono : GameTheory.IsMonotoneOperatorOn U E) :
    ∀ v : H, 0 ≤ ⟪symmPart J v, v⟫_ℝ := by
  intro v
  rw [inner_symmPart_self]
  exact inner_fderiv_nonneg_of_isMonotoneOperatorOn_nhds hderiv hU hmono v

/-- Coercivity lower bound on the smallest singular value: on a nontrivial real inner product
space, if `μ * ‖v‖ ^ 2 ≤ ⟪J v, v⟫_ℝ` for all `v : H`, then `μ ≤ minSingularValue J`. -/
theorem le_minSingularValue_of_mul_norm_sq_le_inner [Nontrivial H] {J : H →L[ℝ] H} {μ : ℝ}
    (hcoerc : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪J v, v⟫_ℝ) :
    μ ≤ minSingularValue J := by
  refine le_minSingularValue_iff.mpr fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv
    simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsq : μ * ‖v‖ * ‖v‖ ≤ ‖J v‖ * ‖v‖ := by
      calc
        μ * ‖v‖ * ‖v‖ = μ * ‖v‖ ^ 2 := by ring
        _ ≤ ⟪J v, v⟫_ℝ := hcoerc v
        _ ≤ ‖J v‖ * ‖v‖ := real_inner_le_norm (J v) v
    exact le_of_mul_le_mul_right hsq hpos

/-- Positive coercivity `μ * ‖v‖ ^ 2 ≤ ⟪J v, v⟫_ℝ` with `0 < μ` on a nontrivial real inner product
space implies `0 < minSingularValue J`. -/
theorem minSingularValue_pos_of_mul_norm_sq_le_inner [Nontrivial H] {J : H →L[ℝ] H} {μ : ℝ}
    (hμ : 0 < μ) (hcoerc : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪J v, v⟫_ℝ) :
    0 < minSingularValue J :=
  lt_of_lt_of_le hμ (le_minSingularValue_of_mul_norm_sq_le_inner hcoerc)

/-- Mean-value characterization of strong monotonicity on a convex set: if `E` has Fréchet
derivative `J z` at every `z ∈ s` satisfying `μ * ‖v‖ ^ 2 ≤ ⟪J z v, v⟫_ℝ`, then `E` is
`μ`-strongly monotone on `s`. -/
theorem isStronglyMonotoneOperatorOn_of_convex_of_hasFDerivAt_of_coercive {s : Set H}
    (hconv : Convex ℝ s) {E : H → H} {J : H → H →L[ℝ] H} {μ : ℝ}
    (hderiv : ∀ z ∈ s, HasFDerivAt E (J z) z)
    (hcoerc : ∀ z ∈ s, ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪J z v, v⟫_ℝ) :
    GameTheory.IsStronglyMonotoneOperatorOn s μ E := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x hx y hy
  let v : H := x - y
  let γ : ℝ → H := fun t ↦ y + t • v
  let φ : ℝ → ℝ := fun t ↦ ⟪E (γ t), v⟫_ℝ
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ s := by
    intro t ht
    have hcomb : γ t = (1 - t) • y + t • x := by
      simp only [γ, v, sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb]
    exact hconv hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ ⟪J (γ t) v, v⟫_ℝ t := by
    intro t ht
    have hγ : HasDerivAt γ v t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add y
    have hEγ : HasDerivAt (fun s : ℝ ↦ E (γ s)) (J (γ t) v) t :=
      (hderiv (γ t) (hγ_mem t ht)).comp_hasDerivAt t hγ
    simpa [φ] using hEγ.inner ℝ (hasDerivAt_const t v)
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := fun t ht ↦
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ ⟪J (γ t) v, v⟫_ℝ)
    zero_lt_one hφ_cont (fun t ht ↦ hφ_deriv t (Set.Ioo_subset_Icc_self ht))
  have hdiff : φ 1 - φ 0 = ⟪E x - E y, x - y⟫_ℝ := by
    simp [φ, γ, v, inner_sub_left]
  rw [sub_zero, div_one, hdiff] at hslope
  rw [← hslope]
  exact hcoerc (γ c) (hγ_mem c (Set.Ioo_subset_Icc_self hc)) v

/-- If `E` has Fréchet derivative `J z` at every `z ∈ Metric.ball xStar δ` satisfying
`μ * ‖v‖ ^ 2 ≤ ⟪J z v, v⟫_ℝ`, then `E` is `μ`-strongly monotone on `Metric.ball xStar δ`. -/
theorem isStronglyMonotoneOperatorOn_ball_of_hasFDerivAt_of_coercive {E : H → H}
    {J : H → H →L[ℝ] H} {xStar : H} {δ μ : ℝ}
    (hderiv : ∀ z ∈ Metric.ball xStar δ, HasFDerivAt E (J z) z)
    (hcoerc : ∀ z ∈ Metric.ball xStar δ, ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪J z v, v⟫_ℝ) :
    GameTheory.IsStronglyMonotoneOperatorOn (Metric.ball xStar δ) μ E :=
  isStronglyMonotoneOperatorOn_of_convex_of_hasFDerivAt_of_coercive (convex_ball xStar δ)
    hderiv hcoerc

/-- Local strong monotonicity from a continuous coercive Fréchet derivative: if `E` has Fréchet
derivative `J z` near `xStar`, `J` is continuous at `xStar`, and `μ * ‖v‖ ^ 2 ≤ ⟪J xStar v, v⟫_ℝ`
with `0 < μ`, then `E` is `(μ / 2)`-strongly monotone on some ball `Metric.ball xStar δ` with
`δ > 0`. -/
theorem exists_ball_isStronglyMonotoneOperatorOn_of_continuousAt_fderiv {E : H → H}
    {J : H → H →L[ℝ] H} {xStar : H} {μ : ℝ}
    (hderiv : ∀ᶠ z in 𝓝 xStar, HasFDerivAt E (J z) z) (hcont : ContinuousAt J xStar)
    (hμ : 0 < μ) (hcoerc : ∀ v : H, μ * ‖v‖ ^ 2 ≤ ⟪J xStar v, v⟫_ℝ) :
    ∃ δ > 0, GameTheory.IsStronglyMonotoneOperatorOn (Metric.ball xStar δ) (μ / 2) E := by
  have hclose : ∀ᶠ z in 𝓝 xStar, dist (J z) (J xStar) < μ / 2 :=
    Metric.tendsto_nhds.mp hcont (μ / 2) (half_pos hμ)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hderiv.and hclose)
  refine ⟨δ, hδ, isStronglyMonotoneOperatorOn_ball_of_hasFDerivAt_of_coercive
    (fun z hz ↦ (hball (Metric.mem_ball.mp hz)).1) fun z hz v ↦ ?_⟩
  have hnorm : ‖J z - J xStar‖ < μ / 2 := by
    simpa [dist_eq_norm] using (hball (Metric.mem_ball.mp hz)).2
  have hpert : |⟪(J z - J xStar) v, v⟫_ℝ| ≤ (μ / 2) * ‖v‖ ^ 2 := by
    calc
      |⟪(J z - J xStar) v, v⟫_ℝ| ≤ ‖(J z - J xStar) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖J z - J xStar‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((J z - J xStar).le_opNorm v) (norm_nonneg v)
      _ = ‖J z - J xStar‖ * ‖v‖ ^ 2 := by ring
      _ ≤ (μ / 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hnorm.le (sq_nonneg ‖v‖)
  have hlower : -((μ / 2) * ‖v‖ ^ 2) ≤ ⟪(J z - J xStar) v, v⟫_ℝ := (abs_le.mp hpert).1
  have hsplit : ⟪J z v, v⟫_ℝ = ⟪J xStar v, v⟫_ℝ + ⟪(J z - J xStar) v, v⟫_ℝ := by
    rw [sub_apply, inner_sub_left]
    ring
  linarith [hcoerc v]

end DifferentialMonotonicity

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- Positive error-bound witness on `ℝ`: the identity operator satisfies `HasLocalErrorBound`
relative to `{0}` with constant `1` and radius `1`. -/
theorem hasLocalErrorBound_id_real : HasLocalErrorBound (id : ℝ → ℝ) ({0} : Set ℝ) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun x _ ↦ ?_⟩
  simp [Metric.infDist_singleton, dist_eq_norm]

/-- Positive ball error-bound witness on `ℝ`: the identity operator satisfies `HasBallErrorBound`
at `0` relative to `{0}` with constant `1` and radius `1`. -/
theorem hasBallErrorBound_id_real : HasBallErrorBound (id : ℝ → ℝ) ({0} : Set ℝ) 0 1 1 :=
  hasLocalErrorBound_id_real.hasBallErrorBound (Set.mem_singleton 0)

/-- Negative ball error-bound witness on `ℝ`: the degenerate map `x ↦ x ^ 2` fails
`HasBallErrorBound` at `0` relative to `{0}` for every `ϑ` and `δ`. -/
theorem not_hasBallErrorBound_sq_real (ϑ δ : ℝ) :
    ¬ HasBallErrorBound (fun x : ℝ ↦ x ^ 2) ({0} : Set ℝ) 0 ϑ δ := by
  intro h
  have hϑ : 0 < ϑ := h.theta_pos
  have hδ : 0 < δ := h.delta_pos
  let x : ℝ := min (δ / 2) (ϑ / 2)
  have hx_pos : 0 < x := lt_min (half_pos hδ) (half_pos hϑ)
  have hx_lt_δ : x < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hx_le_half_ϑ : x ≤ ϑ / 2 := min_le_right _ _
  have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
    exact hx_lt_δ
  have hbound := h.bound hx_ball
  rw [Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), sq] at hbound
  linarith [le_of_mul_le_mul_right hbound hx_pos]

/-- Negative local error-bound witness on `ℝ`: the degenerate map `x ↦ x ^ 2` fails
`HasLocalErrorBound` relative to `{0}` for every `ϑ` and `δ`. -/
theorem not_hasLocalErrorBound_sq_real (ϑ δ : ℝ) :
    ¬ HasLocalErrorBound (fun x : ℝ ↦ x ^ 2) ({0} : Set ℝ) ϑ δ :=
  fun h ↦ not_hasBallErrorBound_sq_real ϑ δ (h.hasBallErrorBound (Set.mem_singleton 0))

/-- The planar skew-symmetric quarter-turn operator `(u, v) ↦ (-v, u)` on `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def skewRot : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm : (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
    ((-WithLp.sndL 2 ℝ ℝ ℝ).prod (WithLp.fstL 2 ℝ ℝ ℝ))

/-- Definitional unfolding of `MonotoneEquation.skewRot`. -/
theorem skewRot_def :
    skewRot =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm : (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
        ((-WithLp.sndL 2 ℝ ℝ ℝ).prod (WithLp.fstL 2 ℝ ℝ ℝ)) :=
  rfl

/-- Pointwise formula for `MonotoneEquation.skewRot`. -/
@[simp, grind =]
theorem skewRot_apply (x : WithLp 2 (ℝ × ℝ)) :
    skewRot x = WithLp.toLp 2 (-(WithLp.ofLp x).2, (WithLp.ofLp x).1) :=
  rfl

/-- `MonotoneEquation.skewRot` is an isometry: `‖skewRot x‖ = ‖x‖` for all `x`. -/
theorem norm_skewRot (x : WithLp 2 (ℝ × ℝ)) : ‖skewRot x‖ = ‖x‖ := by
  have hsq : ‖skewRot x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [skewRot_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `MonotoneEquation.skewRot` is orthogonal to every input vector: `⟪skewRot x, x⟫_ℝ = 0`. -/
theorem inner_skewRot_self (x : WithLp 2 (ℝ × ℝ)) : ⟪skewRot x, x⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply, skewRot_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- `MonotoneEquation.skewRot` is skew-adjoint: `skewRot.adjoint = -skewRot`. -/
theorem adjoint_skewRot : skewRot.adjoint = -skewRot := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [neg_apply, inner_neg_left, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply, skewRot_apply, skewRot_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The smallest singular value of `MonotoneEquation.skewRot` equals `1`. -/
theorem minSingularValue_skewRot : minSingularValue skewRot = 1 :=
  minSingularValue_eq_one_of_norm_eq norm_skewRot

/-- The smallest singular value of `MonotoneEquation.skewRot` is strictly positive. -/
theorem minSingularValue_skewRot_pos : 0 < minSingularValue skewRot := by
  rw [minSingularValue_skewRot]
  exact zero_lt_one

/-- The symmetric part of `MonotoneEquation.skewRot` vanishes identically. -/
theorem symmPart_skewRot : symmPart skewRot = 0 := by
  rw [symmPart_def, adjoint_skewRot, add_neg_cancel, smul_zero]

/-- `MonotoneEquation.skewRot` is a monotone operator on `WithLp 2 (ℝ × ℝ)`. -/
theorem isMonotoneOperator_skewRot : IsMonotoneOperator skewRot := by
  rw [isMonotoneOperator_iff]
  intro x y
  rw [← map_sub, inner_skewRot_self]

/-- `MonotoneEquation.skewRot` satisfies a local error bound relative to `{0}` with constant `1`
and radius `1`. -/
theorem hasLocalErrorBound_skewRot :
    HasLocalErrorBound skewRot ({0} : Set (WithLp 2 (ℝ × ℝ))) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun x _ ↦ ?_⟩
  rw [Metric.infDist_singleton, dist_zero_right, one_mul, norm_skewRot]

/-- `MonotoneEquation.skewRot` is not `μ`-strongly monotone on any ball `Metric.ball 0 r` of
positive radius `r > 0` for any `μ > 0`, separating positive smallest singular value and local
error bounds from local strong monotonicity. -/
theorem not_isStronglyMonotoneOperatorOn_ball_skewRot {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) :
    ¬ GameTheory.IsStronglyMonotoneOperatorOn (Metric.ball (0 : WithLp 2 (ℝ × ℝ)) r) μ skewRot := by
  intro hstrong
  let x : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (r / 2, 0)
  have hx_norm : ‖x‖ = r / 2 := by
    have hsq : ‖x‖ ^ 2 = (r / 2) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [x, abs_of_pos hr]
    exact (sq_eq_sq₀ (norm_nonneg x) (half_pos hr).le).mp hsq
  have hx_ball : x ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) r := by
    rw [Metric.mem_ball, dist_zero_right, hx_norm]
    exact half_lt_self hr
  have h0_ball : (0 : WithLp 2 (ℝ × ℝ)) ∈ Metric.ball (0 : WithLp 2 (ℝ × ℝ)) r :=
    Metric.mem_ball_self hr
  have hineq := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hstrong) x hx_ball 0 h0_ball
  rw [map_zero, sub_zero, sub_zero, inner_skewRot_self, hx_norm] at hineq
  linarith [mul_pos hμ (sq_pos_of_pos (half_pos hr))]

end Witnesses

end MonotoneEquation
