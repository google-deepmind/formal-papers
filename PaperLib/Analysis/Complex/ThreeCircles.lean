module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.ClosedAnnulus

import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.Complex.Annulus.Basic

/-!
# Hadamard's Three-Circles Theorem and Logarithmic Convexity on Annuli

Pulling a Banach-valued holomorphic map on a concentric annulus back along the exponential covering
`w ↦ c + exp w` transforms concentric circles into vertical lines in a closed vertical strip.
Applying Hadamard's three-lines inequality to this pullback yields multiplicative bounds across the
annulus, logarithmic convexity of the circle maximum norm `M(f, c, r) = sup_{‖z - c‖ = r} ‖f z‖` in
`log r`, vanishing propagation from an interior circle, and Laurent monomial rigidity for scalar
holomorphic functions attaining interior three-circles equality.

## Main declarations

* `Complex.openAnnulusAt`, `Complex.closedAnnulusAt`, `Complex.mem_openAnnulusAt`,
  `Complex.mem_closedAnnulusAt`, `Complex.closedAnnulusAt_zero`,
  `Complex.ne_of_mem_openAnnulusAt`, `Complex.openAnnulusAt_mono`: open and closed concentric
  annuli centered at `c ∈ ℂ`, monotonicity, center-avoidance, and the bridge at `c = 0` to
  `Complex.closedAnnulus`.
* `Complex.circleMaxNorm`, `Complex.circleMaxNorm_zero_radius`, `Complex.circleMaxNorm_const`,
  `Complex.annulusExponent`, `Complex.annulusExponent_eq_sub_div_sub`,
  `Complex.annulusExponent_left`, `Complex.annulusExponent_right`,
  `Complex.annulusExponent_mem_Icc`, `Complex.annulusExponent_mem_Ioo`: circle maximum norm and
  logarithmic interpolation weight on concentric annuli.
* `Complex.isOpen_openAnnulusAt`, `Complex.isBounded_openAnnulusAt`,
  `Complex.isCompact_closedAnnulusAt`, `Complex.openAnnulusAt_nonempty`,
  `Complex.isConnected_openAnnulusAt`, `Complex.closure_openAnnulusAt`,
  `Complex.frontier_openAnnulusAt`: topological properties of concentric annuli.
* `Complex.bddAbove_norm_image_sphere`, `Complex.circleMaxNorm_nonneg`,
  `Complex.norm_le_circleMaxNorm`, `Complex.circleMaxNorm_le_iff`,
  `Complex.exists_mem_sphere_norm_eq_circleMaxNorm`, `Complex.circleMaxNorm_sub_zpow_smul`,
  `Complex.norm_le_circleMaxNorm_of_mem_closedBall`, `Complex.circleMaxNorm_mono`: attainment,
  homogeneity under `(z - c) ^ k`, and disc monotonicity of `Complex.circleMaxNorm`.
* `Complex.norm_le_rpow_annulusExponent`, `Complex.circleMaxNorm_le_rpow_annulusExponent`,
  `Complex.eqOn_zero_closedAnnulusAt_of_circleMaxNorm_eq_zero`,
  `Complex.convexOn_log_circleMaxNorm_exp`: Hadamard's three-circles theorem, interior vanishing
  propagation, and logarithmic convexity for Banach-valued holomorphic maps.
* `Complex.circleMaxNorm_const_mul_sub_zpow`,
  `Complex.circleMaxNorm_const_mul_sub_zpow_eq_rpow_annulusExponent`,
  `Complex.exists_eq_mul_sub_zpow_of_circleMaxNorm_eq`: Laurent monomial sharpness and interior
  equality rigidity for scalar holomorphic functions.
* `Complex.circleMaxNorm_inv`, `Complex.circleMaxNorm_inv_two_lt_one`,
  `Complex.circleMaxNorm_add_inv`, `Complex.circleMaxNorm_add_inv_sqrt_two_lt`: explicit
  non-monotonicity and strict three-circles inequality witnesses on `closedAnnulusAt 0 1 2`.

## References

* Kuan Cheng, Elena Grigorescu, Xin Li, Madhu Sudan, Minshen Zhu, *On k-Mer-Based and Maximum
  Likelihood Estimation Algorithms for Trace Reconstruction*, arXiv:2308.14993 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Metric Set

namespace Complex

/-! ### Concentric annuli, circle maximum norm, and logarithmic interpolation exponent -/

/-- The open concentric annulus `{z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂}` centered at `c` with inner
radius `r₁` and outer radius `r₂`, defined as `Metric.ball c r₂ \ Metric.closedBall c r₁`. -/
noncomputable def openAnnulusAt (c : ℂ) (r₁ r₂ : ℝ) : Set ℂ :=
  ball c r₂ \ closedBall c r₁

/-- Definitional formula for `Complex.openAnnulusAt` as `Metric.ball c r₂ \ Metric.closedBall c r₁`.
-/
theorem openAnnulusAt_def (c : ℂ) (r₁ r₂ : ℝ) :
    openAnnulusAt c r₁ r₂ = ball c r₂ \ closedBall c r₁ := by rfl

/-- Membership characterization for `Complex.openAnnulusAt`: `z ∈ openAnnulusAt c r₁ r₂` if and only
if `r₁ < ‖z - c‖` and `‖z - c‖ < r₂`. -/
@[simp, grind =]
theorem mem_openAnnulusAt {c : ℂ} {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ openAnnulusAt c r₁ r₂ ↔ r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂ := by
  simp [openAnnulusAt, dist_eq_norm, and_comm]

/-- The closed concentric annulus `{z : ℂ | r₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r₂}` centered at `c` with
inner radius `r₁` and outer radius `r₂`, defined as `Metric.closedBall c r₂ \ Metric.ball c r₁`. -/
noncomputable def closedAnnulusAt (c : ℂ) (r₁ r₂ : ℝ) : Set ℂ :=
  closedBall c r₂ \ ball c r₁

/-- Definitional formula for `Complex.closedAnnulusAt` as
`Metric.closedBall c r₂ \ Metric.ball c r₁`. -/
theorem closedAnnulusAt_def (c : ℂ) (r₁ r₂ : ℝ) :
    closedAnnulusAt c r₁ r₂ = closedBall c r₂ \ ball c r₁ := by rfl

/-- Membership characterization for `Complex.closedAnnulusAt`: `z ∈ closedAnnulusAt c r₁ r₂` if and
only if `r₁ ≤ ‖z - c‖` and `‖z - c‖ ≤ r₂`. -/
@[simp, grind =]
theorem mem_closedAnnulusAt {c : ℂ} {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ closedAnnulusAt c r₁ r₂ ↔ r₁ ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ r₂ := by
  simp [closedAnnulusAt, dist_eq_norm, and_comm]

/-- At center `0`, `Complex.closedAnnulusAt` agrees with `Complex.closedAnnulus`. -/
@[simp]
theorem closedAnnulusAt_zero (r₁ r₂ : ℝ) : closedAnnulusAt 0 r₁ r₂ = closedAnnulus r₁ r₂ := by
  ext z; simp

/-- The open concentric annulus is contained in the corresponding closed concentric annulus. -/
theorem openAnnulusAt_subset_closedAnnulusAt (c : ℂ) (r₁ r₂ : ℝ) :
    openAnnulusAt c r₁ r₂ ⊆ closedAnnulusAt c r₁ r₂ := by
  intro z hz
  rw [mem_openAnnulusAt] at hz
  exact mem_closedAnnulusAt.mpr ⟨hz.1.le, hz.2.le⟩

/-- Any concentric circle of radius `r ∈ [r₁, r₂]` lies in `closedAnnulusAt c r₁ r₂`. -/
theorem sphere_subset_closedAnnulusAt {c : ℂ} {r₁ r₂ r : ℝ} (hr : r ∈ Icc r₁ r₂) :
    sphere c r ⊆ closedAnnulusAt c r₁ r₂ := by
  intro z hz
  rw [mem_sphere, dist_eq_norm] at hz
  exact mem_closedAnnulusAt.mpr ⟨hz.symm ▸ hr.1, hz.symm ▸ hr.2⟩

/-- Any concentric circle of radius `r ∈ (r₁, r₂)` lies in `openAnnulusAt c r₁ r₂`. -/
theorem sphere_subset_openAnnulusAt {c : ℂ} {r₁ r₂ r : ℝ} (hr : r ∈ Ioo r₁ r₂) :
    sphere c r ⊆ openAnnulusAt c r₁ r₂ := by
  intro z hz
  rw [mem_sphere, dist_eq_norm] at hz
  exact mem_openAnnulusAt.mpr ⟨hz.symm ▸ hr.1, hz.symm ▸ hr.2⟩

/-- Every point of `openAnnulusAt c r₁ r₂` (`0 ≤ r₁`) is distinct from the center `c`. -/
theorem ne_of_mem_openAnnulusAt {c z : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hz : z ∈ openAnnulusAt c r₁ r₂) : z ≠ c :=
  sub_ne_zero.mp (norm_pos_iff.mp (hr₁.trans_lt (mem_openAnnulusAt.mp hz).1))

/-- `openAnnulusAt` is antitone in the inner radius and monotone in the outer radius. -/
theorem openAnnulusAt_mono {c : ℂ} {r₁ r₂ R₁ R₂ : ℝ} (hr : r₂ ≤ r₁) (hR : R₁ ≤ R₂) :
    openAnnulusAt c r₁ R₁ ⊆ openAnnulusAt c r₂ R₂ := fun _ hz ↦
  mem_openAnnulusAt.mpr
    ⟨lt_of_le_of_lt hr (mem_openAnnulusAt.mp hz).1,
      lt_of_lt_of_le (mem_openAnnulusAt.mp hz).2 hR⟩

private lemma sub_ne_zero_of_mem_closedAnnulusAt {c z : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hz : z ∈ closedAnnulusAt c r₁ r₂) : z - c ≠ 0 :=
  norm_pos_iff.mp (hr₁.trans_le (mem_closedAnnulusAt.mp hz).1)

/-- The supremum `sup_{z ∈ sphere c r} ‖f z‖` of the norm of `f : ℂ → E` on the circle centered at
`c` of radius `r`. For `0 ≤ r` and `f` continuous on `Metric.sphere c r`, this is the maximum norm
of `f` on that circle. -/
noncomputable def circleMaxNorm {E : Type*} [SeminormedAddCommGroup E]
    (f : ℂ → E) (c : ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' sphere c r)

/-- Definitional formula for `Complex.circleMaxNorm` as `sSup ((fun z ↦ ‖f z‖) '' sphere c r)`. -/
theorem circleMaxNorm_def {E : Type*} [SeminormedAddCommGroup E] (f : ℂ → E) (c : ℂ) (r : ℝ) :
    circleMaxNorm f c r = sSup ((fun z ↦ ‖f z‖) '' sphere c r) := by rfl

/-- At radius `0`, the circle maximum norm reduces to `‖f c‖`. -/
@[simp]
theorem circleMaxNorm_zero_radius {E : Type*} [SeminormedAddCommGroup E]
    (f : ℂ → E) (c : ℂ) : circleMaxNorm f c 0 = ‖f c‖ := by
  simp [circleMaxNorm]

/-- On any circle of nonnegative radius `r`, the circle maximum norm of a constant map equals the
norm of its value. -/
@[simp]
theorem circleMaxNorm_const {E : Type*} [SeminormedAddCommGroup E]
    (v : E) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    circleMaxNorm (fun _ ↦ v) c r = ‖v‖ := by
  rw [circleMaxNorm_def, (NormedSpace.sphere_nonempty.mpr hr).image_const, csSup_singleton]

/-- `circleMaxNorm` depends only on the values of `f` on `Metric.sphere c r`. -/
theorem circleMaxNorm_congr {E : Type*} [SeminormedAddCommGroup E]
    {f g : ℂ → E} {c : ℂ} {r : ℝ} (h : EqOn f g (sphere c r)) :
    circleMaxNorm f c r = circleMaxNorm g c r := by
  rw [circleMaxNorm_def, circleMaxNorm_def, image_congr (fun z hz ↦ congrArg norm (h hz))]

/-- The logarithmic interpolation weight `log (r / r₁) / log (r₂ / r₁)` of radius `r` between
inner radius `r₁` and outer radius `r₂`. -/
noncomputable def annulusExponent (r₁ r₂ r : ℝ) : ℝ :=
  Real.log (r / r₁) / Real.log (r₂ / r₁)

/-- Definitional formula for `Complex.annulusExponent`. -/
theorem annulusExponent_def (r₁ r₂ r : ℝ) :
    annulusExponent r₁ r₂ r = Real.log (r / r₁) / Real.log (r₂ / r₁) := by rfl

/-- For positive radii `r₁, r₂, r > 0`, `annulusExponent r₁ r₂ r` equals
`(log r - log r₁) / (log r₂ - log r₁)`. -/
theorem annulusExponent_eq_sub_div_sub {r₁ r₂ r : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : 0 < r) :
    annulusExponent r₁ r₂ r = (Real.log r - Real.log r₁) / (Real.log r₂ - Real.log r₁) := by
  rw [annulusExponent_def, Real.log_div hr.ne' hr₁.ne', Real.log_div hr₂.ne' hr₁.ne']

/-- For `0 < r₁ < r₂`, the logarithmic interpolation weight vanishes at the inner radius `r₁`. -/
@[simp]
theorem annulusExponent_left {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    annulusExponent r₁ r₂ r₁ = 0 := by
  have hden : Real.log (r₂ / r₁) ≠ 0 := (Real.log_pos ((one_lt_div hr₁).mpr hr)).ne'
  rw [annulusExponent_def, div_eq_iff hden, zero_mul, div_self hr₁.ne', Real.log_one]

/-- For `0 < r₁ < r₂`, the logarithmic interpolation weight equals `1` at the outer radius `r₂`. -/
@[simp]
theorem annulusExponent_right {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    annulusExponent r₁ r₂ r₂ = 1 := by
  have hden : Real.log (r₂ / r₁) ≠ 0 := (Real.log_pos ((one_lt_div hr₁).mpr hr)).ne'
  rw [annulusExponent_def, div_self hden]

/-- For `0 < r₁ < r₂` and `r ∈ [r₁, r₂]`, the logarithmic weight `annulusExponent r₁ r₂ r` lies in
`[0, 1]`. -/
theorem annulusExponent_mem_Icc {r₁ r₂ r : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hmem : r ∈ Icc r₁ r₂) : annulusExponent r₁ r₂ r ∈ Icc 0 1 := by
  have hr_pos : 0 < r := hr₁.trans_le hmem.1
  have hr₂_pos : 0 < r₂ := hr₁.trans hr
  have hden : 0 < Real.log r₂ - Real.log r₁ := sub_pos.mpr (Real.log_lt_log hr₁ hr)
  rw [annulusExponent_eq_sub_div_sub hr₁ hr₂_pos hr_pos]
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log hr₁ hmem.1)) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right (Real.log_le_log hr_pos hmem.2) _)⟩

/-- For `0 < r₁` and `r ∈ (r₁, r₂)`, the logarithmic weight `annulusExponent r₁ r₂ r` lies strictly
inside `(0, 1)`. -/
theorem annulusExponent_mem_Ioo {r₁ r₂ r : ℝ} (hr₁ : 0 < r₁) (hmem : r ∈ Ioo r₁ r₂) :
    annulusExponent r₁ r₂ r ∈ Ioo 0 1 := by
  have hr_pos : 0 < r := hr₁.trans hmem.1
  have hr₂_pos : 0 < r₂ := hr_pos.trans hmem.2
  have hden : 0 < Real.log r₂ - Real.log r₁ :=
    sub_pos.mpr (Real.log_lt_log hr₁ (hmem.1.trans hmem.2))
  rw [annulusExponent_eq_sub_div_sub hr₁ hr₂_pos hr_pos]
  refine ⟨div_pos (sub_pos.mpr (Real.log_lt_log hr₁ hmem.1)) hden,
    (div_lt_one hden).mpr (sub_lt_sub_right (Real.log_lt_log hr_pos hmem.2) _)⟩

/-! ### Topology of concentric annuli, attainment, and disc monotonicity -/

private lemma image_addLeft_openAnnulus (c : ℂ) (r₁ r₂ : ℝ) :
    Homeomorph.addLeft c '' (ball (0 : ℂ) r₂ \ closedBall 0 r₁) = openAnnulusAt c r₁ r₂ := by
  simp [openAnnulusAt_def]

private lemma image_addLeft_closedAnnulus (c : ℂ) (r₁ r₂ : ℝ) :
    Homeomorph.addLeft c '' (closedBall (0 : ℂ) r₂ \ ball 0 r₁) = closedAnnulusAt c r₁ r₂ := by
  simp [closedAnnulusAt_def]

/-- Every open concentric annulus in `ℂ` is open. -/
theorem isOpen_openAnnulusAt (c : ℂ) (r₁ r₂ : ℝ) : IsOpen (openAnnulusAt c r₁ r₂) :=
  isOpen_ball.sdiff isClosed_closedBall

/-- Every open concentric annulus in `ℂ` is bounded. -/
theorem isBounded_openAnnulusAt (c : ℂ) (r₁ r₂ : ℝ) :
    Bornology.IsBounded (openAnnulusAt c r₁ r₂) :=
  isBounded_ball.subset sdiff_subset

/-- Every closed concentric annulus in `ℂ` is compact. -/
theorem isCompact_closedAnnulusAt (c : ℂ) (r₁ r₂ : ℝ) : IsCompact (closedAnnulusAt c r₁ r₂) :=
  (isCompact_closedBall c r₂).diff isOpen_ball

/-- For `0 ≤ r₁ < r₂`, the open concentric annulus `openAnnulusAt c r₁ r₂` is nonempty. -/
theorem openAnnulusAt_nonempty {c : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    (openAnnulusAt c r₁ r₂).Nonempty := by
  refine ⟨c + (((r₁ + r₂) / 2 : ℝ) : ℂ), ?_⟩
  have hm_nonneg : 0 ≤ (r₁ + r₂) / 2 := by linarith
  rw [mem_openAnnulusAt, add_sub_cancel_left, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hm_nonneg]
  exact ⟨by linarith, by linarith⟩

/-- For `0 ≤ r₁ < r₂`, the open concentric annulus `openAnnulusAt c r₁ r₂` is nonempty and
connected. -/
theorem isConnected_openAnnulusAt {c : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    IsConnected (openAnnulusAt c r₁ r₂) := by
  refine ⟨openAnnulusAt_nonempty hr₁ hr, ?_⟩
  rw [← image_addLeft_openAnnulus]
  exact (TauCeti.Complex.isPreconnected_ball_diff_closedBall hr₁ r₂).image _
    (Homeomorph.addLeft c).continuous.continuousOn

/-- For `0 ≤ r₁ < r₂`, the closure of `openAnnulusAt c r₁ r₂` is `closedAnnulusAt c r₁ r₂`. -/
theorem closure_openAnnulusAt {c : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    closure (openAnnulusAt c r₁ r₂) = closedAnnulusAt c r₁ r₂ := by
  rw [← image_addLeft_openAnnulus, ← image_addLeft_closedAnnulus,
    ← (Homeomorph.addLeft c).image_closure,
    TauCeti.Complex.closure_ball_diff_closedBall hr₁ hr]

/-- For `0 ≤ r₁ < r₂`, the frontier of `openAnnulusAt c r₁ r₂` is the union of the inner and outer
boundary circles `Metric.sphere c r₁ ∪ Metric.sphere c r₂`. -/
theorem frontier_openAnnulusAt {c : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    frontier (openAnnulusAt c r₁ r₂) = sphere c r₁ ∪ sphere c r₂ := by
  rw [(isOpen_openAnnulusAt c r₁ r₂).frontier_eq, closure_openAnnulusAt hr₁ hr]
  ext z
  simp only [mem_sdiff, mem_closedAnnulusAt, mem_openAnnulusAt, mem_union, mem_sphere,
    dist_eq_norm, not_and, not_lt]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    rcases h₁.eq_or_lt with heq | hlt
    · exact Or.inl heq.symm
    · exact Or.inr (le_antisymm h₂ (h₃ hlt))
  · rintro (h | h) <;> rw [h]
    · exact ⟨⟨le_rfl, hr.le⟩, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
    · exact ⟨⟨hr.le, le_rfl⟩, fun _ ↦ le_rfl⟩

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- If `f` is continuous on `Metric.sphere c r`, then `z ↦ ‖f z‖` is bounded above on
`Metric.sphere c r`. -/
theorem bddAbove_norm_image_sphere {f : ℂ → E} {c : ℂ} {r : ℝ}
    (hf : ContinuousOn f (sphere c r)) :
    BddAbove ((fun z ↦ ‖f z‖) '' sphere c r) :=
  (isCompact_sphere c r).bddAbove_image hf.norm

/-- Pointwise upper bound on `Metric.sphere c r` by `circleMaxNorm f c r` for continuous `f`. -/
theorem norm_le_circleMaxNorm {f : ℂ → E} {c : ℂ} {r : ℝ}
    (hf : ContinuousOn f (sphere c r)) {z : ℂ} (hz : z ∈ sphere c r) :
    ‖f z‖ ≤ circleMaxNorm f c r :=
  le_csSup (bddAbove_norm_image_sphere hf) ⟨z, hz, rfl⟩

/-- Least-upper-bound characterization of `circleMaxNorm f c r` for `0 ≤ r` and continuous `f`. -/
theorem circleMaxNorm_le_iff {f : ℂ → E} {c : ℂ} {r M : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere c r)) :
    circleMaxNorm f c r ≤ M ↔ ∀ z ∈ sphere c r, ‖f z‖ ≤ M := by
  rw [circleMaxNorm_def,
    csSup_le_iff (bddAbove_norm_image_sphere hf) ((NormedSpace.sphere_nonempty.mpr hr).image _),
    forall_mem_image]

/-- For `0 ≤ r` and `f` continuous on `Metric.sphere c r`, `circleMaxNorm f c r` is nonnegative. -/
theorem circleMaxNorm_nonneg {f : ℂ → E} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere c r)) :
    0 ≤ circleMaxNorm f c r := by
  obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (x := c).mpr hr
  exact (norm_nonneg (f z)).trans (norm_le_circleMaxNorm hf hz)

/-- Compactness attainment: for `0 ≤ r` and `f` continuous on `Metric.sphere c r`, there exists a
point `z₀ ∈ Metric.sphere c r` at which `‖f z₀‖ = circleMaxNorm f c r`. -/
theorem exists_mem_sphere_norm_eq_circleMaxNorm {f : ℂ → E} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (sphere c r)) :
    ∃ z ∈ sphere c r, ‖f z‖ = circleMaxNorm f c r := by
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (isCompact_sphere c r).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr hr) hf.norm
  refine ⟨z₀, hz₀, le_antisymm (norm_le_circleMaxNorm hf hz₀) ?_⟩
  exact (circleMaxNorm_le_iff hr hf).mpr fun z hz ↦ isMaxOn_iff.mp hmax z hz

/-- Multiplying `f` by `(z - c) ^ k` (`k ∈ ℤ`) scales `circleMaxNorm` on `Metric.sphere c r`
(`r > 0`) by `r ^ k`. -/
theorem circleMaxNorm_sub_zpow_smul [NormedSpace ℂ E] {f : ℂ → E} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (k : ℤ) (hf : ContinuousOn f (sphere c r)) :
    circleMaxNorm (fun z ↦ (z - c) ^ k • f z) c r = r ^ k * circleMaxNorm f c r := by
  have hne_zero : ∀ z ∈ sphere c r, z - c ≠ 0 ∨ 0 ≤ k := fun z hz ↦ by
    left
    rw [mem_sphere, dist_eq_norm] at hz
    exact norm_pos_iff.mp (hz.symm ▸ hr)
  have hg : ContinuousOn (fun z ↦ (z - c) ^ k • f z) (sphere c r) :=
    ((continuousOn_id.sub continuousOn_const).zpow₀ k hne_zero).smul hf
  have hnorm_eq : ∀ z ∈ sphere c r, ‖(z - c) ^ k • f z‖ = r ^ k * ‖f z‖ := fun z hz ↦ by
    rw [mem_sphere, dist_eq_norm] at hz
    rw [norm_smul, norm_zpow, hz]
  refine le_antisymm ?_ ?_
  · refine (circleMaxNorm_le_iff hr.le hg).mpr fun z hz ↦ ?_
    rw [hnorm_eq z hz]
    exact mul_le_mul_of_nonneg_left (norm_le_circleMaxNorm hf hz) (zpow_pos hr k).le
  · obtain ⟨z₀, hz₀, heq⟩ := exists_mem_sphere_norm_eq_circleMaxNorm hr.le hf
    rw [← heq, ← hnorm_eq z₀ hz₀]
    exact norm_le_circleMaxNorm hg hz₀

end Seminormed

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Maximum modulus bound on a closed disc: if `f` is continuous on `Metric.closedBall c r` and
complex differentiable on `Metric.ball c r`, then `‖f z‖ ≤ circleMaxNorm f c r` for every
`z ∈ Metric.closedBall c r`. -/
theorem norm_le_circleMaxNorm_of_mem_closedBall {f : ℂ → E} {c : ℂ} {r : ℝ}
    (hf_cont : ContinuousOn f (closedBall c r))
    (hf_diff : DifferentiableOn ℂ f (ball c r))
    {z : ℂ} (hz : z ∈ closedBall c r) :
    ‖f z‖ ≤ circleMaxNorm f c r := by
  have hr : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hz)
  rcases hr.eq_or_lt with rfl | hr_pos
  · rw [closedBall_zero, mem_singleton_iff] at hz
    rw [hz, circleMaxNorm_zero_radius]
  · have hcl : closure (ball c r) = closedBall c r := closure_ball c hr_pos.ne'
    have hd : DiffContOnCl ℂ f (ball c r) := ⟨hf_diff, hcl ▸ hf_cont⟩
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw ↦ ?_) (hcl ▸ hz)
    rw [frontier_ball c hr_pos.ne'] at hw
    exact norm_le_circleMaxNorm (hf_cont.mono sphere_subset_closedBall) hw

/-- Disc monotonicity of the circle maximum norm: if `f` extends continuously to
`Metric.closedBall c r₂` and holomorphically across `Metric.ball c r₂`, then
`circleMaxNorm f c r₁ ≤ circleMaxNorm f c r₂` for `0 ≤ r₁ ≤ r₂`. -/
theorem circleMaxNorm_mono {f : ℂ → E} {c : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hf_cont : ContinuousOn f (closedBall c r₂))
    (hf_diff : DifferentiableOn ℂ f (ball c r₂)) :
    circleMaxNorm f c r₁ ≤ circleMaxNorm f c r₂ := by
  have hsub : sphere c r₁ ⊆ closedBall c r₂ :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall hr)
  exact (circleMaxNorm_le_iff hr₁ (hf_cont.mono hsub)).mpr fun z hz ↦
    norm_le_circleMaxNorm_of_mem_closedBall hf_cont hf_diff (hsub hz)

/-! ### Hadamard's three-circles theorem, vanishing propagation, and logarithmic convexity -/

/-- **Hadamard's three-circles theorem** (pointwise boundary-bound form): if `0 < r₁ < r₂`, `f` is
continuous on `closedAnnulusAt c r₁ r₂` and complex differentiable on `openAnnulusAt c r₁ r₂`,
`‖f‖ ≤ A₁` on `Metric.sphere c r₁`, and `‖f‖ ≤ A₂` on `Metric.sphere c r₂`, then
`‖f z‖ ≤ A₁ ^ (1 - θ) * A₂ ^ θ` for every `z ∈ closedAnnulusAt c r₁ r₂`, where
`θ = annulusExponent r₁ r₂ ‖z - c‖`. -/
theorem norm_le_rpow_annulusExponent {f : ℂ → E} {c : ℂ} {r₁ r₂ A₁ A₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hf_cont : ContinuousOn f (closedAnnulusAt c r₁ r₂))
    (hf_diff : DifferentiableOn ℂ f (openAnnulusAt c r₁ r₂))
    (hA₁ : ∀ z ∈ sphere c r₁, ‖f z‖ ≤ A₁)
    (hA₂ : ∀ z ∈ sphere c r₂, ‖f z‖ ≤ A₂)
    {z : ℂ} (hz : z ∈ closedAnnulusAt c r₁ r₂) :
    ‖f z‖ ≤ A₁ ^ (1 - annulusExponent r₁ r₂ ‖z - c‖) *
      A₂ ^ annulusExponent r₁ r₂ ‖z - c‖ := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  let l : ℝ := Real.log r₁
  let u : ℝ := Real.log r₂
  have hul : l < u := Real.log_lt_log hr₁ hr
  let φ : ℂ → ℂ := fun w ↦ c + exp w
  let g : ℂ → E := fun w ↦ f (φ w)
  have hφ_norm : ∀ w : ℂ, ‖φ w - c‖ = Real.exp w.re := fun w ↦ by
    simp [φ, norm_exp]
  have hmaps_closed : MapsTo φ (HadamardThreeLines.verticalClosedStrip l u)
      (closedAnnulusAt c r₁ r₂) := fun w hw ↦ by
    rw [mem_closedAnnulusAt, hφ_norm]
    exact ⟨(Real.exp_log hr₁).symm ▸ Real.exp_le_exp.mpr hw.1,
      (Real.exp_log hr₂).symm ▸ Real.exp_le_exp.mpr hw.2⟩
  have hmaps_open : MapsTo φ (HadamardThreeLines.verticalStrip l u)
      (openAnnulusAt c r₁ r₂) := fun w hw ↦ by
    rw [mem_openAnnulusAt, hφ_norm]
    exact ⟨(Real.exp_log hr₁).symm ▸ Real.exp_lt_exp.mpr hw.1,
      (Real.exp_log hr₂).symm ▸ Real.exp_lt_exp.mpr hw.2⟩
  have hcl_sub : closure (HadamardThreeLines.verticalStrip l u) ⊆
      HadamardThreeLines.verticalClosedStrip l u :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
  have hd : DiffContOnCl ℂ g (HadamardThreeLines.verticalStrip l u) :=
    ⟨hf_diff.comp (differentiable_exp.const_add c).differentiableOn hmaps_open,
      (hf_cont.comp (continuous_exp.const_add c).continuousOn hmaps_closed).mono hcl_sub⟩
  obtain ⟨B, hB⟩ := (isCompact_closedAnnulusAt c r₁ r₂).bddAbove_image hf_cont.norm
  have hg_bdd : BddAbove ((norm ∘ g) '' HadamardThreeLines.verticalClosedStrip l u) :=
    ⟨B, by rintro _ ⟨w, hw, rfl⟩; exact hB ⟨φ w, hmaps_closed hw, rfl⟩⟩
  have hleft : ∀ w ∈ re ⁻¹' {l}, ‖g w‖ ≤ A₁ := fun w hw ↦ by
    apply hA₁ (φ w)
    have hw_re : w.re = l := by simpa using hw
    rw [mem_sphere, dist_eq_norm, hφ_norm, hw_re]
    exact Real.exp_log hr₁
  have hright : ∀ w ∈ re ⁻¹' {u}, ‖g w‖ ≤ A₂ := fun w hw ↦ by
    apply hA₂ (φ w)
    have hw_re : w.re = u := by simpa using hw
    rw [mem_sphere, dist_eq_norm, hφ_norm, hw_re]
    exact Real.exp_log hr₂
  have hzc : z - c ≠ 0 := sub_ne_zero_of_mem_closedAnnulusAt hr₁ hz
  have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr hzc
  have hz_bounds := mem_closedAnnulusAt.mp hz
  let w₀ : ℂ := log (z - c)
  have hw₀ : w₀ ∈ HadamardThreeLines.verticalClosedStrip l u := by
    change Real.log r₁ ≤ (log (z - c)).re ∧ (log (z - c)).re ≤ Real.log r₂
    rw [log_re]
    exact ⟨Real.log_le_log hr₁ hz_bounds.1, Real.log_le_log hnorm_pos hz_bounds.2⟩
  have hgw₀ : g w₀ = f z := by
    simp [g, φ, w₀, exp_log hzc]
  have hexp_eq : (w₀.re - l) / (u - l) = annulusExponent r₁ r₂ ‖z - c‖ := by
    rw [annulusExponent_eq_sub_div_sub hr₁ hr₂ hnorm_pos]
    simp [w₀, l, u, log_re]
  have hmain := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    hul hw₀ hd hg_bdd hleft hright
  rwa [hgw₀, hexp_eq] at hmain

/-- **Hadamard's three-circles theorem** (circle maximum norm form): for `0 < r₁ < r₂`, `f`
continuous on `closedAnnulusAt c r₁ r₂` and complex differentiable on `openAnnulusAt c r₁ r₂`, and
every `r ∈ [r₁, r₂]`,
`circleMaxNorm f c r ≤ circleMaxNorm f c r₁ ^ (1 - θ) * circleMaxNorm f c r₂ ^ θ` with
`θ = annulusExponent r₁ r₂ r`. -/
theorem circleMaxNorm_le_rpow_annulusExponent {f : ℂ → E} {c : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hf_cont : ContinuousOn f (closedAnnulusAt c r₁ r₂))
    (hf_diff : DifferentiableOn ℂ f (openAnnulusAt c r₁ r₂))
    {r : ℝ} (hmem : r ∈ Icc r₁ r₂) :
    circleMaxNorm f c r ≤
      circleMaxNorm f c r₁ ^ (1 - annulusExponent r₁ r₂ r) *
        circleMaxNorm f c r₂ ^ annulusExponent r₁ r₂ r := by
  have hr_nonneg : 0 ≤ r := hr₁.le.trans hmem.1
  have hsub₁ : sphere c r₁ ⊆ closedAnnulusAt c r₁ r₂ :=
    sphere_subset_closedAnnulusAt ⟨le_rfl, hr.le⟩
  have hsub₂ : sphere c r₂ ⊆ closedAnnulusAt c r₁ r₂ :=
    sphere_subset_closedAnnulusAt ⟨hr.le, le_rfl⟩
  have hsub : sphere c r ⊆ closedAnnulusAt c r₁ r₂ := sphere_subset_closedAnnulusAt hmem
  refine (circleMaxNorm_le_iff hr_nonneg (hf_cont.mono hsub)).mpr fun z hz ↦ ?_
  have hdist : ‖z - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
  rw [← hdist]
  exact norm_le_rpow_annulusExponent hr₁ hr hf_cont hf_diff
    (fun w hw ↦ norm_le_circleMaxNorm (hf_cont.mono hsub₁) hw)
    (fun w hw ↦ norm_le_circleMaxNorm (hf_cont.mono hsub₂) hw)
    (hsub hz)

/-- Vanishing on an interior concentric circle propagates to the entire closed annulus: if
`0 < r₁`, `r₀ ∈ (r₁, r₂)`, and `circleMaxNorm f c r₀ = 0`, then `f z = 0` for every
`z ∈ closedAnnulusAt c r₁ r₂`. -/
theorem eqOn_zero_closedAnnulusAt_of_circleMaxNorm_eq_zero {f : ℂ → E} {c : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁)
    (hf_cont : ContinuousOn f (closedAnnulusAt c r₁ r₂))
    (hf_diff : DifferentiableOn ℂ f (openAnnulusAt c r₁ r₂))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo r₁ r₂)
    (hzero : circleMaxNorm f c r₀ = 0) :
    ∀ z ∈ closedAnnulusAt c r₁ r₂, f z = 0 := by
  have hr : r₁ < r₂ := hr₀.1.trans hr₀.2
  have hr₀_pos : 0 < r₀ := hr₁.trans hr₀.1
  have hopen : EqOn f 0 (openAnnulusAt c r₁ r₂) := fun w hw ↦ by
    let r := ‖w - c‖
    have hw_bounds := mem_openAnnulusAt.mp hw
    have hw_sphere : w ∈ sphere c r := by simp [r]
    have hf_sphere : ContinuousOn f (sphere c r) :=
      hf_cont.mono (sphere_subset_closedAnnulusAt ⟨hw_bounds.1.le, hw_bounds.2.le⟩)
    have hM_le_zero : circleMaxNorm f c r ≤ 0 := by
      rcases lt_trichotomy r r₀ with hlt | rfl | hgt
      · have hc_sub : closedAnnulusAt c r₁ r₀ ⊆ closedAnnulusAt c r₁ r₂ := fun u hu ↦
          mem_closedAnnulusAt.mpr ⟨(mem_closedAnnulusAt.mp hu).1,
            (mem_closedAnnulusAt.mp hu).2.trans hr₀.2.le⟩
        have ho_sub : openAnnulusAt c r₁ r₀ ⊆ openAnnulusAt c r₁ r₂ := fun u hu ↦
          mem_openAnnulusAt.mpr ⟨(mem_openAnnulusAt.mp hu).1,
            (mem_openAnnulusAt.mp hu).2.trans hr₀.2⟩
        have hθ : 0 < annulusExponent r₁ r₀ r :=
          (annulusExponent_mem_Ioo hr₁ ⟨hw_bounds.1, hlt⟩).1
        have hle := circleMaxNorm_le_rpow_annulusExponent hr₁ hr₀.1 (hf_cont.mono hc_sub)
          (hf_diff.mono ho_sub) ⟨hw_bounds.1.le, hlt.le⟩
        rwa [hzero, Real.zero_rpow hθ.ne', mul_zero] at hle
      · exact hzero.le
      · have hc_sub : closedAnnulusAt c r₀ r₂ ⊆ closedAnnulusAt c r₁ r₂ := fun u hu ↦
          mem_closedAnnulusAt.mpr ⟨hr₀.1.le.trans (mem_closedAnnulusAt.mp hu).1,
            (mem_closedAnnulusAt.mp hu).2⟩
        have ho_sub : openAnnulusAt c r₀ r₂ ⊆ openAnnulusAt c r₁ r₂ := fun u hu ↦
          mem_openAnnulusAt.mpr ⟨hr₀.1.trans (mem_openAnnulusAt.mp hu).1,
            (mem_openAnnulusAt.mp hu).2⟩
        have hθ : annulusExponent r₀ r₂ r < 1 :=
          (annulusExponent_mem_Ioo hr₀_pos ⟨hgt, hw_bounds.2⟩).2
        have hsub_ne : 1 - annulusExponent r₀ r₂ r ≠ 0 := (sub_pos.mpr hθ).ne'
        have hle := circleMaxNorm_le_rpow_annulusExponent hr₀_pos hr₀.2 (hf_cont.mono hc_sub)
          (hf_diff.mono ho_sub) ⟨hgt.le, hw_bounds.2.le⟩
        rwa [hzero, Real.zero_rpow hsub_ne, zero_mul] at hle
    exact norm_le_zero_iff.mp ((norm_le_circleMaxNorm hf_sphere hw_sphere).trans hM_le_zero)
  have hclosed : EqOn f 0 (closedAnnulusAt c r₁ r₂) := by
    rw [← closure_openAnnulusAt hr₁.le hr]
    exact hopen.of_subset_closure
      (closure_openAnnulusAt hr₁.le hr ▸ hf_cont) continuousOn_const subset_closure Subset.rfl
  exact fun z hz ↦ hclosed hz

private lemma log_circleMaxNorm_exp_combo_le_of_lt {f : ℂ → E} {c : ℂ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hf : DifferentiableOn ℂ f {z : ℂ | z ≠ c ∧ Real.log ‖z - c‖ ∈ I})
    (hpos : ∀ t ∈ I, 0 < circleMaxNorm f c (Real.exp t))
    {t₁ t₂ a b : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hlt : t₁ < t₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.log (circleMaxNorm f c (Real.exp (a * t₁ + b * t₂))) ≤
      a * Real.log (circleMaxNorm f c (Real.exp t₁)) +
        b * Real.log (circleMaxNorm f c (Real.exp t₂)) := by
  have hs_mem : a * t₁ + b * t₂ ∈ I := hI ht₁ ht₂ ha hb hab
  have hs_Icc : a * t₁ + b * t₂ ∈ Icc t₁ t₂ :=
    convex_Icc t₁ t₂ (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) ha hb hab
  have hsub_closed : closedAnnulusAt c (Real.exp t₁) (Real.exp t₂) ⊆
      {z : ℂ | z ≠ c ∧ Real.log ‖z - c‖ ∈ I} := fun z hz ↦ by
    have hzb := mem_closedAnnulusAt.mp hz
    have hzc : z ≠ c := sub_ne_zero.mp (sub_ne_zero_of_mem_closedAnnulusAt (Real.exp_pos t₁) hz)
    have hnorm_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    refine ⟨hzc, hI.ordConnected.out ht₁ ht₂ ⟨?_, ?_⟩⟩
    · simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos t₁) hzb.1
    · simpa [Real.log_exp] using Real.log_le_log hnorm_pos hzb.2
  have hsub_open : openAnnulusAt c (Real.exp t₁) (Real.exp t₂) ⊆
      {z : ℂ | z ≠ c ∧ Real.log ‖z - c‖ ∈ I} :=
    (openAnnulusAt_subset_closedAnnulusAt c (Real.exp t₁) (Real.exp t₂)).trans hsub_closed
  have hexp_lt : Real.exp t₁ < Real.exp t₂ := Real.exp_lt_exp.mpr hlt
  have hexp_mem : Real.exp (a * t₁ + b * t₂) ∈ Icc (Real.exp t₁) (Real.exp t₂) :=
    ⟨Real.exp_le_exp.mpr hs_Icc.1, Real.exp_le_exp.mpr hs_Icc.2⟩
  have hθ : annulusExponent (Real.exp t₁) (Real.exp t₂) (Real.exp (a * t₁ + b * t₂)) = b := by
    rw [annulusExponent_eq_sub_div_sub (Real.exp_pos t₁) (Real.exp_pos t₂)
      (Real.exp_pos (a * t₁ + b * t₂)), Real.log_exp, Real.log_exp, Real.log_exp]
    have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hnum : a * t₁ + b * t₂ - t₁ = b * (t₂ - t₁) := by
      linear_combination t₁ * hab
    rw [hnum, mul_div_cancel_right₀ b hne]
  have h1θ : 1 - b = a := by linarith
  have hM_le := circleMaxNorm_le_rpow_annulusExponent (Real.exp_pos t₁) hexp_lt
    (hf.mono hsub_closed).continuousOn (hf.mono hsub_open) hexp_mem
  rw [hθ, h1θ] at hM_le
  have hM₁ : 0 < circleMaxNorm f c (Real.exp t₁) := hpos t₁ ht₁
  have hM₂ : 0 < circleMaxNorm f c (Real.exp t₂) := hpos t₂ ht₂
  have hM_s : 0 < circleMaxNorm f c (Real.exp (a * t₁ + b * t₂)) := hpos _ hs_mem
  calc
    Real.log (circleMaxNorm f c (Real.exp (a * t₁ + b * t₂)))
      ≤ Real.log (circleMaxNorm f c (Real.exp t₁) ^ a * circleMaxNorm f c (Real.exp t₂) ^ b) :=
        Real.log_le_log hM_s hM_le
    _ = a * Real.log (circleMaxNorm f c (Real.exp t₁)) +
          b * Real.log (circleMaxNorm f c (Real.exp t₂)) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hM₁ a).ne' (Real.rpow_pos_of_pos hM₂ b).ne',
          Real.log_rpow hM₁, Real.log_rpow hM₂]

/-- Logarithmic convexity of the circle maximum norm: for any convex set `I ⊆ ℝ` (in particular any
open interval), if `f` is complex differentiable on `{z : ℂ | z ≠ c ∧ Real.log ‖z - c‖ ∈ I}` and
`circleMaxNorm f c (Real.exp t) > 0` for every `t ∈ I`, then
`t ↦ Real.log (circleMaxNorm f c (Real.exp t))` is convex on `I`. -/
theorem convexOn_log_circleMaxNorm_exp {f : ℂ → E} {c : ℂ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hf : DifferentiableOn ℂ f {z : ℂ | z ≠ c ∧ Real.log ‖z - c‖ ∈ I})
    (hpos : ∀ t ∈ I, 0 < circleMaxNorm f c (Real.exp t)) :
    ConvexOn ℝ I (fun t ↦ Real.log (circleMaxNorm f c (Real.exp t))) := by
  refine ⟨hI, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact log_circleMaxNorm_exp_combo_le_of_lt hI hf hpos ht₁ ht₂ hlt ha hb hab
  · have hsum : a * t₁ + b * t₁ = t₁ := by linear_combination t₁ * hab
    have hgoal : a * Real.log (circleMaxNorm f c (Real.exp t₁)) +
        b * Real.log (circleMaxNorm f c (Real.exp t₁)) =
        Real.log (circleMaxNorm f c (Real.exp t₁)) := by
      linear_combination Real.log (circleMaxNorm f c (Real.exp t₁)) * hab
    simp only [smul_eq_mul, hsum, hgoal, le_rfl]
  · have hswap := log_circleMaxNorm_exp_combo_le_of_lt hI hf hpos ht₂ ht₁ hgt hb ha
      (add_comm b a ▸ hab)
    simpa only [smul_eq_mul, add_comm (b * t₂) (a * t₁),
      add_comm (b * Real.log (circleMaxNorm f c (Real.exp t₂)))
        (a * Real.log (circleMaxNorm f c (Real.exp t₁)))] using hswap

end NormedSpace

/-! ### Scalar Laurent monomial sharpness, interior rigidity, and strict-inequality witnesses -/

private lemma zpow_rpow_annulusExponent_eq (k : ℤ) {r₁ r₂ r : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hmem : r ∈ Icc r₁ r₂) :
    (r₁ ^ k) ^ (1 - annulusExponent r₁ r₂ r) * (r₂ ^ k) ^ annulusExponent r₁ r₂ r = r ^ k := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hr_pos : 0 < r := hr₁.trans_le hmem.1
  have hden : Real.log r₂ - Real.log r₁ ≠ 0 := sub_ne_zero.mpr (Real.log_lt_log hr₁ hr).ne'
  rw [Real.rpow_def_of_pos (zpow_pos hr₁ k), Real.rpow_def_of_pos (zpow_pos hr₂ k),
    ← Real.exp_add, Real.log_zpow, Real.log_zpow,
    annulusExponent_eq_sub_div_sub hr₁ hr₂ hr_pos]
  have hexp : (k : ℝ) * Real.log r₁ *
        (1 - (Real.log r - Real.log r₁) / (Real.log r₂ - Real.log r₁)) +
      (k : ℝ) * Real.log r₂ * ((Real.log r - Real.log r₁) / (Real.log r₂ - Real.log r₁)) =
      Real.log (r ^ k) := by
    rw [Real.log_zpow]
    field_simp [hden]
    ring
  rw [hexp, Real.exp_log (zpow_pos hr_pos k)]

/-- For `a, c ∈ ℂ`, `k ∈ ℤ`, and `r > 0`, the Laurent monomial `z ↦ a * (z - c) ^ k` has circle
maximum norm `‖a‖ * r ^ k`. -/
@[simp]
theorem circleMaxNorm_const_mul_sub_zpow (a c : ℂ) (k : ℤ) {r : ℝ} (hr : 0 < r) :
    circleMaxNorm (fun z ↦ a * (z - c) ^ k) c r = ‖a‖ * r ^ k := by
  have hcongr : EqOn (fun z ↦ a * (z - c) ^ k) (fun z ↦ (z - c) ^ k • a) (sphere c r) :=
    fun z _ ↦ mul_comm a ((z - c) ^ k)
  rw [circleMaxNorm_congr hcongr, circleMaxNorm_sub_zpow_smul hr k continuousOn_const,
    circleMaxNorm_const a c hr.le, mul_comm]

/-- Every scalar Laurent monomial `z ↦ a * (z - c) ^ k` attains equality in Hadamard's
three-circles theorem across the entire closed interval `[r₁, r₂]` (`0 < r₁ < r₂`). -/
theorem circleMaxNorm_const_mul_sub_zpow_eq_rpow_annulusExponent (a c : ℂ) (k : ℤ)
    {r₁ r₂ r : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hmem : r ∈ Icc r₁ r₂) :
    circleMaxNorm (fun z ↦ a * (z - c) ^ k) c r =
      circleMaxNorm (fun z ↦ a * (z - c) ^ k) c r₁ ^ (1 - annulusExponent r₁ r₂ r) *
        circleMaxNorm (fun z ↦ a * (z - c) ^ k) c r₂ ^ annulusExponent r₁ r₂ r := by
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hr_pos : 0 < r := hr₁.trans_le hmem.1
  rw [circleMaxNorm_const_mul_sub_zpow a c k hr_pos,
    circleMaxNorm_const_mul_sub_zpow a c k hr₁,
    circleMaxNorm_const_mul_sub_zpow a c k hr₂]
  by_cases ha : a = 0
  · subst ha
    simp only [norm_zero, zero_mul]
    by_cases hθ : annulusExponent r₁ r₂ r = 0
    · rw [hθ, sub_zero, Real.rpow_one, zero_mul]
    · rw [Real.zero_rpow hθ, mul_zero]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [Real.mul_rpow ha_pos.le (zpow_pos hr₁ k).le,
      Real.mul_rpow ha_pos.le (zpow_pos hr₂ k).le,
      mul_mul_mul_comm, ← Real.rpow_add ha_pos, sub_add_cancel, Real.rpow_one,
      zpow_rpow_annulusExponent_eq k hr₁ hr hmem]

/-- **Laurent monomial rigidity in Hadamard's three-circles theorem**: if `f : ℂ → ℂ` is continuous
on `closedAnnulusAt c r₁ r₂` and complex differentiable on `openAnnulusAt c r₁ r₂` (`0 < r₁`),
`circleMaxNorm f c r₁ > 0`, `circleMaxNorm f c r₂ = (r₂ / r₁) ^ k * circleMaxNorm f c r₁` for an
integer `k ∈ ℤ`, and `f` attains three-circles equality at some interior radius `r₀ ∈ (r₁, r₂)`,
then `f z = a * (z - c) ^ k` on `closedAnnulusAt c r₁ r₂` for some `a ∈ ℂ` with
`‖a‖ = r₁ ^ (-k) * circleMaxNorm f c r₁`. -/
theorem exists_eq_mul_sub_zpow_of_circleMaxNorm_eq {f : ℂ → ℂ} {c : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁)
    (hf_cont : ContinuousOn f (closedAnnulusAt c r₁ r₂))
    (hf_diff : DifferentiableOn ℂ f (openAnnulusAt c r₁ r₂))
    (hM₁ : 0 < circleMaxNorm f c r₁)
    {k : ℤ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo r₁ r₂)
    (hM₂ : circleMaxNorm f c r₂ = (r₂ / r₁) ^ k * circleMaxNorm f c r₁)
    (hM₀ : circleMaxNorm f c r₀ =
      circleMaxNorm f c r₁ ^ (1 - annulusExponent r₁ r₂ r₀) *
        circleMaxNorm f c r₂ ^ annulusExponent r₁ r₂ r₀) :
    ∃ a : ℂ, ‖a‖ = r₁ ^ (-k) * circleMaxNorm f c r₁ ∧
      ∀ z ∈ closedAnnulusAt c r₁ r₂, f z = a * (z - c) ^ k := by
  have hr : r₁ < r₂ := hr₀.1.trans hr₀.2
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hr₀_pos : 0 < r₀ := hr₁.trans hr₀.1
  let h : ℂ → ℂ := fun z ↦ (z - c) ^ (-k) • f z
  have hne_closed : ∀ z ∈ closedAnnulusAt c r₁ r₂, z - c ≠ 0 :=
    fun z hz ↦ sub_ne_zero_of_mem_closedAnnulusAt hr₁ hz
  have hh_cont : ContinuousOn h (closedAnnulusAt c r₁ r₂) :=
    ((continuousOn_id.sub continuousOn_const).zpow₀ (-k) fun z hz ↦ Or.inl (hne_closed z hz)).smul
      hf_cont
  have hh_diff : DifferentiableOn ℂ h (openAnnulusAt c r₁ r₂) :=
    ((differentiableOn_id.sub (differentiableOn_const c)).zpow
      (Or.inl fun z hz ↦ hne_closed z (openAnnulusAt_subset_closedAnnulusAt c r₁ r₂ hz))).smul
      hf_diff
  let μ : ℝ := r₁ ^ (-k) * circleMaxNorm f c r₁
  have hμ_pos : 0 < μ := mul_pos (zpow_pos hr₁ (-k)) hM₁
  have hM₁_eq : circleMaxNorm f c r₁ = μ * r₁ ^ k := by
    dsimp [μ]
    rw [mul_right_comm, zpow_neg, inv_mul_cancel₀ (zpow_pos hr₁ k).ne', one_mul]
  have hM₂_eq : circleMaxNorm f c r₂ = μ * r₂ ^ k := by
    rw [hM₂, div_zpow, hM₁_eq]
    have hr₁k : r₁ ^ k ≠ 0 := (zpow_pos hr₁ k).ne'
    field_simp [hr₁k]
  have hh_r₁ : circleMaxNorm h c r₁ = μ :=
    circleMaxNorm_sub_zpow_smul hr₁ (-k)
      (hf_cont.mono (sphere_subset_closedAnnulusAt ⟨le_rfl, hr.le⟩))
  have hh_r₂ : circleMaxNorm h c r₂ = μ := by
    rw [circleMaxNorm_sub_zpow_smul hr₂ (-k)
      (hf_cont.mono (sphere_subset_closedAnnulusAt ⟨hr.le, le_rfl⟩)), hM₂_eq,
      mul_left_comm, zpow_neg, inv_mul_cancel₀ (zpow_pos hr₂ k).ne', mul_one]
  have hh_r₀ : circleMaxNorm h c r₀ = μ := by
    have hM₀_eq : circleMaxNorm f c r₀ = μ * r₀ ^ k := by
      rw [hM₀, hM₁_eq, hM₂_eq, Real.mul_rpow hμ_pos.le (zpow_pos hr₁ k).le,
        Real.mul_rpow hμ_pos.le (zpow_pos hr₂ k).le, mul_mul_mul_comm, ← Real.rpow_add hμ_pos,
        sub_add_cancel, Real.rpow_one, zpow_rpow_annulusExponent_eq k hr₁ hr ⟨hr₀.1.le, hr₀.2.le⟩]
    rw [circleMaxNorm_sub_zpow_smul hr₀_pos (-k)
      (hf_cont.mono (sphere_subset_closedAnnulusAt ⟨hr₀.1.le, hr₀.2.le⟩)), hM₀_eq,
      mul_left_comm, zpow_neg, inv_mul_cancel₀ (zpow_pos hr₀_pos k).ne', mul_one]
  have hh_le : ∀ z ∈ closedAnnulusAt c r₁ r₂, ‖h z‖ ≤ μ := fun z hz ↦ by
    have hsub₁ := sphere_subset_closedAnnulusAt (c := c) ⟨le_rfl, hr.le⟩
    have hsub₂ := sphere_subset_closedAnnulusAt (c := c) ⟨hr.le, le_rfl⟩
    have hbound := norm_le_rpow_annulusExponent hr₁ hr hh_cont hh_diff
      (fun w hw ↦ hh_r₁ ▸ norm_le_circleMaxNorm (hh_cont.mono hsub₁) hw)
      (fun w hw ↦ hh_r₂ ▸ norm_le_circleMaxNorm (hh_cont.mono hsub₂) hw) hz
    rwa [← Real.rpow_add hμ_pos, sub_add_cancel, Real.rpow_one] at hbound
  obtain ⟨z₀, hz₀_sphere, hz₀_norm⟩ := exists_mem_sphere_norm_eq_circleMaxNorm hr₀_pos.le
    (hh_cont.mono (sphere_subset_closedAnnulusAt ⟨hr₀.1.le, hr₀.2.le⟩))
  rw [hh_r₀] at hz₀_norm
  have hz₀_open : z₀ ∈ openAnnulusAt c r₁ r₂ := sphere_subset_openAnnulusAt hr₀ hz₀_sphere
  have hmax : IsMaxOn (norm ∘ h) (openAnnulusAt c r₁ r₂) z₀ := fun z hz ↦ by
    change ‖h z‖ ≤ ‖h z₀‖
    rw [hz₀_norm]
    exact hh_le z (openAnnulusAt_subset_closedAnnulusAt c r₁ r₂ hz)
  have hd : DiffContOnCl ℂ h (openAnnulusAt c r₁ r₂) :=
    ⟨hh_diff, (closure_openAnnulusAt hr₁.le hr).symm ▸ hh_cont⟩
  have heq_cl := eqOn_closure_of_isPreconnected_of_isMaxOn_norm
    (isConnected_openAnnulusAt hr₁.le hr).isPreconnected (isOpen_openAnnulusAt c r₁ r₂)
    hd hz₀_open hmax
  rw [closure_openAnnulusAt hr₁.le hr] at heq_cl
  refine ⟨h z₀, hz₀_norm, fun z hz ↦ ?_⟩
  have hz_ne : z - c ≠ 0 := hne_closed z hz
  have hhz : (z - c) ^ (-k) * f z = h z₀ := heq_cl hz
  calc
    f z = (z - c) ^ k * ((z - c) ^ (-k) * f z) := by
      rw [← mul_assoc, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero k hz_ne), one_mul]
    _ = h z₀ * (z - c) ^ k := by rw [hhz, mul_comm]

/-- On `Metric.sphere 0 r` (`r > 0`), the inversion map `z ↦ z⁻¹` has circle maximum norm `r⁻¹`. -/
@[simp]
theorem circleMaxNorm_inv {r : ℝ} (hr : 0 < r) : circleMaxNorm (·⁻¹ : ℂ → ℂ) 0 r = r⁻¹ := by
  have hcongr : EqOn (·⁻¹ : ℂ → ℂ) (fun z ↦ 1 * (z - 0) ^ (-1 : ℤ)) (sphere 0 r) := by
    intro z _; simp
  rw [circleMaxNorm_congr hcongr, circleMaxNorm_const_mul_sub_zpow 1 0 (-1) hr]; simp

/-- Non-monotonicity witness on `closedAnnulusAt 0 1 2`: `z ↦ z⁻¹` is continuous on the closed
annulus and complex differentiable on the open annulus, yet
`circleMaxNorm (·⁻¹) 0 2 < circleMaxNorm (·⁻¹) 0 1`, showing that `circleMaxNorm_mono` fails without
holomorphic extension across the inner disc. -/
theorem circleMaxNorm_inv_two_lt_one :
    ContinuousOn (·⁻¹ : ℂ → ℂ) (closedAnnulusAt 0 1 2) ∧
      DifferentiableOn ℂ (·⁻¹ : ℂ → ℂ) (openAnnulusAt 0 1 2) ∧
      circleMaxNorm (·⁻¹ : ℂ → ℂ) 0 2 < circleMaxNorm (·⁻¹ : ℂ → ℂ) 0 1 := by
  have hne : ∀ z ∈ closedAnnulusAt 0 1 2, z ≠ 0 := by
    intro z hz
    simpa using sub_ne_zero_of_mem_closedAnnulusAt zero_lt_one hz
  refine ⟨continuousOn_id.inv₀ hne,
    differentiableOn_id.inv (fun z hz ↦ hne z (openAnnulusAt_subset_closedAnnulusAt 0 1 2 hz)), ?_⟩
  rw [circleMaxNorm_inv zero_lt_two, circleMaxNorm_inv zero_lt_one]
  norm_num

/-- On `Metric.sphere 0 r` (`r > 0`), the Joukowski map `z ↦ z + z⁻¹` attains circle maximum norm
`r + r⁻¹` at `z = r`. -/
theorem circleMaxNorm_add_inv {r : ℝ} (hr : 0 < r) :
    circleMaxNorm (fun z : ℂ ↦ z + z⁻¹) 0 r = r + r⁻¹ := by
  have hne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact norm_pos_iff.mp (hz.symm ▸ hr)
  have hf : ContinuousOn (fun z : ℂ ↦ z + z⁻¹) (sphere 0 r) :=
    continuousOn_id.add (continuousOn_id.inv₀ hne)
  refine le_antisymm ?_ ?_
  · refine (circleMaxNorm_le_iff hr.le hf).mpr fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hz
    exact (norm_add_le z z⁻¹).trans_eq (by rw [norm_inv, hz])
  · have hr_mem : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      simp [abs_of_nonneg hr.le]
    have hpos : 0 ≤ r + r⁻¹ := add_nonneg hr.le (inv_nonneg.mpr hr.le)
    have hval : ‖(r : ℂ) + (r : ℂ)⁻¹‖ = r + r⁻¹ := by
      rw [← ofReal_inv, ← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact hval ▸ norm_le_circleMaxNorm hf hr_mem

/-- Non-vacuity and strict-inequality witness for Hadamard's three-circles theorem: on
`closedAnnulusAt 0 1 2` at the geometric-mean radius `r = √2`, the non-monomial `z ↦ z + z⁻¹`
satisfies strict inequality
`circleMaxNorm f 0 (√2) < circleMaxNorm f 0 1 ^ (1 - θ) * circleMaxNorm f 0 2 ^ θ`. -/
theorem circleMaxNorm_add_inv_sqrt_two_lt :
    ContinuousOn (fun z : ℂ ↦ z + z⁻¹) (closedAnnulusAt 0 1 2) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ z + z⁻¹) (openAnnulusAt 0 1 2) ∧
      circleMaxNorm (fun z : ℂ ↦ z + z⁻¹) 0 (Real.sqrt 2) <
        circleMaxNorm (fun z : ℂ ↦ z + z⁻¹) 0 1 ^ (1 - annulusExponent 1 2 (Real.sqrt 2)) *
          circleMaxNorm (fun z : ℂ ↦ z + z⁻¹) 0 2 ^ annulusExponent 1 2 (Real.sqrt 2) := by
  have hne : ∀ z ∈ closedAnnulusAt 0 1 2, z ≠ 0 := by
    intro z hz
    simpa using sub_ne_zero_of_mem_closedAnnulusAt zero_lt_one hz
  refine ⟨continuousOn_id.add (continuousOn_id.inv₀ hne),
    differentiableOn_id.add
      (differentiableOn_id.inv fun z hz ↦ hne z (openAnnulusAt_subset_closedAnnulusAt 0 1 2 hz)),
    ?_⟩
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hθ : annulusExponent 1 2 (Real.sqrt 2) = 1 / 2 := by
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [annulusExponent_def, div_one, div_one, Real.log_sqrt zero_le_two]
    field_simp [hlog2]
  rw [hθ, circleMaxNorm_add_inv hsqrt_pos, circleMaxNorm_add_inv zero_lt_one,
    circleMaxNorm_add_inv zero_lt_two]
  have hrhs : ((1 : ℝ) + 1⁻¹) ^ ((1 : ℝ) - 1 / 2) * ((2 : ℝ) + 2⁻¹) ^ ((1 : ℝ) / 2) =
      Real.sqrt 5 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.mul_rpow (by norm_num) (by norm_num),
      show ((1 : ℝ) + 1⁻¹) * ((2 : ℝ) + 2⁻¹) = 5 by norm_num, ← Real.sqrt_eq_rpow]
  rw [hrhs]
  have hlhs_pos : 0 ≤ Real.sqrt 2 + (Real.sqrt 2)⁻¹ :=
    add_nonneg hsqrt_pos.le (inv_nonneg.mpr hsqrt_pos.le)
  rw [← sq_lt_sq₀ hlhs_pos (Real.sqrt_nonneg 5)]
  have hsq_lhs : (Real.sqrt 2 + (Real.sqrt 2)⁻¹) ^ 2 = 9 / 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hne2 : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
    calc
      (Real.sqrt 2 + (Real.sqrt 2)⁻¹) ^ 2
        = Real.sqrt 2 ^ 2 + 2 * (Real.sqrt 2 * (Real.sqrt 2)⁻¹) + (Real.sqrt 2 ^ 2)⁻¹ := by ring
      _ = 2 + 2 * 1 + 2⁻¹ := by rw [hsq2, mul_inv_cancel₀ hne2]
      _ = 9 / 2 := by norm_num
  rw [hsq_lhs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

end Complex
