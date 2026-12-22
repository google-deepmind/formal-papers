module

public import PaperLib.Geometry.MinimalSurface.MinimalGraph
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The Catenoid Profile and Catenoidal Minimal Graphs

Radial catenoid profile
`u_c(ρ) = c * Real.log ((ρ + √(ρ ^ 2 - c ^ 2)) / c) = c * Real.arcosh (ρ / c)`,
open waist-disk exterior `E_c = {x ∈ ℝ² | c < ‖x‖}`, and upper/lower catenoid minimal graphs
`x ↦ ±u_c(‖x‖)` over `E_c`.

Reuses Mathlib's `Real.arcosh` for hyperbolic inversion, strict monotonicity, continuity,
derivatives, and arbitrary-order smoothness (`ContDiffOn ℝ n` for all `n : WithTop ℕ∞`, including
real analyticity `n = ω`), computes the Fréchet derivative, gradient, area element, and all first
and second partial derivatives of `catenoidGraph c` intrinsically via `HasFDerivAt.norm_sq`,
verifies the minimal surface PDE `minimalGraphOp (catenoidGraph c) x = 0`, computes the classical
Gaussian curvature `K = -(c ^ 2 / ‖x‖ ^ 4) < 0`, and establishes sharp two-sided logarithmic growth
bounds and asymptotic radial slope decay.

## Main declarations

- `MinimalSurface.catenoidProfile`: radial profile bridged to `Real.arcosh`
  (`catenoidProfile_eq_mul_arcosh`), with scaling homogeneity, hyperbolic inversions
  (`cosh_catenoidProfile`, `sinh_catenoidProfile`, `catenoidProfile_cosh`), positivity, zero locus,
  strict monotonicity on `[c, ∞)`, continuity, `HasStrictDerivAt`/`HasDerivAt`, `C^n` smoothness
  (`contDiffOn_catenoidProfile`), two-sided logarithmic bounds (`catenoidProfile_log_bounds`),
  divergence to `+∞`, and radial slope decay (`tendsto_deriv_catenoidProfile_atTop`).
- `MinimalSurface.catenoidExterior`: open exterior domain `{x : ℝ² | c < ‖x‖}`, with membership
  characterization, openness, antitonicity, reflection, rotational / linear-isometry
  (`mem_catenoidExterior_iff_of_norm_eq`, `linearIsometry_mem_catenoidExterior_iff`,
  `linearIsometryEquiv_mem_catenoidExterior_iff`, `preimage_linearIsometry_catenoidExterior`,
  `preimage_linearIsometryEquiv_catenoidExterior`, `image_linearIsometryEquiv_catenoidExterior`),
  and scaling symmetry (`smul_mem_catenoidExterior_iff`, `image_smul_catenoidExterior`),
  nonemptiness, and positive/negative boundary witnesses.
- `MinimalSurface.catenoidGraph`: upper catenoid graph `x ↦ catenoidProfile c ‖x‖`, with parity,
  rotational / linear-isometry invariance (`catenoidGraph_eq_of_norm_eq`,
  `catenoidGraph_comp_linearIsometry`, `catenoidGraph_comp_linearIsometryEquiv`), dilation
  equivariance, hyperbolic inversion, continuity on `{‖x‖ ≥ c}`, `C^n` smoothness
  (`contDiffOn_catenoidGraph`), and logarithmic bounds (`catenoidGraph_log_bounds`,
  `catenoidGraph_ge_mul_log_two`).
- Closed-form derivatives, PDE, and curvatures on `catenoidExterior c`: `hasFDerivAt_catenoidGraph`,
  `partialX_catenoidGraph`, `partialY_catenoidGraph`, `gradient_catenoidGraph`,
  `graphGradSq_catenoidGraph`, `graphAreaElement_catenoidGraph`, `partialXX_catenoidGraph`,
  `partialXY_catenoidGraph`, `partialYY_catenoidGraph`, `laplacian_catenoidGraph`,
  `hessianDet_catenoidGraph`, `minimalGraphOp_catenoidGraph`, `isMinimalGraphOn_catenoid`,
  `isMinimalGraphOn_lowerCatenoid`, `graphMeanCurvature_catenoidGraph`,
  `meanCurvature_catenoidGraph`, `isMinimalAt_catenoidGraph`, `graphGaussCurvature2D_catenoidGraph`,
  `gaussCurvature_catenoidGraph`, `gaussCurvature_catenoidGraph_neg`.
- Separating and non-flatness witnesses: `witness_catenoidExterior_mem_and_notMem`,
  `witness_catenoidGraph_curved`.

## References

* Pavel Grinfeld, *A Method for Preserving Geometric Meaning in the Calculus of Variations*,
  arXiv:2608.19496 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The catenoid profile -/

/-- Radial catenoid profile `u_c(ρ) = c * Real.log ((ρ + √(ρ ^ 2 - c ^ 2)) / c)` of waist radius
`c > 0`, agreeing with `c * Real.arcosh (ρ / c)` for all `ρ : ℝ`. -/
noncomputable def catenoidProfile (c ρ : ℝ) : ℝ :=
  c * Real.log ((ρ + √(ρ ^ 2 - c ^ 2)) / c)

/-- Unfolding identity for `catenoidProfile`. -/
theorem catenoidProfile_def (c ρ : ℝ) :
    catenoidProfile c ρ = c * Real.log ((ρ + √(ρ ^ 2 - c ^ 2)) / c) := by rfl

/-- Degenerate waist radius `c = 0` yields the identically zero profile. -/
@[simp, grind =] theorem catenoidProfile_zero_left (ρ : ℝ) : catenoidProfile 0 ρ = 0 := by
  rw [catenoidProfile_def, zero_mul]

/-- Bridge to `Real.arcosh`: for `0 < c` and all `ρ : ℝ`, `u_c(ρ) = c * Real.arcosh (ρ / c)`. -/
theorem catenoidProfile_eq_mul_arcosh {c ρ : ℝ} (hc : 0 < c) :
    catenoidProfile c ρ = c * Real.arcosh (ρ / c) := by
  rw [catenoidProfile_def, Real.arcosh]
  congr 2; rw [add_div]; congr 1
  have hdiv : (ρ / c) ^ 2 - 1 = (ρ ^ 2 - c ^ 2) / c ^ 2 := by field_simp [hc.ne']
  by_cases h : 0 ≤ ρ ^ 2 - c ^ 2
  · rw [hdiv, Real.sqrt_div h, Real.sqrt_sq hc.le]
  · have h1 : ρ ^ 2 - c ^ 2 ≤ 0 := le_of_not_ge h
    have h2 : (ρ / c) ^ 2 - 1 ≤ 0 := hdiv ▸ div_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg c)
    rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2, zero_div]

/-- At the waist radius `ρ = c > 0`, the catenoid profile vanishes: `u_c(c) = 0`. -/
@[simp] theorem catenoidProfile_self {c : ℝ} (hc : 0 < c) : catenoidProfile c c = 0 := by
  rw [catenoidProfile_eq_mul_arcosh hc, div_self hc.ne', Real.arcosh_zero, mul_zero]

/-- Positive scaling homogeneity: `u_{lam * c}(lam * ρ) = lam * u_c(ρ)` for `lam, c > 0`. -/
theorem catenoidProfile_scale {lam c ρ : ℝ} (hlam : 0 < lam) (hc : 0 < c) :
    catenoidProfile (lam * c) (lam * ρ) = lam * catenoidProfile c ρ := by
  rw [catenoidProfile_eq_mul_arcosh (mul_pos hlam hc), catenoidProfile_eq_mul_arcosh hc,
    mul_div_mul_left _ _ hlam.ne', mul_assoc]

/-- The catenoid profile right-inverts `t ↦ c * cosh (t / c)` on `[c, ∞)`. -/
theorem cosh_catenoidProfile {c ρ : ℝ} (hc : 0 < c) (hρ : c ≤ ρ) :
    c * Real.cosh (catenoidProfile c ρ / c) = ρ := by
  rw [catenoidProfile_eq_mul_arcosh hc, mul_div_cancel_left₀ _ hc.ne',
    Real.cosh_arcosh ((one_le_div hc).mpr hρ), mul_div_cancel₀ _ hc.ne']

/-- Companion hyperbolic sine identity `c * sinh (u_c(ρ) / c) = √(ρ ^ 2 - c ^ 2)` for `c ≤ ρ`. -/
theorem sinh_catenoidProfile {c ρ : ℝ} (hc : 0 < c) (hρ : c ≤ ρ) :
    c * Real.sinh (catenoidProfile c ρ / c) = √(ρ ^ 2 - c ^ 2) := by
  have h0 : 0 ≤ ρ ^ 2 - c ^ 2 := by nlinarith
  have hdiv : (ρ / c) ^ 2 - 1 = (ρ ^ 2 - c ^ 2) / c ^ 2 := by field_simp [hc.ne']
  rw [catenoidProfile_eq_mul_arcosh hc, mul_div_cancel_left₀ _ hc.ne',
    Real.sinh_arcosh ((one_le_div hc).mpr hρ), hdiv, Real.sqrt_div h0, Real.sqrt_sq hc.le,
    mul_div_cancel₀ _ hc.ne']

/-- The catenoid profile left-inverts `t ↦ c * cosh (t / c)` on `[0, ∞)`. -/
theorem catenoidProfile_cosh {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    catenoidProfile c (c * Real.cosh (t / c)) = t := by
  rw [catenoidProfile_eq_mul_arcosh hc, mul_div_cancel_left₀ _ hc.ne',
    Real.arcosh_cosh (div_nonneg ht hc.le), mul_div_cancel₀ _ hc.ne']

/-- For `0 < c ≤ ρ`, the catenoid profile is nonnegative. -/
theorem catenoidProfile_nonneg {c ρ : ℝ} (hc : 0 < c) (hρ : c ≤ ρ) : 0 ≤ catenoidProfile c ρ := by
  rw [catenoidProfile_eq_mul_arcosh hc]
  exact mul_nonneg hc.le (Real.arcosh_nonneg ((one_le_div hc).mpr hρ))

/-- For `0 < c < ρ`, the catenoid profile is strictly positive. -/
theorem catenoidProfile_pos {c ρ : ℝ} (hc : 0 < c) (hρ : c < ρ) : 0 < catenoidProfile c ρ := by
  rw [catenoidProfile_eq_mul_arcosh hc]
  exact mul_pos hc (Real.arcosh_pos ((one_lt_div hc).mpr hρ))

/-- On `[c, ∞)` with `c > 0`, `catenoidProfile c ρ = 0` iff `ρ = c`. -/
theorem catenoidProfile_eq_zero_iff {c ρ : ℝ} (hc : 0 < c) (hρ : c ≤ ρ) :
    catenoidProfile c ρ = 0 ↔ ρ = c := by
  rw [catenoidProfile_eq_mul_arcosh hc, mul_eq_zero, or_iff_right hc.ne',
    Real.arcosh_eq_zero_iff ((one_le_div hc).mpr hρ), div_eq_one_iff_eq hc.ne']

/-- The catenoid profile is strictly increasing on `[c, ∞)` for `c > 0`. -/
theorem strictMonoOn_catenoidProfile {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (catenoidProfile c) (Set.Ici c) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  rw [catenoidProfile_eq_mul_arcosh hc, catenoidProfile_eq_mul_arcosh hc]
  exact mul_lt_mul_of_pos_left
    (Real.strictMonoOn_arcosh (div_pos (hc.trans_le hρ₁) hc) (div_pos (hc.trans_le hρ₂) hc)
      (div_lt_div_of_pos_right hlt hc)) hc

/-- Order equivalence for `catenoidProfile c` on `[c, ∞)`. -/
theorem catenoidProfile_le_iff {c ρ₁ ρ₂ : ℝ} (hc : 0 < c) (h₁ : c ≤ ρ₁) (h₂ : c ≤ ρ₂) :
    catenoidProfile c ρ₁ ≤ catenoidProfile c ρ₂ ↔ ρ₁ ≤ ρ₂ :=
  (strictMonoOn_catenoidProfile hc).le_iff_le h₁ h₂

/-- Strict order equivalence for `catenoidProfile c` on `[c, ∞)`. -/
theorem catenoidProfile_lt_iff {c ρ₁ ρ₂ : ℝ} (hc : 0 < c) (h₁ : c ≤ ρ₁) (h₂ : c ≤ ρ₂) :
    catenoidProfile c ρ₁ < catenoidProfile c ρ₂ ↔ ρ₁ < ρ₂ :=
  (strictMonoOn_catenoidProfile hc).lt_iff_lt h₁ h₂

/-- The catenoid profile is continuous on `[c, ∞)` for `c > 0`. -/
theorem continuousOn_catenoidProfile {c : ℝ} (hc : 0 < c) :
    ContinuousOn (catenoidProfile c) (Set.Ici c) := by
  rw [show catenoidProfile c = fun ρ ↦ c * Real.arcosh (ρ / c) from
    funext fun _ ↦ catenoidProfile_eq_mul_arcosh hc]
  exact continuousOn_const.mul (Real.continuousOn_arcosh.comp
    (continuousOn_id.div_const c) fun _ hρ ↦ (one_le_div hc).mpr hρ)

/-- Strict derivative of the catenoid profile: `u_c'(ρ) = c / √(ρ ^ 2 - c ^ 2)` for `0 < c < ρ`. -/
theorem hasStrictDerivAt_catenoidProfile {c ρ : ℝ} (hc : 0 < c) (hρ : c < ρ) :
    HasStrictDerivAt (catenoidProfile c) (c / √(ρ ^ 2 - c ^ 2)) ρ := by
  have heq : catenoidProfile c = fun t ↦ c * Real.arcosh (t / c) :=
    funext fun _ ↦ catenoidProfile_eq_mul_arcosh hc
  have h1 : HasStrictDerivAt (fun t : ℝ ↦ t / c) (1 / c) ρ := (hasStrictDerivAt_id ρ).div_const c
  have h2 := ((Real.hasStrictDerivAt_arcosh ((one_lt_div hc).mpr hρ)).comp ρ h1).const_mul c
  rw [heq]
  refine (show HasStrictDerivAt (fun t ↦ c * Real.arcosh (t / c)) _ ρ from h2).congr_deriv ?_
  have hq : 0 < ρ ^ 2 - c ^ 2 := by nlinarith
  have hdiv : (ρ / c) ^ 2 - 1 = (ρ ^ 2 - c ^ 2) / c ^ 2 := by field_simp [hc.ne']
  have hsq : √(ρ ^ 2 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  rw [hdiv, Real.sqrt_div hq.le, Real.sqrt_sq hc.le]; field_simp [hc.ne', hsq]

/-- Derivative of the catenoid profile: `u_c'(ρ) = c / √(ρ ^ 2 - c ^ 2)` for `0 < c < ρ`. -/
theorem hasDerivAt_catenoidProfile {c ρ : ℝ} (hc : 0 < c) (hρ : c < ρ) :
    HasDerivAt (catenoidProfile c) (c / √(ρ ^ 2 - c ^ 2)) ρ :=
  (hasStrictDerivAt_catenoidProfile hc hρ).hasDerivAt

/-- Value of `deriv (catenoidProfile c) ρ` for `0 < c < ρ`. -/
theorem deriv_catenoidProfile {c ρ : ℝ} (hc : 0 < c) (hρ : c < ρ) :
    deriv (catenoidProfile c) ρ = c / √(ρ ^ 2 - c ^ 2) := (hasDerivAt_catenoidProfile hc hρ).deriv

/-- Pointwise smoothness (`C^n`, including real analyticity `n = ω`) at every `ρ > c > 0`. -/
theorem contDiffAt_catenoidProfile {c ρ : ℝ} (hc : 0 < c) (hρ : c < ρ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (catenoidProfile c) ρ := by
  have heq : catenoidProfile c = fun t ↦ c * (Real.arcosh ∘ fun s : ℝ ↦ s / c) t :=
    funext fun _ ↦ catenoidProfile_eq_mul_arcosh hc
  have hd : ContDiffAt ℝ n (fun t : ℝ ↦ t / c) ρ := (contDiff_id.div_const c).contDiffAt
  have ha : ContDiffAt ℝ n Real.arcosh (ρ / c) := Real.contDiffAt_arcosh ((one_lt_div hc).mpr hρ)
  rw [heq]; exact contDiffAt_const.mul (ha.comp ρ hd)

/-- Smoothness (`C^n`, for every `n : WithTop ℕ∞`) of `catenoidProfile c` on `(c, ∞)`. -/
theorem contDiffOn_catenoidProfile {c : ℝ} (hc : 0 < c) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (catenoidProfile c) (Set.Ioi c) :=
  fun _ hρ ↦ (contDiffAt_catenoidProfile hc hρ).contDiffWithinAt

/-- **Two-sided logarithmic growth bounds** for the catenoid profile: for `0 < c ≤ ρ`,
`c * Real.log (ρ / c) ≤ catenoidProfile c ρ ≤ c * Real.log (2 * ρ / c)`. -/
theorem catenoidProfile_log_bounds {c ρ : ℝ} (hc : 0 < c) (hρ : c ≤ ρ) :
    c * Real.log (ρ / c) ≤ catenoidProfile c ρ ∧
      catenoidProfile c ρ ≤ c * Real.log (2 * ρ / c) := by
  have hs0 : 0 ≤ √(ρ ^ 2 - c ^ 2) := Real.sqrt_nonneg _
  have hsρ : √(ρ ^ 2 - c ^ 2) ≤ ρ :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  rw [catenoidProfile_def]
  exact ⟨mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (by linarith) hc)
        (div_le_div_of_nonneg_right (by linarith) hc.le)) hc.le,
    mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (by linarith) hc)
        (div_le_div_of_nonneg_right (by linarith) hc.le)) hc.le⟩

/-- The catenoid profile diverges to `+∞` as `ρ → +∞`. -/
theorem tendsto_catenoidProfile_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (catenoidProfile c) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨c, fun _ hρ ↦ (catenoidProfile_log_bounds hc hρ).1⟩)
    (Filter.Tendsto.const_mul_atTop hc <|
      Real.tendsto_log_atTop.comp <| Filter.tendsto_id.atTop_div_const hc)

/-- Asymptotic decay of `c / √(ρ ^ 2 - c ^ 2) → 0` as `ρ → +∞` (for every `c : ℝ`). -/
theorem tendsto_catenoidProfile_slope_atTop (c : ℝ) :
    Filter.Tendsto (fun ρ : ℝ ↦ c / √(ρ ^ 2 - c ^ 2)) Filter.atTop (𝓝 0) := by
  have hsq : Filter.Tendsto (fun ρ : ℝ ↦ ρ ^ 2 - c ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' Filter.atTop
      (Filter.eventually_atTop.mpr ⟨1, fun ρ hρ ↦ by dsimp only [id]; nlinarith⟩)
      (Filter.tendsto_atTop_add_const_right _ (-c ^ 2) Filter.tendsto_id)
  refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop.mpr fun b ↦ ?_)
  filter_upwards [hsq.eventually_ge_atTop (max b 0 ^ 2)] with ρ hρ
  calc b ≤ max b 0 := le_max_left b 0
    _ = √(max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ √(ρ ^ 2 - c ^ 2) := Real.sqrt_le_sqrt hρ

/-- Asymptotic decay of `deriv (catenoidProfile c) ρ → 0` as `ρ → +∞`. -/
theorem tendsto_deriv_catenoidProfile_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (deriv (catenoidProfile c)) Filter.atTop (𝓝 0) := by
  refine (tendsto_catenoidProfile_slope_atTop c).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop c] with _ hρ
  exact (deriv_catenoidProfile hc hρ).symm

/-! ### Exterior domain of the waist disk -/

/-- Open exterior domain `{x : ℝ² | c < ‖x‖}` outside the closed waist disk of radius `c`. -/
def catenoidExterior (c : ℝ) : Set ℝ² := {x : ℝ² | c < ‖x‖}

/-- Unfolding identity for `catenoidExterior`. -/
theorem catenoidExterior_def (c : ℝ) : catenoidExterior c = {x : ℝ² | c < ‖x‖} := by rfl

/-- Membership characterization for `catenoidExterior c`. -/
@[simp, grind =] theorem mem_catenoidExterior_iff {c : ℝ} {x : ℝ²} :
    x ∈ catenoidExterior c ↔ c < ‖x‖ := by rfl

/-- `catenoidExterior c` is the complement of the closed ball `Metric.closedBall 0 c`. -/
theorem catenoidExterior_eq_compl_closedBall (c : ℝ) :
    catenoidExterior c = (Metric.closedBall (0 : ℝ²) c)ᶜ := by ext x; simp

/-- For every `c : ℝ`, `catenoidExterior c` is open in `ℝ²`. -/
theorem isOpen_catenoidExterior (c : ℝ) : IsOpen (catenoidExterior c) :=
  isOpen_lt continuous_const continuous_norm

/-- `catenoidExterior` is antitone in the waist radius `c`. -/
theorem catenoidExterior_anti {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    catenoidExterior c₂ ⊆ catenoidExterior c₁ := fun _ hx ↦ h.trans_lt hx

/-- For `0 ≤ c`, every point in `catenoidExterior c` has strictly positive Euclidean norm. -/
theorem norm_pos_of_mem_catenoidExterior {c : ℝ} (hc : 0 ≤ c) {x : ℝ²}
    (hx : x ∈ catenoidExterior c) : 0 < ‖x‖ := hc.trans_lt hx

/-- For `0 ≤ c`, every point in `catenoidExterior c` is nonzero. -/
theorem ne_zero_of_mem_catenoidExterior {c : ℝ} (hc : 0 ≤ c) {x : ℝ²}
    (hx : x ∈ catenoidExterior c) : x ≠ 0 :=
  norm_pos_iff.mp (norm_pos_of_mem_catenoidExterior hc hx)

/-- `catenoidExterior c` is symmetric under negation. -/
theorem neg_mem_catenoidExterior_iff {c : ℝ} {x : ℝ²} :
    -x ∈ catenoidExterior c ↔ x ∈ catenoidExterior c := by simp

/-- Rotational invariance of `catenoidExterior c`: points of equal norm have identical
membership. -/
theorem mem_catenoidExterior_iff_of_norm_eq {c : ℝ} {x y : ℝ²} (h : ‖x‖ = ‖y‖) :
    x ∈ catenoidExterior c ↔ y ∈ catenoidExterior c := by
  rw [mem_catenoidExterior_iff, mem_catenoidExterior_iff, h]

/-- `catenoidExterior c` is invariant under every linear isometry `O : ℝ² →ₗᵢ[ℝ] ℝ²`
(covering all rotations and reflections in `O(2)`). -/
theorem linearIsometry_mem_catenoidExterior_iff (O : ℝ² →ₗᵢ[ℝ] ℝ²) {c : ℝ} {x : ℝ²} :
    O x ∈ catenoidExterior c ↔ x ∈ catenoidExterior c := by
  rw [mem_catenoidExterior_iff, mem_catenoidExterior_iff, O.norm_map]

/-- `catenoidExterior c` is invariant under every linear isometry equivalence `O : ℝ² ≃ₗᵢ[ℝ] ℝ²`
(the full orthogonal group `O(2)`). -/
theorem linearIsometryEquiv_mem_catenoidExterior_iff (O : ℝ² ≃ₗᵢ[ℝ] ℝ²) {c : ℝ} {x : ℝ²} :
    O x ∈ catenoidExterior c ↔ x ∈ catenoidExterior c :=
  linearIsometry_mem_catenoidExterior_iff O.toLinearIsometry

/-- Set-level preimage invariance of `catenoidExterior c` under any linear isometry
`O : ℝ² →ₗᵢ[ℝ] ℝ²`. -/
@[simp, grind =] theorem preimage_linearIsometry_catenoidExterior (O : ℝ² →ₗᵢ[ℝ] ℝ²) (c : ℝ) :
    O ⁻¹' catenoidExterior c = catenoidExterior c :=
  Set.ext fun _ ↦ linearIsometry_mem_catenoidExterior_iff O

/-- Set-level preimage invariance of `catenoidExterior c` under any linear isometry equivalence
`O : ℝ² ≃ₗᵢ[ℝ] ℝ²`. -/
@[simp, grind =] theorem preimage_linearIsometryEquiv_catenoidExterior (O : ℝ² ≃ₗᵢ[ℝ] ℝ²)
    (c : ℝ) :
    O ⁻¹' catenoidExterior c = catenoidExterior c :=
  Set.ext fun _ ↦ linearIsometryEquiv_mem_catenoidExterior_iff O

/-- Set-level image invariance of `catenoidExterior c` under any linear isometry equivalence
`O : ℝ² ≃ₗᵢ[ℝ] ℝ²`. -/
@[simp, grind =] theorem image_linearIsometryEquiv_catenoidExterior (O : ℝ² ≃ₗᵢ[ℝ] ℝ²) (c : ℝ) :
    O '' catenoidExterior c = catenoidExterior c := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (linearIsometryEquiv_mem_catenoidExterior_iff O).mpr hx,
    fun hy ↦ ⟨O.symm y, (linearIsometryEquiv_mem_catenoidExterior_iff O.symm).mpr hy,
      O.apply_symm_apply y⟩⟩

/-- Positive radial scaling compatibility for `catenoidExterior`. -/
theorem smul_mem_catenoidExterior_iff {lam c : ℝ} (hlam : 0 < lam) {x : ℝ²} :
    lam • x ∈ catenoidExterior (lam * c) ↔ x ∈ catenoidExterior c := by
  simp only [mem_catenoidExterior_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam,
    mul_lt_mul_iff_right₀ hlam]

/-- Positive dilation scaling of the exterior domain: `(lam • ·) '' E_c = E_{lam * c}` for
`0 < lam`. -/
theorem image_smul_catenoidExterior {lam c : ℝ} (hlam : 0 < lam) :
    (lam • ·) '' catenoidExterior c = catenoidExterior (lam * c) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (smul_mem_catenoidExterior_iff hlam).mpr hx, fun hy ↦ ?_⟩
  refine ⟨lam⁻¹ • y, ?_, smul_inv_smul₀ hlam.ne' y⟩
  exact (smul_mem_catenoidExterior_iff hlam).mp (by rwa [smul_inv_smul₀ hlam.ne'])

private theorem norm_smul_e0 {a : ℝ} (ha : 0 ≤ a) :
    ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, PiLp.norm_single, norm_one, mul_one]

/-- Negative witness: for `0 ≤ c`, the origin does not belong to `catenoidExterior c`. -/
theorem zero_notMem_catenoidExterior {c : ℝ} (hc : 0 ≤ c) : (0 : ℝ²) ∉ catenoidExterior c := by
  simp [hc]

/-- Boundary negative witness: for `0 ≤ c`, `c • e₀ ∉ catenoidExterior c`. -/
theorem waist_single_zero_notMem_catenoidExterior {c : ℝ} (hc : 0 ≤ c) :
    c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉ catenoidExterior c := by
  rw [mem_catenoidExterior_iff, norm_smul_e0 hc]; exact lt_irrefl c

/-- Positive witness: for `0 < c`, `(2 * c) • e₀ ∈ catenoidExterior c`. -/
theorem two_mul_single_zero_mem_catenoidExterior {c : ℝ} (hc : 0 < c) :
    (2 * c) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ catenoidExterior c := by
  rw [mem_catenoidExterior_iff, norm_smul_e0 (by linarith)]; linarith

/-- For every `c : ℝ`, `catenoidExterior c` is nonempty. -/
theorem nonempty_catenoidExterior (c : ℝ) : (catenoidExterior c).Nonempty := by
  refine ⟨(max c 0 + 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
  rw [mem_catenoidExterior_iff, norm_smul_e0 (by linarith [le_max_right c 0])]
  linarith [le_max_left c 0]

/-! ### The upper catenoid graph -/

/-- Upper catenoid graph height function `u_c(x) = catenoidProfile c ‖x‖` over `ℝ²`. -/
noncomputable def catenoidGraph (c : ℝ) (x : ℝ²) : ℝ := catenoidProfile c ‖x‖

/-- Unfolding identity for `catenoidGraph`. -/
theorem catenoidGraph_def (c : ℝ) (x : ℝ²) : catenoidGraph c x = catenoidProfile c ‖x‖ := by rfl

/-- Degenerate waist radius `c = 0` yields the identically zero graph. -/
@[simp, grind =] theorem catenoidGraph_zero_left (x : ℝ²) : catenoidGraph 0 x = 0 := by
  rw [catenoidGraph_def, catenoidProfile_zero_left]

/-- `catenoidGraph c` is even under planar negation `x ↦ -x`. -/
@[simp, grind =] theorem catenoidGraph_neg (c : ℝ) (x : ℝ²) :
    catenoidGraph c (-x) = catenoidGraph c x := by
  rw [catenoidGraph_def, catenoidGraph_def, norm_neg]

/-- Rotational invariance of `catenoidGraph c`: points of equal norm have equal height. -/
theorem catenoidGraph_eq_of_norm_eq (c : ℝ) {x y : ℝ²} (h : ‖x‖ = ‖y‖) :
    catenoidGraph c x = catenoidGraph c y := by rw [catenoidGraph_def, catenoidGraph_def, h]

/-- Linear-isometry invariance of `catenoidGraph c`: every `O : ℝ² →ₗᵢ[ℝ] ℝ²` preserves heights. -/
@[simp, grind =] theorem catenoidGraph_comp_linearIsometry (O : ℝ² →ₗᵢ[ℝ] ℝ²) (c : ℝ) (x : ℝ²) :
    catenoidGraph c (O x) = catenoidGraph c x :=
  catenoidGraph_eq_of_norm_eq c (O.norm_map x)

/-- Orthogonal invariance of `catenoidGraph c`: every `O : ℝ² ≃ₗᵢ[ℝ] ℝ²` preserves heights. -/
@[simp, grind =] theorem catenoidGraph_comp_linearIsometryEquiv (O : ℝ² ≃ₗᵢ[ℝ] ℝ²) (c : ℝ)
    (x : ℝ²) :
    catenoidGraph c (O x) = catenoidGraph c x :=
  catenoidGraph_comp_linearIsometry O.toLinearIsometry c x

/-- Bridge expressing `catenoidGraph c x` via `Real.arcosh` for `0 < c`. -/
theorem catenoidGraph_eq_mul_arcosh {c : ℝ} (hc : 0 < c) (x : ℝ²) :
    catenoidGraph c x = c * Real.arcosh (‖x‖ / c) := catenoidProfile_eq_mul_arcosh hc

/-- Positive dilation equivariance: `u_{lam * c}(lam • x) = lam * u_c(x)` for `lam, c > 0`. -/
theorem catenoidGraph_scale {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (x : ℝ²) :
    catenoidGraph (lam * c) (lam • x) = lam * catenoidGraph c x := by
  rw [catenoidGraph_def, catenoidGraph_def, norm_smul, Real.norm_eq_abs, abs_of_pos hlam,
    catenoidProfile_scale hlam hc]

/-- Along the waist circle `‖x‖ = c > 0`, `catenoidGraph c x = 0`. -/
theorem catenoidGraph_eq_zero_of_norm_eq {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : ‖x‖ = c) :
    catenoidGraph c x = 0 := by rw [catenoidGraph_def, hx, catenoidProfile_self hc]

/-- For `0 < c ≤ ‖x‖`, `catenoidGraph c x` is nonnegative. -/
theorem catenoidGraph_nonneg {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : c ≤ ‖x‖) :
    0 ≤ catenoidGraph c x := catenoidProfile_nonneg hc hx

/-- On `catenoidExterior c` with `0 < c`, `catenoidGraph c x` is strictly positive. -/
theorem catenoidGraph_pos {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : x ∈ catenoidExterior c) :
    0 < catenoidGraph c x := catenoidProfile_pos hc hx

/-- Hyperbolic cosine inversion on `{x : ℝ² | c ≤ ‖x‖}`: `c * cosh (u_c(x) / c) = ‖x‖`. -/
theorem cosh_catenoidGraph_of_le {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : c ≤ ‖x‖) :
    c * Real.cosh (catenoidGraph c x / c) = ‖x‖ := cosh_catenoidProfile hc hx

/-- Hyperbolic cosine inversion on `catenoidExterior c`: `c * cosh (u_c(x) / c) = ‖x‖`. -/
theorem cosh_catenoidGraph {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : x ∈ catenoidExterior c) :
    c * Real.cosh (catenoidGraph c x / c) = ‖x‖ := cosh_catenoidProfile hc hx.le

/-- Continuity of `catenoidGraph c` on the closed exterior `{x : ℝ² | c ≤ ‖x‖}`. -/
theorem continuousOn_catenoidGraph {c : ℝ} (hc : 0 < c) :
    ContinuousOn (catenoidGraph c) {x : ℝ² | c ≤ ‖x‖} :=
  (continuousOn_catenoidProfile hc).comp continuous_norm.continuousOn fun _ hx ↦ hx

/-- Pointwise smoothness (`C^n`, including real analyticity `n = ω`) on `catenoidExterior c`. -/
theorem contDiffAt_catenoidGraph {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : x ∈ catenoidExterior c)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (catenoidGraph c) x :=
  (contDiffAt_catenoidProfile hc hx).comp x
    (contDiffAt_norm ℝ (ne_zero_of_mem_catenoidExterior hc.le hx))

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`) of `catenoidGraph c` on `catenoidExterior c`. -/
theorem contDiffOn_catenoidGraph {c : ℝ} (hc : 0 < c) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (catenoidGraph c) (catenoidExterior c) :=
  fun _ hx ↦ (contDiffAt_catenoidGraph hc hx).contDiffWithinAt

/-- Sharp two-sided logarithmic growth bounds for `catenoidGraph c` on `{x : ℝ² | c ≤ ‖x‖}`. -/
theorem catenoidGraph_log_bounds {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : c ≤ ‖x‖) :
    c * Real.log (‖x‖ / c) ≤ catenoidGraph c x ∧
      catenoidGraph c x ≤ c * Real.log (2 * ‖x‖ / c) := catenoidProfile_log_bounds hc hx

/-- Uniform positive logarithmic lower bound: for `0 < c` and `2 * c ≤ ‖x‖`, `c log 2 ≤ u_c(x)`. -/
theorem catenoidGraph_ge_mul_log_two {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : 2 * c ≤ ‖x‖) :
    c * Real.log 2 ≤ catenoidGraph c x :=
  calc c * Real.log 2 ≤ c * Real.log (‖x‖ / c) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two ((le_div_iff₀ hc).mpr hx)) hc.le
    _ ≤ catenoidGraph c x := (catenoidGraph_log_bounds hc (by linarith)).1

/-! ### Intrinsic derivatives, gradient, area element, PDE, and curvatures -/

private theorem norm_sq_R2 (x : ℝ²) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem exterior_pos {c : ℝ} (hc : 0 < c) {x : ℝ²} (hx : x ∈ catenoidExterior c) :
    0 < ‖x‖ ∧ 0 < ‖x‖ ^ 2 - c ^ 2 ∧ √(‖x‖ ^ 2 - c ^ 2) ≠ 0 := by
  have hsub : 0 < ‖x‖ ^ 2 - c ^ 2 := by nlinarith [mem_catenoidExterior_iff.mp hx]
  exact ⟨norm_pos_of_mem_catenoidExterior hc.le hx, hsub, (Real.sqrt_pos.mpr hsub).ne'⟩

private theorem hasFDerivAt_norm_sq_R2 (x : ℝ²) :
    HasFDerivAt (fun y : ℝ² ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
  have h : HasFDerivAt (fun y : ℝ² ↦ y) (ContinuousLinearMap.id ℝ ℝ²) x := hasFDerivAt_id x
  convert h.norm_sq using 1; ext v; simp

private theorem hasFDerivAt_norm_of_ne_zero {x : ℝ²} (hx : x ≠ 0) :
    HasFDerivAt (fun y : ℝ² ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp : HasFDerivAt (fun y : ℝ² ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (Real.hasDerivAt_sqrt (sq_pos_of_pos hnorm_pos).ne').comp_hasFDerivAt x
      (hasFDerivAt_norm_sq_R2 x)
  rw [show (fun y : ℝ² ↦ √(‖y‖ ^ 2)) = (fun y : ℝ² ↦ ‖y‖) from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hcomp
  have hL : (1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext v; simp only [smul_apply, Real.sqrt_sq hnorm_pos.le, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]; field_simp [hnorm_pos.ne']
  rwa [hL] at hcomp

section FirstOrderCatenoid

variable {c : ℝ} {x : ℝ²}

/-- Fréchet derivative of `catenoidGraph c` at `x ∈ catenoidExterior c`:
`Du_c(x)(v) = (c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2))) * ⟪x, v⟫`. -/
theorem hasFDerivAt_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    HasFDerivAt (catenoidGraph c) ((c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2))) • innerSL ℝ x) x := by
  have hcomp : HasFDerivAt (catenoidGraph c)
      ((c / √(‖x‖ ^ 2 - c ^ 2)) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_catenoidProfile hc hx).comp_hasFDerivAt x
      (hasFDerivAt_norm_of_ne_zero (ne_zero_of_mem_catenoidExterior hc.le hx))
  have hL : (c / √(‖x‖ ^ 2 - c ^ 2)) • (‖x‖⁻¹ • innerSL ℝ x) =
      (c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2))) • innerSL ℝ x := by
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  rwa [hL] at hcomp

/-- First partial derivative `∂_x` of `catenoidGraph c` on `catenoidExterior c`. -/
theorem partialX_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialX (catenoidGraph c) x = c * x 0 / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2)) := by
  rw [partialX_def, (hasFDerivAt_catenoidGraph hc hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring

/-- First partial derivative `∂_y` of `catenoidGraph c` on `catenoidExterior c`. -/
theorem partialY_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialY (catenoidGraph c) x = c * x 1 / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2)) := by
  rw [partialY_def, (hasFDerivAt_catenoidGraph hc hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]; ring

/-- Explicit radial gradient: `∇ u_c(x) = (c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2))) • x`. -/
theorem gradient_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    ∇ (catenoidGraph c) x = (c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2))) • x := by
  ext i; fin_cases i
  · change (∇ (catenoidGraph c) x) 0 = ((c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2))) • x) 0
    rw [← partialX_eq_gradient, partialX_catenoidGraph hc hx, PiLp.smul_apply, smul_eq_mul]; ring
  · change (∇ (catenoidGraph c) x) 1 = ((c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2))) • x) 1
    rw [← partialY_eq_gradient, partialY_catenoidGraph hc hx, PiLp.smul_apply, smul_eq_mul]; ring

/-- Squared Euclidean gradient norm of `catenoidGraph c`: `|∇ u_c(x)|² = c² / (‖x‖² - c²)`. -/
theorem graphGradSq_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    graphGradSq (catenoidGraph c) x = c ^ 2 / (‖x‖ ^ 2 - c ^ 2) := by
  obtain ⟨hnorm, hsub, _⟩ := exterior_pos hc hx
  have hs : √(‖x‖ ^ 2 - c ^ 2) ^ 2 = ‖x‖ ^ 2 - c ^ 2 := Real.sq_sqrt hsub.le
  rw [graphGradSq_def, partialX_catenoidGraph hc hx, partialY_catenoidGraph hc hx, div_pow, div_pow,
    ← add_div, mul_pow, mul_pow, ← mul_add, ← norm_sq_R2, mul_pow, hs]
  field_simp [hnorm.ne', hsub.ne']

/-- Area element of `catenoidGraph c`: `√(1 + |∇ u_c(x)|²) = ‖x‖ / √(‖x‖² - c²)`. -/
theorem graphAreaElement_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    TauCeti.graphAreaElement (catenoidGraph c) x = ‖x‖ / √(‖x‖ ^ 2 - c ^ 2) := by
  obtain ⟨hnorm, hsub, _⟩ := exterior_pos hc hx
  have hsq : √(‖x‖ ^ 2 - c ^ 2) ^ 2 = ‖x‖ ^ 2 - c ^ 2 := Real.sq_sqrt hsub.le
  refine (sq_eq_sq₀ (TauCeti.graphAreaElement_pos _ _).le
    (div_nonneg hnorm.le (Real.sqrt_nonneg _))).mp ?_
  rw [TauCeti.sq_graphAreaElement, ← graphGradSq_eq_norm_sq_gradient,
    graphGradSq_catenoidGraph hc hx, div_pow, hsq]; field_simp [hsub.ne']; ring

end FirstOrderCatenoid

private noncomputable def catenoidFactor (c q : ℝ) : ℝ := c / √(q * (q - c ^ 2))

private theorem catenoidFactor_norm_sq (c : ℝ) (x : ℝ²) :
    catenoidFactor c (‖x‖ ^ 2) = c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2)) := by
  rw [catenoidFactor, Real.sqrt_mul (sq_nonneg ‖x‖), Real.sqrt_sq (norm_nonneg x)]

private theorem hasDerivAt_catenoidFactor {c q : ℝ} (hc : 0 < c) (hq : c ^ 2 < q) :
    HasDerivAt (catenoidFactor c)
      (-(c * (2 * q - c ^ 2)) / (2 * q * (q - c ^ 2) * √(q * (q - c ^ 2)))) q := by
  have hq0 : 0 < q := lt_trans (sq_pos_of_pos hc) hq
  have hsub : 0 < q - c ^ 2 := sub_pos.mpr hq
  have hP : 0 < q * (q - c ^ 2) := mul_pos hq0 hsub
  have hmul : HasDerivAt (fun t : ℝ ↦ t * (t - c ^ 2)) (2 * q - c ^ 2) q :=
    ((hasDerivAt_id' q).mul ((hasDerivAt_id' q).sub_const (c ^ 2))).congr_deriv (by ring)
  have hspos : 0 < √(q * (q - c ^ 2)) := Real.sqrt_pos.mpr hP
  refine ((hasDerivAt_const q c).div (hmul.sqrt hP.ne') hspos.ne').congr_deriv ?_
  rw [Real.sq_sqrt hP.le]; field_simp [hq0.ne', hsub.ne', hspos.ne']; ring

section SecondOrderCatenoid

variable {c : ℝ} {x : ℝ²}

private theorem hasFDerivAt_catenoidCoord (hc : 0 < c) (hx : x ∈ catenoidExterior c) (i : Fin 2) :
    HasFDerivAt (fun y : ℝ² ↦ catenoidFactor c (‖y‖ ^ 2) * y i)
      (x i • ((-(c * (2 * ‖x‖ ^ 2 - c ^ 2)) /
          (‖x‖ ^ 3 * (‖x‖ ^ 2 - c ^ 2) * √(‖x‖ ^ 2 - c ^ 2))) • innerSL ℝ x) +
        (c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2))) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  obtain ⟨hnorm, hsub, hsq_ne⟩ := exterior_pos hc hx
  have hfac := (hasDerivAt_catenoidFactor hc (sub_pos.mp hsub)).comp_hasFDerivAt x
    (hasFDerivAt_norm_sq_R2 x)
  change HasFDerivAt (fun y : ℝ² ↦ catenoidFactor c (‖y‖ ^ 2)) _ x at hfac
  have hL : (-(c * (2 * ‖x‖ ^ 2 - c ^ 2)) / (2 * ‖x‖ ^ 2 * (‖x‖ ^ 2 - c ^ 2) *
        √(‖x‖ ^ 2 * (‖x‖ ^ 2 - c ^ 2)))) • (2 • innerSL ℝ x) =
      (-(c * (2 * ‖x‖ ^ 2 - c ^ 2)) /
        (‖x‖ ^ 3 * (‖x‖ ^ 2 - c ^ 2) * √(‖x‖ ^ 2 - c ^ 2))) • innerSL ℝ x := by
    ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Real.sqrt_mul (sq_nonneg ‖x‖), Real.sqrt_sq hnorm.le]
    field_simp [hnorm.ne', hsub.ne', hsq_ne]
  rw [hL] at hfac
  have hmul := hfac.mul (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [catenoidFactor_norm_sq c x, add_comm] at hmul; exact hmul

private theorem partialX_catenoidGraph_eventuallyEq (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialX (catenoidGraph c) =ᶠ[𝓝 x] fun y ↦ catenoidFactor c (‖y‖ ^ 2) * y 0 := by
  filter_upwards [(isOpen_catenoidExterior c).mem_nhds hx] with y hy
  rw [partialX_catenoidGraph hc hy, catenoidFactor_norm_sq c y]; ring

private theorem partialY_catenoidGraph_eventuallyEq (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialY (catenoidGraph c) =ᶠ[𝓝 x] fun y ↦ catenoidFactor c (‖y‖ ^ 2) * y 1 := by
  filter_upwards [(isOpen_catenoidExterior c).mem_nhds hx] with y hy
  rw [partialY_catenoidGraph hc hy, catenoidFactor_norm_sq c y]; ring

private theorem fderiv_catenoidCoord_single (hc : 0 < c) (hx : x ∈ catenoidExterior c)
    (i j : Fin 2) :
    fderiv ℝ (fun y : ℝ² ↦ catenoidFactor c (‖y‖ ^ 2) * y i) x (EuclideanSpace.single j 1) =
      -(c * x i * x j * (2 * ‖x‖ ^ 2 - c ^ 2)) /
          (‖x‖ ^ 3 * (‖x‖ ^ 2 - c ^ 2) * √(‖x‖ ^ 2 - c ^ 2)) +
        (if j = i then c / (‖x‖ * √(‖x‖ ^ 2 - c ^ 2)) else 0) := by
  rw [(hasFDerivAt_catenoidCoord hc hx i).fderiv]
  have hproj : EuclideanSpace.proj (𝕜 := ℝ) i (EuclideanSpace.single j (1 : ℝ)) =
      if j = i then 1 else 0 := by
    change (EuclideanSpace.single j (1 : ℝ) : ℝ²) i = _; simp [PiLp.single_apply, eq_comm]
  simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    smul_eq_mul, one_mul, conj_trivial, hproj]; split_ifs <;> ring

/-- Pure second partial `∂_{xx}` of `catenoidGraph c` on `catenoidExterior c`:
`c (x₁² (‖x‖² - c²) - x₀² ‖x‖²) / (‖x‖³ (‖x‖² - c²) √(‖x‖² - c²))`. -/
theorem partialXX_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialXX (catenoidGraph c) x =
      c * (x 1 ^ 2 * (‖x‖ ^ 2 - c ^ 2) - x 0 ^ 2 * ‖x‖ ^ 2) /
        (‖x‖ ^ 3 * (‖x‖ ^ 2 - c ^ 2) * √(‖x‖ ^ 2 - c ^ 2)) := by
  obtain ⟨hnorm, hsub, hsq_ne⟩ := exterior_pos hc hx; have hr2 := norm_sq_R2 x
  rw [partialXX_def, partialX_congr_nhds (partialX_catenoidGraph_eventuallyEq hc hx), partialX_def,
    fderiv_catenoidCoord_single hc hx 0 0]
  simp only [↓reduceIte]; field_simp [hnorm.ne', hsub.ne', hsq_ne]; grind

/-- Mixed second partial `∂_{xy}`: `-(c x₀ x₁ (2 ‖x‖² - c²)) / (‖x‖³ (‖x‖² - c²) √(‖x‖² - c²))`. -/
theorem partialXY_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialXY (catenoidGraph c) x =
      -(c * x 0 * x 1 * (2 * ‖x‖ ^ 2 - c ^ 2)) /
        (‖x‖ ^ 3 * (‖x‖ ^ 2 - c ^ 2) * √(‖x‖ ^ 2 - c ^ 2)) := by
  rw [partialXY_def, partialY_congr_nhds (partialX_catenoidGraph_eventuallyEq hc hx), partialY_def,
    fderiv_catenoidCoord_single hc hx 0 1]
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, add_zero]

/-- Pure second partial `∂_{yy}` of `catenoidGraph c` on `catenoidExterior c`:
`c (x₀² (‖x‖² - c²) - x₁² ‖x‖²) / (‖x‖³ (‖x‖² - c²) √(‖x‖² - c²))`. -/
theorem partialYY_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialYY (catenoidGraph c) x =
      c * (x 0 ^ 2 * (‖x‖ ^ 2 - c ^ 2) - x 1 ^ 2 * ‖x‖ ^ 2) /
        (‖x‖ ^ 3 * (‖x‖ ^ 2 - c ^ 2) * √(‖x‖ ^ 2 - c ^ 2)) := by
  obtain ⟨hnorm, hsub, hsq_ne⟩ := exterior_pos hc hx; have hr2 := norm_sq_R2 x
  rw [partialYY_def, partialY_congr_nhds (partialY_catenoidGraph_eventuallyEq hc hx), partialY_def,
    fderiv_catenoidCoord_single hc hx 1 1]
  simp only [↓reduceIte]; field_simp [hnorm.ne', hsub.ne', hsq_ne]; grind

/-- Euclidean Laplacian: `u_{xx} + u_{yy} = -(c³ / (‖x‖ (‖x‖² - c²) √(‖x‖² - c²)))`. -/
theorem laplacian_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialXX (catenoidGraph c) x + partialYY (catenoidGraph c) x =
      -(c ^ 3 / (‖x‖ * (‖x‖ ^ 2 - c ^ 2) * √(‖x‖ ^ 2 - c ^ 2))) := by
  obtain ⟨hnorm, hsub, hsq_ne⟩ := exterior_pos hc hx; have hr2 := norm_sq_R2 x
  rw [partialXX_catenoidGraph hc hx, partialYY_catenoidGraph hc hx]
  field_simp [hnorm.ne', hsub.ne', hsq_ne]; grind

/-- Hessian determinant: `u_{xx} u_{yy} - u_{xy}² = -(c² / (‖x‖² - c²)²)`. -/
theorem hessianDet_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    partialXX (catenoidGraph c) x * partialYY (catenoidGraph c) x -
        partialXY (catenoidGraph c) x ^ 2 = -(c ^ 2 / (‖x‖ ^ 2 - c ^ 2) ^ 2) := by
  obtain ⟨hnorm, hsub, hsq_ne⟩ := exterior_pos hc hx
  have hs2 : √(‖x‖ ^ 2 - c ^ 2) ^ 2 = ‖x‖ ^ 2 - c ^ 2 := Real.sq_sqrt hsub.le
  have hr2 := norm_sq_R2 x
  rw [partialXX_catenoidGraph hc hx, partialYY_catenoidGraph hc hx, partialXY_catenoidGraph hc hx]
  field_simp [hnorm.ne', hsub.ne', hsq_ne]; grind

/-- Minimal surface graph PDE on `catenoidExterior c`: `minimalGraphOp (catenoidGraph c) x = 0`. -/
theorem minimalGraphOp_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    minimalGraphOp (catenoidGraph c) x = 0 := by
  obtain ⟨hnorm, hsub, hsq_ne⟩ := exterior_pos hc hx
  have hs2 : √(‖x‖ ^ 2 - c ^ 2) ^ 2 = ‖x‖ ^ 2 - c ^ 2 := Real.sq_sqrt hsub.le
  have hr2 := norm_sq_R2 x
  rw [minimalGraphOp_def, partialX_catenoidGraph hc hx, partialY_catenoidGraph hc hx,
    partialXX_catenoidGraph hc hx, partialXY_catenoidGraph hc hx, partialYY_catenoidGraph hc hx]
  field_simp [hnorm.ne', hsub.ne', hsq_ne]; grind

end SecondOrderCatenoid

/-- **Main theorem (upper catenoid minimal graph)**: for `0 < c`, `catenoidGraph c` is a minimal
graph on `catenoidExterior c`. -/
theorem isMinimalGraphOn_catenoid {c : ℝ} (hc : 0 < c) :
    IsMinimalGraphOn (catenoidGraph c) (catenoidExterior c) where
  isOpen_domain := isOpen_catenoidExterior c
  contDiffOn := contDiffOn_catenoidGraph hc
  minimal_pde := fun _ hx ↦ minimalGraphOp_catenoidGraph hc hx

/-- **Corollary (lower catenoid minimal graph)**: for `0 < c`, `x ↦ -catenoidGraph c x` is a
minimal graph on `catenoidExterior c`. -/
theorem isMinimalGraphOn_lowerCatenoid {c : ℝ} (hc : 0 < c) :
    IsMinimalGraphOn (fun x ↦ -catenoidGraph c x) (catenoidExterior c) :=
  (isMinimalGraphOn_catenoid hc).neg

section CurvaturesCatenoid

variable {c : ℝ} {x : ℝ²}

/-- `TauCeti.graphMeanCurvature` vanishes identically for `catenoidGraph c` on `E_c`. -/
theorem graphMeanCurvature_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    TauCeti.graphMeanCurvature (catenoidGraph c) x = 0 :=
  (isMinimalGraphOn_iff_graphMeanCurvature_eq_zero.mp (isMinimalGraphOn_catenoid hc)).2.2 x hx

/-- `ParametricSurface.meanCurvature` vanishes identically for the catenoid graph immersion. -/
theorem meanCurvature_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    ParametricSurface.meanCurvature (TauCeti.graphImmersion (catenoidGraph c)) x = 0 :=
  (isMinimalGraphOn_iff_meanCurvature_eq_zero.mp (isMinimalGraphOn_catenoid hc)).2.2 x hx

/-- The graph immersion of `catenoidGraph c` satisfies `TauCeti.IsMinimalAt` on `E_c`. -/
theorem isMinimalAt_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    TauCeti.IsMinimalAt (TauCeti.graphImmersion (catenoidGraph c)) x :=
  (isMinimalGraphOn_iff_isMinimalAt.mp (isMinimalGraphOn_catenoid hc)).2.2 x hx

/-- Classical Gaussian curvature via `TauCeti.graphGaussCurvature2D`: `K(x) = -(c² / ‖x‖⁴)`. -/
theorem graphGaussCurvature2D_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    TauCeti.graphGaussCurvature2D (catenoidGraph c) x = -(c ^ 2 / ‖x‖ ^ 4) := by
  obtain ⟨hnorm, hsub, _⟩ := exterior_pos hc hx
  rw [graphGaussCurvature2D_eq_partials (contDiffAt_catenoidGraph hc hx),
    hessianDet_catenoidGraph hc hx, graphGradSq_catenoidGraph hc hx]
  field_simp [hnorm.ne', hsub.ne']; ring

/-- Classical Gaussian curvature via `ParametricSurface.gaussCurvature`: `K(x) = -(c² / ‖x‖⁴)`. -/
theorem gaussCurvature_catenoidGraph (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    ParametricSurface.gaussCurvature (TauCeti.graphImmersion (catenoidGraph c)) x =
      -(c ^ 2 / ‖x‖ ^ 4) := by
  rw [gaussCurvature_graphImmersion (contDiffAt_catenoidGraph hc hx),
    graphGaussCurvature2D_catenoidGraph hc hx]

/-- The catenoid graph has strictly negative Gaussian curvature everywhere on `E_c`. -/
theorem gaussCurvature_catenoidGraph_neg (hc : 0 < c) (hx : x ∈ catenoidExterior c) :
    ParametricSurface.gaussCurvature (TauCeti.graphImmersion (catenoidGraph c)) x < 0 := by
  have hnorm : 0 < ‖x‖ := norm_pos_of_mem_catenoidExterior hc.le hx
  rw [gaussCurvature_catenoidGraph hc hx]; exact neg_lt_zero.mpr (by positivity)

end CurvaturesCatenoid

/-! ### Concrete separating and non-flatness witnesses -/

/-- Concrete positive and negative membership witnesses for `catenoidExterior 1`:
`2 • e₀ ∈ catenoidExterior 1`, while both `0` and the waist point `e₀` lie outside it. -/
theorem witness_catenoidExterior_mem_and_notMem :
    (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ catenoidExterior 1 ∧
      (0 : ℝ²) ∉ catenoidExterior 1 ∧
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉ catenoidExterior 1 := by
  refine ⟨by simpa only [mul_one] using two_mul_single_zero_mem_catenoidExterior zero_lt_one,
    zero_notMem_catenoidExterior zero_le_one, ?_⟩
  simpa only [one_smul] using waist_single_zero_notMem_catenoidExterior zero_le_one

/-- Concrete non-flatness and curvature witness for the unit catenoid `c = 1` at `x = 2 • e₀`:
lies in `catenoidExterior 1`, has positive height, squared gradient `1 / 3`, area element `2 / √3`,
Hessian `diag(-2 / (3 √3), 1 / (2 √3))`, nonzero `∂_{xx}`, vanishing minimal graph operator,
and Gaussian curvature `-1 / 16`. -/
theorem witness_catenoidGraph_curved :
    let x : ℝ² := (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    x ∈ catenoidExterior 1 ∧ 0 < catenoidGraph 1 x ∧
      graphGradSq (catenoidGraph 1) x = 1 / 3 ∧
      TauCeti.graphAreaElement (catenoidGraph 1) x = 2 / √3 ∧
      partialXX (catenoidGraph 1) x = -(2 / (3 * √3)) ∧ partialXY (catenoidGraph 1) x = 0 ∧
      partialYY (catenoidGraph 1) x = 1 / (2 * √3) ∧ partialXX (catenoidGraph 1) x ≠ 0 ∧
      minimalGraphOp (catenoidGraph 1) x = 0 ∧
      ParametricSurface.gaussCurvature (TauCeti.graphImmersion (catenoidGraph 1)) x =
        -(1 / 16) := by
  intro x
  have hx : x ∈ catenoidExterior 1 := by
    simpa only [mul_one] using two_mul_single_zero_mem_catenoidExterior zero_lt_one
  have hnorm : ‖x‖ = 2 := norm_smul_e0 (by norm_num)
  have hx0 : x 0 = 2 := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hsqrt : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h41 : (2 : ℝ) ^ 2 - 1 ^ 2 = 3 := by norm_num
  have hxx : partialXX (catenoidGraph 1) x = -(2 / (3 * √3)) := by
    rw [partialXX_catenoidGraph zero_lt_one hx, hnorm, hx0, hx1, h41]; field_simp [hsqrt]; ring
  refine ⟨hx, catenoidGraph_pos zero_lt_one hx, ?_, ?_, hxx, ?_, ?_, ?_,
    minimalGraphOp_catenoidGraph zero_lt_one hx, ?_⟩
  · rw [graphGradSq_catenoidGraph zero_lt_one hx, hnorm]; norm_num
  · rw [graphAreaElement_catenoidGraph zero_lt_one hx, hnorm, h41]
  · rw [partialXY_catenoidGraph zero_lt_one hx, hx1]; simp
  · rw [partialYY_catenoidGraph zero_lt_one hx, hnorm, hx0, hx1, h41]; field_simp [hsqrt]; ring
  · rw [hxx]; exact neg_ne_zero.mpr (by positivity)
  · rw [gaussCurvature_catenoidGraph zero_lt_one hx, hnorm]; norm_num

end MinimalSurface
