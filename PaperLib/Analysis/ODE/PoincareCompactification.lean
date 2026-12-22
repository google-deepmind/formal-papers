module

public import PaperLib.Geometry.Sphere.Slerp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincaré Compactification of Autonomous Differential Equations

Let `E` be a real inner product space. The **Poincaré hemisphere compactification** embeds `E` onto
the open upper hemisphere `{(z, y) ∈ E × ℝ | ‖z‖ ^ 2 + y ^ 2 = 1 ∧ 0 < y}` of the unit sphere in
`E × ℝ` via
$$x \mapsto (z(x), y(x)) = \left(\frac{x}{\sqrt{1 + \|x\|^2}}, \frac{1}{\sqrt{1 + \|x\|^2}}\right),
  \qquad \kappa(x) = \sqrt{1 + \|x\|^2},$$
sending spatial infinity `‖x‖ → +∞` to the equatorial sphere at infinity `{(z, 0) | ‖z‖ = 1}`.
For a vector field `v : E → E` admitting a continuous degree-`n` rescaled extension
`F : E × ℝ → E` satisfying `y(x) ^ n • v(x) = F(z(x), y(x))`, introducing the rescaled time
$$\tau(t) = \int_{t_0}^t \kappa(x(s))^{n - 1}\,ds$$
desingularizes the dynamics up to `y = 0` into the smooth tangential-radial system
$$\frac{dz}{d\tau} = F(z, y) - \langle z, F(z, y)\rangle z, \qquad
  \frac{dy}{d\tau} = -y \langle z, F(z, y)\rangle.$$

## Main declarations

* `ODE.poincareFactor`, `ODE.poincareDir`, `ODE.poincareRad`, `ODE.poincareInv`: the Poincaré
  scaling factor `√(1 + ‖x‖ ^ 2)`, directional coordinate `κ(x)⁻¹ • x`, radial coordinate
  `κ(x)⁻¹`, and open-ball inverse `(√(1 - ‖z‖ ^ 2))⁻¹ • z`, with hemisphere norm identities and
  asymptotic equivalences (`ODE.tendsto_poincareRad_zero_iff_tendsto_norm_atTop`,
  `ODE.tendsto_poincareDir_iff_of_tendsto_norm_atTop`).
* `ODE.sphereProject`: radial orthogonal projection `w - ⟪z, w⟫ • z` onto the tangent hyperplane
  `Metric.sphereTangentSpace z`, together with exact chain-rule derivatives
  `ODE.hasDerivAt_poincareRad` and `ODE.hasDerivAt_poincareDir`.
* `ODE.hasFDerivAt_homogeneous_self`, `ODE.fderiv_sphereProject_self_of_homogeneous`,
  `ODE.fderiv_sphereProject_mem_sphereTangentSpace`: Euler's homogeneous derivative identity and
  the invariant block decomposition of `D(z ↦ sphereProject z (F z))` at an equilibrium `z` on the
  unit sphere into the radial eigenspace `ℝ ∙ z` (eigenvalue `-2 * ⟪z, F z⟫`) and the tangent
  hyperplane `Metric.sphereTangentSpace z`.
* `ODE.poincareRescaledTime`, `ODE.tendsto_poincareRescaledTime_atTop_of_blowup`,
  `ODE.tendsto_poincareRescaledTime_atTop_of_growup`,
  `ODE.sphereProject_eq_zero_of_directional_blowup`,
  `ODE.sphereProject_eq_zero_of_directional_growup`: divergence of rescaled time `τ(t) → +∞` along
  any finite-time blow-up or infinite-time grow-up trajectory, and the Elias–Gingold theorem that
  every directional escape `‖x(t)‖ → +∞`, `‖x(t)‖⁻¹ • x(t) → z*` converges to an equilibrium
  `sphereProject z* (F(z*, 0)) = 0` on the sphere at infinity.
* `ODE.poincareInv_riccati_witness`, `ODE.not_directional_planar_spiral_witness`: concrete
  directional Riccati blow-up and non-directional planar spiral benchmarks.

## References

* Emil Graf, Ioannis G. Kevrekidis, Alex Townsend, *Blow-up Parameter Landscapes for Polynomial
  Dynamical Systems*, arXiv:2607.14269 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric MeasureTheory Set
open scoped RealInnerProductSpace Topology intervalIntegral ContDiff

namespace ODE

section Chart

section NormedFactor

variable {E : Type*} [NormedAddCommGroup E]

/-- The Poincaré scaling factor `κ(x) = √(1 + ‖x‖ ^ 2)` on a real normed group `E`. -/
noncomputable def poincareFactor (x : E) : ℝ :=
  √(1 + ‖x‖ ^ 2)

theorem poincareFactor_def : poincareFactor (E := E) = fun x ↦ √(1 + ‖x‖ ^ 2) := (rfl)

theorem poincareFactor_apply (x : E) : poincareFactor x = √(1 + ‖x‖ ^ 2) := (rfl)

@[simp]
theorem poincareFactor_zero : poincareFactor (0 : E) = 1 := by
  simp [poincareFactor]

@[simp]
theorem poincareFactor_neg (x : E) : poincareFactor (-x) = poincareFactor x := by
  simp [poincareFactor]

theorem one_le_poincareFactor (x : E) : 1 ≤ poincareFactor x := by
  rw [poincareFactor_apply]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

theorem poincareFactor_pos (x : E) : 0 < poincareFactor x :=
  lt_of_lt_of_le zero_lt_one (one_le_poincareFactor x)

theorem poincareFactor_ne_zero (x : E) : poincareFactor x ≠ 0 :=
  (poincareFactor_pos x).ne'

@[simp]
theorem sq_poincareFactor (x : E) : poincareFactor x ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [poincareFactor_apply, Real.sq_sqrt (by positivity)]

theorem norm_lt_poincareFactor (x : E) : ‖x‖ < poincareFactor x := by
  rw [poincareFactor_apply]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The radial coordinate `y(x) = κ(x)⁻¹ = 1 / √(1 + ‖x‖ ^ 2)` of the Poincaré compactification. -/
noncomputable def poincareRad (x : E) : ℝ :=
  (poincareFactor x)⁻¹

theorem poincareRad_def : poincareRad (E := E) = fun x ↦ (poincareFactor x)⁻¹ := (rfl)

theorem poincareRad_apply (x : E) : poincareRad x = (poincareFactor x)⁻¹ := (rfl)

@[simp]
theorem poincareRad_zero : poincareRad (0 : E) = 1 := by
  simp [poincareRad]

@[simp]
theorem poincareRad_neg (x : E) : poincareRad (-x) = poincareRad x := by
  simp [poincareRad]

theorem poincareRad_pos (x : E) : 0 < poincareRad x :=
  inv_pos.mpr (poincareFactor_pos x)

theorem poincareRad_ne_zero (x : E) : poincareRad x ≠ 0 :=
  (poincareRad_pos x).ne'

theorem poincareRad_le_one (x : E) : poincareRad x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_poincareFactor x)

/-- Spatial escape `‖x t‖ → +∞` is equivalent to `poincareRad (x t) → 0`. -/
theorem tendsto_poincareRad_zero_iff_tendsto_norm_atTop {α : Type*} {l : Filter α} {x : α → E} :
    Tendsto (fun t ↦ poincareRad (x t)) l (𝓝 0) ↔ Tendsto (fun t ↦ ‖x t‖) l atTop := by
  constructor
  · intro hrad
    rw [Filter.tendsto_atTop]
    intro B
    have hpos : 0 < (1 + max B 0)⁻¹ := by positivity
    filter_upwards [hrad.eventually (gt_mem_nhds hpos)] with t ht
    have hlt : poincareRad (x t) < (1 + max B 0)⁻¹ := ht
    rw [poincareRad_apply, inv_lt_inv₀ (poincareFactor_pos (x t)) (by positivity)] at hlt
    have hsq : (1 + max B 0) ^ 2 < 1 + ‖x t‖ ^ 2 := by
      have h1 : 0 ≤ 1 + max B 0 := by positivity
      have h2 : (1 + max B 0) ^ 2 < poincareFactor (x t) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg h1, abs_of_pos (poincareFactor_pos _)])
      rwa [sq_poincareFactor] at h2
    have hB : max B 0 ≤ ‖x t‖ := by nlinarith [le_max_right B 0, norm_nonneg (x t)]
    exact (le_max_left B 0).trans hB
  · intro hnorm
    have hsq : Tendsto (fun t ↦ 1 + ‖x t‖ ^ 2) l atTop :=
      tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm)
    have hfac : Tendsto (fun t ↦ poincareFactor (x t)) l atTop := by
      have hcomp := Real.tendsto_sqrt_atTop.comp hsq
      refine hcomp.congr fun t ↦ ?_
      simp [poincareFactor]
    exact tendsto_inv_atTop_zero.comp hfac

end NormedFactor

section NormedSpaceChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional coordinate `z(x) = κ(x)⁻¹ • x` of the Poincaré compactification. -/
noncomputable def poincareDir (x : E) : E :=
  (poincareFactor x)⁻¹ • x

theorem poincareDir_def : poincareDir (E := E) = fun x ↦ (poincareFactor x)⁻¹ • x := (rfl)

theorem poincareDir_apply (x : E) : poincareDir x = (poincareFactor x)⁻¹ • x := (rfl)

@[simp]
theorem poincareDir_zero : poincareDir (0 : E) = 0 := by
  simp [poincareDir]

@[simp]
theorem poincareDir_neg (x : E) : poincareDir (-x) = -poincareDir x := by
  simp [poincareDir]

theorem poincareDir_eq_poincareRad_smul (x : E) : poincareDir x = poincareRad x • x := (rfl)

theorem inv_poincareRad_smul_poincareDir (x : E) : (poincareRad x)⁻¹ • poincareDir x = x := by
  rw [poincareDir_eq_poincareRad_smul, inv_smul_smul₀ (poincareRad_ne_zero x)]

theorem norm_poincareDir (x : E) : ‖poincareDir x‖ = poincareRad x * ‖x‖ := by
  rw [poincareDir_eq_poincareRad_smul, norm_smul, Real.norm_of_nonneg (poincareRad_pos x).le]

/-- Every point `(poincareDir x, poincareRad x)` lies on the unit sphere `‖z‖ ^ 2 + y ^ 2 = 1`. -/
@[simp]
theorem norm_poincareDir_sq_add_poincareRad_sq (x : E) :
    ‖poincareDir x‖ ^ 2 + poincareRad x ^ 2 = 1 := by
  rw [norm_poincareDir, mul_pow, poincareRad_apply, inv_pow]
  have hne : poincareFactor x ^ 2 ≠ 0 := pow_ne_zero 2 (poincareFactor_ne_zero x)
  have hsq : poincareFactor x ^ 2 = 1 + ‖x‖ ^ 2 := sq_poincareFactor x
  calc
    (poincareFactor x ^ 2)⁻¹ * ‖x‖ ^ 2 + (poincareFactor x ^ 2)⁻¹
        = (poincareFactor x ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) := by ring
    _ = (poincareFactor x ^ 2)⁻¹ * poincareFactor x ^ 2 := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ hne

theorem norm_poincareDir_lt_one (x : E) : ‖poincareDir x‖ < 1 := by
  have h1 : ‖poincareDir x‖ ^ 2 < 1 := by
    have hpos : 0 < poincareRad x ^ 2 := sq_pos_of_pos (poincareRad_pos x)
    linarith [norm_poincareDir_sq_add_poincareRad_sq x]
  nlinarith [norm_nonneg (poincareDir x)]

/-- Inverse Poincaré map from the open unit ball `{z : E | ‖z‖ < 1}` back to `E`, given by
`z ↦ (√(1 - ‖z‖ ^ 2))⁻¹ • z`. -/
noncomputable def poincareInv (z : E) : E :=
  (√(1 - ‖z‖ ^ 2))⁻¹ • z

theorem poincareInv_def : poincareInv (E := E) = fun z ↦ (√(1 - ‖z‖ ^ 2))⁻¹ • z := (rfl)

theorem poincareInv_apply (z : E) : poincareInv z = (√(1 - ‖z‖ ^ 2))⁻¹ • z := (rfl)

@[simp]
theorem poincareInv_zero : poincareInv (0 : E) = 0 := by
  simp [poincareInv]

/-- Left inverse identity `poincareInv (poincareDir x) = x` for all `x : E`. -/
@[simp]
theorem poincareInv_poincareDir (x : E) : poincareInv (poincareDir x) = x := by
  have hrad : 1 - ‖poincareDir x‖ ^ 2 = poincareRad x ^ 2 := by
    linarith [norm_poincareDir_sq_add_poincareRad_sq x]
  rw [poincareInv_apply, hrad, Real.sqrt_sq (poincareRad_pos x).le]
  exact inv_poincareRad_smul_poincareDir x

/-- Evaluation of `poincareFactor (poincareInv z)` for `‖z‖ < 1`. -/
theorem poincareFactor_poincareInv {z : E} (hz : ‖z‖ < 1) :
    poincareFactor (poincareInv z) = (√(1 - ‖z‖ ^ 2))⁻¹ := by
  have hsub : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsqrt : 0 < √(1 - ‖z‖ ^ 2) := Real.sqrt_pos.mpr hsub
  have hn : ‖(√(1 - ‖z‖ ^ 2))⁻¹‖ = (√(1 - ‖z‖ ^ 2))⁻¹ :=
    Real.norm_of_nonneg (inv_nonneg.mpr hsqrt.le)
  rw [poincareFactor_apply, poincareInv_apply, norm_smul, hn, mul_pow, inv_pow,
    Real.sq_sqrt hsub.le]
  have hsum : 1 + (1 - ‖z‖ ^ 2)⁻¹ * ‖z‖ ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ := by
    field_simp [hsub.ne']
    ring
  rw [hsum, Real.sqrt_inv]

/-- Right inverse identity `poincareDir (poincareInv z) = z` on the open unit ball `‖z‖ < 1`. -/
theorem poincareDir_poincareInv {z : E} (hz : ‖z‖ < 1) :
    poincareDir (poincareInv z) = z := by
  have hsub : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hsqrt : √(1 - ‖z‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  rw [poincareDir_apply, poincareFactor_poincareInv hz, inv_inv, poincareInv_apply,
    smul_inv_smul₀ hsqrt]

/-- Evaluation of `poincareRad (poincareInv z)` on the open unit ball `‖z‖ < 1`. -/
theorem poincareRad_poincareInv {z : E} (hz : ‖z‖ < 1) :
    poincareRad (poincareInv z) = √(1 - ‖z‖ ^ 2) := by
  rw [poincareRad_apply, poincareFactor_poincareInv hz, inv_inv]

/-- Along any escaping family `‖x t‖ → +∞`, convergence of the Poincaré direction
`poincareDir (x t)` is equivalent to convergence of the unit direction `‖x t‖⁻¹ • x t`. -/
theorem tendsto_poincareDir_iff_of_tendsto_norm_atTop {α : Type*} {l : Filter α} {x : α → E}
    (hnorm : Tendsto (fun t ↦ ‖x t‖) l atTop) {zStar : E} :
    Tendsto (fun t ↦ poincareDir (x t)) l (𝓝 zStar) ↔
      Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) l (𝓝 zStar) := by
  have hrad : Tendsto (fun t ↦ poincareRad (x t)) l (𝓝 0) :=
    tendsto_poincareRad_zero_iff_tendsto_norm_atTop.mpr hnorm
  have hratio : Tendsto (fun t ↦ ‖poincareDir (x t)‖) l (𝓝 1) := by
    have hsq : Tendsto (fun t ↦ 1 - poincareRad (x t) ^ 2) l (𝓝 (1 - 0 ^ 2)) :=
      tendsto_const_nhds.sub (hrad.pow 2)
    have hsqrt : Tendsto (fun t ↦ √(1 - poincareRad (x t) ^ 2)) l (𝓝 (√1)) :=
      (Real.continuous_sqrt.tendsto 1).comp (by simpa using hsq)
    simpa only [Real.sqrt_one] using hsqrt.congr fun t ↦ by
      have h1 : 1 - poincareRad (x t) ^ 2 = ‖poincareDir (x t)‖ ^ 2 := by
        linarith [norm_poincareDir_sq_add_poincareRad_sq (x t)]
      rw [h1, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · intro hdir
    have hinv : Tendsto (fun t ↦ ‖poincareDir (x t)‖⁻¹) l (𝓝 1⁻¹) := hratio.inv₀ one_ne_zero
    have hsmul :
        Tendsto (fun t ↦ ‖poincareDir (x t)‖⁻¹ • poincareDir (x t)) l (𝓝 ((1 : ℝ)⁻¹ • zStar)) :=
      hinv.smul hdir
    rw [inv_one, one_smul] at hsmul
    refine hsmul.congr' ?_
    filter_upwards [hnorm.eventually (eventually_gt_atTop 0)] with t _
    rw [norm_poincareDir, poincareDir_eq_poincareRad_smul, mul_inv, mul_smul, smul_comm,
      inv_smul_smul₀ (poincareRad_ne_zero (x t))]
  · intro hunit
    have hsmul : Tendsto (fun t ↦ ‖poincareDir (x t)‖ • (‖x t‖⁻¹ • x t)) l (𝓝 ((1 : ℝ) • zStar)) :=
      hratio.smul hunit
    rw [one_smul] at hsmul
    refine hsmul.congr' ?_
    filter_upwards [hnorm.eventually (eventually_gt_atTop 0)] with t ht
    rw [norm_poincareDir, mul_smul, smul_inv_smul₀ ht.ne', ← poincareDir_eq_poincareRad_smul]

end NormedSpaceChart

section SmoothChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smoothness of `ODE.poincareFactor` on any real inner product space. -/
theorem contDiff_poincareFactor {k : ℕ∞ω} : ContDiff ℝ k (poincareFactor (E := E)) := by
  have h1 : ContDiff ℝ k (fun x : E ↦ 1 + ‖x‖ ^ 2) := contDiff_const.add (contDiff_norm_sq ℝ)
  exact h1.sqrt fun x ↦ by positivity

/-- Fréchet derivative of `ODE.poincareFactor`: `Dκ(x)(v) = κ(x)⁻¹ * ⟪x, v⟫`. -/
theorem hasFDerivAt_poincareFactor (x : E) :
    HasFDerivAt poincareFactor ((poincareFactor x)⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun u : E ↦ 1 + ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h0 := (hasFDerivAt_const (1 : ℝ) x).add (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    refine h0.congr_fderiv ?_
    ext v
    simp [two_smul]
  have hsqrt := hsq.sqrt (by positivity)
  have hfn : (fun u : E ↦ √(1 + ‖u‖ ^ 2)) = poincareFactor := by
    ext u; rfl
  rw [hfn] at hsqrt
  convert hsqrt using 1
  ext v
  simp only [poincareFactor_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hne : √(1 + ‖x‖ ^ 2) ≠ 0 := (poincareFactor_pos x).ne'
  field_simp [hne]

theorem contDiff_poincareRad {k : ℕ∞ω} : ContDiff ℝ k (poincareRad (E := E)) :=
  contDiff_poincareFactor.inv fun x ↦ poincareFactor_ne_zero x

theorem contDiff_poincareDir {k : ℕ∞ω} : ContDiff ℝ k (poincareDir (E := E)) :=
  contDiff_poincareRad.smul contDiff_id

end SmoothChart

end Chart

/-! ### Sphere Projection, Chain-Rule Dynamics, and Euler Block Decomposition -/

section DynamicsAndLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial orthogonal projection `w - ⟪z, w⟫ • z`, restricting on `‖z‖ = 1` to the orthogonal
projection onto `Metric.sphereTangentSpace z`. -/
noncomputable def sphereProject (z w : E) : E :=
  w - ⟪z, w⟫ • z

theorem sphereProject_def : sphereProject (E := E) = fun z w ↦ w - ⟪z, w⟫ • z := (rfl)

theorem sphereProject_apply (z w : E) : sphereProject z w = w - ⟪z, w⟫ • z := (rfl)

@[simp]
theorem sphereProject_zero_right (z : E) : sphereProject z 0 = 0 := by
  simp [sphereProject]

@[simp]
theorem sphereProject_zero_left (w : E) : sphereProject 0 w = w := by
  simp [sphereProject]

theorem sphereProject_add_right (z w₁ w₂ : E) :
    sphereProject z (w₁ + w₂) = sphereProject z w₁ + sphereProject z w₂ := by
  simp only [sphereProject_apply, inner_add_right, add_smul]
  abel

theorem sphereProject_smul_right (z : E) (c : ℝ) (w : E) :
    sphereProject z (c • w) = c • sphereProject z w := by
  simp only [sphereProject_apply, inner_smul_right, smul_sub, mul_smul]

theorem inner_sphereProject_self {z : E} (hz : ‖z‖ = 1) (w : E) :
    ⟪z, sphereProject z w⟫ = 0 := by
  rw [sphereProject_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hz]
  ring

theorem sphereProject_mem_sphereTangentSpace (z : sphere (0 : E) 1) (w : E) :
    sphereProject (z : E) w ∈ sphereTangentSpace z := by
  rw [mem_sphereTangentSpace]
  exact inner_sphereProject_self (mem_sphere_zero_iff_norm.mp z.property) w

theorem sphereProject_eq_zero_iff {z w : E} :
    sphereProject z w = 0 ↔ w = ⟪z, w⟫ • z := by
  rw [sphereProject_apply, sub_eq_zero]

/-- Chain-rule derivative of the radial coordinate `y(x(t)) = poincareRad (x t)`. -/
theorem hasDerivAt_poincareRad {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ poincareRad (x s)) (-(poincareRad (x t)) ^ 3 * ⟪x t, v⟫) t := by
  have hfac : HasDerivAt (fun s ↦ poincareFactor (x s)) (poincareRad (x t) * ⟪x t, v⟫) t := by
    simpa only [poincareRad_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      Function.comp_def] using (hasFDerivAt_poincareFactor (x t)).comp_hasDerivAt t hx
  have hinv := hfac.inv (poincareFactor_ne_zero (x t))
  have hfn : (fun s ↦ poincareFactor (x s))⁻¹ = fun s ↦ poincareRad (x s) := by
    ext s; rfl
  rw [hfn] at hinv
  convert hinv using 1
  simp only [poincareRad_apply]
  have hne : poincareFactor (x t) ≠ 0 := poincareFactor_ne_zero (x t)
  field_simp [hne]

theorem hasDerivWithinAt_poincareRad {x : ℝ → E} {v : E} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun u ↦ poincareRad (x u)) (-(poincareRad (x t)) ^ 3 * ⟪x t, v⟫) s t := by
  have hfac :
      HasDerivWithinAt (fun u ↦ poincareFactor (x u)) (poincareRad (x t) * ⟪x t, v⟫) s t := by
    simpa only [poincareRad_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      Function.comp_def] using (hasFDerivAt_poincareFactor (x t)).comp_hasDerivWithinAt t hx
  have hinv := hfac.inv (poincareFactor_ne_zero (x t))
  have hfn : (fun u ↦ poincareFactor (x u))⁻¹ = fun u ↦ poincareRad (x u) := by
    ext u; rfl
  rw [hfn] at hinv
  convert hinv using 1
  simp only [poincareRad_apply]
  have hne : poincareFactor (x t) ≠ 0 := poincareFactor_ne_zero (x t)
  field_simp [hne]

/-- Chain-rule derivative of the directional coordinate `z(x(t)) = poincareDir (x t)`. -/
theorem hasDerivAt_poincareDir {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ poincareDir (x s))
      (poincareRad (x t) • sphereProject (poincareDir (x t)) v) t := by
  have hsmul := (hasDerivAt_poincareRad hx).smul hx
  have hfn : ((fun s ↦ poincareRad (x s)) • x) = fun s ↦ poincareDir (x s) := by
    ext s; rfl
  rw [hfn] at hsmul
  refine hsmul.congr_deriv ?_
  rw [sphereProject_apply, poincareDir_eq_poincareRad_smul, inner_smul_left, RCLike.conj_to_real,
    smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

theorem hasDerivWithinAt_poincareDir {x : ℝ → E} {v : E} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) :
    HasDerivWithinAt (fun u ↦ poincareDir (x u))
      (poincareRad (x t) • sphereProject (poincareDir (x t)) v) s t := by
  have hsmul := (hasDerivWithinAt_poincareRad hx).smul hx
  have hfn : ((fun u ↦ poincareRad (x u)) • x) = fun u ↦ poincareDir (x u) := by
    ext u; rfl
  rw [hfn] at hsmul
  refine hsmul.congr_deriv ?_
  rw [sphereProject_apply, poincareDir_eq_poincareRad_smul, inner_smul_left, RCLike.conj_to_real,
    smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- **Euler's homogeneous function identity**: if `F : E → E` is positively homogeneous of degree
`n` along `z` and has Fréchet derivative `F'` at `z`, then `F' z = n • F z`. -/
theorem hasFDerivAt_homogeneous_self {F : E → E} {F' : E →L[ℝ] E} {z : E} {n : ℕ}
    (hF' : HasFDerivAt F F' z) (hhom : ∀ c : ℝ, 0 < c → F (c • z) = c ^ n • F z) :
    F' z = (n : ℝ) • F z := by
  have h1 : HasDerivAt (fun c : ℝ ↦ F (c • z)) (F' z) 1 := by
    have hlin : HasDerivAt (fun c : ℝ ↦ c • z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have hF1 : HasFDerivAt F F' ((1 : ℝ) • z) := by simpa only [one_smul] using hF'
    simpa only [Function.comp_def] using hF1.comp_hasDerivAt 1 hlin
  have h2 : HasDerivAt (fun c : ℝ ↦ c ^ n • F z) ((n : ℝ) • F z) 1 := by
    simpa using ((hasDerivAt_pow n (1 : ℝ)).smul_const (F z))
  have heq : (fun c : ℝ ↦ F (c • z)) =ᶠ[𝓝 1] fun c : ℝ ↦ c ^ n • F z := by
    filter_upwards [lt_mem_nhds zero_lt_one] with c hc using hhom c hc
  exact h1.unique (h2.congr_of_eventuallyEq heq)

private lemma hasFDerivAt_inner_pair {F : E → E} {F' : E →L[ℝ] E} {z : E}
    (hF' : HasFDerivAt F F' z) :
    HasFDerivAt (fun u ↦ ⟪u, F u⟫) ((innerSL ℝ (F z)).comp (ContinuousLinearMap.id ℝ E) +
      (innerSL ℝ z).comp F') z := by
  refine ((hasFDerivAt_id z).inner ℝ hF').congr_fderiv ?_
  ext v
  simp [fderivInnerCLM_apply, real_inner_comm]
  ring

/-- Explicit Fréchet derivative of the sphere-projected field `u ↦ sphereProject u (F u)`. -/
theorem hasFDerivAt_sphereProject_comp {F : E → E} {F' : E →L[ℝ] E} {z : E}
    (hF' : HasFDerivAt F F' z) :
    HasFDerivAt (fun u ↦ sphereProject u (F u))
      (F' - ((innerSL ℝ (F z)).comp (ContinuousLinearMap.id ℝ E) +
        (innerSL ℝ z).comp F').smulRight z - ⟪z, F z⟫ • ContinuousLinearMap.id ℝ E) z := by
  have hsmul := (hasFDerivAt_inner_pair hF').smul (hasFDerivAt_id z)
  have hsub := hF'.sub hsmul
  have hfn : (F - (fun u ↦ ⟪u, F u⟫) • id) = fun u ↦ sphereProject u (F u) := by
    ext u; simp [sphereProject_apply]
  rw [hfn] at hsub
  convert hsub using 1
  ext v
  simp [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

/-- **Radial eigenvalue of the ambient Jacobian at an equilibrium at infinity**: if `‖z‖ = 1`,
`sphereProject z (F z) = 0`, and `F` is positively homogeneous of degree `n`, then `z` is an
eigenvector of `fderiv ℝ (fun u ↦ sphereProject u (F u)) z` with eigenvalue `-2 * ⟪z, F z⟫`. -/
theorem fderiv_sphereProject_self_of_homogeneous {F : E → E} {F' : E →L[ℝ] E} {z : E} {n : ℕ}
    (hz : ‖z‖ = 1) (heq : sphereProject z (F z) = 0) (hF' : HasFDerivAt F F' z)
    (hhom : ∀ c : ℝ, 0 < c → F (c • z) = c ^ n • F z) :
    fderiv ℝ (fun u ↦ sphereProject u (F u)) z z = (-2 * ⟪z, F z⟫) • z := by
  rw [(hasFDerivAt_sphereProject_comp hF').fderiv]
  have heuler : F' z = (n : ℝ) • F z := hasFDerivAt_homogeneous_self hF' hhom
  have hFz : F z = ⟪z, F z⟫ • z := sphereProject_eq_zero_iff.mp heq
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, heuler]
  rw [hFz]
  simp only [inner_smul_right, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hz,
    one_pow, mul_one, smul_smul]
  match_scalars
  ring

/-- **Tangent-hyperplane invariance of the ambient Jacobian**: at any unit equilibrium
`z : Metric.sphere (0 : E) 1` with `sphereProject z (F z) = 0`, the ambient Fréchet derivative of
`u ↦ sphereProject u (F u)` maps `Metric.sphereTangentSpace z` into itself. -/
theorem fderiv_sphereProject_mem_sphereTangentSpace {F : E → E} {F' : E →L[ℝ] E}
    (z : sphere (0 : E) 1) (heq : sphereProject (z : E) (F z) = 0) (hF' : HasFDerivAt F F' z)
    {w : E} (hw : w ∈ sphereTangentSpace z) :
    fderiv ℝ (fun u ↦ sphereProject u (F u)) z w ∈ sphereTangentSpace z := by
  have hz : ‖(z : E)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hFz : F z = ⟪(z : E), F z⟫ • (z : E) := sphereProject_eq_zero_iff.mp heq
  have hzw : ⟪(z : E), w⟫ = 0 := mem_sphereTangentSpace.mp hw
  rw [mem_sphereTangentSpace, (hasFDerivAt_sphereProject_comp hF').fderiv]
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply]
  rw [hFz]
  simp only [inner_sub_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hz, one_pow, mul_one, hzw, mul_zero, zero_add]
  ring

end DynamicsAndLinearization

/-! ### Rescaled Time and the Elias–Gingold Directional Equilibrium Theorem -/

section RescaledTimeDef

variable {E : Type*} [NormedAddCommGroup E]

/-- Rescaled Poincaré time `τ(t) = ∫ s in t₀..t, poincareFactor (x s) ^ ((n : ℤ) - 1)`, defined
for all `n : ℕ` without natural-number subtraction truncation. -/
noncomputable def poincareRescaledTime (n : ℕ) (x : ℝ → E) (t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, poincareFactor (x s) ^ ((n : ℤ) - 1)

theorem poincareRescaledTime_def (n : ℕ) (x : ℝ → E) (t₀ t : ℝ) :
    poincareRescaledTime n x t₀ t = ∫ s in t₀..t, poincareFactor (x s) ^ ((n : ℤ) - 1) := (rfl)

@[simp]
theorem poincareRescaledTime_same (n : ℕ) (x : ℝ → E) (t₀ : ℝ) :
    poincareRescaledTime n x t₀ t₀ = 0 := by
  simp [poincareRescaledTime]

theorem poincareRescaledTime_of_one_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ → E) (t₀ t : ℝ) :
    poincareRescaledTime n x t₀ t = ∫ s in t₀..t, poincareFactor (x s) ^ (n - 1) := by
  simp only [poincareRescaledTime_def]
  congr 1 with s
  have hz : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hz, zpow_natCast]

end RescaledTimeDef

section RescaledTimeAndBlowup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma log_poincareRad_bound_of_rescaled {n : ℕ} {v : E → E} {F : E × ℝ → E}
    {M : ℝ}
    (hscale : ∀ x : E, poincareRad x ^ n • v x = F (poincareDir x, poincareRad x))
    (hbound : ∀ z : E, ∀ y : ℝ, ‖z‖ ≤ 1 → 0 ≤ y → y ≤ 1 → |⟪z, F (z, y)⟫| ≤ M)
    {x : ℝ → E} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hderiv : ∀ s ∈ Icc t₀ t, HasDerivWithinAt x (v (x s)) (Icc t₀ t) s) :
    Real.log (poincareRad (x t₀)) - Real.log (poincareRad (x t)) ≤
      M * poincareRescaledTime n x t₀ t := by
  have hx_cont : ContinuousOn x (Icc t₀ t) := fun s hs ↦ (hderiv s hs).continuousWithinAt
  let φ : ℝ → ℝ := fun s ↦ -Real.log (poincareRad (x s))
  let ψ : ℝ → ℝ := fun s ↦ M * poincareFactor (x s) ^ ((n : ℤ) - 1)
  have hψ_cont : ContinuousOn ψ (Icc t₀ t) := by
    refine continuousOn_const.mul ?_
    have hfac_cont : ContinuousOn (fun s ↦ poincareFactor (x s)) (Icc t₀ t) :=
      (contDiff_poincareFactor (k := 0)).continuous.comp_continuousOn hx_cont
    exact hfac_cont.zpow₀ _ fun s _ ↦ Or.inl (poincareFactor_ne_zero (x s))
  have hψ_int : IntervalIntegrable ψ volume t₀ t := hψ_cont.intervalIntegrable_of_Icc ht
  have hint_cont : ContinuousOn (fun u ↦ ∫ s in t₀..u, ψ s) (Icc t₀ t) := by
    simpa only [uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hψ_int left_mem_uIcc
  have hφ_deriv : ∀ s ∈ Icc t₀ t,
      HasDerivWithinAt φ (poincareFactor (x s) ^ ((n : ℤ) - 1) *
        ⟪poincareDir (x s), F (poincareDir (x s), poincareRad (x s))⟫) (Icc t₀ t) s := by
    intro s hs
    have hrad := hasDerivWithinAt_poincareRad (hderiv s hs)
    have hlog := (hrad.log (poincareRad_ne_zero (x s))).neg
    convert hlog using 1
    have hF := congr_arg (fun w ↦ ⟪poincareDir (x s), w⟫) (hscale (x s))
    simp only [inner_smul_right] at hF
    have hne : poincareFactor (x s) ≠ 0 := poincareFactor_ne_zero (x s)
    have hy : poincareRad (x s) = (poincareFactor (x s))⁻¹ := poincareRad_apply (x s)
    have hdir : ⟪poincareDir (x s), v (x s)⟫ =
        poincareRad (x s) * ⟪x s, v (x s)⟫ := by
      rw [poincareDir_eq_poincareRad_smul, inner_smul_left, RCLike.conj_to_real]
    have hpow : poincareFactor (x s) ^ n * (poincareFactor (x s))⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
    rw [← hF, hdir, hy, zpow_sub₀ hne, zpow_natCast, zpow_one]
    calc
      poincareFactor (x s) ^ n / poincareFactor (x s) *
          ((poincareFactor (x s))⁻¹ ^ n * ((poincareFactor (x s))⁻¹ * ⟪x s, v (x s)⟫))
          = (poincareFactor (x s) ^ n * (poincareFactor (x s))⁻¹ ^ n) *
              ((poincareFactor (x s))⁻¹ ^ 2 * ⟪x s, v (x s)⟫) := by ring
      _ = (poincareFactor (x s))⁻¹ ^ 2 * ⟪x s, v (x s)⟫ := by rw [hpow, one_mul]
      _ = -(-((poincareFactor (x s))⁻¹) ^ 3 * ⟪x s, v (x s)⟫ / (poincareFactor (x s))⁻¹) := by
            field_simp [hne]
  have hφ_cont : ContinuousOn φ (Icc t₀ t) := fun s hs ↦ (hφ_deriv s hs).continuousWithinAt
  let G : ℝ → ℝ := fun u ↦ (∫ s in t₀..u, ψ s) - φ u
  have hG_mono : MonotoneOn G (Icc t₀ t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t) (hint_cont.sub hφ_cont)
    · intro s hs
      have hsIoo : s ∈ Ioo t₀ t := by simpa only [interior_Icc] using hs
      have h1 : HasDerivAt (fun u ↦ ∫ r in t₀..u, ψ r) (ψ s) s := by
        apply intervalIntegral.integral_hasDerivAt_right
        · exact hψ_int.mono_set (uIcc_subset_uIcc_left (by
            simpa only [uIcc_of_le ht] using Ioo_subset_Icc_self hsIoo))
        · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hψ_cont.mono Ioo_subset_Icc_self) s hsIoo
        · exact (hψ_cont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hsIoo)
      have h2 : HasDerivWithinAt φ _ (interior (Icc t₀ t)) s :=
        (hφ_deriv s (Ioo_subset_Icc_self hsIoo)).mono interior_subset
      exact h1.hasDerivWithinAt.sub h2
    · intro s _
      have hb := le_of_abs_le (hbound (poincareDir (x s)) (poincareRad (x s))
        (norm_poincareDir_lt_one (x s)).le (poincareRad_pos (x s)).le (poincareRad_le_one (x s)))
      have hpos : 0 ≤ poincareFactor (x s) ^ ((n : ℤ) - 1) :=
        zpow_nonneg (poincareFactor_pos (x s)).le _
      dsimp only [ψ]
      nlinarith
  have hle := hG_mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hle' : -φ t₀ ≤ M * poincareRescaledTime n x t₀ t - φ t := by
    simpa only [G, ψ, intervalIntegral.integral_same, mul_zero, zero_sub,
      intervalIntegral.integral_const_mul, poincareRescaledTime_def] using hle
  dsimp only [φ] at hle'
  linarith

/-- **Divergence of rescaled time at a finite-time blow-up**: if `y(x) ^ n • v(x) = F(z(x), y(x))`
with `F` bounded on the closed unit cylinder `‖z‖ ≤ 1, 0 ≤ y ≤ 1`, then along any trajectory `x` on
`[t₀, b)` with `‖x(t)‖ → +∞` as `t ↑ b`, the rescaled time `poincareRescaledTime n x t₀ t` tends to
`+∞`. -/
theorem tendsto_poincareRescaledTime_atTop_of_blowup {n : ℕ} {v : E → E} {F : E × ℝ → E}
    (hscale : ∀ x : E, poincareRad x ^ n • v x = F (poincareDir x, poincareRad x))
    (hbdd : ∃ M : ℝ, ∀ z : E, ∀ y : ℝ, ‖z‖ ≤ 1 → 0 ≤ y → y ≤ 1 → |⟪z, F (z, y)⟫| ≤ M)
    {x : ℝ → E} {t₀ b : ℝ} (ht₀b : t₀ < b)
    (hderiv : ∀ t ∈ Ico t₀ b, HasDerivWithinAt x (v (x t)) (Ico t₀ b) t)
    (hblow : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] b) atTop) :
    Tendsto (poincareRescaledTime n x t₀) (𝓝[<] b) atTop := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hMbdd : ∀ z : E, ∀ y : ℝ, ‖z‖ ≤ 1 → 0 ≤ y → y ≤ 1 → |⟪z, F (z, y)⟫| ≤ M :=
    fun z y hz hy0 hy1 ↦ (hM₀ z y hz hy0 hy1).trans (le_max_left M₀ 1)
  have hrad : Tendsto (fun t ↦ poincareRad (x t)) (𝓝[<] b) (𝓝 0) :=
    tendsto_poincareRad_zero_iff_tendsto_norm_atTop.mpr hblow
  have hrad_pos : ∀ᶠ t in 𝓝[<] b, poincareRad (x t) ∈ Ioi (0 : ℝ) :=
    Eventually.of_forall fun t ↦ poincareRad_pos (x t)
  have hlog : Tendsto (fun t ↦ -Real.log (poincareRad (x t))) (𝓝[<] b) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hrad, hrad_pos⟩))
  rw [Filter.tendsto_atTop]
  intro B
  have hgt := hlog.eventually (eventually_ge_atTop (M * B - Real.log (poincareRad (x t₀))))
  filter_upwards [Ioo_mem_nhdsLT ht₀b, hgt] with t ht hlogt
  have hIcc : ∀ s ∈ Icc t₀ t, HasDerivWithinAt x (v (x s)) (Icc t₀ t) s := fun s hs ↦
    (hderiv s ⟨hs.1, hs.2.trans_lt ht.2⟩).mono fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hbd := log_poincareRad_bound_of_rescaled hscale hMbdd ht.1.le hIcc
  have hMB : M * B ≤ M * poincareRescaledTime n x t₀ t := by linarith
  exact le_of_mul_le_mul_left hMB hMpos

/-- **Divergence of rescaled time along a global grow-up trajectory**: if `‖x(t)‖ → +∞` as
`t → +∞`, then `poincareRescaledTime n x t₀ t → +∞` as `t → +∞`. -/
theorem tendsto_poincareRescaledTime_atTop_of_growup {n : ℕ} {v : E → E} {F : E × ℝ → E}
    (hscale : ∀ x : E, poincareRad x ^ n • v x = F (poincareDir x, poincareRad x))
    (hbdd : ∃ M : ℝ, ∀ z : E, ∀ y : ℝ, ‖z‖ ≤ 1 → 0 ≤ y → y ≤ 1 → |⟪z, F (z, y)⟫| ≤ M)
    {x : ℝ → E} {t₀ : ℝ}
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v (x t)) (Ici t₀) t)
    (hgrow : Tendsto (fun t ↦ ‖x t‖) atTop atTop) :
    Tendsto (poincareRescaledTime n x t₀) atTop atTop := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hMbdd : ∀ z : E, ∀ y : ℝ, ‖z‖ ≤ 1 → 0 ≤ y → y ≤ 1 → |⟪z, F (z, y)⟫| ≤ M :=
    fun z y hz hy0 hy1 ↦ (hM₀ z y hz hy0 hy1).trans (le_max_left M₀ 1)
  have hrad : Tendsto (fun t ↦ poincareRad (x t)) atTop (𝓝 0) :=
    tendsto_poincareRad_zero_iff_tendsto_norm_atTop.mpr hgrow
  have hrad_pos : ∀ᶠ t in atTop, poincareRad (x t) ∈ Ioi (0 : ℝ) :=
    Eventually.of_forall fun t ↦ poincareRad_pos (x t)
  have hlog : Tendsto (fun t ↦ -Real.log (poincareRad (x t))) atTop atTop :=
    Filter.tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hrad, hrad_pos⟩))
  rw [Filter.tendsto_atTop]
  intro B
  have hgt := hlog.eventually (eventually_ge_atTop (M * B - Real.log (poincareRad (x t₀))))
  filter_upwards [eventually_ge_atTop t₀, hgt] with t ht hlogt
  have hIcc : ∀ s ∈ Icc t₀ t, HasDerivWithinAt x (v (x s)) (Icc t₀ t) s := fun s hs ↦
    (hderiv s hs.1).mono fun u hu ↦ hu.1
  have hbd := log_poincareRad_bound_of_rescaled hscale hMbdd ht hIcc
  have hMB : M * B ≤ M * poincareRescaledTime n x t₀ t := by linarith
  exact le_of_mul_le_mul_left hMB hMpos

private lemma directional_escape_interval_contradiction {n : ℕ} {v : E → E} {F : E × ℝ → E}
    (hscale : ∀ x : E, poincareRad x ^ n • v x = F (poincareDir x, poincareRad x))
    {x : ℝ → E} {t₀ t₁ t₂ : ℝ} (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ < t₂)
    (hderiv : ∀ s ∈ Ioo t₁ t₂, HasDerivAt x (v (x s)) s)
    (hx_cont : ContinuousOn x (Icc t₀ t₂))
    {zStar : E} (hw : sphereProject zStar (F (zStar, 0)) ≠ 0)
    (hq_ge : ∀ s ∈ Ioo t₁ t₂, ‖sphereProject zStar (F (zStar, 0))‖ ^ 2 / 2 ≤
      ⟪sphereProject zStar (F (zStar, 0)),
        sphereProject (poincareDir (x s)) (F (poincareDir (x s), poincareRad (x s)))⟫)
    (hzb₂ : |⟪sphereProject zStar (F (zStar, 0)), poincareDir (x t₂)⟫ -
      ⟪sphereProject zStar (F (zStar, 0)), zStar⟫| ≤ 1)
    (hτ₂ : poincareRescaledTime n x t₀ t₁ +
      (|⟪sphereProject zStar (F (zStar, 0)), poincareDir (x t₁)⟫ -
        ⟪sphereProject zStar (F (zStar, 0)), zStar⟫| + 2) /
          (‖sphereProject zStar (F (zStar, 0))‖ ^ 2 / 2) ≤
      poincareRescaledTime n x t₀ t₂) :
    False := by
  let w : E := sphereProject zStar (F (zStar, 0))
  let q : ℝ → E := fun t ↦ sphereProject (poincareDir (x t))
    (F (poincareDir (x t), poincareRad (x t)))
  let φ : E →L[ℝ] ℝ := innerSL ℝ w
  have hhalf : 0 < ‖w‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hw]
  let κp : ℝ → ℝ := fun s ↦ poincareFactor (x s) ^ ((n : ℤ) - 1)
  have hκ_cont : ContinuousOn κp (Icc t₀ t₂) :=
    ((contDiff_poincareFactor (k := 0)).continuous.comp_continuousOn hx_cont).zpow₀ _
      fun s _ ↦ Or.inl (poincareFactor_ne_zero (x s))
  have hτ_diff : poincareRescaledTime n x t₀ t₂ - poincareRescaledTime n x t₀ t₁ =
      ∫ s in t₁..t₂, κp s := by
    have h1 : IntervalIntegrable κp volume t₀ t₁ :=
      (hκ_cont.mono (Icc_subset_Icc_right ht₁₂.le)).intervalIntegrable_of_Icc ht₀₁
    have h2 : IntervalIntegrable κp volume t₁ t₂ :=
      (hκ_cont.mono (Icc_subset_Icc_left ht₀₁)).intervalIntegrable_of_Icc ht₁₂.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    simp only [poincareRescaledTime_def]
    linarith
  let G : ℝ → ℝ := fun u ↦ φ (poincareDir (x u)) - (‖w‖ ^ 2 / 2) * ∫ s in t₁..u, κp s
  have hκ_int₁₂ : IntervalIntegrable κp volume t₁ t₂ :=
    (hκ_cont.mono (Icc_subset_Icc_left ht₀₁)).intervalIntegrable_of_Icc ht₁₂.le
  have hG_cont : ContinuousOn G (Icc t₁ t₂) := by
    refine (φ.continuous.comp_continuousOn
      ((contDiff_poincareDir (k := 0)).continuous.comp_continuousOn
        (hx_cont.mono (Icc_subset_Icc_left ht₀₁)))).sub (continuousOn_const.mul ?_)
    simpa only [uIcc_of_le ht₁₂.le] using
      intervalIntegral.continuousOn_primitive_interval' hκ_int₁₂ left_mem_uIcc
  have hG_mono : MonotoneOn G (Icc t₁ t₂) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₁ t₂) hG_cont
    · intro s hs
      have hsIoo : s ∈ Ioo t₁ t₂ := by simpa only [interior_Icc] using hs
      have hxs : HasDerivAt x (v (x s)) s := hderiv s hsIoo
      have hzs : HasDerivAt (fun u ↦ poincareDir (x u)) (κp s • q s) s := by
        convert hasDerivAt_poincareDir hxs using 1
        have hv : v (x s) =
            (poincareRad (x s) ^ n)⁻¹ • F (poincareDir (x s), poincareRad (x s)) := by
          rw [← hscale (x s), inv_smul_smul₀ (pow_ne_zero n (poincareRad_ne_zero (x s)))]
        rw [hv, sphereProject_smul_right, smul_smul]
        congr 1
        have hne : poincareFactor (x s) ≠ 0 := poincareFactor_ne_zero (x s)
        simp only [κp, poincareRad_apply, inv_pow, inv_inv, zpow_sub₀ hne, zpow_natCast, zpow_one]
        field_simp [hne]
      have h1 : HasDerivAt (fun u ↦ φ (poincareDir (x u))) (φ (κp s • q s)) s :=
        φ.hasFDerivAt.comp_hasDerivAt s hzs
      have h2 : HasDerivAt (fun u ↦ ∫ r in t₁..u, κp r) (κp s) s := by
        apply intervalIntegral.integral_hasDerivAt_right
        · exact hκ_int₁₂.mono_set (uIcc_subset_uIcc_left (by
            simpa only [uIcc_of_le ht₁₂.le] using Ioo_subset_Icc_self hsIoo))
        · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hκ_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht₀₁))) s hsIoo
        · exact (hκ_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht₀₁))).continuousAt
            (isOpen_Ioo.mem_nhds hsIoo)
      exact (h1.sub (h2.const_mul (‖w‖ ^ 2 / 2))).hasDerivWithinAt
    · intro s hs
      have hsIoo : s ∈ Ioo t₁ t₂ := by simpa only [interior_Icc] using hs
      have hqs : ‖w‖ ^ 2 / 2 ≤ φ (q s) := hq_ge s hsIoo
      have hκ_pos : 0 ≤ κp s := zpow_nonneg (poincareFactor_pos (x s)).le _
      rw [map_smul, smul_eq_mul]
      nlinarith
  have hcmp := hG_mono (left_mem_Icc.mpr ht₁₂.le) (right_mem_Icc.mpr ht₁₂.le) ht₁₂.le
  simp only [G, intervalIntegral.integral_same, mul_zero, sub_zero, ← hτ_diff] at hcmp
  have hdiv : (|φ (poincareDir (x t₁)) - φ zStar| + 2) / (‖w‖ ^ 2 / 2) ≤
      poincareRescaledTime n x t₀ t₂ - poincareRescaledTime n x t₀ t₁ :=
    le_sub_iff_add_le'.mpr hτ₂
  have hmul : |φ (poincareDir (x t₁)) - φ zStar| + 2 ≤
      (‖w‖ ^ 2 / 2) * (poincareRescaledTime n x t₀ t₂ - poincareRescaledTime n x t₀ t₁) := by
    rwa [div_le_iff₀ hhalf, mul_comm] at hdiv
  have hz1 := le_abs_self (φ zStar - φ (poincareDir (x t₁)))
  rw [abs_sub_comm] at hz1
  have hz2 : φ (poincareDir (x t₂)) - φ zStar ≤ 1 := (abs_le.mp hzb₂).2
  linarith

/-- **Elias–Gingold Directional Blow-Up Theorem (finite time)**: if a solution `x` on `[t₀, b)`
satisfies `‖x(t)‖ → +∞` and `‖x(t)‖⁻¹ • x(t) → zStar` as `t ↑ b`, where `v` admits a continuous
degree-`n` rescaling `y(x) ^ n • v(x) = F(z(x), y(x))`, then `‖zStar‖ = 1` and `zStar` is an
equilibrium of the tangential field at infinity: `sphereProject zStar (F (zStar, 0)) = 0`. -/
theorem sphereProject_eq_zero_of_directional_blowup {n : ℕ} {v : E → E} {F : E × ℝ → E}
    (hF_cont : ContinuousOn F {p : E × ℝ | ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1})
    (hscale : ∀ x : E, poincareRad x ^ n • v x = F (poincareDir x, poincareRad x))
    (hbdd : ∃ M : ℝ, ∀ z : E, ∀ y : ℝ, ‖z‖ ≤ 1 → 0 ≤ y → y ≤ 1 → |⟪z, F (z, y)⟫| ≤ M)
    {x : ℝ → E} {t₀ b : ℝ} (ht₀b : t₀ < b)
    (hderiv : ∀ t ∈ Ico t₀ b, HasDerivWithinAt x (v (x t)) (Ico t₀ b) t)
    (hblow : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] b) atTop)
    {zStar : E} (hdir : Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) (𝓝[<] b) (𝓝 zStar)) :
    ‖zStar‖ = 1 ∧ sphereProject zStar (F (zStar, 0)) = 0 := by
  have : (𝓝[<] b).NeBot := nhdsLT_neBot b
  have hz_lim : Tendsto (fun t ↦ poincareDir (x t)) (𝓝[<] b) (𝓝 zStar) :=
    (tendsto_poincareDir_iff_of_tendsto_norm_atTop hblow).mpr hdir
  have hy_lim : Tendsto (fun t ↦ poincareRad (x t)) (𝓝[<] b) (𝓝 0) :=
    tendsto_poincareRad_zero_iff_tendsto_norm_atTop.mpr hblow
  have hz_norm : ‖zStar‖ = 1 := by
    have hsq : Tendsto (fun t ↦ ‖poincareDir (x t)‖ ^ 2 + poincareRad (x t) ^ 2) (𝓝[<] b)
        (𝓝 (‖zStar‖ ^ 2 + 0 ^ 2)) := (hz_lim.norm.pow 2).add (hy_lim.pow 2)
    have h1 : ‖zStar‖ ^ 2 + 0 ^ 2 = 1 := tendsto_nhds_unique hsq
      (tendsto_const_nhds.congr fun t ↦ (norm_poincareDir_sq_add_poincareRad_sq (x t)).symm)
    nlinarith [norm_nonneg zStar]
  refine ⟨hz_norm, ?_⟩
  let w : E := sphereProject zStar (F (zStar, 0))
  let q : ℝ → E := fun t ↦ sphereProject (poincareDir (x t))
    (F (poincareDir (x t), poincareRad (x t)))
  have hF_lim : Tendsto (fun t ↦ F (poincareDir (x t), poincareRad (x t))) (𝓝[<] b)
      (𝓝 (F (zStar, 0))) := by
    have hmem : (zStar, (0 : ℝ)) ∈ {p : E × ℝ | ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} :=
      ⟨hz_norm.le, le_rfl, zero_le_one⟩
    refine (hF_cont (zStar, 0) hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz_lim.prodMk_nhds hy_lim, ?_⟩)
    exact Eventually.of_forall fun t ↦
      ⟨(norm_poincareDir_lt_one (x t)).le, (poincareRad_pos (x t)).le, poincareRad_le_one (x t)⟩
  have hq_lim : Tendsto q (𝓝[<] b) (𝓝 w) :=
    hF_lim.sub ((hz_lim.inner hF_lim).smul hz_lim)
  have hτ_lim : Tendsto (poincareRescaledTime n x t₀) (𝓝[<] b) atTop :=
    tendsto_poincareRescaledTime_atTop_of_blowup hscale hbdd ht₀b hderiv hblow
  by_contra hw
  have hhalf : 0 < ‖w‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hw]
  let φ : E →L[ℝ] ℝ := innerSL ℝ w
  have hφ_lim : Tendsto (fun t ↦ φ (q t)) (𝓝[<] b) (𝓝 (‖w‖ ^ 2)) := by
    have hc : Tendsto (fun t ↦ φ (q t)) (𝓝[<] b) (𝓝 (φ w)) :=
      (φ.continuous.tendsto w).comp hq_lim
    simpa only [φ, innerSL_apply_apply, real_inner_self_eq_norm_sq] using hc
  obtain ⟨t₁, ht₁b, ht₀₁, hq_ge⟩ :
      ∃ t₁ < b, t₀ ≤ t₁ ∧ ∀ s ∈ Ico t₁ b, ‖w‖ ^ 2 / 2 ≤ φ (q s) := by
    have hev : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo t₀ b ∧ ‖w‖ ^ 2 / 2 ≤ φ (q s) :=
      Filter.Eventually.and (Ioo_mem_nhdsLT ht₀b)
        (hφ_lim.eventually (le_mem_nhds (by linarith : ‖w‖ ^ 2 / 2 < ‖w‖ ^ 2)))
    rcases (mem_nhdsLT_iff_exists_Ioo_subset.mp hev) with ⟨l, hl, hsub⟩
    have hl' : l < b := hl
    refine ⟨max t₀ ((l + b) / 2), max_lt ht₀b (by linarith), le_max_left _ _, fun s hs ↦ ?_⟩
    exact (hsub ⟨lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hs.1), hs.2⟩).2
  have hz_bdd : ∀ᶠ t in 𝓝[<] b, |φ (poincareDir (x t)) - φ zStar| ≤ 1 := by
    have hc : Tendsto (fun t ↦ |φ (poincareDir (x t)) - φ zStar|) (𝓝[<] b) (𝓝 0) := by
      have h0 := (((φ.continuous.tendsto zStar).comp hz_lim).sub_const (φ zStar)).abs
      simpa only [Function.comp_def, sub_self, abs_zero] using h0
    exact (hc.eventually (gt_mem_nhds zero_lt_one)).mono fun _ ht ↦ ht.le
  have hτ_big := hτ_lim.eventually (eventually_ge_atTop
    (poincareRescaledTime n x t₀ t₁ + (|φ (poincareDir (x t₁)) - φ zStar| + 2) / (‖w‖ ^ 2 / 2)))
  obtain ⟨t₂, ⟨ht₁₂, hzb₂⟩, hτ₂⟩ :=
    (Filter.Eventually.and (Filter.Eventually.and (Ioo_mem_nhdsLT ht₁b) hz_bdd) hτ_big).exists
  have hx_cont : ContinuousOn x (Icc t₀ t₂) := fun s hs ↦
    ((hderiv s ⟨hs.1, hs.2.trans_lt ht₁₂.2⟩).mono
      (show Icc t₀ t₂ ⊆ Ico t₀ b from fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht₁₂.2⟩)).continuousWithinAt
  have hderivIoo : ∀ s ∈ Ioo t₁ t₂, HasDerivAt x (v (x s)) s := fun s hsIoo ↦
    (hderiv s ⟨(ht₀₁.trans_lt hsIoo.1).le, hsIoo.2.trans ht₁₂.2⟩).hasDerivAt
      (Ico_mem_nhds (ht₀₁.trans_lt hsIoo.1) (hsIoo.2.trans ht₁₂.2))
  exact directional_escape_interval_contradiction hscale ht₀₁ ht₁₂.1 hderivIoo hx_cont hw
    (fun s hs ↦ hq_ge s ⟨hs.1.le, hs.2.trans ht₁₂.2⟩) hzb₂ hτ₂

/-- **Elias–Gingold Directional Grow-Up Theorem (infinite time)**: if a solution `x` on `[t₀, ∞)`
satisfies `‖x(t)‖ → +∞` and `‖x(t)‖⁻¹ • x(t) → zStar` as `t → +∞`, where `v` admits a continuous
degree-`n` rescaling `y(x) ^ n • v(x) = F(z(x), y(x))`, then `‖zStar‖ = 1` and
`sphereProject zStar (F (zStar, 0)) = 0`. -/
theorem sphereProject_eq_zero_of_directional_growup {n : ℕ} {v : E → E} {F : E × ℝ → E}
    (hF_cont : ContinuousOn F {p : E × ℝ | ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1})
    (hscale : ∀ x : E, poincareRad x ^ n • v x = F (poincareDir x, poincareRad x))
    (hbdd : ∃ M : ℝ, ∀ z : E, ∀ y : ℝ, ‖z‖ ≤ 1 → 0 ≤ y → y ≤ 1 → |⟪z, F (z, y)⟫| ≤ M)
    {x : ℝ → E} {t₀ : ℝ}
    (hderiv : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v (x t)) (Ici t₀) t)
    (hgrow : Tendsto (fun t ↦ ‖x t‖) atTop atTop)
    {zStar : E} (hdir : Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) atTop (𝓝 zStar)) :
    ‖zStar‖ = 1 ∧ sphereProject zStar (F (zStar, 0)) = 0 := by
  have hz_lim : Tendsto (fun t ↦ poincareDir (x t)) atTop (𝓝 zStar) :=
    (tendsto_poincareDir_iff_of_tendsto_norm_atTop hgrow).mpr hdir
  have hy_lim : Tendsto (fun t ↦ poincareRad (x t)) atTop (𝓝 0) :=
    tendsto_poincareRad_zero_iff_tendsto_norm_atTop.mpr hgrow
  have hz_norm : ‖zStar‖ = 1 := by
    have hsq : Tendsto (fun t ↦ ‖poincareDir (x t)‖ ^ 2 + poincareRad (x t) ^ 2) atTop
        (𝓝 (‖zStar‖ ^ 2 + 0 ^ 2)) := (hz_lim.norm.pow 2).add (hy_lim.pow 2)
    have h1 : ‖zStar‖ ^ 2 + 0 ^ 2 = 1 := tendsto_nhds_unique hsq
      (tendsto_const_nhds.congr fun t ↦ (norm_poincareDir_sq_add_poincareRad_sq (x t)).symm)
    nlinarith [norm_nonneg zStar]
  refine ⟨hz_norm, ?_⟩
  let w : E := sphereProject zStar (F (zStar, 0))
  let q : ℝ → E := fun t ↦ sphereProject (poincareDir (x t))
    (F (poincareDir (x t), poincareRad (x t)))
  have hF_lim : Tendsto (fun t ↦ F (poincareDir (x t), poincareRad (x t))) atTop
      (𝓝 (F (zStar, 0))) := by
    have hmem : (zStar, (0 : ℝ)) ∈ {p : E × ℝ | ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} :=
      ⟨hz_norm.le, le_rfl, zero_le_one⟩
    refine (hF_cont (zStar, 0) hmem).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hz_lim.prodMk_nhds hy_lim, ?_⟩)
    exact Eventually.of_forall fun t ↦
      ⟨(norm_poincareDir_lt_one (x t)).le, (poincareRad_pos (x t)).le, poincareRad_le_one (x t)⟩
  have hq_lim : Tendsto q atTop (𝓝 w) :=
    hF_lim.sub ((hz_lim.inner hF_lim).smul hz_lim)
  have hτ_lim : Tendsto (poincareRescaledTime n x t₀) atTop atTop :=
    tendsto_poincareRescaledTime_atTop_of_growup hscale hbdd hderiv hgrow
  by_contra hw
  have hhalf : 0 < ‖w‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hw]
  let φ : E →L[ℝ] ℝ := innerSL ℝ w
  have hφ_lim : Tendsto (fun t ↦ φ (q t)) atTop (𝓝 (‖w‖ ^ 2)) := by
    have hc : Tendsto (fun t ↦ φ (q t)) atTop (𝓝 (φ w)) :=
      (φ.continuous.tendsto w).comp hq_lim
    simpa only [φ, innerSL_apply_apply, real_inner_self_eq_norm_sq] using hc
  obtain ⟨t₁, ht₀₁, hq_ge⟩ : ∃ t₁ ≥ t₀, ∀ s ≥ t₁, ‖w‖ ^ 2 / 2 ≤ φ (q s) := by
    obtain ⟨T, hT⟩ := mem_atTop_sets.mp
      (hφ_lim.eventually (le_mem_nhds (by linarith : ‖w‖ ^ 2 / 2 < ‖w‖ ^ 2)))
    exact ⟨max t₀ T, le_max_left _ _, fun s hs ↦ hT s ((le_max_right _ _).trans hs)⟩
  have hz_bdd : ∀ᶠ t in atTop, |φ (poincareDir (x t)) - φ zStar| ≤ 1 := by
    have hc : Tendsto (fun t ↦ |φ (poincareDir (x t)) - φ zStar|) atTop (𝓝 0) := by
      have h0 := (((φ.continuous.tendsto zStar).comp hz_lim).sub_const (φ zStar)).abs
      simpa only [Function.comp_def, sub_self, abs_zero] using h0
    exact (hc.eventually (gt_mem_nhds zero_lt_one)).mono fun _ ht ↦ ht.le
  have hτ_big := hτ_lim.eventually (eventually_ge_atTop
    (poincareRescaledTime n x t₀ t₁ + (|φ (poincareDir (x t₁)) - φ zStar| + 2) / (‖w‖ ^ 2 / 2)))
  obtain ⟨t₂, ⟨ht₁₂, hzb₂⟩, hτ₂⟩ :=
    (((eventually_gt_atTop t₁).and hz_bdd).and hτ_big).exists
  have hx_cont : ContinuousOn x (Icc t₀ t₂) := fun s hs ↦
    ((hderiv s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hderivIoo : ∀ s ∈ Ioo t₁ t₂, HasDerivAt x (v (x s)) s := fun s hsIoo ↦
    (hderiv s (ht₀₁.trans hsIoo.1.le)).hasDerivAt (Ici_mem_nhds (ht₀₁.trans_lt hsIoo.1))
  exact directional_escape_interval_contradiction hscale ht₀₁ ht₁₂ hderivIoo hx_cont hw
    (fun s hs ↦ hq_ge s hs.1.le) hzb₂ hτ₂

end RescaledTimeAndBlowup

/-! ### Concrete Directional and Non-Directional Benchmarks -/

section Benchmarks

/-- Concrete scalar Riccati witness: `x(t) = (1 - t)⁻¹` on `[0, 1)` escapes in direction `+1`
with diverging rescaled time and vanishes under `sphereProject 1`. -/
theorem poincareInv_riccati_witness :
    poincareInv (1 / 2 : ℝ) = (√(3 / 4 : ℝ))⁻¹ * (1 / 2) ∧
      sphereProject (1 : ℝ) ((1 : ℝ) ^ 2) = 0 ∧
      Tendsto (fun t : ℝ ↦ poincareRad ((1 - t)⁻¹)) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨by norm_num [poincareInv], by simp [sphereProject], ?_⟩
  rw [tendsto_poincareRad_zero_iff_tendsto_norm_atTop]
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hinv : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  exact hinv.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpos : 0 < (1 - t)⁻¹ := inv_pos.mpr (sub_pos.mpr ht)
    exact (Real.norm_of_nonneg hpos.le).symm)

/-- Concrete planar rotational escape witness: the curve `x(t) = e ^ t • (cos t, sin t)` in
`EuclideanSpace ℝ (Fin 2)` satisfies `poincareRad (x t) → 0` as `t → +∞`, yet has no limiting
direction `‖x t‖⁻¹ • x t`, and the rotational cubic field `(-x₂(x₁²+x₂²), x₁(x₁²+x₂²))` has zero
equilibria on the unit circle. -/
theorem not_directional_planar_spiral_witness :
    let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ Real.exp t • WithLp.toLp 2 ![Real.cos t, Real.sin t]
    let rot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![-(z 1) * (z 0 ^ 2 + z 1 ^ 2), z 0 * (z 0 ^ 2 + z 1 ^ 2)]
    Tendsto (fun t ↦ poincareRad (x t)) atTop (𝓝 0) ∧
      (¬ ∃ zStar : EuclideanSpace ℝ (Fin 2), Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) atTop (𝓝 zStar)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ = 1 → sphereProject z (rot z) ≠ 0) := by
  intro x rot
  have hunit : ∀ t : ℝ,
      ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    intro t
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hnorm : ∀ t : ℝ, ‖x t‖ = Real.exp t := fun t ↦ by
    simp [x, norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, hunit t]
  refine ⟨?_, ?_, ?_⟩
  · rw [tendsto_poincareRad_zero_iff_tendsto_norm_atTop]
    simpa only [hnorm] using Real.tendsto_exp_atTop
  · rintro ⟨zStar, hz⟩
    have h0 : Tendsto (fun t ↦ (‖x t‖⁻¹ • x t) 0) atTop (𝓝 (zStar 0)) :=
      (PiLp.continuous_apply 2 _ 0).tendsto zStar |>.comp hz
    have hcos : Tendsto Real.cos atTop (𝓝 (zStar 0)) := by
      refine h0.congr fun t ↦ ?_
      simp [x, hnorm t, inv_smul_smul₀ (Real.exp_pos t).ne']
    have h2pi : ∀ k : ℕ, Real.cos (2 * Real.pi * k) = 1 := fun k ↦ by
      simpa [mul_comm] using Real.cos_nat_mul_two_pi k
    have hpi : ∀ k : ℕ, Real.cos (Real.pi + 2 * Real.pi * k) = -1 := fun k ↦ by
      rw [mul_comm (2 * Real.pi), Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hmul_top : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have hl1 : zStar 0 = 1 := tendsto_nhds_unique (hcos.comp hmul_top)
      (tendsto_const_nhds.congr fun k ↦ (h2pi k).symm)
    have hl2 : zStar 0 = -1 := tendsto_nhds_unique
      (hcos.comp (tendsto_atTop_add_const_left _ Real.pi hmul_top))
      (tendsto_const_nhds.congr fun k ↦ (hpi k).symm)
    linarith
  · intro z hz hzero
    have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by
      have := congr_arg (· ^ 2) hz
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)] at this
      simpa [Fin.sum_univ_two] using this
    have hinner : ⟪z, rot z⟫ = 0 := by
      rw [PiLp.inner_apply]
      simp [rot, Fin.sum_univ_two]
      ring
    have hrot0 : rot z = 0 := by
      simpa [sphereProject, hinner] using hzero
    have h0 : (rot z) 0 = 0 := by simp [hrot0]
    have h1 : (rot z) 1 = 0 := by simp [hrot0]
    simp only [rot, hsq, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hz1 : z 1 = 0 := neg_eq_zero.mp h0
    linarith [sq_eq_zero_iff.mpr h1, sq_eq_zero_iff.mpr hz1]

end Benchmarks

end ODE
