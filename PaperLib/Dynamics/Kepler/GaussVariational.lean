module

public import PaperLib.Dynamics.Kepler.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Perturbed Two-Body Motion and Gauss Variational Equations

Planar perturbed Newtonian two-body motion, radial and transverse frame components, Gauss
variational equations for specific angular momentum, orbital angular acceleration, the
Laplace–Runge–Lenz eccentricity vector, scalar eccentricity, and true anomaly, the circular-orbit
perturbation obstruction, and isolated apsides under radial-free forcing.

## Main declarations

- `Dynamics.IsPerturbedKeplerSol`, `Dynamics.isPerturbedKeplerSol_def`,
  `Dynamics.isPerturbedKeplerSol_iff`, `Dynamics.radialPerturb`, `Dynamics.transversePerturb`,
  `Dynamics.radialVelocity`, `Dynamics.transverseVelocity`,
  `Dynamics.eq_radialPerturb_smul_add_transversePerturb_smul`, `Dynamics.neg_rot90_eq_frame`:
  perturbed two-body differential system and moving-frame projections.
- `Dynamics.hasDerivAt_norm_of_perturbed`, `Dynamics.hasDerivAt_norm_sq_of_perturbed`,
  `Dynamics.hasDerivAt_specificAngMom_of_perturbed`,
  `Dynamics.hasDerivAt_angularRate_of_perturbed`,
  `Dynamics.hasDerivAt_polarAngle_rate_of_eventuallyEq`,
  `Dynamics.hasDerivAt_polarAngle_rate_of_mem_nhds`,
  `Dynamics.hasDerivAt_eccentricityVec_of_perturbed`:
  derivatives of radial norm, angular momentum, orbital angular rate, and eccentricity vector.
- `Dynamics.hasDerivAt_eccentricity_of_perturbed`,
  `Dynamics.hasDerivAt_eccentricity_of_perturbed_pos`,
  `Dynamics.exists_hasDerivAt_trueAnomaly_near`,
  `Dynamics.hasDerivAt_trueAnomaly_of_perturbed`,
  `Dynamics.hasDerivAt_trueAnomaly_of_perturbed_pos`:
  scalar Gauss variational equations for `(e, θ)` and local differentiable true-anomaly lifts.
- `Dynamics.circular_obstruction_of_perturbed`, `Dynamics.isolated_apsis_of_perturbed`,
  `Dynamics.not_forall_eccentricitySin_eq_zero_of_perturbed`,
  `Dynamics.not_forall_sin_eq_zero_of_trueAnomaly`:
  vanishing-perturbation obstruction on circular arcs and isolated apsides / nonvanishing of
  `sin θ` under radial-free forcing.

## References

* Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo, *Characterization
  of Singular Arcs in Spacecraft Trajectory Optimization*, arXiv:2311.04123 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open scoped InnerProductSpace Topology

/-! ### Perturbed two-body motion and moving-frame projections -/

section PerturbedMotion

/-- A pair `(r, v)` is a perturbed planar two-body trajectory on `I` with gravitational parameter
`μ` and perturbing acceleration `aT` if at every `t ∈ I`, `r t ≠ 0`, `HasDerivAt r (v t) t`, and
`HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t + aT t) t`. -/
@[expose]
def IsPerturbedKeplerSol (μ : ℝ) (r v aT : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧
    HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t + aT t) t

/-- Definitional formula for `Dynamics.IsPerturbedKeplerSol`. -/
lemma isPerturbedKeplerSol_def (μ : ℝ) (r v aT : ℝ → EuclideanSpace ℝ (Fin 2)) (I : Set ℝ) :
    IsPerturbedKeplerSol μ r v aT I =
      (∀ t ∈ I, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧
        HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t + aT t) t) := by rfl

lemma isPerturbedKeplerSol_iff {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} :
    IsPerturbedKeplerSol μ r v aT I ↔
      ∀ t ∈ I, r t ≠ 0 ∧ HasDerivAt r (v t) t ∧
        HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t + aT t) t := by rfl

lemma IsPerturbedKeplerSol.ne_zero {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) : r t ≠ 0 :=
  (hsol t ht).1

lemma IsPerturbedKeplerSol.hasDerivAt_pos {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt r (v t) t := (hsol t ht).2.1

lemma IsPerturbedKeplerSol.hasDerivAt_vel {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t + aT t) t := (hsol t ht).2.2

lemma IsPerturbedKeplerSol.mono {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I J : Set ℝ} (hsol : IsPerturbedKeplerSol μ r v aT I) (hJI : J ⊆ I) :
    IsPerturbedKeplerSol μ r v aT J := fun t ht ↦ hsol t (hJI ht)

/-- Radial perturbation component $a_r = \langle r, a_T \rangle / \|r\|$ along the unit radial
direction. -/
@[expose]
noncomputable def radialPerturb (r aT : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪r, aT⟫_ℝ / ‖r‖

/-- Definitional formula for `Dynamics.radialPerturb`. -/
lemma radialPerturb_def (r aT : EuclideanSpace ℝ (Fin 2)) :
    radialPerturb r aT = ⟪r, aT⟫_ℝ / ‖r‖ := by rfl

@[simp, grind =]
lemma radialPerturb_zero_left (aT : EuclideanSpace ℝ (Fin 2)) : radialPerturb 0 aT = 0 := by
  simp [radialPerturb_def]

@[simp, grind =]
lemma radialPerturb_zero_right (r : EuclideanSpace ℝ (Fin 2)) : radialPerturb r 0 = 0 := by
  simp [radialPerturb_def]

/-- Transverse perturbation component $a_s = \omega(r, a_T) / \|r\|$ along the unit transverse
direction `‖r‖⁻¹ • rot90 r`. -/
@[expose]
noncomputable def transversePerturb (r aT : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarCross r aT / ‖r‖

/-- Definitional formula for `Dynamics.transversePerturb`. -/
lemma transversePerturb_def (r aT : EuclideanSpace ℝ (Fin 2)) :
    transversePerturb r aT = planarCross r aT / ‖r‖ := by rfl

@[simp, grind =]
lemma transversePerturb_zero_left (aT : EuclideanSpace ℝ (Fin 2)) :
    transversePerturb 0 aT = 0 := by simp [transversePerturb_def]

@[simp, grind =]
lemma transversePerturb_zero_right (r : EuclideanSpace ℝ (Fin 2)) :
    transversePerturb r 0 = 0 := by simp [transversePerturb_def]

/-- Radial velocity component $v_r = \langle r, v \rangle / \|r\|$. -/
@[expose]
noncomputable def radialVelocity (r v : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪r, v⟫_ℝ / ‖r‖

/-- Definitional formula for `Dynamics.radialVelocity`. -/
lemma radialVelocity_def (r v : EuclideanSpace ℝ (Fin 2)) :
    radialVelocity r v = ⟪r, v⟫_ℝ / ‖r‖ := by rfl

@[simp, grind =]
lemma radialVelocity_zero_pos (v : EuclideanSpace ℝ (Fin 2)) : radialVelocity 0 v = 0 := by
  simp [radialVelocity_def]

@[simp, grind =]
lemma radialVelocity_zero_vel (r : EuclideanSpace ℝ (Fin 2)) : radialVelocity r 0 = 0 := by
  simp [radialVelocity_def]

/-- Transverse velocity component $v_\perp = h(r, v) / \|r\|$. -/
@[expose]
noncomputable def transverseVelocity (r v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  specificAngMom r v / ‖r‖

/-- Definitional formula for `Dynamics.transverseVelocity`. -/
lemma transverseVelocity_def (r v : EuclideanSpace ℝ (Fin 2)) :
    transverseVelocity r v = specificAngMom r v / ‖r‖ := by rfl

@[simp, grind =]
lemma transverseVelocity_zero_pos (v : EuclideanSpace ℝ (Fin 2)) :
    transverseVelocity 0 v = 0 := by simp [transverseVelocity_def]

@[simp, grind =]
lemma transverseVelocity_zero_vel (r : EuclideanSpace ℝ (Fin 2)) :
    transverseVelocity r 0 = 0 := by simp [transverseVelocity_def]

/-- Orthonormal frame decomposition of any planar vector `w` in the moving radial-transverse basis
`(‖r‖⁻¹ • r, ‖r‖⁻¹ • rot90 r)` for nonzero `r`. -/
theorem ortho_decomp_unit {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    w = (⟪r, w⟫_ℝ / ‖r‖) • (‖r‖⁻¹ • r) +
      (planarCross r w / ‖r‖) • (‖r‖⁻¹ • rot90 r) := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  conv_lhs => rw [planar_ortho_decomp hr w]
  simp only [smul_smul]
  congr 1 <;> [congr 1; congr 1] <;> field_simp [hrn]

/-- Frame decomposition `aT = a_r ê_r + a_s ê_t` of a perturbing acceleration `aT` relative to a
nonzero position vector `r`. -/
theorem eq_radialPerturb_smul_add_transversePerturb_smul {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ≠ 0) (aT : EuclideanSpace ℝ (Fin 2)) :
    aT = radialPerturb r aT • (‖r‖⁻¹ • r) +
      transversePerturb r aT • (‖r‖⁻¹ • rot90 r) := by
  rw [radialPerturb_def, transversePerturb_def]; exact ortho_decomp_unit hr aT

/-- Moving-frame expansion `-rot90 w = w_⊥ ê_r - w_r ê_t` for any planar vector `w` relative to
nonzero `r`. -/
theorem neg_rot90_eq_frame {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    -rot90 w = (planarCross r w / ‖r‖) • (‖r‖⁻¹ • r) -
      (⟪r, w⟫_ℝ / ‖r‖) • (‖r‖⁻¹ • rot90 r) := by
  have h1 : planarCross r (-rot90 w) = -⟪r, w⟫_ℝ := by
    rw [planarCross_neg_right, planarCross_rot90_right]
  have h2 : ⟪r, -rot90 w⟫_ℝ = planarCross r w := by
    rw [inner_neg_right, inner_rot90_right, ← planarCross_def, neg_neg]
  rw [sub_eq_add_neg, ← neg_smul]
  simpa [h1, h2, neg_div] using ortho_decomp_unit hr (-rot90 w)

/-- Relation `specificAngMom r v = ‖r‖ * transverseVelocity r v` for nonzero `r`. -/
theorem specificAngMom_eq_norm_mul_transverseVelocity {r : EuclideanSpace ℝ (Fin 2)}
    (hr : r ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    specificAngMom r v = ‖r‖ * transverseVelocity r v := by
  rw [transverseVelocity_def, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hr)]

/-- Bridge `radialVelocity r v = (μ / specificAngMom r v) * eccentricitySin μ r v`. -/
theorem radialVelocity_eq {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) (hh : specificAngMom r v ≠ 0) :
    radialVelocity r v = (μ / specificAngMom r v) * eccentricitySin μ r v := by
  rw [radialVelocity_def]; exact radial_velocity_eq hμ hr hh

/-- Bridge `transverseVelocity r v = (μ / specificAngMom r v) * (1 + eccentricityCos μ r v)`. -/
theorem transverseVelocity_eq {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) (hh : specificAngMom r v ≠ 0) :
    transverseVelocity r v = (μ / specificAngMom r v) * (1 + eccentricityCos μ r v) := by
  rw [transverseVelocity_def]; exact transverse_velocity_eq hμ hr hh

end PerturbedMotion

/-! ### Derivatives of radial distance, angular momentum, angular rate, and eccentricity vector -/

section GaussVectorDerivatives

/-- Along a perturbed two-body trajectory, the radial distance `s ↦ ‖r s‖` is differentiable at
every `t ∈ I` with derivative `radialVelocity (r t) (v t)`. -/
theorem hasDerivAt_norm_of_perturbed {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ‖r s‖) (radialVelocity (r t) (v t)) t := by
  rw [radialVelocity_def]
  exact hasDerivAt_norm_of_ne_zero (hsol.hasDerivAt_pos ht) (hsol.ne_zero ht)

/-- Along a perturbed two-body trajectory, `s ↦ ‖r s‖ ^ 2` is differentiable at every `t ∈ I` with
derivative `2 * ‖r t‖ * radialVelocity (r t) (v t)`. -/
theorem hasDerivAt_norm_sq_of_perturbed {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ‖r s‖ ^ 2) (2 * ‖r t‖ * radialVelocity (r t) (v t)) t := by
  have hrn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (hsol.ne_zero ht)
  refine (hsol.hasDerivAt_pos ht).norm_sq.congr_deriv ?_
  rw [radialVelocity_def]; field_simp [hrn]

/-- **Angular momentum balance**: along a perturbed two-body trajectory, the specific angular
momentum satisfies `ḣ(t) = ‖r t‖ * transversePerturb (r t) (aT t)`. -/
theorem hasDerivAt_specificAngMom_of_perturbed {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ specificAngMom (r s) (v s))
      (‖r t‖ * transversePerturb (r t) (aT t)) t := by
  have hrn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr (hsol.ne_zero ht)
  refine (hasDerivAt_specificAngMom (hsol.hasDerivAt_pos ht)
    (hsol.hasDerivAt_vel ht)).congr_deriv ?_
  rw [planarCross_self, add_zero, planarCross_add_right, planarCross_smul_right,
    planarCross_self, mul_zero, zero_add, transversePerturb_def, mul_div_cancel₀ _ hrn]

/-- **Orbital angular acceleration**: along a perturbed two-body trajectory with `μ ≠ 0`,
`s ↦ specificAngMom (r s) (v s) / ‖r s‖ ^ 2` has derivative
`-2 * μ / ‖r t‖ ^ 3 * eccentricitySin μ (r t) (v t) + transversePerturb (r t) (aT t) / ‖r t‖`. -/
theorem hasDerivAt_angularRate_of_perturbed {μ : ℝ} (hμ : μ ≠ 0)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ specificAngMom (r s) (v s) / ‖r s‖ ^ 2)
      (-2 * μ / ‖r t‖ ^ 3 * eccentricitySin μ (r t) (v t) +
        transversePerturb (r t) (aT t) / ‖r t‖) t := by
  have hr := hsol.ne_zero ht
  have hrn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hdiv := (hasDerivAt_specificAngMom_of_perturbed hsol ht).div
    (hasDerivAt_norm_sq_of_perturbed hsol ht) (pow_ne_zero 2 hrn)
  refine hdiv.congr_deriv ?_
  have hsin : specificAngMom (r t) (v t) * radialVelocity (r t) (v t) =
      μ * eccentricitySin μ (r t) (v t) := by
    rw [radialVelocity_def, eccentricitySin_eq hμ hr]; field_simp [hμ, hrn]
  calc (‖r t‖ * transversePerturb (r t) (aT t) * ‖r t‖ ^ 2 -
          specificAngMom (r t) (v t) * (2 * ‖r t‖ * radialVelocity (r t) (v t))) /
          (‖r t‖ ^ 2) ^ 2
      = transversePerturb (r t) (aT t) / ‖r t‖ -
          2 * (specificAngMom (r t) (v t) * radialVelocity (r t) (v t)) / ‖r t‖ ^ 3 := by
        field_simp [hrn]
    _ = -2 * μ / ‖r t‖ ^ 3 * eccentricitySin μ (r t) (v t) +
          transversePerturb (r t) (aT t) / ‖r t‖ := by
        rw [hsin]; ring

/-- Specialization of orbital angular acceleration to any angular-rate function `α'` agreeing with
`specificAngMom (r s) (v s) / ‖r s‖ ^ 2` near `t`. -/
theorem hasDerivAt_polarAngle_rate_of_eventuallyEq {μ : ℝ} (hμ : μ ≠ 0)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {α' : ℝ → ℝ} {t : ℝ} (ht : t ∈ I)
    (hα' : ∀ᶠ s in 𝓝 t, α' s = specificAngMom (r s) (v s) / ‖r s‖ ^ 2) :
    HasDerivAt α'
      (-2 * μ / ‖r t‖ ^ 3 * eccentricitySin μ (r t) (v t) +
        transversePerturb (r t) (aT t) / ‖r t‖) t :=
  (hasDerivAt_angularRate_of_perturbed hμ hsol ht).congr_of_eventuallyEq hα'

/-- When `I ∈ 𝓝 t` and `α` is a polar angle differentiable near `t` with derivative `α'`, we have
`α' t = specificAngMom (r t) (v t) / ‖r t‖ ^ 2` and `α'` satisfies the orbital angular
acceleration equation at `t`. -/
theorem hasDerivAt_polarAngle_rate_of_mem_nhds {μ : ℝ} (hμ : μ ≠ 0)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {α α' : ℝ → ℝ} {t : ℝ}
    (ht_mem : I ∈ 𝓝 t) (hα : ∀ᶠ s in 𝓝 t, HasDerivAt α (α' s) s)
    (hdir : ∀ᶠ s in 𝓝 t, ‖r s‖⁻¹ • r s = !₂[Real.cos (α s), Real.sin (α s)]) :
    α' t = specificAngMom (r t) (v t) / ‖r t‖ ^ 2 ∧
      HasDerivAt α'
        (-2 * μ / ‖r t‖ ^ 3 * eccentricitySin μ (r t) (v t) +
          transversePerturb (r t) (aT t) / ‖r t‖) t := by
  have ht : t ∈ I := mem_of_mem_nhds ht_mem
  have hrate : ∀ᶠ s in 𝓝 t, α' s = specificAngMom (r s) (v s) / ‖r s‖ ^ 2 := by
    filter_upwards [ht_mem, hα, hdir.eventually_nhds] with s hs hαs hdirs
    have hpa := (hasDerivAt_polar_angle (hsol.hasDerivAt_pos hs) (hsol.ne_zero hs) hαs hdirs).1
    rwa [specificAngMom_def]
  exact ⟨hrate.self_of_nhds, hasDerivAt_polarAngle_rate_of_eventuallyEq hμ hsol ht hrate⟩

/-- **Eccentricity vector derivative**: along a perturbed two-body trajectory with `μ ≠ 0`,
`s ↦ eccentricityVec μ (r s) (v s)` is differentiable at every `t ∈ I` with derivative
`(2 h a_s / μ) • ê_r - ((‖r‖ v_r a_s + h a_r) / μ) • ê_t`. -/
theorem hasDerivAt_eccentricityVec_of_perturbed {μ : ℝ} (hμ : μ ≠ 0)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ eccentricityVec μ (r s) (v s))
      ((2 * specificAngMom (r t) (v t) * transversePerturb (r t) (aT t) / μ) •
          (‖r t‖⁻¹ • r t) -
        ((‖r t‖ * radialVelocity (r t) (v t) * transversePerturb (r t) (aT t) +
          specificAngMom (r t) (v t) * radialPerturb (r t) (aT t)) / μ) •
          (‖r t‖⁻¹ • rot90 (r t))) t := by
  have hr := hsol.ne_zero ht
  have hrn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hh := hasDerivAt_specificAngMom_of_perturbed hsol ht
  have hrotv : HasDerivAt (fun s ↦ -rot90 (v s)) (-rot90 (-(μ / ‖r t‖ ^ 3) • r t + aT t)) t :=
    (hasDerivAt_rot90 (hsol.hasDerivAt_vel ht)).neg
  have hterm1 : HasDerivAt (fun s ↦ (specificAngMom (r s) (v s) / μ) • (-rot90 (v s)))
      ((specificAngMom (r t) (v t) / μ) • (-rot90 (-(μ / ‖r t‖ ^ 3) • r t + aT t)) +
        (‖r t‖ * transversePerturb (r t) (aT t) / μ) • (-rot90 (v t))) t :=
    (hh.div_const μ).smul hrotv
  have hterm2 := hasDerivAt_inv_norm_smul (hsol.hasDerivAt_pos ht) hr
  have he : HasDerivAt (fun s ↦ eccentricityVec μ (r s) (v s)) _ t :=
    (hterm1.sub hterm2).congr_of_eventuallyEq
      (.of_forall fun s ↦ eccentricityVec_def μ (r s) (v s))
  refine he.congr_deriv ?_
  have hcancel : (specificAngMom (r t) (v t) / μ) • (-rot90 (-(μ / ‖r t‖ ^ 3) • r t + aT t)) -
      (planarCross (r t) (v t) / ‖r t‖ ^ 3) • rot90 (r t) =
      (specificAngMom (r t) (v t) / μ) • (-rot90 (aT t)) := by
    rw [map_add, map_smul, neg_add, smul_add, neg_smul, neg_neg, smul_smul, ← specificAngMom_def]
    have hcoeff : (specificAngMom (r t) (v t) / μ) * (μ / ‖r t‖ ^ 3) =
        specificAngMom (r t) (v t) / ‖r t‖ ^ 3 := by field_simp [hμ, hrn]
    rw [hcoeff, add_sub_cancel_left]
  rw [add_comm, add_sub_assoc, hcancel, add_comm,
    neg_rot90_eq_frame hr (v t), neg_rot90_eq_frame hr (aT t)]
  set e_r : EuclideanSpace ℝ (Fin 2) := ‖r t‖⁻¹ • r t
  set e_t : EuclideanSpace ℝ (Fin 2) := ‖r t‖⁻¹ • rot90 (r t)
  set h := specificAngMom (r t) (v t)
  set vr := radialVelocity (r t) (v t)
  set ar := radialPerturb (r t) (aT t)
  set as := transversePerturb (r t) (aT t)
  have h1 : (h / μ) * as + (‖r t‖ * as / μ) * (h / ‖r t‖) = 2 * h * as / μ := by
    field_simp [hrn, hμ]; ring
  have h2 : (h / μ) * ar + (‖r t‖ * as / μ) * vr = (‖r t‖ * vr * as + h * ar) / μ := by
    field_simp [hμ]; ring
  have har_eq : ⟪r t, aT t⟫_ℝ / ‖r t‖ = ar := rfl
  have has_eq : planarCross (r t) (aT t) / ‖r t‖ = as := rfl
  have hvr_eq : ⟪r t, v t⟫_ℝ / ‖r t‖ = vr := rfl
  have hvt_eq : planarCross (r t) (v t) / ‖r t‖ = h / ‖r t‖ := by
    rw [← specificAngMom_def]
  rw [har_eq, has_eq, hvr_eq, hvt_eq]
  change (h / μ) • (as • e_r - ar • e_t) + (‖r t‖ * as / μ) • ((h / ‖r t‖) • e_r - vr • e_t) =
    (2 * h * as / μ) • e_r - ((‖r t‖ * vr * as + h * ar) / μ) • e_t
  rw [← h1, ← h2]; module

end GaussVectorDerivatives

/-! ### Scalar Gauss variational equations for eccentricity and true anomaly -/

section ScalarGaussVariational

private lemma unit_radial_transverse_inner {r : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0) :
    ⟪‖r‖⁻¹ • r, ‖r‖⁻¹ • r⟫_ℝ = 1 ∧
      ⟪‖r‖⁻¹ • r, ‖r‖⁻¹ • rot90 r⟫_ℝ = 0 ∧
      ⟪‖r‖⁻¹ • rot90 r, ‖r‖⁻¹ • r⟫_ℝ = 0 ∧
      ⟪‖r‖⁻¹ • rot90 r, ‖r‖⁻¹ • rot90 r⟫_ℝ = 1 ∧
      planarCross (‖r‖⁻¹ • r) (‖r‖⁻¹ • rot90 r) = 1 := by
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have h1 : ⟪‖r‖⁻¹ • r, ‖r‖⁻¹ • r⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hrn]
  have h2 : ⟪‖r‖⁻¹ • r, ‖r‖⁻¹ • rot90 r⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_self_rot90, mul_zero, mul_zero]
  have h2' : ⟪‖r‖⁻¹ • rot90 r, ‖r‖⁻¹ • r⟫_ℝ = 0 := by rw [real_inner_comm, h2]
  have h3 : ⟪‖r‖⁻¹ • rot90 r, ‖r‖⁻¹ • rot90 r⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_rot90_rot90, real_inner_self_eq_norm_sq]
    field_simp [hrn]
  have h4 : planarCross (‖r‖⁻¹ • r) (‖r‖⁻¹ • rot90 r) = 1 := by
    rw [planarCross_smul_left, planarCross_smul_right, planarCross_rot90_right,
      real_inner_self_eq_norm_sq]
    field_simp [hrn]
  exact ⟨h1, h2, h2', h3, h4⟩

private lemma eccentricityVec_eq_frame {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)} (hr : r ≠ 0) :
    eccentricityVec μ r v =
      eccentricityCos μ r v • (‖r‖⁻¹ • r) - eccentricitySin μ r v • (‖r‖⁻¹ • rot90 r) := by
  conv_lhs => rw [ortho_decomp_unit hr (eccentricityVec μ r v)]
  rw [eccentricityCos_def, eccentricitySin_def, planarCross_skew r (eccentricityVec μ r v),
    real_inner_comm r (eccentricityVec μ r v), neg_div, neg_smul, ← sub_eq_add_neg]

private lemma eccentricity_deriv_algebra {μ h e cosθ sinθ ar as rvr : ℝ}
    (hμ : μ ≠ 0) (he : e ≠ 0) (h1c : 1 + e * cosθ ≠ 0)
    (hsc : sinθ ^ 2 + cosθ ^ 2 = 1) (hrvr : rvr = h * e * sinθ / (1 + e * cosθ)) :
    (e * cosθ * (2 * h * as / μ) + e * sinθ * ((rvr * as + h * ar) / μ)) / e =
      (h / μ) * (sinθ * ar + (((2 + e * cosθ) * cosθ + e) / (1 + e * cosθ)) * as) := by
  rw [hrvr]
  have hsin : sinθ ^ 2 = 1 - cosθ ^ 2 := by linarith
  field_simp [hμ, he, h1c]
  linear_combination h * e * as * hsin

private lemma trueAnomaly_deriv_algebra {μ h e cosθ sinθ ar as rvr : ℝ}
    (hμ : μ ≠ 0) (he : e ≠ 0) (h1c : 1 + e * cosθ ≠ 0)
    (hrvr : rvr = h * e * sinθ / (1 + e * cosθ)) :
    -((e * cosθ * (-((rvr * as + h * ar) / μ)) +
        e * sinθ * (2 * h * as / μ)) / e ^ 2) =
      (h / (μ * e * (1 + e * cosθ))) *
        ((1 + e * cosθ) * cosθ * ar - (2 + e * cosθ) * sinθ * as) := by
  rw [hrvr]; field_simp [hμ, he, h1c]; ring

private lemma trueAnomaly_cos_sin_of_unit {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    {θ : ℝ} (he : eccentricityVec μ r v ≠ 0)
    (hcos : Real.cos θ = eccentricityCos μ r v / eccentricity μ r v)
    (hsin : Real.sin θ = eccentricitySin μ r v / eccentricity μ r v) :
    eccentricityCos μ r v = eccentricity μ r v * Real.cos θ ∧
      eccentricitySin μ r v = eccentricity μ r v * Real.sin θ := by
  have he_ne : eccentricity μ r v ≠ 0 := by rwa [ne_eq, eccentricity_eq_zero_iff]
  exact ⟨by rw [hcos, mul_div_cancel₀ _ he_ne], by rw [hsin, mul_div_cancel₀ _ he_ne]⟩

private lemma sqrt_coeffs_of_specificAngMom {μ r_norm h c : ℝ}
    (hμ : 0 < μ) (hrn : 0 < r_norm) (hh : 0 < h) (hc : 0 < c)
    (hh2 : h ^ 2 = μ * r_norm * c) :
    h / μ = Real.sqrt (r_norm * c / μ) ∧
      h / (μ * c) = Real.sqrt (r_norm / (μ * c)) ∧
      h / r_norm ^ 2 = Real.sqrt (μ / r_norm ^ 3 * c) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity), hh2]
    field_simp [hμ.ne']
  · rw [← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity), hh2]
    field_simp [hμ.ne', hc.ne']
  · rw [← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt (by positivity), hh2]
    field_simp [hrn.ne']

/-- **Scalar Gauss variational equation for eccentricity** (general nonzero angular momentum):
at any `t ∈ I` with `0 < μ`, `0 < eccentricity μ (r t) (v t)`, and `specificAngMom (r t) (v t) ≠ 0`,
for any angle `θ` matching the true-anomaly projections at `t`, `s ↦ eccentricity μ (r s) (v s)`
has derivative
`(h / μ) * (sin θ * a_r + (((2 + e cos θ) cos θ + e) / (1 + e cos θ)) * a_s)`. -/
theorem hasDerivAt_eccentricity_of_perturbed {μ : ℝ} (hμ : 0 < μ)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I)
    (he_pos : 0 < eccentricity μ (r t) (v t)) (hh : specificAngMom (r t) (v t) ≠ 0)
    {θ : ℝ}
    (hcos : Real.cos θ = eccentricityCos μ (r t) (v t) / eccentricity μ (r t) (v t))
    (hsin : Real.sin θ = eccentricitySin μ (r t) (v t) / eccentricity μ (r t) (v t)) :
    HasDerivAt (fun s ↦ eccentricity μ (r s) (v s))
      ((specificAngMom (r t) (v t) / μ) *
        (Real.sin θ * radialPerturb (r t) (aT t) +
          (((2 + eccentricity μ (r t) (v t) * Real.cos θ) * Real.cos θ +
              eccentricity μ (r t) (v t)) /
            (1 + eccentricity μ (r t) (v t) * Real.cos θ)) *
            transversePerturb (r t) (aT t))) t := by
  have hr := hsol.ne_zero ht
  have hrn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have he_vec : eccentricityVec μ (r t) (v t) ≠ 0 :=
    (eccentricity_eq_zero_iff μ (r t) (v t)).not.mp he_pos.ne'
  have he_der := hasDerivAt_eccentricityVec_of_perturbed hμ.ne' hsol ht
  have he_norm := hasDerivAt_norm_of_ne_zero he_der he_vec
  have he_eq : (fun s ↦ eccentricity μ (r s) (v s)) = fun s ↦ ‖eccentricityVec μ (r s) (v s)‖ :=
    funext fun s ↦ eccentricity_def μ (r s) (v s)
  rw [he_eq]
  refine he_norm.congr_deriv ?_
  obtain ⟨hec, hes⟩ := trueAnomaly_cos_sin_of_unit he_vec hcos hsin
  obtain ⟨h11, h12, h21, h22, -⟩ := unit_radial_transverse_inner hr
  have hinner : ⟪eccentricityVec μ (r t) (v t),
      (2 * specificAngMom (r t) (v t) * transversePerturb (r t) (aT t) / μ) • (‖r t‖⁻¹ • r t) -
        ((‖r t‖ * radialVelocity (r t) (v t) * transversePerturb (r t) (aT t) +
          specificAngMom (r t) (v t) * radialPerturb (r t) (aT t)) / μ) •
          (‖r t‖⁻¹ • rot90 (r t))⟫_ℝ =
      eccentricityCos μ (r t) (v t) *
        (2 * specificAngMom (r t) (v t) * transversePerturb (r t) (aT t) / μ) +
      eccentricitySin μ (r t) (v t) *
        ((‖r t‖ * radialVelocity (r t) (v t) * transversePerturb (r t) (aT t) +
          specificAngMom (r t) (v t) * radialPerturb (r t) (aT t)) / μ) := by
    conv_lhs => rw [eccentricityVec_eq_frame hr]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, h11,
      real_inner_smul_left, real_inner_smul_right, h12,
      real_inner_smul_left, real_inner_smul_right, h21,
      real_inner_smul_left, real_inner_smul_right, h22]
    ring
  have h1c_pos : 0 < 1 + eccentricity μ (r t) (v t) * Real.cos θ := by
    rw [← hec]; exact one_add_eccentricityCos_pos hμ hr hh
  have h1c_eq : 1 + eccentricity μ (r t) (v t) * Real.cos θ =
      specificAngMom (r t) (v t) ^ 2 / (μ * ‖r t‖) := by
    rw [← hec, one_add_eccentricityCos_eq hμ.ne' hr]
  have hrvr : ‖r t‖ * radialVelocity (r t) (v t) =
      specificAngMom (r t) (v t) * eccentricity μ (r t) (v t) * Real.sin θ /
        (1 + eccentricity μ (r t) (v t) * Real.cos θ) := by
    rw [radialVelocity_eq hμ.ne' hr hh, hes, h1c_eq]
    field_simp [hμ.ne', hrn, hh]
  rw [hinner, hec, hes, ← eccentricity_def]
  exact eccentricity_deriv_algebra hμ.ne' he_pos.ne' h1c_pos.ne' (Real.sin_sq_add_cos_sq θ) hrvr

/-- **Scalar Gauss variational equation for eccentricity** in square-root form when `0 < h`. -/
theorem hasDerivAt_eccentricity_of_perturbed_pos {μ : ℝ} (hμ : 0 < μ)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I)
    (he_pos : 0 < eccentricity μ (r t) (v t)) (hh : 0 < specificAngMom (r t) (v t))
    {θ : ℝ}
    (hcos : Real.cos θ = eccentricityCos μ (r t) (v t) / eccentricity μ (r t) (v t))
    (hsin : Real.sin θ = eccentricitySin μ (r t) (v t) / eccentricity μ (r t) (v t)) :
    HasDerivAt (fun s ↦ eccentricity μ (r s) (v s))
      (Real.sqrt (‖r t‖ * (1 + eccentricity μ (r t) (v t) * Real.cos θ) / μ) *
          Real.sin θ * radialPerturb (r t) (aT t) +
        Real.sqrt (‖r t‖ / (μ * (1 + eccentricity μ (r t) (v t) * Real.cos θ))) *
          ((2 + eccentricity μ (r t) (v t) * Real.cos θ) * Real.cos θ +
            eccentricity μ (r t) (v t)) *
          transversePerturb (r t) (aT t)) t := by
  have hr := hsol.ne_zero ht
  have he_vec : eccentricityVec μ (r t) (v t) ≠ 0 :=
    (eccentricity_eq_zero_iff μ (r t) (v t)).not.mp he_pos.ne'
  obtain ⟨hec, -⟩ := trueAnomaly_cos_sin_of_unit he_vec hcos hsin
  have h1c_pos : 0 < 1 + eccentricity μ (r t) (v t) * Real.cos θ := by
    rw [← hec]; exact one_add_eccentricityCos_pos hμ hr hh.ne'
  have hh2 : specificAngMom (r t) (v t) ^ 2 =
      μ * ‖r t‖ * (1 + eccentricity μ (r t) (v t) * Real.cos θ) := by
    have h1 := one_add_eccentricityCos_eq (v := v t) hμ.ne' hr
    rw [hec] at h1
    rw [h1]; field_simp [hμ.ne', (norm_pos_iff.mpr hr).ne']
  obtain ⟨hs1, hs2, -⟩ :=
    sqrt_coeffs_of_specificAngMom hμ (norm_pos_iff.mpr hr) hh h1c_pos hh2
  refine (hasDerivAt_eccentricity_of_perturbed hμ hsol ht he_pos hh.ne' hcos hsin).congr_deriv ?_
  calc (specificAngMom (r t) (v t) / μ) *
        (Real.sin θ * radialPerturb (r t) (aT t) +
          (((2 + eccentricity μ (r t) (v t) * Real.cos θ) * Real.cos θ +
              eccentricity μ (r t) (v t)) /
            (1 + eccentricity μ (r t) (v t) * Real.cos θ)) *
            transversePerturb (r t) (aT t))
      = (specificAngMom (r t) (v t) / μ) * Real.sin θ * radialPerturb (r t) (aT t) +
          (specificAngMom (r t) (v t) / (μ * (1 + eccentricity μ (r t) (v t) * Real.cos θ))) *
            ((2 + eccentricity μ (r t) (v t) * Real.cos θ) * Real.cos θ +
              eccentricity μ (r t) (v t)) *
            transversePerturb (r t) (aT t) := by
        field_simp [hμ.ne', h1c_pos.ne']
    _ = _ := by rw [hs1, hs2]

/-- Existence of a local differentiable true-anomaly lift `θ : ℝ → ℝ` near any `t ∈ I` where
`0 < eccentricity μ (r t) (v t)`. -/
theorem exists_hasDerivAt_trueAnomaly_near {μ : ℝ} (hμ : μ ≠ 0)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I)
    (he_pos : 0 < eccentricity μ (r t) (v t)) :
    ∃ θ : ℝ → ℝ, ∃ θ' : ℝ, HasDerivAt θ θ' t ∧
      ∀ᶠ s in 𝓝 t, eccentricityVec μ (r s) (v s) ≠ 0 ∧
        Real.cos (θ s) = eccentricityCos μ (r s) (v s) / eccentricity μ (r s) (v s) ∧
        Real.sin (θ s) = eccentricitySin μ (r s) (v s) / eccentricity μ (r s) (v s) := by
  have he_vec_t : eccentricityVec μ (r t) (v t) ≠ 0 :=
    (eccentricity_eq_zero_iff μ (r t) (v t)).not.mp he_pos.ne'
  have hr_t := hsol.ne_zero ht
  have he_der := hasDerivAt_eccentricityVec_of_perturbed hμ hsol ht
  have hue := hasDerivAt_inv_norm_smul he_der he_vec_t
  have hur := hasDerivAt_inv_norm_smul (hsol.hasDerivAt_pos ht) hr_t
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    !₂[⟪‖eccentricityVec μ (r s) (v s)‖⁻¹ • eccentricityVec μ (r s) (v s), ‖r s‖⁻¹ • r s⟫_ℝ,
      planarCross (‖eccentricityVec μ (r s) (v s)‖⁻¹ • eccentricityVec μ (r s) (v s))
        (‖r s‖⁻¹ • r s)]
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hz : HasDerivAt z _ t := (((hue.inner ℝ hur).smul_const e₀).add
    ((hasDerivAt_planarCross hue hur).smul_const e₁)).congr_of_eventuallyEq
      (.of_forall fun s ↦ by ext i; fin_cases i <;> simp [z, e₀, e₁])
  have he_ev : ∀ᶠ s in 𝓝 t, eccentricityVec μ (r s) (v s) ≠ 0 :=
    he_der.continuousAt.eventually_ne he_vec_t
  have hr_ev : ∀ᶠ s in 𝓝 t, r s ≠ 0 :=
    (hsol.hasDerivAt_pos ht).continuousAt.eventually_ne hr_t
  have hnorm : ∀ᶠ s in 𝓝 t, ‖z s‖ = 1 := by
    filter_upwards [he_ev, hr_ev] with s hes hrs
    have hue_n : ‖‖eccentricityVec μ (r s) (v s)‖⁻¹ • eccentricityVec μ (r s) (v s)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hes)]
    have hur_n : ‖‖r s‖⁻¹ • r s‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrs)]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow]
    rw [add_comm, planarCross_sq_add_inner_sq, hue_n, hur_n, one_pow, mul_one]
  obtain ⟨θ, θ', hθ, hdir⟩ := exists_hasDerivAt_polar_angle_unitCircle hz hnorm
  refine ⟨θ, θ', hθ, ?_⟩
  filter_upwards [he_ev, hr_ev, hdir] with s hes _ hds
  refine ⟨hes, ?_, ?_⟩
  · have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hds.symm
    simp only [z, Matrix.cons_val_zero] at hc
    rw [hc, real_inner_smul_left, real_inner_smul_right, eccentricityCos_def, eccentricity_def,
      div_eq_mul_inv, div_eq_mul_inv]
    ring
  · have hs := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hds.symm
    have lhs1 : (!₂[Real.cos (θ s), Real.sin (θ s)]) 1 = Real.sin (θ s) := rfl
    have rhs1 : z s 1 = planarCross
        (‖eccentricityVec μ (r s) (v s)‖⁻¹ • eccentricityVec μ (r s) (v s)) (‖r s‖⁻¹ • r s) :=
      rfl
    rw [lhs1, rhs1] at hs
    rw [hs, planarCross_smul_left, planarCross_smul_right, eccentricitySin_def, eccentricity_def,
      div_eq_mul_inv, div_eq_mul_inv]
    ring

/-- **Scalar Gauss variational equation for true anomaly** (general nonzero angular momentum):
along any true anomaly `θ` differentiable at `t` and matching the conic projections near `t`,
`θ̇(t) = h / ‖r‖^2 + (h / (μ e (1 + e cos θ))) [(1 + e cos θ) cos θ a_r - (2 + e cos θ) sin θ a_s]`.
-/
theorem hasDerivAt_trueAnomaly_of_perturbed {μ : ℝ} (hμ : 0 < μ)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {θ : ℝ → ℝ} {θ' t : ℝ} (ht : t ∈ I)
    (he_pos : 0 < eccentricity μ (r t) (v t)) (hh : specificAngMom (r t) (v t) ≠ 0)
    (hθ : HasDerivAt θ θ' t)
    (hcos : ∀ᶠ s in 𝓝 t,
      Real.cos (θ s) = eccentricityCos μ (r s) (v s) / eccentricity μ (r s) (v s))
    (hsin : ∀ᶠ s in 𝓝 t,
      Real.sin (θ s) = eccentricitySin μ (r s) (v s) / eccentricity μ (r s) (v s)) :
    θ' = specificAngMom (r t) (v t) / ‖r t‖ ^ 2 +
      (specificAngMom (r t) (v t) /
        (μ * eccentricity μ (r t) (v t) * (1 + eccentricity μ (r t) (v t) * Real.cos (θ t)))) *
        ((1 + eccentricity μ (r t) (v t) * Real.cos (θ t)) * Real.cos (θ t) *
            radialPerturb (r t) (aT t) -
          (2 + eccentricity μ (r t) (v t) * Real.cos (θ t)) * Real.sin (θ t) *
            transversePerturb (r t) (aT t)) := by
  have hr := hsol.ne_zero ht
  have hrn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have he_vec : eccentricityVec μ (r t) (v t) ≠ 0 :=
    (eccentricity_eq_zero_iff μ (r t) (v t)).not.mp he_pos.ne'
  have he_der := hasDerivAt_eccentricityVec_of_perturbed hμ.ne' hsol ht
  have hue := hasDerivAt_inv_norm_smul he_der he_vec
  have hur := hasDerivAt_inv_norm_smul (hsol.hasDerivAt_pos ht) hr
  let u_e : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ ‖eccentricityVec μ (r s) (v s)‖⁻¹ • eccentricityVec μ (r s) (v s)
  let u_r : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ‖r s‖⁻¹ • r s
  have hcos_ev : ∀ᶠ s in 𝓝 t, ⟪u_e s, u_r s⟫_ℝ = Real.cos (θ s) := by
    filter_upwards [hcos] with s hcs
    simp only [u_e, u_r, hcs, real_inner_smul_left, real_inner_smul_right,
      eccentricityCos_def, eccentricity_def, div_eq_mul_inv]
    ring
  have hsin_ev : ∀ᶠ s in 𝓝 t, planarCross (u_e s) (u_r s) = Real.sin (θ s) := by
    filter_upwards [hsin] with s hss
    simp only [u_e, u_r, hss, planarCross_smul_left, planarCross_smul_right,
      eccentricitySin_def, eccentricity_def, div_eq_mul_inv]
    ring
  have hc_eq := (((Real.hasDerivAt_cos (θ t)).comp t hθ).congr_of_eventuallyEq hcos_ev).unique
    (hue.inner ℝ hur)
  have hs_eq := (((Real.hasDerivAt_sin (θ t)).comp t hθ).congr_of_eventuallyEq hsin_ev).unique
    (hasDerivAt_planarCross hue hur)
  set η : ℝ := specificAngMom (r t) (v t) / ‖r t‖ ^ 2
  set e_der := (2 * specificAngMom (r t) (v t) * transversePerturb (r t) (aT t) / μ) •
      (‖r t‖⁻¹ • r t) -
    ((‖r t‖ * radialVelocity (r t) (v t) * transversePerturb (r t) (aT t) +
      specificAngMom (r t) (v t) * radialPerturb (r t) (aT t)) / μ) •
      (‖r t‖⁻¹ • rot90 (r t))
  set κ : ℝ := planarCross (eccentricityVec μ (r t) (v t)) e_der / eccentricity μ (r t) (v t) ^ 2
  have he_ne : eccentricity μ (r t) (v t) ≠ 0 := he_pos.ne'
  have hc_simp : -Real.sin (θ t) * θ' = -(η - κ) * Real.sin (θ t) := by
    have hinner1 : ⟪(planarCross (eccentricityVec μ (r t) (v t)) e_der /
          ‖eccentricityVec μ (r t) (v t)‖ ^ 3) • rot90 (eccentricityVec μ (r t) (v t)),
          u_r t⟫_ℝ = κ * planarCross (u_e t) (u_r t) := by
      rw [real_inner_smul_left, ← planarCross_def, planarCross_smul_left, ← eccentricity_def]
      dsimp only [κ, u_e]; field_simp [he_ne]
    have hinner2 : ⟪u_e t, (planarCross (r t) (v t) / ‖r t‖ ^ 3) • rot90 (r t)⟫_ℝ =
        -η * planarCross (u_e t) (u_r t) := by
      rw [real_inner_smul_right, inner_rot90_right, ← planarCross_def,
        planarCross_smul_right, ← specificAngMom_def]
      dsimp only [η, u_r]; field_simp [hrn]
    rw [hc_eq, hinner1, hinner2, hsin_ev.self_of_nhds]; ring
  have hs_simp : Real.cos (θ t) * θ' = (η - κ) * Real.cos (θ t) := by
    have hcross1 : planarCross ((planarCross (eccentricityVec μ (r t) (v t)) e_der /
          ‖eccentricityVec μ (r t) (v t)‖ ^ 3) • rot90 (eccentricityVec μ (r t) (v t)))
          (u_r t) = -κ * ⟪u_e t, u_r t⟫_ℝ := by
      rw [planarCross_smul_left, planarCross_rot90_left, real_inner_smul_left, ← eccentricity_def]
      dsimp only [κ, u_e]; field_simp [he_ne]
    have hcross2 : planarCross (u_e t) ((planarCross (r t) (v t) / ‖r t‖ ^ 3) • rot90 (r t)) =
        η * ⟪u_e t, u_r t⟫_ℝ := by
      rw [planarCross_smul_right, planarCross_rot90_right, real_inner_smul_right,
        ← specificAngMom_def]
      dsimp only [η, u_r]; field_simp [hrn]
    rw [hs_eq, hcross1, hcross2, hcos_ev.self_of_nhds]; ring
  have hθ'_eq : θ' = η - κ := by
    calc θ' = (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * θ' := by
          rw [Real.cos_sq_add_sin_sq, one_mul]
      _ = Real.cos (θ t) * (Real.cos (θ t) * θ') - Real.sin (θ t) * (-Real.sin (θ t) * θ') := by
          ring
      _ = (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * (η - κ) := by
          rw [hc_simp, hs_simp]; ring
      _ = η - κ := by rw [Real.cos_sq_add_sin_sq, one_mul]
  obtain ⟨hec, hes⟩ := trueAnomaly_cos_sin_of_unit he_vec hcos.self_of_nhds hsin.self_of_nhds
  obtain ⟨-, -, -, -, hcr12⟩ := unit_radial_transverse_inner hr
  have hcr21 : planarCross (‖r t‖⁻¹ • rot90 (r t)) (‖r t‖⁻¹ • r t) = -1 := by
    rw [planarCross_skew, hcr12]
  have hcross_e : planarCross (eccentricityVec μ (r t) (v t)) e_der =
      eccentricityCos μ (r t) (v t) *
        (-((‖r t‖ * radialVelocity (r t) (v t) * transversePerturb (r t) (aT t) +
          specificAngMom (r t) (v t) * radialPerturb (r t) (aT t)) / μ)) +
      eccentricitySin μ (r t) (v t) *
        (2 * specificAngMom (r t) (v t) * transversePerturb (r t) (aT t) / μ) := by
    dsimp only [e_der]
    conv_lhs => rw [eccentricityVec_eq_frame hr]
    rw [planarCross_sub_left, planarCross_sub_right, planarCross_sub_right,
      planarCross_smul_left, planarCross_smul_right, planarCross_self, mul_zero, mul_zero,
      planarCross_smul_left, planarCross_smul_right, hcr12,
      planarCross_smul_left, planarCross_smul_right, hcr21,
      planarCross_smul_left, planarCross_smul_right, planarCross_self, mul_zero, mul_zero]
    ring
  have h1c_pos : 0 < 1 + eccentricity μ (r t) (v t) * Real.cos (θ t) := by
    rw [← hec]; exact one_add_eccentricityCos_pos hμ hr hh
  have h1c_eq : 1 + eccentricity μ (r t) (v t) * Real.cos (θ t) =
      specificAngMom (r t) (v t) ^ 2 / (μ * ‖r t‖) := by
    rw [← hec, one_add_eccentricityCos_eq hμ.ne' hr]
  have hrvr : ‖r t‖ * radialVelocity (r t) (v t) =
      specificAngMom (r t) (v t) * eccentricity μ (r t) (v t) * Real.sin (θ t) /
        (1 + eccentricity μ (r t) (v t) * Real.cos (θ t)) := by
    rw [radialVelocity_eq hμ.ne' hr hh, hes, h1c_eq]; field_simp [hμ.ne', hrn, hh]
  rw [hθ'_eq, sub_eq_add_neg]
  congr 1
  dsimp only [κ]
  rw [hcross_e, hec, hes]
  exact trueAnomaly_deriv_algebra hμ.ne' he_pos.ne' h1c_pos.ne' hrvr

/-- **Scalar Gauss variational equation for true anomaly** in square-root form when `0 < h`. -/
theorem hasDerivAt_trueAnomaly_of_perturbed_pos {μ : ℝ} (hμ : 0 < μ)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {θ : ℝ → ℝ} {θ' t : ℝ} (ht : t ∈ I)
    (he_pos : 0 < eccentricity μ (r t) (v t)) (hh : 0 < specificAngMom (r t) (v t))
    (hθ : HasDerivAt θ θ' t)
    (hcos : ∀ᶠ s in 𝓝 t,
      Real.cos (θ s) = eccentricityCos μ (r s) (v s) / eccentricity μ (r s) (v s))
    (hsin : ∀ᶠ s in 𝓝 t,
      Real.sin (θ s) = eccentricitySin μ (r s) (v s) / eccentricity μ (r s) (v s)) :
    θ' = Real.sqrt (μ / ‖r t‖ ^ 3 * (1 + eccentricity μ (r t) (v t) * Real.cos (θ t))) +
      (eccentricity μ (r t) (v t))⁻¹ *
        Real.sqrt (‖r t‖ / (μ * (1 + eccentricity μ (r t) (v t) * Real.cos (θ t)))) *
        ((1 + eccentricity μ (r t) (v t) * Real.cos (θ t)) * Real.cos (θ t) *
            radialPerturb (r t) (aT t) -
          (2 + eccentricity μ (r t) (v t) * Real.cos (θ t)) * Real.sin (θ t) *
            transversePerturb (r t) (aT t)) := by
  have hr := hsol.ne_zero ht
  have he_vec : eccentricityVec μ (r t) (v t) ≠ 0 :=
    (eccentricity_eq_zero_iff μ (r t) (v t)).not.mp he_pos.ne'
  obtain ⟨hec, -⟩ := trueAnomaly_cos_sin_of_unit he_vec hcos.self_of_nhds hsin.self_of_nhds
  have h1c_pos : 0 < 1 + eccentricity μ (r t) (v t) * Real.cos (θ t) := by
    rw [← hec]; exact one_add_eccentricityCos_pos hμ hr hh.ne'
  have hh2 : specificAngMom (r t) (v t) ^ 2 =
      μ * ‖r t‖ * (1 + eccentricity μ (r t) (v t) * Real.cos (θ t)) := by
    have h1 := one_add_eccentricityCos_eq (v := v t) hμ.ne' hr
    rw [hec] at h1
    rw [h1]; field_simp [hμ.ne', (norm_pos_iff.mpr hr).ne']
  obtain ⟨-, hs2, hs1⟩ :=
    sqrt_coeffs_of_specificAngMom hμ (norm_pos_iff.mpr hr) hh h1c_pos hh2
  rw [hasDerivAt_trueAnomaly_of_perturbed hμ hsol ht he_pos hh.ne' hθ hcos hsin, hs1]
  congr 1
  have hfac : specificAngMom (r t) (v t) /
      (μ * eccentricity μ (r t) (v t) * (1 + eccentricity μ (r t) (v t) * Real.cos (θ t))) =
      (eccentricity μ (r t) (v t))⁻¹ *
        (specificAngMom (r t) (v t) / (μ * (1 + eccentricity μ (r t) (v t) * Real.cos (θ t)))) := by
    field_simp [he_pos.ne', hμ.ne', h1c_pos.ne']
  rw [hfac, hs2]

end ScalarGaussVariational

/-! ### Circular-orbit perturbation obstruction and isolated apsides -/

section ObstructionsAndApsides

private lemma eq_of_hasDerivWithinAt_zero_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {J : Set ℝ} (hJ : J.OrdConnected)
    (hf : ∀ τ ∈ J, HasDerivWithinAt f 0 J τ)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : f t = f s := by
  have hle_eq : ∀ {a b : ℝ}, a ∈ J → b ∈ J → a ≤ b → f b = f a := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ J := hJ.out ha hb
    have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hf τ (hsub hτ)).mono hsub) (fun _ _ ↦ by rw [norm_zero])
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [zero_mul] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
  rcases le_total s t with hst | hts
  · exact hle_eq hs ht hst
  · exact (hle_eq ht hs hts).symm

/-- **Circular-orbit perturbation obstruction**: if `e(t) = 0` identically on a nondegenerate
order-connected subinterval `J ⊆ I` of a perturbed two-body trajectory with `0 < μ`, then
every perturbation component vanishes identically on `J` (`a_s = 0`, `a_r = 0`, `aT = 0`),
`h(t)^2 = μ ‖r(t)‖` and `h(t) ≠ 0`, and the orbital radius `‖r(t)‖` is constant on `J`. -/
theorem circular_obstruction_of_perturbed {μ : ℝ} (hμ : 0 < μ)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I J : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) (hJI : J ⊆ I)
    (hJ_ord : J.OrdConnected) (hJ_nontriv : J.Nontrivial)
    (he_zero : ∀ t ∈ J, eccentricity μ (r t) (v t) = 0) :
    ∀ t ∈ J, transversePerturb (r t) (aT t) = 0 ∧ radialPerturb (r t) (aT t) = 0 ∧
      aT t = 0 ∧ specificAngMom (r t) (v t) ^ 2 = μ * ‖r t‖ ∧
      specificAngMom (r t) (v t) ≠ 0 ∧ ∀ t₁ ∈ J, ∀ t₂ ∈ J, ‖r t₁‖ = ‖r t₂‖ := by
  have hJ_conv : Convex ℝ J := hJ_ord.convex
  have hJ_uniq : UniqueDiffOn ℝ J :=
    uniqueDiffOn_convex hJ_conv (hJ_conv.nontrivial_iff_nonempty_interior.mp hJ_nontriv)
  have hrad_zero : ∀ t ∈ J, radialVelocity (r t) (v t) = 0 ∧
      specificAngMom (r t) (v t) ^ 2 = μ * ‖r t‖ ∧ specificAngMom (r t) (v t) ≠ 0 := by
    intro t ht
    have hr := hsol.ne_zero (hJI ht)
    have hrn_pos : 0 < ‖r t‖ := norm_pos_iff.mpr hr
    have he_vec : eccentricityVec μ (r t) (v t) = 0 :=
      (eccentricity_eq_zero_iff μ (r t) (v t)).mp (he_zero t ht)
    have hcos : eccentricityCos μ (r t) (v t) = 0 := by
      rw [eccentricityCos_def, he_vec, inner_zero_left, zero_div]
    have hsin : eccentricitySin μ (r t) (v t) = 0 := by
      rw [eccentricitySin_def, he_vec, planarCross_zero_left, zero_div]
    have hh2 : specificAngMom (r t) (v t) ^ 2 = μ * ‖r t‖ := by
      have h1 := one_add_eccentricityCos_eq (v := v t) hμ.ne' hr
      rw [hcos, add_zero] at h1
      exact (div_eq_one_iff_eq (mul_ne_zero hμ.ne' hrn_pos.ne')).mp h1.symm
    have hh_ne : specificAngMom (r t) (v t) ≠ 0 := by
      intro hh0; rw [hh0, zero_pow two_ne_zero] at hh2; linarith [mul_pos hμ hrn_pos]
    exact ⟨by rw [radialVelocity_eq hμ.ne' hr hh_ne, hsin, mul_zero], hh2, hh_ne⟩
  have hconst_norm : ∀ t₁ ∈ J, ∀ t₂ ∈ J, ‖r t₁‖ = ‖r t₂‖ := by
    intro t₁ ht₁ t₂ ht₂
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    refine eq_of_hasDerivWithinAt_zero_on (f := fun s ↦ ‖r s‖ ^ 2) hJ_ord (fun τ hτ ↦ ?_) ht₂ ht₁
    have hder : HasDerivWithinAt (fun s ↦ ‖r s‖ ^ 2)
        (2 * ‖r τ‖ * radialVelocity (r τ) (v τ)) J τ :=
      (hasDerivAt_norm_sq_of_perturbed hsol (hJI hτ)).hasDerivWithinAt
    rwa [(hrad_zero τ hτ).1, mul_zero] at hder
  intro t ht
  have hr := hsol.ne_zero (hJI ht)
  obtain ⟨hvr, hh2, hh_ne⟩ := hrad_zero t ht
  have he_vec_zero_on : ∀ s ∈ J, eccentricityVec μ (r s) (v s) = 0 :=
    fun s hs ↦ (eccentricity_eq_zero_iff μ (r s) (v s)).mp (he_zero s hs)
  have hzero_deriv : HasDerivWithinAt (fun s ↦ eccentricityVec μ (r s) (v s)) 0 J t :=
    (hasDerivWithinAt_const t J (0 : EuclideanSpace ℝ (Fin 2))).congr
      (fun s hs ↦ he_vec_zero_on s hs) (he_vec_zero_on t ht)
  have hvec_eq : (2 * specificAngMom (r t) (v t) * transversePerturb (r t) (aT t) / μ) •
        (‖r t‖⁻¹ • r t) -
      ((‖r t‖ * radialVelocity (r t) (v t) * transversePerturb (r t) (aT t) +
        specificAngMom (r t) (v t) * radialPerturb (r t) (aT t)) / μ) •
        (‖r t‖⁻¹ • rot90 (r t)) = 0 :=
    (hJ_uniq t ht).eq_deriv J
      (hasDerivAt_eccentricityVec_of_perturbed hμ.ne' hsol (hJI ht)).hasDerivWithinAt hzero_deriv
  rw [hvr, mul_zero, zero_mul, zero_add] at hvec_eq
  obtain ⟨h11, h12, h21, h22, -⟩ := unit_radial_transverse_inner hr
  have has_eq : transversePerturb (r t) (aT t) = 0 := by
    have hin := congrArg (fun x ↦ ⟪‖r t‖⁻¹ • r t, x⟫_ℝ) hvec_eq
    rw [inner_zero_right, inner_sub_right, real_inner_smul_right, h11,
      real_inner_smul_right, h12, mul_zero, mul_one, sub_zero, ← div_mul_eq_mul_div] at hin
    exact (mul_eq_zero.mp hin).resolve_left
      (div_ne_zero (mul_ne_zero two_ne_zero hh_ne) hμ.ne')
  have har_eq : radialPerturb (r t) (aT t) = 0 := by
    have hin := congrArg (fun x ↦ ⟪‖r t‖⁻¹ • rot90 (r t), x⟫_ℝ) hvec_eq
    rw [inner_zero_right, inner_sub_right, real_inner_smul_right, h21,
      real_inner_smul_right, h22, mul_zero, zero_sub, mul_one, neg_eq_zero,
      ← div_mul_eq_mul_div] at hin
    exact (mul_eq_zero.mp hin).resolve_left (div_ne_zero hh_ne hμ.ne')
  have haT_eq : aT t = 0 := by
    rw [eq_radialPerturb_smul_add_transversePerturb_smul hr (aT t), har_eq, has_eq,
      zero_smul, zero_smul, add_zero]
  exact ⟨has_eq, har_eq, haT_eq, hh2, hh_ne, hconst_norm⟩

/-- **Isolated apsides under radial-free forcing**: if at `t₀ ∈ I` we have `a_r(t₀) = 0`,
`0 < h(t₀)`, `0 < e(t₀)`, and a local differentiable true anomaly `θ` satisfies `sin (θ t₀) = 0`,
then `θ' = √(μ / ‖r t₀‖^3 * (1 + e cos θ)) = h / ‖r t₀‖^2 > 0`, and consequently `sin (θ t) ≠ 0`
on a punctured neighborhood `0 < |t - t₀| < δ`. -/
theorem isolated_apsis_of_perturbed {μ : ℝ} (hμ : 0 < μ)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) {θ : ℝ → ℝ} {θ' t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (har : radialPerturb (r t₀) (aT t₀) = 0) (hh : 0 < specificAngMom (r t₀) (v t₀))
    (he_pos : 0 < eccentricity μ (r t₀) (v t₀))
    (hθ : HasDerivAt θ θ' t₀)
    (hcos : ∀ᶠ s in 𝓝 t₀,
      Real.cos (θ s) = eccentricityCos μ (r s) (v s) / eccentricity μ (r s) (v s))
    (hsin : ∀ᶠ s in 𝓝 t₀,
      Real.sin (θ s) = eccentricitySin μ (r s) (v s) / eccentricity μ (r s) (v s))
    (hsin0 : Real.sin (θ t₀) = 0) :
    θ' = Real.sqrt (μ / ‖r t₀‖ ^ 3 * (1 + eccentricity μ (r t₀) (v t₀) * Real.cos (θ t₀))) ∧
      θ' = specificAngMom (r t₀) (v t₀) / ‖r t₀‖ ^ 2 ∧
      0 < θ' ∧
      ∃ δ > 0, ∀ t, 0 < |t - t₀| → |t - t₀| < δ → Real.sin (θ t) ≠ 0 := by
  have hrn : ‖r t₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hsol.ne_zero ht₀)
  have hθ'_pos_form := hasDerivAt_trueAnomaly_of_perturbed_pos hμ hsol ht₀ he_pos hh hθ hcos hsin
  have hθ'_gen := hasDerivAt_trueAnomaly_of_perturbed hμ hsol ht₀ he_pos hh.ne' hθ hcos hsin
  rw [har, hsin0, mul_zero, mul_zero, zero_mul, sub_zero, mul_zero, add_zero]
    at hθ'_pos_form hθ'_gen
  have hθ'_pos : 0 < θ' := by rw [hθ'_gen]; exact div_pos hh (sq_pos_of_ne_zero hrn)
  have hev_ne : ∀ᶠ t in 𝓝[≠] t₀, 0 < |θ t - θ t₀| := by
    filter_upwards [hθ.tendsto_slope (isOpen_Ioi.mem_nhds hθ'_pos)] with t ht
    change 0 < slope θ t₀ t at ht
    rw [slope_def_field, div_pos_iff] at ht
    rcases ht with ⟨hnum, _⟩ | ⟨hnum, _⟩ <;>
      exact abs_pos.mpr (by linarith)
  have hev_lt : ∀ᶠ t in 𝓝 t₀, |θ t - θ t₀| < Real.pi :=
    (hθ.continuousAt.sub continuousAt_const).abs.eventually
      (isOpen_Iio.mem_nhds (by simpa using Real.pi_pos))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k * Real.pi = θ t₀ := Real.sin_eq_zero_iff.mp hsin0
  rw [nhdsWithin, Filter.eventually_inf_principal] at hev_ne
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hev_ne
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_lt
  refine ⟨hθ'_pos_form, hθ'_gen, hθ'_pos, min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t hpos hlt ↦ ?_⟩
  have h1 : 0 < |θ t - θ t₀| :=
    hδ₁ (mem_ball_iff_norm.mpr (lt_of_lt_of_le hlt (min_le_left _ _)))
      (sub_ne_zero.mp (abs_pos.mp hpos))
  have h2 : |θ t - θ t₀| < Real.pi :=
    hδ₂ (mem_ball_iff_norm.mpr (lt_of_lt_of_le hlt (min_le_right _ _)))
  intro hsin_t
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin_t
  have hdiff : θ t - θ t₀ = ((m - k : ℤ) : ℝ) * Real.pi := by rw [← hm, ← hk]; push_cast; ring
  have hmk_ne : m ≠ k := by
    intro heq; rw [heq, sub_self, Int.cast_zero, zero_mul] at hdiff; simp [hdiff] at h1
  have habs_ge : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmk_ne)
  have hge_pi : Real.pi ≤ |θ t - θ t₀| := by
    rw [hdiff, abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi = 1 * Real.pi := (one_mul _).symm
      _ ≤ |((m - k : ℤ) : ℝ)| * Real.pi := by gcongr
  linarith

/-- Interval corollary of isolated apsides (projection form): if `a_r = 0`, `0 < h`, and `0 < e`
on a nondegenerate order-connected subinterval `J ⊆ I`, then `eccentricitySin` cannot vanish
identically on `J`. -/
theorem not_forall_eccentricitySin_eq_zero_of_perturbed {μ : ℝ} (hμ : 0 < μ)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I J : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) (hJI : J ⊆ I)
    (hJ_ord : J.OrdConnected) (hJ_nontriv : J.Nontrivial)
    (har : ∀ t ∈ J, radialPerturb (r t) (aT t) = 0)
    (hh : ∀ t ∈ J, 0 < specificAngMom (r t) (v t))
    (he_pos : ∀ t ∈ J, 0 < eccentricity μ (r t) (v t)) :
    ¬ ∀ t ∈ J, eccentricitySin μ (r t) (v t) = 0 := by
  intro hzero
  obtain ⟨a, ha, b, hb, hab⟩ := hJ_nontriv
  have hinterior : ∃ t₀, t₀ ∈ interior J ∧ t₀ ∈ J := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a + b) / 2, interior_mono (hJ_ord.out ha hb)
        (by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩),
        hJ_ord.out ha hb ⟨by linarith, by linarith⟩⟩
    · exact ⟨(b + a) / 2, interior_mono (hJ_ord.out hb ha)
        (by rw [interior_Icc]; exact ⟨by linarith, by linarith⟩),
        hJ_ord.out hb ha ⟨by linarith, by linarith⟩⟩
  obtain ⟨t₀, ht₀_int, ht₀⟩ := hinterior
  obtain ⟨θ, θ', hθ, hev⟩ :=
    exists_hasDerivAt_trueAnomaly_near hμ.ne' hsol (hJI ht₀) (he_pos t₀ ht₀)
  have hcos := hev.mono fun _ h ↦ h.2.1
  have hsin := hev.mono fun _ h ↦ h.2.2
  have hsin0 : Real.sin (θ t₀) = 0 := by rw [hsin.self_of_nhds, hzero t₀ ht₀, zero_div]
  obtain ⟨-, -, -, δ, hδ_pos, hδ⟩ := isolated_apsis_of_perturbed hμ hsol (hJI ht₀)
    (har t₀ ht₀) (hh t₀ ht₀) (he_pos t₀ ht₀) hθ hcos hsin hsin0
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht₀_int)
  have hsin_t : ∀ᶠ s in 𝓝 t₀, s ∈ J → Real.sin (θ s) = 0 :=
    hsin.mono fun s hs hsJ ↦ by rw [hs, hzero s hsJ, zero_div]
  obtain ⟨γ, hγ_pos, hγ⟩ :=
    Metric.eventually_nhds_iff.mp (hsin_t.and (Metric.ball_mem_nhds t₀ hε_pos))
  let η : ℝ := min (δ / 2) (γ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hγ_pos)
  obtain ⟨h1, h2⟩ := hγ (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hγ_pos))
  exact hδ (t₀ + η) (by rw [add_sub_cancel_left, abs_of_pos hη_pos]; exact hη_pos)
    (by
      rw [add_sub_cancel_left, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    (h1 (hε h2))

/-- Interval corollary of isolated apsides along a fixed true-anomaly function `θ`: if
`a_r = 0`, `0 < h`, `0 < e` on `J`, then `sin ∘ θ` cannot vanish identically on `J`. -/
theorem not_forall_sin_eq_zero_of_trueAnomaly {μ : ℝ} (hμ : 0 < μ)
    {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)} {I J : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v aT I) (hJI : J ⊆ I)
    (hJ_ord : J.OrdConnected) (hJ_nontriv : J.Nontrivial)
    (har : ∀ t ∈ J, radialPerturb (r t) (aT t) = 0)
    (hh : ∀ t ∈ J, 0 < specificAngMom (r t) (v t))
    (he_pos : ∀ t ∈ J, 0 < eccentricity μ (r t) (v t))
    {θ : ℝ → ℝ} (hsin : ∀ t ∈ J,
      Real.sin (θ t) = eccentricitySin μ (r t) (v t) / eccentricity μ (r t) (v t)) :
    ¬ ∀ t ∈ J, Real.sin (θ t) = 0 := by
  intro hzero
  apply not_forall_eccentricitySin_eq_zero_of_perturbed hμ hsol hJI hJ_ord hJ_nontriv har hh he_pos
  intro t ht
  have h1 := hzero t ht
  rw [hsin t ht, div_eq_zero_iff] at h1
  exact h1.resolve_right (he_pos t ht).ne'

end ObstructionsAndApsides

end Dynamics
