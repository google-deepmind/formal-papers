module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Isothermal Compressible Pipe Flow Foundations

Foundational theory, proved under standard Lean axioms, for 1D parabolic isothermal Euler flow in
rigid inclined pipes: pipe geometry and signed quadratic flux, ideal isothermal equation of state
and acoustic non-dimensionalization, endpoint flux average/difference isomorphism,
removable-singularity exponential relative slope, 3-way acoustic non-dimensionalization `List.TFAE`
with `HasDerivAt` chain-rule bridge, exact spatial integrating-factor balance, horizontal limit,
trapezoidal and midpoint quadrature bridges (`intervalIntegral.trapezoidalRule`,
`PaperLib.Quadrature.compositeMidpointSum`), multi-segment horizontal/inclined series
telescoping, and non-vacuity witnesses on `ℝ`.

## Main definitions

* `PaperLib.IsothermalFlow.pipeArea`, `PaperLib.IsothermalFlow.massFlowRate`,
  `PaperLib.IsothermalFlow.signedSq`, `PaperLib.IsothermalFlow.signedSqrt`,
  `PaperLib.IsothermalFlow.signedSqOrderIso`: circular cross-sectional area, mass flow rate, and
  odd signed-quadratic order isomorphism `ℝ ≃o ℝ`.
* `PaperLib.IsothermalFlow.isothermalPressure`, `PaperLib.IsothermalFlow.isothermalDensity`,
  `PaperLib.IsothermalFlow.isothermalPressureLinearEquiv`, `PaperLib.IsothermalFlow.refDensity`,
  `PaperLib.IsothermalFlow.refMassFlux`, `PaperLib.IsothermalFlow.refTime`,
  `PaperLib.IsothermalFlow.nondimScale`, `PaperLib.IsothermalFlow.nondimLinearEquiv`: ideal
  isothermal EOS and acoustic scaling equivalences.
* `PaperLib.IsothermalFlow.avgFlux`, `PaperLib.IsothermalFlow.diffFlux`,
  `PaperLib.IsothermalFlow.inletOfAvgDiff`, `PaperLib.IsothermalFlow.outletOfAvgDiff`,
  `PaperLib.IsothermalFlow.fluxAvgDiffLinearEquiv`: endpoint flux average/difference isomorphism.
* `PaperLib.IsothermalFlow.expRelSlope`, `PaperLib.IsothermalFlow.inclinationBeta`: exponential
  relative slope $\psi(\beta) = (e^\beta - 1)/\beta$ and dimensionless inclination parameter.
* `PaperLib.IsothermalFlow.IsDimIsothermalEulerAt`,
  `PaperLib.IsothermalFlow.IsNondimHatEulerAt`,
  `PaperLib.IsothermalFlow.IsNondimSqDensityEulerAt`: dimensional, non-dimensional hat, and
  squared-density isothermal Euler PDE relations.

## Main results

* `PaperLib.IsothermalFlow.strictMono_signedSq`, `PaperLib.IsothermalFlow.strictMono_signedSqrt`,
  `PaperLib.IsothermalFlow.nondimScale_isothermalPressure_eq`: strict monotonicity and acoustic
  EOS compatibility.
* `PaperLib.IsothermalFlow.expRelSlope_pos`, `PaperLib.IsothermalFlow.expRelSlope_neg_eq`,
  `PaperLib.IsothermalFlow.tendsto_expRelSlope_zero`,
  `PaperLib.IsothermalFlow.continuous_expRelSlope`,
  `PaperLib.IsothermalFlow.integral_exp_mul_div_eq_expRelSlope`,
  `PaperLib.IsothermalFlow.strictMono_expRelSlope`: positivity, reflection, continuity at `0`,
  exponential integral identity, and strict monotonicity of `PaperLib.IsothermalFlow.expRelSlope`.
* `PaperLib.IsothermalFlow.isDimIsothermalEulerAt_iff_isNondimHatEulerAt`,
  `PaperLib.IsothermalFlow.isNondimHatEulerAt_iff_isNondimSqDensityEulerAt`,
  `PaperLib.IsothermalFlow.isothermalEuler_nondim_tfae`,
  `PaperLib.IsothermalFlow.isothermalEuler_hasDerivAt_tfae`: three-way acoustic
  non-dimensionalization equivalence and `HasDerivAt` chain-rule bridge.
* `PaperLib.IsothermalFlow.inclined_sq_density_integral_identity`,
  `PaperLib.IsothermalFlow.inclined_sq_density_balance`,
  `PaperLib.IsothermalFlow.horizontal_sq_density_balance`,
  `PaperLib.IsothermalFlow.tendsto_inclined_sq_density_balance_zero`,
  `PaperLib.IsothermalFlow.trapezoidalRule_mass_balance_of_affine_density`,
  `PaperLib.IsothermalFlow.lumped_mass_balance_of_affine_density`,
  `PaperLib.IsothermalFlow.midpoint_friction_one`,
  `PaperLib.IsothermalFlow.midpoint_friction_affine_one`,
  `PaperLib.IsothermalFlow.midpoint_weighted_friction_one`,
  `PaperLib.IsothermalFlow.horizontal_mesh_sq_density_drop`,
  `PaperLib.IsothermalFlow.expRelSlope_mul_sum_exp`,
  `PaperLib.IsothermalFlow.inclined_uniform_mesh_sq_density_drop`: spatial integrating-factor
  balances, quadrature bridges, and multi-segment series telescoping.

## References

* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Grundlehren der
  mathematischen Wissenschaften, Springer, 2016, doi:10.1007/978-3-662-49451-6.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, doi:10.1017/cbo9780511791253.
* M. K. Banda, M. Herty, and A. Klar, "Coupling conditions for gas networks governed by the
  isothermal Euler equations", *Networks & Heterogeneous Media* (2006),
  doi:10.3934/nhm.2006.1.295.
* M. C. Steinbach, "On PDE solution in transient optimization of gas networks", *Journal of
  Computational and Applied Mathematics* (2006), doi:10.1016/j.cam.2006.04.018.
* M. Gugat and M. Herty, "Existence of classical solutions and feedback stabilization for the flow
  in gas networks", *ESAIM: Control, Optimisation and Calculus of Variations* (2009),
  doi:10.1051/cocv/2009035.
* M. Gugat and M. Dick, "Time-delayed boundary feedback stabilization of the isothermal Euler
  equations with friction", *Mathematical Control & Related Fields* (2011),
  doi:10.3934/mcrf.2011.1.469.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace PaperLib.IsothermalFlow

/-! ### 1. Pipe Geometry and Signed Quadratic Flux -/

section GeometryAndSignedSq

/-- Cross-sectional area $\pi D^2 / 4$ of a circular pipe of diameter `D`. -/
def pipeArea (D : ℝ) : ℝ := Real.pi * D ^ 2 / 4

theorem pipeArea_def (D : ℝ) : pipeArea D = Real.pi * D ^ 2 / 4 := by rfl

@[simp, grind =] theorem pipeArea_zero : pipeArea 0 = 0 := by simp [pipeArea_def]

@[simp, grind =] theorem pipeArea_neg (D : ℝ) : pipeArea (-D) = pipeArea D := by simp [pipeArea_def]

theorem pipeArea_nonneg (D : ℝ) : 0 ≤ pipeArea D := by
  rw [pipeArea_def]; have := Real.pi_pos.le; positivity

theorem pipeArea_pos {D : ℝ} (hD : D ≠ 0) : 0 < pipeArea D := by
  rw [pipeArea_def]; have := Real.pi_pos; have := sq_pos_of_ne_zero hD; positivity

@[simp, grind =] theorem pipeArea_pos_iff (D : ℝ) : 0 < pipeArea D ↔ D ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h, pipeArea_pos⟩

theorem pipeArea_smul (c D : ℝ) : pipeArea (c * D) = c ^ 2 * pipeArea D := by
  simp only [pipeArea_def]; ring

/-- Mass flow rate $\rho v A(D)$ through a circular pipe of diameter `D`. -/
def massFlowRate (ρ v D : ℝ) : ℝ := ρ * v * pipeArea D

theorem massFlowRate_def (ρ v D : ℝ) : massFlowRate ρ v D = ρ * v * pipeArea D := by rfl

@[simp, grind =] theorem massFlowRate_zero_density (v D : ℝ) : massFlowRate 0 v D = 0 := by
  simp [massFlowRate_def]

@[simp, grind =] theorem massFlowRate_zero_vel (ρ D : ℝ) : massFlowRate ρ 0 D = 0 := by
  simp [massFlowRate_def]

@[simp, grind =] theorem massFlowRate_zero_diam (ρ v : ℝ) : massFlowRate ρ v 0 = 0 := by
  simp [massFlowRate_def]

theorem massFlowRate_div_pipeArea (ρ v : ℝ) {D : ℝ} (hD : D ≠ 0) :
    massFlowRate ρ v D / pipeArea D = ρ * v :=
  mul_div_cancel_right₀ _ (pipeArea_pos hD).ne'

/-- Signed quadratic map $x \mapsto x |x|$ appearing in Darcy–Weisbach friction. -/
def signedSq (x : ℝ) : ℝ := x * |x|

theorem signedSq_def (x : ℝ) : signedSq x = x * |x| := by rfl

@[simp, grind =] theorem signedSq_zero : signedSq 0 = 0 := by simp [signedSq_def]

@[simp, grind =] theorem signedSq_neg (x : ℝ) : signedSq (-x) = -signedSq x := by
  simp [signedSq_def]

theorem signedSq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : signedSq x = x ^ 2 := by
  rw [signedSq_def, abs_of_nonneg hx, sq]

theorem signedSq_of_nonpos {x : ℝ} (hx : x ≤ 0) : signedSq x = -(x ^ 2) := by
  rw [signedSq_def, abs_of_nonpos hx]; ring

@[simp, grind =] theorem abs_signedSq (x : ℝ) : |signedSq x| = x ^ 2 := by
  rw [signedSq_def, abs_mul, abs_abs, ← sq, sq_abs]

@[simp, grind =] theorem signedSq_nonneg_iff (x : ℝ) : 0 ≤ signedSq x ↔ 0 ≤ x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedSq_of_nonneg hx]; exact ⟨fun _ ↦ hx, fun _ ↦ sq_nonneg x⟩
  · rw [signedSq_of_nonpos hx.le]; have := sq_pos_of_neg hx; constructor <;> intro <;> linarith

@[simp, grind =] theorem signedSq_nonpos_iff (x : ℝ) : signedSq x ≤ 0 ↔ x ≤ 0 := by
  have h := signedSq_nonneg_iff (-x); rw [signedSq_neg] at h
  exact ⟨fun hx ↦ by linarith [h.mp (by linarith)], fun hx ↦ by linarith [h.mpr (by linarith)]⟩

@[simp, grind =] theorem signedSq_pos_iff (x : ℝ) : 0 < signedSq x ↔ 0 < x := by
  rw [← not_le, signedSq_nonpos_iff, not_le]

@[simp, grind =] theorem signedSq_neg_iff (x : ℝ) : signedSq x < 0 ↔ x < 0 := by
  rw [← not_le, signedSq_nonneg_iff, not_le]

@[simp, grind =] theorem signedSq_eq_zero_iff (x : ℝ) : signedSq x = 0 ↔ x = 0 := by
  simp [signedSq_def]

/-- `signedSq` is strictly increasing on all of `ℝ`. -/
theorem strictMono_signedSq : StrictMono signedSq := by
  intro x y hxy
  rcases le_or_gt 0 x with hx | hx
  · rw [signedSq_of_nonneg hx, signedSq_of_nonneg (hx.trans hxy.le)]; nlinarith
  · rcases le_or_gt 0 y with hy | hy
    · linarith [(signedSq_neg_iff x).mpr hx, (signedSq_nonneg_iff y).mpr hy]
    · rw [signedSq_of_nonpos hx.le, signedSq_of_nonpos hy.le]; nlinarith

theorem signedSq_injective : Function.Injective signedSq := strictMono_signedSq.injective

@[simp, grind =] theorem signedSq_eq_iff {x y : ℝ} : signedSq x = signedSq y ↔ x = y :=
  signedSq_injective.eq_iff

@[simp, grind =] theorem signedSq_le_iff {x y : ℝ} : signedSq x ≤ signedSq y ↔ x ≤ y :=
  strictMono_signedSq.le_iff_le

@[simp, grind =] theorem signedSq_lt_iff {x y : ℝ} : signedSq x < signedSq y ↔ x < y :=
  strictMono_signedSq.lt_iff_lt

theorem signedSq_smul (c x : ℝ) : signedSq (c * x) = signedSq c * signedSq x := by
  rw [signedSq_def, signedSq_def, signedSq_def, abs_mul]; ring

theorem signedSq_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    signedSq (c * x) = c ^ 2 * signedSq x := by rw [signedSq_smul, signedSq_of_nonneg hc]

theorem signedSq_div_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    signedSq (x / c) = signedSq x / c ^ 2 := by
  have hc0 : c ≠ 0 := hc.ne'
  rw [div_eq_mul_inv, mul_comm, signedSq_smul, signedSq_of_nonneg (inv_nonneg.mpr hc.le)]
  field_simp [hc0]

theorem continuous_signedSq : Continuous signedSq :=
  show Continuous (fun x : ℝ ↦ x * |x|) from continuous_id.mul continuous_abs

/-- Odd inverse of `signedSq`: $\sqrt{y}$ for $y \ge 0$ and $-\sqrt{-y}$ for $y < 0$. -/
def signedSqrt (y : ℝ) : ℝ := if 0 ≤ y then Real.sqrt y else -Real.sqrt (-y)

theorem signedSqrt_def (y : ℝ) :
    signedSqrt y = if 0 ≤ y then Real.sqrt y else -Real.sqrt (-y) := by rfl

@[simp, grind =] theorem signedSqrt_zero : signedSqrt 0 = 0 := by simp [signedSqrt_def]

theorem signedSqrt_of_nonneg {y : ℝ} (hy : 0 ≤ y) : signedSqrt y = Real.sqrt y := by
  rw [signedSqrt_def, ite_eq_left_iff]; exact fun h ↦ absurd hy h

theorem signedSqrt_of_nonpos {y : ℝ} (hy : y ≤ 0) : signedSqrt y = -Real.sqrt (-y) := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  · rw [signedSqrt_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hlt)

@[simp, grind =] theorem signedSqrt_neg (y : ℝ) : signedSqrt (-y) = -signedSqrt y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [signedSqrt_of_nonpos hy.le, signedSqrt_of_nonneg (by linarith : 0 ≤ -y), neg_neg]
  · simp
  · rw [signedSqrt_of_nonneg hy.le, signedSqrt_of_nonpos (by linarith : -y ≤ 0), neg_neg]

@[simp, grind =] theorem signedSq_signedSqrt (y : ℝ) : signedSq (signedSqrt y) = y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [signedSqrt_of_nonneg hy, signedSq_of_nonneg (Real.sqrt_nonneg y), Real.sq_sqrt hy]
  · rw [signedSqrt_of_nonpos hy.le, signedSq_neg,
      signedSq_of_nonneg (Real.sqrt_nonneg (-y)), Real.sq_sqrt (by linarith)]; ring

@[simp, grind =] theorem signedSqrt_signedSq (x : ℝ) : signedSqrt (signedSq x) = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedSq_of_nonneg hx, signedSqrt_of_nonneg (sq_nonneg x), Real.sqrt_sq hx]
  · rw [signedSq_of_nonpos hx.le, signedSqrt_neg,
      signedSqrt_of_nonneg (sq_nonneg x), Real.sqrt_sq_eq_abs, abs_of_neg hx, neg_neg]

theorem strictMono_signedSqrt : StrictMono signedSqrt := by
  intro x y hxy; by_contra h
  have hsq := strictMono_signedSq.monotone (not_lt.mp h)
  rw [signedSq_signedSqrt, signedSq_signedSqrt] at hsq; exact not_lt_of_ge hsq hxy

theorem continuous_signedSqrt : Continuous signedSqrt :=
  Continuous.if_le Real.continuous_sqrt (Real.continuous_sqrt.comp continuous_neg).neg
    continuous_const continuous_id fun _ hy ↦ by simp [hy.symm]

/-- Order isomorphism `ℝ ≃o ℝ` realized by `signedSq` with explicit inverse `signedSqrt`. -/
def signedSqOrderIso : ℝ ≃o ℝ where
  toFun := signedSq
  invFun := signedSqrt
  left_inv := signedSqrt_signedSq
  right_inv := signedSq_signedSqrt
  map_rel_iff' := strictMono_signedSq.le_iff_le

@[simp, grind =] theorem signedSqOrderIso_apply (x : ℝ) : signedSqOrderIso x = signedSq x := by rfl

@[simp, grind =] theorem signedSqOrderIso_symm_apply (y : ℝ) :
    signedSqOrderIso.symm y = signedSqrt y := by rfl

end GeometryAndSignedSq

/-! ### 2. Isothermal Equation of State and Acoustic Non-Dimensionalization -/

section EquationOfState

/-- Isothermal ideal-gas pressure $p = a^2 \rho$ for sound speed `a` and density `ρ`. -/
def isothermalPressure (a ρ : ℝ) : ℝ := a ^ 2 * ρ

theorem isothermalPressure_def (a ρ : ℝ) : isothermalPressure a ρ = a ^ 2 * ρ := by rfl

@[simp, grind =] theorem isothermalPressure_zero (a : ℝ) : isothermalPressure a 0 = 0 := by
  simp [isothermalPressure_def]

theorem isothermalPressure_add (a ρ₁ ρ₂ : ℝ) :
    isothermalPressure a (ρ₁ + ρ₂) = isothermalPressure a ρ₁ + isothermalPressure a ρ₂ := by
  simp only [isothermalPressure_def]; ring

theorem isothermalPressure_smul (a c ρ : ℝ) :
    isothermalPressure a (c * ρ) = c * isothermalPressure a ρ := by
  simp only [isothermalPressure_def]; ring

/-- Isothermal density $\rho = p / a^2$ recovered from pressure `p` and sound speed `a`. -/
def isothermalDensity (a p : ℝ) : ℝ := p / a ^ 2

theorem isothermalDensity_def (a p : ℝ) : isothermalDensity a p = p / a ^ 2 := by rfl

@[simp, grind =] theorem isothermalDensity_zero (a : ℝ) : isothermalDensity a 0 = 0 := by
  simp [isothermalDensity_def]

@[simp] theorem isothermalDensity_isothermalPressure {a : ℝ} (ha : a ≠ 0) (ρ : ℝ) :
    isothermalDensity a (isothermalPressure a ρ) = ρ := by
  rw [isothermalDensity_def, isothermalPressure_def, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha)]

@[simp] theorem isothermalPressure_isothermalDensity {a : ℝ} (ha : a ≠ 0) (p : ℝ) :
    isothermalPressure a (isothermalDensity a p) = p := by
  rw [isothermalPressure_def, isothermalDensity_def, mul_div_cancel₀ _ (pow_ne_zero 2 ha)]

/-- Linear equivalence `ℝ ≃ₗ[ℝ] ℝ` given by the isothermal EOS `ρ ↦ a^2 * ρ` (`a ≠ 0`). -/
def isothermalPressureLinearEquiv {a : ℝ} (ha : a ≠ 0) : ℝ ≃ₗ[ℝ] ℝ where
  toFun := isothermalPressure a
  invFun := isothermalDensity a
  map_add' := isothermalPressure_add a
  map_smul' c ρ := by simp only [smul_eq_mul, RingHom.id_apply, isothermalPressure_smul]
  left_inv := isothermalDensity_isothermalPressure ha
  right_inv := isothermalPressure_isothermalDensity ha

@[simp, grind =] theorem isothermalPressureLinearEquiv_apply {a : ℝ} (ha : a ≠ 0) (ρ : ℝ) :
    isothermalPressureLinearEquiv ha ρ = isothermalPressure a ρ := by rfl

@[simp, grind =] theorem isothermalPressureLinearEquiv_symm_apply {a : ℝ} (ha : a ≠ 0) (p : ℝ) :
    (isothermalPressureLinearEquiv ha).symm p = isothermalDensity a p := by rfl

/-- Acoustic reference density $\rho_0 = p_0 / a^2$. -/
def refDensity (p₀ a : ℝ) : ℝ := p₀ / a ^ 2

/-- Acoustic reference mass flux $\varphi_0 = p_0 / a$. -/
def refMassFlux (p₀ a : ℝ) : ℝ := p₀ / a

/-- Acoustic reference time $t_0 = \ell / a$. -/
def refTime (ℓ a : ℝ) : ℝ := ℓ / a

theorem refDensity_def (p₀ a : ℝ) : refDensity p₀ a = p₀ / a ^ 2 := by rfl

theorem refDensity_pos {p₀ a : ℝ} (hp₀ : 0 < p₀) (ha : a ≠ 0) : 0 < refDensity p₀ a :=
  div_pos hp₀ (sq_pos_of_ne_zero ha)

theorem refDensity_ne_zero {p₀ a : ℝ} (hp₀ : p₀ ≠ 0) (ha : a ≠ 0) : refDensity p₀ a ≠ 0 :=
  div_ne_zero hp₀ (pow_ne_zero 2 ha)

theorem refMassFlux_def (p₀ a : ℝ) : refMassFlux p₀ a = p₀ / a := by rfl

theorem refMassFlux_pos {p₀ a : ℝ} (hp₀ : 0 < p₀) (ha : 0 < a) : 0 < refMassFlux p₀ a :=
  div_pos hp₀ ha

theorem refTime_def (ℓ a : ℝ) : refTime ℓ a = ℓ / a := by rfl

theorem refTime_pos {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : 0 < a) : 0 < refTime ℓ a := div_pos hℓ ha

/-- Non-dimensionalization map `x ↦ x / s` relative to a reference scale `s`. -/
def nondimScale (s x : ℝ) : ℝ := x / s

theorem nondimScale_def (s x : ℝ) : nondimScale s x = x / s := by rfl

@[simp, grind =] theorem nondimScale_zero (s : ℝ) : nondimScale s 0 = 0 := by simp [nondimScale_def]

@[simp, grind =] theorem nondimScale_one (x : ℝ) : nondimScale 1 x = x := by simp [nondimScale_def]

theorem nondimScale_self {s : ℝ} (hs : s ≠ 0) : nondimScale s s = 1 := div_self hs

theorem nondimScale_add (s x y : ℝ) : nondimScale s (x + y) = nondimScale s x + nondimScale s y :=
  add_div x y s

theorem nondimScale_smul (s c x : ℝ) : nondimScale s (c * x) = c * nondimScale s x := by
  simp only [nondimScale_def]; ring

theorem mul_nondimScale {s : ℝ} (hs : s ≠ 0) (x : ℝ) : s * nondimScale s x = x :=
  mul_div_cancel₀ x hs

/-- Linear equivalence `ℝ ≃ₗ[ℝ] ℝ` given by `nondimScale s` for a nonzero scale `s`. -/
def nondimLinearEquiv {s : ℝ} (hs : s ≠ 0) : ℝ ≃ₗ[ℝ] ℝ where
  toFun := nondimScale s
  invFun y := s * y
  map_add' := nondimScale_add s
  map_smul' c x := by simp only [smul_eq_mul, RingHom.id_apply, nondimScale_smul]
  left_inv x := mul_nondimScale hs x
  right_inv y := by rw [nondimScale_def, mul_div_cancel_left₀ y hs]

@[simp, grind =] theorem nondimLinearEquiv_apply {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    nondimLinearEquiv hs x = nondimScale s x := by rfl

@[simp, grind =] theorem nondimLinearEquiv_symm_apply {s : ℝ} (hs : s ≠ 0) (y : ℝ) :
    (nondimLinearEquiv hs).symm y = s * y := by rfl

/-- Acoustic compatibility of the isothermal EOS: for `p₀ ≠ 0` and `a ≠ 0`,
`nondimScale p₀ (isothermalPressure a ρ) = nondimScale (refDensity p₀ a) ρ`. -/
theorem nondimScale_isothermalPressure_eq {p₀ a : ℝ} (hp₀ : p₀ ≠ 0) (ha : a ≠ 0) (ρ : ℝ) :
    nondimScale p₀ (isothermalPressure a ρ) = nondimScale (refDensity p₀ a) ρ := by
  rw [nondimScale_def, isothermalPressure_def, nondimScale_def, refDensity_def]
  field_simp [hp₀, ha]

end EquationOfState

/-! ### 3. Endpoint Flux Average/Difference Isomorphism -/

section FluxAvgDiff

/-- Midpoint average flux $(\varphi_{\mathrm{out}} + \varphi_{\mathrm{in}}) / 2$. -/
def avgFlux (φ_in φ_out : ℝ) : ℝ := (φ_out + φ_in) / 2

/-- Half-difference flux $(\varphi_{\mathrm{out}} - \varphi_{\mathrm{in}}) / 2$. -/
def diffFlux (φ_in φ_out : ℝ) : ℝ := (φ_out - φ_in) / 2

/-- Reconstructed inlet flux $\varphi_+ - \varphi_-$ from average and half-difference fluxes. -/
def inletOfAvgDiff (φ_p φ_m : ℝ) : ℝ := φ_p - φ_m

/-- Reconstructed outlet flux $\varphi_+ + \varphi_-$ from average and half-difference fluxes. -/
def outletOfAvgDiff (φ_p φ_m : ℝ) : ℝ := φ_p + φ_m

theorem avgFlux_def (φ_in φ_out : ℝ) : avgFlux φ_in φ_out = (φ_out + φ_in) / 2 := by rfl

theorem diffFlux_def (φ_in φ_out : ℝ) : diffFlux φ_in φ_out = (φ_out - φ_in) / 2 := by rfl

theorem inletOfAvgDiff_def (φ_p φ_m : ℝ) : inletOfAvgDiff φ_p φ_m = φ_p - φ_m := by rfl

theorem outletOfAvgDiff_def (φ_p φ_m : ℝ) : outletOfAvgDiff φ_p φ_m = φ_p + φ_m := by rfl

@[simp, grind =] theorem avgFlux_self (φ : ℝ) : avgFlux φ φ = φ := by rw [avgFlux_def]; ring

@[simp, grind =] theorem diffFlux_self (φ : ℝ) : diffFlux φ φ = 0 := by rw [diffFlux_def]; ring

@[simp, grind =] theorem avgFlux_inletOfAvgDiff_outletOfAvgDiff (φ_p φ_m : ℝ) :
    avgFlux (inletOfAvgDiff φ_p φ_m) (outletOfAvgDiff φ_p φ_m) = φ_p := by
  rw [avgFlux_def, inletOfAvgDiff_def, outletOfAvgDiff_def]; ring

@[simp, grind =] theorem diffFlux_inletOfAvgDiff_outletOfAvgDiff (φ_p φ_m : ℝ) :
    diffFlux (inletOfAvgDiff φ_p φ_m) (outletOfAvgDiff φ_p φ_m) = φ_m := by
  rw [diffFlux_def, inletOfAvgDiff_def, outletOfAvgDiff_def]; ring

@[simp, grind =] theorem inletOfAvgDiff_avgFlux_diffFlux (φ_in φ_out : ℝ) :
    inletOfAvgDiff (avgFlux φ_in φ_out) (diffFlux φ_in φ_out) = φ_in := by
  rw [inletOfAvgDiff_def, avgFlux_def, diffFlux_def]; ring

@[simp, grind =] theorem outletOfAvgDiff_avgFlux_diffFlux (φ_in φ_out : ℝ) :
    outletOfAvgDiff (avgFlux φ_in φ_out) (diffFlux φ_in φ_out) = φ_out := by
  rw [outletOfAvgDiff_def, avgFlux_def, diffFlux_def]; ring

theorem outletOfAvgDiff_sub_inletOfAvgDiff (φ_p φ_m : ℝ) :
    outletOfAvgDiff φ_p φ_m - inletOfAvgDiff φ_p φ_m = 2 * φ_m := by
  rw [outletOfAvgDiff_def, inletOfAvgDiff_def]; ring

theorem outletOfAvgDiff_add_inletOfAvgDiff (φ_p φ_m : ℝ) :
    outletOfAvgDiff φ_p φ_m + inletOfAvgDiff φ_p φ_m = 2 * φ_p := by
  rw [outletOfAvgDiff_def, inletOfAvgDiff_def]; ring

/-- Linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)` mapping endpoint fluxes `(φ_in, φ_out)` to
`(avgFlux φ_in φ_out, diffFlux φ_in φ_out)`. -/
def fluxAvgDiffLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (avgFlux p.1 p.2, diffFlux p.1 p.2)
  invFun q := (inletOfAvgDiff q.1 q.2, outletOfAvgDiff q.1 q.2)
  map_add' p₁ p₂ := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, avgFlux_def, diffFlux_def] <;> ring
  map_smul' c p := by
    apply Prod.ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, avgFlux_def,
        diffFlux_def] <;> ring
  left_inv p := Prod.ext (inletOfAvgDiff_avgFlux_diffFlux p.1 p.2)
    (outletOfAvgDiff_avgFlux_diffFlux p.1 p.2)
  right_inv q := Prod.ext (avgFlux_inletOfAvgDiff_outletOfAvgDiff q.1 q.2)
    (diffFlux_inletOfAvgDiff_outletOfAvgDiff q.1 q.2)

@[simp, grind =] theorem fluxAvgDiffLinearEquiv_apply (p : ℝ × ℝ) :
    fluxAvgDiffLinearEquiv p = (avgFlux p.1 p.2, diffFlux p.1 p.2) := by rfl

@[simp, grind =] theorem fluxAvgDiffLinearEquiv_symm_apply (q : ℝ × ℝ) :
    fluxAvgDiffLinearEquiv.symm q = (inletOfAvgDiff q.1 q.2, outletOfAvgDiff q.1 q.2) := by rfl

end FluxAvgDiff

/-! ### 4. Exponential Relative Slope and Inclination Parameter -/

section ExpRelSlope

/-- Removable-singularity exponential relative slope $\psi(\beta) = (e^\beta - 1) / \beta$
with $\psi(0) = 1$. -/
def expRelSlope (β : ℝ) : ℝ := if β = 0 then 1 else (Real.exp β - 1) / β

theorem expRelSlope_def (β : ℝ) :
    expRelSlope β = if β = 0 then 1 else (Real.exp β - 1) / β := by rfl

@[simp, grind =] theorem expRelSlope_zero : expRelSlope 0 = 1 := by simp [expRelSlope_def]

theorem expRelSlope_of_ne {β : ℝ} (hβ : β ≠ 0) : expRelSlope β = (Real.exp β - 1) / β := by
  rw [expRelSlope_def, ite_eq_right_iff]; exact fun h ↦ absurd h hβ

/-- Clearing the denominator gives `β * expRelSlope β = Real.exp β - 1` for every `β : ℝ`. -/
theorem mul_expRelSlope (β : ℝ) : β * expRelSlope β = Real.exp β - 1 := by
  by_cases hβ : β = 0
  · subst hβ; simp
  · rw [expRelSlope_of_ne hβ, mul_div_cancel₀ _ hβ]

/-- `expRelSlope β` is strictly positive for every real `β`. -/
theorem expRelSlope_pos (β : ℝ) : 0 < expRelSlope β := by
  rcases lt_trichotomy β 0 with hβ | rfl | hβ
  · rw [expRelSlope_of_ne hβ.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hβ)) hβ
  · rw [expRelSlope_zero]; norm_num
  · rw [expRelSlope_of_ne hβ.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hβ)) hβ

theorem expRelSlope_ne_zero (β : ℝ) : expRelSlope β ≠ 0 := (expRelSlope_pos β).ne'

/-- Reflection identity `expRelSlope (-β) = Real.exp (-β) * expRelSlope β` for all `β : ℝ`. -/
theorem expRelSlope_neg_eq (β : ℝ) : expRelSlope (-β) = Real.exp (-β) * expRelSlope β := by
  by_cases hβ : β = 0
  · subst hβ; simp
  · rw [expRelSlope_of_ne (neg_ne_zero.mpr hβ), expRelSlope_of_ne hβ]
    have hmul : Real.exp (-β) * Real.exp β = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hβ]; linarith [hmul]

/-- Limit at the removable singularity: `expRelSlope β → 1` as `β → 0`. -/
theorem tendsto_expRelSlope_zero : Tendsto expRelSlope (nhds 0) (nhds 1) := by
  have hderiv : HasDerivAt Real.exp 1 0 := by
    simpa only [Real.exp_zero] using Real.hasDerivAt_exp 0
  have hwithin : Tendsto expRelSlope (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [expRelSlope_of_ne ht, zero_add, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
  rw [Metric.tendsto_nhds]; intro ε hε
  have h := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hwithin ε hε)
  filter_upwards [h] with t ht
  by_cases ht0 : t = 0
  · subst ht0; simpa [expRelSlope_zero] using hε
  · exact ht ht0

/-- `expRelSlope` is continuous on all of `ℝ`. -/
theorem continuous_expRelSlope : Continuous expRelSlope := by
  rw [continuous_iff_continuousAt]; intro β
  by_cases hβ : β = 0
  · subst hβ; simpa only [ContinuousAt, expRelSlope_zero] using tendsto_expRelSlope_zero
  · have hev : expRelSlope =ᶠ[nhds β] fun t ↦ (Real.exp t - 1) / t := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hβ] with t ht; exact expRelSlope_of_ne ht
    exact ((Real.continuous_exp.continuousAt.sub continuousAt_const).div
      continuousAt_id hβ).congr hev.symm

/-- Exact exponential integral identity: for all `β L : ℝ`,
`∫ x in (0 : ℝ)..L, Real.exp (β * x / L) = L * expRelSlope β`. -/
theorem integral_exp_mul_div_eq_expRelSlope (β L : ℝ) :
    ∫ x in (0 : ℝ)..L, Real.exp (β * x / L) = L * expRelSlope β := by
  by_cases hL : L = 0
  · subst hL; simp
  · by_cases hβ : β = 0
    · subst hβ
      simp only [zero_mul, zero_div, Real.exp_zero, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one, expRelSlope_zero]
    · have hderiv : ∀ x ∈ [[(0 : ℝ), L]],
          HasDerivAt (fun t : ℝ ↦ (L / β) * Real.exp (β * t / L))
            (Real.exp (β * x / L)) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ β * t / L) (β / L) x := by
          simpa only [mul_one] using ((hasDerivAt_id' x).const_mul β).div_const L
        refine (hlin.exp.const_mul (L / β)).congr_deriv ?_; field_simp [hβ, hL]
      have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (β * x / L)) volume 0 L :=
        (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).div_const L)).intervalIntegrable 0 L
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [mul_zero, zero_div, Real.exp_zero, mul_div_cancel_right₀ _ hL,
        expRelSlope_of_ne hβ]
      field_simp [hβ]

theorem integral_exp_mul_unit (β : ℝ) :
    ∫ t in (0 : ℝ)..1, Real.exp (β * t) = expRelSlope β := by
  simpa only [div_one, one_mul] using integral_exp_mul_div_eq_expRelSlope β 1

/-- `expRelSlope` is strictly increasing on `ℝ`. -/
theorem strictMono_expRelSlope : StrictMono expRelSlope := by
  intro β₁ β₂ hβ
  rw [← integral_exp_mul_unit β₁, ← integral_exp_mul_unit β₂]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (fun t ht ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ.le ht.1.le))
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hβ (by norm_num))⟩

/-- Dimensionless inclination parameter $\beta = -2 \ell g_\parallel L / a^2$. -/
def inclinationBeta (ℓ g_par L a : ℝ) : ℝ := -(2 * ℓ * g_par * L / a ^ 2)

theorem inclinationBeta_def (ℓ g_par L a : ℝ) :
    inclinationBeta ℓ g_par L a = -(2 * ℓ * g_par * L / a ^ 2) := by rfl

@[simp, grind =] theorem inclinationBeta_zero_gravity (ℓ L a : ℝ) :
    inclinationBeta ℓ 0 L a = 0 := by simp [inclinationBeta_def]

@[simp, grind =] theorem inclinationBeta_zero_length (ℓ g_par a : ℝ) :
    inclinationBeta ℓ g_par 0 a = 0 := by simp [inclinationBeta_def]

theorem inclinationBeta_neg_gravity (ℓ g_par L a : ℝ) :
    inclinationBeta ℓ (-g_par) L a = -inclinationBeta ℓ g_par L a := by
  simp only [inclinationBeta_def]; ring

theorem inclinationBeta_add_length (ℓ g_par L₁ L₂ a : ℝ) :
    inclinationBeta ℓ g_par (L₁ + L₂) a =
      inclinationBeta ℓ g_par L₁ a + inclinationBeta ℓ g_par L₂ a := by
  simp only [inclinationBeta_def]; ring

theorem inclinationBeta_div_length (ℓ g_par a : ℝ) {L : ℝ} (hL : L ≠ 0) :
    inclinationBeta ℓ g_par L a / L = -(2 * ℓ * g_par / a ^ 2) := by
  rw [inclinationBeta_def]; by_cases ha : a = 0
  · subst ha; simp
  · field_simp [hL, ha]

end ExpRelSlope

/-! ### 5. Parabolic Isothermal Euler PDE and 3-Way Acoustic Non-Dimensionalization -/

section NonDimPDE

/-- Pointwise dimensional parabolic isothermal Euler PDE relation with derivatives
`dρdt = ∂ρ/∂t`, `dφdx = ∂φ/∂x`, and `dpdx = ∂p/∂x`. -/
def IsDimIsothermalEulerAt (a lam D g_par ρ φ p dρdt dφdx dpdx : ℝ) : Prop :=
  dρdt + dφdx = 0 ∧
    dpdx = ρ * g_par - (lam / (2 * D)) * (signedSq φ / ρ) ∧ p = isothermalPressure a ρ

/-- Pointwise non-dimensional hat-variable parabolic isothermal Euler PDE relation. -/
def IsNondimHatEulerAt (ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx : ℝ) : Prop :=
  dφhdx + dρhdt = 0 ∧
    dphdx = (ℓ / a ^ 2) * ρh * g_par - (lam * ℓ / (2 * D)) * (signedSq φh / ρh) ∧ ph = ρh

/-- Pointwise non-dimensional squared-density parabolic isothermal Euler PDE relation. -/
def IsNondimSqDensityEulerAt (ℓ a lam D g_par ρh φh dρhdt dφhdx dρhSqdx : ℝ) : Prop :=
  dφhdx + dρhdt = 0 ∧
    dρhSqdx = (2 * ℓ * g_par / a ^ 2) * ρh ^ 2 - (lam * ℓ / D) * signedSq φh

@[grind =] theorem isDimIsothermalEulerAt_iff (a lam D g_par ρ φ p dρdt dφdx dpdx : ℝ) :
    IsDimIsothermalEulerAt a lam D g_par ρ φ p dρdt dφdx dpdx ↔
      dρdt + dφdx = 0 ∧ dpdx = ρ * g_par - (lam / (2 * D)) * (signedSq φ / ρ) ∧
        p = isothermalPressure a ρ := by rfl

@[grind =] theorem isNondimHatEulerAt_iff
    (ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx : ℝ) :
    IsNondimHatEulerAt ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx ↔
      dφhdx + dρhdt = 0 ∧ dphdx = (ℓ / a ^ 2) * ρh * g_par - (lam * ℓ / (2 * D)) *
        (signedSq φh / ρh) ∧ ph = ρh := by rfl

@[grind =] theorem isNondimSqDensityEulerAt_iff
    (ℓ a lam D g_par ρh φh dρhdt dφhdx dρhSqdx : ℝ) :
    IsNondimSqDensityEulerAt ℓ a lam D g_par ρh φh dρhdt dφhdx dρhSqdx ↔
      dφhdx + dρhdt = 0 ∧
        dρhSqdx = (2 * ℓ * g_par / a ^ 2) * ρh ^ 2 - (lam * ℓ / D) * signedSq φh := by rfl

/-- Equivalence between dimensional and non-dimensional hat-variable isothermal Euler PDE
relations under acoustic scaling (`a > 0`, `p₀ > 0`, `ℓ > 0`, `D > 0`, `ρ ≠ 0`). -/
theorem isDimIsothermalEulerAt_iff_isNondimHatEulerAt
    {ℓ a p₀ lam D g_par ρ φ p dρdt dφdx dpdx : ℝ}
    (ha : 0 < a) (hp₀ : 0 < p₀) (hℓ : 0 < ℓ) (hD : 0 < D) (hρ : ρ ≠ 0) :
    IsDimIsothermalEulerAt a lam D g_par ρ φ p dρdt dφdx dpdx ↔
      IsNondimHatEulerAt ℓ a lam D g_par
        (nondimScale (refDensity p₀ a) ρ) (nondimScale (refMassFlux p₀ a) φ) (nondimScale p₀ p)
        (ℓ * a / p₀ * dρdt) (ℓ * a / p₀ * dφdx) (ℓ / p₀ * dpdx) := by
  have hflux_pos := refMassFlux_pos hp₀ ha
  have hscale_ne : ℓ * a / p₀ ≠ 0 := by positivity
  have hlp_ne : ℓ / p₀ ≠ 0 := (div_pos hℓ hp₀).ne'
  have hcont : dρdt + dφdx = 0 ↔ ℓ * a / p₀ * dφdx + ℓ * a / p₀ * dρdt = 0 := by
    rw [show ℓ * a / p₀ * dφdx + ℓ * a / p₀ * dρdt = (ℓ * a / p₀) * (dρdt + dφdx) by ring,
      mul_eq_zero, or_iff_right hscale_ne]
  have hrhs : ℓ / p₀ * (ρ * g_par - lam / (2 * D) * (signedSq φ / ρ)) =
      ℓ / a ^ 2 * nondimScale (refDensity p₀ a) ρ * g_par - lam * ℓ / (2 * D) *
        (signedSq (nondimScale (refMassFlux p₀ a) φ) / nondimScale (refDensity p₀ a) ρ) := by
    rw [nondimScale_def (refMassFlux p₀ a), signedSq_div_pos hflux_pos,
      nondimScale_def, refDensity_def, refMassFlux_def]
    field_simp [ha.ne', hp₀.ne', hD.ne', hρ]
  have hmom : dpdx = ρ * g_par - lam / (2 * D) * (signedSq φ / ρ) ↔
      ℓ / p₀ * dpdx = ℓ / a ^ 2 * nondimScale (refDensity p₀ a) ρ * g_par - lam * ℓ / (2 * D) *
        (signedSq (nondimScale (refMassFlux p₀ a) φ) / nondimScale (refDensity p₀ a) ρ) := by
    rw [← hrhs]; exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hlp_ne h⟩
  have heos : p = isothermalPressure a ρ ↔ nondimScale p₀ p = nondimScale (refDensity p₀ a) ρ := by
    rw [← nondimScale_isothermalPressure_eq hp₀.ne' ha.ne' ρ, nondimScale_def, nondimScale_def]
    exact ⟨fun h ↦ by rw [h], fun h ↦ (div_left_inj₀ hp₀.ne').mp h⟩
  exact and_congr hcont (and_congr hmom heos)

/-- Equivalence between non-dimensional hat-variable and squared-density PDE relations when
`ph = ρh`, `ρh ≠ 0`, `a ≠ 0`, and `D ≠ 0`. -/
theorem isNondimHatEulerAt_iff_isNondimSqDensityEulerAt
    {ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx : ℝ}
    (ha : a ≠ 0) (hD : D ≠ 0) (hρh : ρh ≠ 0) (hph : ph = ρh) :
    IsNondimHatEulerAt ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx ↔
      IsNondimSqDensityEulerAt ℓ a lam D g_par ρh φh dρhdt dφhdx (2 * ρh * dphdx) := by
  simp only [isNondimHatEulerAt_iff, isNondimSqDensityEulerAt_iff, hph, and_true]
  refine and_congr Iff.rfl ⟨fun h ↦ by rw [h]; field_simp [ha, hD, hρh], fun h ↦ ?_⟩
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hρh) ?_; rw [h]; field_simp [ha, hD, hρh]

/-- **Three-way acoustic non-dimensionalization `TFAE`**: for `a > 0`, `p₀ > 0`, `ℓ > 0`, `D > 0`,
`ρ ≠ 0`, and `p = isothermalPressure a ρ`, the dimensional, non-dimensional hat-variable, and
squared-density isothermal Euler PDE relations are pairwise equivalent. -/
theorem isothermalEuler_nondim_tfae
    {ℓ a p₀ lam D g_par ρ φ p dρdt dφdx dpdx : ℝ}
    (ha : 0 < a) (hp₀ : 0 < p₀) (hℓ : 0 < ℓ) (hD : 0 < D) (hρ : ρ ≠ 0)
    (hp : p = isothermalPressure a ρ) :
    List.TFAE [
      IsDimIsothermalEulerAt a lam D g_par ρ φ p dρdt dφdx dpdx,
      IsNondimHatEulerAt ℓ a lam D g_par
        (nondimScale (refDensity p₀ a) ρ) (nondimScale (refMassFlux p₀ a) φ) (nondimScale p₀ p)
        (ℓ * a / p₀ * dρdt) (ℓ * a / p₀ * dφdx) (ℓ / p₀ * dpdx),
      IsNondimSqDensityEulerAt ℓ a lam D g_par
        (nondimScale (refDensity p₀ a) ρ) (nondimScale (refMassFlux p₀ a) φ)
        (ℓ * a / p₀ * dρdt) (ℓ * a / p₀ * dφdx)
        (2 * nondimScale (refDensity p₀ a) ρ * (ℓ / p₀ * dpdx))
    ] := by
  have hρh : nondimScale (refDensity p₀ a) ρ ≠ 0 :=
    div_ne_zero hρ (refDensity_ne_zero hp₀.ne' ha.ne')
  have hph : nondimScale p₀ p = nondimScale (refDensity p₀ a) ρ := by
    rw [hp, nondimScale_isothermalPressure_eq hp₀.ne' ha.ne']
  tfae_have 1 ↔ 2 := isDimIsothermalEulerAt_iff_isNondimHatEulerAt ha hp₀ hℓ hD hρ
  tfae_have 2 ↔ 3 := isNondimHatEulerAt_iff_isNondimSqDensityEulerAt ha.ne' hD.ne' hρh hph
  tfae_finish

private lemma hasDerivAt_const_mul_id (c x : ℝ) : HasDerivAt (fun s ↦ c * s) c x := by
  simpa only [mul_one] using (hasDerivAt_id' x).const_mul c

/-- Chain-rule derivative of the rescaled density profile in non-dimensional time. -/
theorem hasDerivAt_nondim_time {ρt : ℝ → ℝ} {ℓ a p₀ dρdt tHat : ℝ} (ha : a ≠ 0) (hp₀ : p₀ ≠ 0)
    (hρt : HasDerivAt ρt dρdt (refTime ℓ a * tHat)) :
    HasDerivAt (fun s ↦ nondimScale (refDensity p₀ a) (ρt (refTime ℓ a * s)))
      (ℓ * a / p₀ * dρdt) tHat := by
  refine ((hρt.comp tHat (hasDerivAt_const_mul_id _ tHat)).div_const (refDensity p₀ a)).congr_deriv
    ?_; rw [refTime_def, refDensity_def]; field_simp [ha, hp₀]

/-- Chain-rule derivative of the rescaled mass-flux profile in non-dimensional space. -/
theorem hasDerivAt_nondim_flux {φx : ℝ → ℝ} {ℓ a p₀ dφdx xHat : ℝ} (ha : a ≠ 0) (hp₀ : p₀ ≠ 0)
    (hφx : HasDerivAt φx dφdx (ℓ * xHat)) :
    HasDerivAt (fun s ↦ nondimScale (refMassFlux p₀ a) (φx (ℓ * s)))
      (ℓ * a / p₀ * dφdx) xHat := by
  refine ((hφx.comp xHat (hasDerivAt_const_mul_id _ xHat)).div_const
    (refMassFlux p₀ a)).congr_deriv ?_; rw [refMassFlux_def]; field_simp [ha, hp₀]

/-- Chain-rule derivative of the rescaled pressure profile in non-dimensional space. -/
theorem hasDerivAt_nondim_pressure {px : ℝ → ℝ} {ℓ p₀ dpdx xHat : ℝ}
    (hpx : HasDerivAt px dpdx (ℓ * xHat)) :
    HasDerivAt (fun s ↦ nondimScale p₀ (px (ℓ * s))) (ℓ / p₀ * dpdx) xHat := by
  refine ((hpx.comp xHat (hasDerivAt_const_mul_id _ xHat)).div_const p₀).congr_deriv ?_; ring

/-- Chain-rule derivative of the rescaled squared-density profile in non-dimensional space. -/
theorem hasDerivAt_nondim_sqDensity {ρx : ℝ → ℝ} {ℓ a p₀ dρdx xHat : ℝ} (ha : a ≠ 0) (hp₀ : p₀ ≠ 0)
    (hρx : HasDerivAt ρx dρdx (ℓ * xHat)) :
    HasDerivAt (fun s ↦ (nondimScale (refDensity p₀ a) (ρx (ℓ * s))) ^ 2)
      (2 * nondimScale (refDensity p₀ a) (ρx (ℓ * xHat)) * (ℓ / p₀ * (a ^ 2 * dρdx))) xHat := by
  refine (((hρx.comp xHat (hasDerivAt_const_mul_id _ xHat)).div_const
    (refDensity p₀ a)).pow 2).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, nondimScale_def,
    refDensity_def]; field_simp [ha, hp₀]

/-- `HasDerivAt` chain-rule bridge for `isothermalEuler_nondim_tfae` on differentiable
time/space profiles `ρt, ρx, φx : ℝ → ℝ` with `ρx (ℓ * xHat) ≠ 0`. -/
theorem isothermalEuler_hasDerivAt_tfae {ρt ρx φx : ℝ → ℝ}
    {ℓ a p₀ lam D g_par tHat xHat dρdt dρdx dφdx : ℝ}
    (ha : 0 < a) (hp₀ : 0 < p₀) (hℓ : 0 < ℓ) (hD : 0 < D) (hρ : ρx (ℓ * xHat) ≠ 0)
    (hρt : HasDerivAt ρt dρdt (refTime ℓ a * tHat))
    (hρx : HasDerivAt ρx dρdx (ℓ * xHat)) (hφx : HasDerivAt φx dφdx (ℓ * xHat)) :
    List.TFAE [
      IsDimIsothermalEulerAt a lam D g_par
        (ρx (ℓ * xHat)) (φx (ℓ * xHat)) (isothermalPressure a (ρx (ℓ * xHat)))
        (deriv ρt (refTime ℓ a * tHat)) (deriv φx (ℓ * xHat))
        (deriv (fun s ↦ isothermalPressure a (ρx s)) (ℓ * xHat)),
      IsNondimHatEulerAt ℓ a lam D g_par
        (nondimScale (refDensity p₀ a) (ρx (ℓ * xHat)))
        (nondimScale (refMassFlux p₀ a) (φx (ℓ * xHat)))
        (nondimScale p₀ (isothermalPressure a (ρx (ℓ * xHat))))
        (deriv (fun s ↦ nondimScale (refDensity p₀ a) (ρt (refTime ℓ a * s))) tHat)
        (deriv (fun s ↦ nondimScale (refMassFlux p₀ a) (φx (ℓ * s))) xHat)
        (deriv (fun s ↦ nondimScale p₀ (isothermalPressure a (ρx (ℓ * s)))) xHat),
      IsNondimSqDensityEulerAt ℓ a lam D g_par
        (nondimScale (refDensity p₀ a) (ρx (ℓ * xHat)))
        (nondimScale (refMassFlux p₀ a) (φx (ℓ * xHat)))
        (deriv (fun s ↦ nondimScale (refDensity p₀ a) (ρt (refTime ℓ a * s))) tHat)
        (deriv (fun s ↦ nondimScale (refMassFlux p₀ a) (φx (ℓ * s))) xHat)
        (deriv (fun s ↦ (nondimScale (refDensity p₀ a) (ρx (ℓ * s))) ^ 2) xHat)
    ] := by
  have hp_deriv : HasDerivAt (fun s ↦ isothermalPressure a (ρx s)) (a ^ 2 * dρdx) (ℓ * xHat) :=
    hρx.const_mul (a ^ 2)
  rw [hρt.deriv, hφx.deriv, hp_deriv.deriv,
    (hasDerivAt_nondim_time ha.ne' hp₀.ne' hρt).deriv,
    (hasDerivAt_nondim_flux ha.ne' hp₀.ne' hφx).deriv,
    (hasDerivAt_nondim_pressure hp_deriv).deriv,
    (hasDerivAt_nondim_sqDensity ha.ne' hp₀.ne' hρx).deriv]
  exact isothermalEuler_nondim_tfae (g_par := g_par) (lam := lam) (D := D)
    (ρ := ρx (ℓ * xHat)) (φ := φx (ℓ * xHat)) (p := isothermalPressure a (ρx (ℓ * xHat)))
    (dρdt := dρdt) (dφdx := dφdx) (dpdx := a ^ 2 * dρdx) ha hp₀ hℓ hD hρ rfl

end NonDimPDE

/-! ### 6. Integrating-Factor Lumped Pipe DAE, Quadrature Bridges, and Series Telescoping -/

section LumpedPipeAndTelescoping

/-- **Exact spatial integrating-factor identity**: if `x ↦ ρ x ^ 2` satisfies the squared-density
momentum equation with flux profile `φ` on `[[0, L]]` (`L ≠ 0`) and `x ↦ exp (β * x / L) *
signedSq (φ x)` is interval-integrable on `0..L` (`β = inclinationBeta ℓ g_par L a`), then
`exp β * ρ L ^ 2 - ρ 0 ^ 2 = -(lam * ℓ / D) * ∫ x in 0..L, exp (β * x / L) * signedSq (φ x)`. -/
theorem inclined_sq_density_integral_identity {ρ φ : ℝ → ℝ} {ℓ a lam D g_par L : ℝ} (hL : L ≠ 0)
    (hode : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt (fun s ↦ ρ s ^ 2)
      ((2 * ℓ * g_par / a ^ 2) * ρ x ^ 2 - (lam * ℓ / D) * signedSq (φ x)) x)
    (hint : IntervalIntegrable
      (fun x ↦ Real.exp (inclinationBeta ℓ g_par L a * x / L) * signedSq (φ x)) volume 0 L) :
    Real.exp (inclinationBeta ℓ g_par L a) * ρ L ^ 2 - ρ 0 ^ 2 =
      -(lam * ℓ / D) * ∫ x in (0 : ℝ)..L,
        Real.exp (inclinationBeta ℓ g_par L a * x / L) * signedSq (φ x) := by
  set β : ℝ := inclinationBeta ℓ g_par L a
  have hβ_div := inclinationBeta_div_length ℓ g_par a hL
  have hF : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt (fun s ↦ Real.exp (β * s / L) * ρ s ^ 2)
      (-(lam * ℓ / D) * (Real.exp (β * x / L) * signedSq (φ x))) x := fun x hx ↦ by
    have hlin : HasDerivAt (fun s ↦ β * s / L) (β / L) x :=
      (hasDerivAt_const_mul_id β x).div_const L
    refine (hlin.exp.mul (hode x hx)).congr_deriv ?_; rw [hβ_div]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint.const_mul (-(lam * ℓ / D)))
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul, mul_div_cancel_right₀ _ hL] at hftc
  exact hftc.symm

/-- **Constant-flux spatial balance**: specializing `inclined_sq_density_integral_identity` to
constant flux `φ_p` gives
`exp β * ρ_j ^ 2 - ρ_i ^ 2 = -(lam * ℓ * L / D) * expRelSlope β * signedSq φ_p`. -/
theorem inclined_sq_density_balance {ρ : ℝ → ℝ} {ℓ a lam D g_par L φ_p ρ_i ρ_j : ℝ}
    (hL : L ≠ 0) (hρ₀ : ρ 0 = ρ_i) (hρL : ρ L = ρ_j)
    (hode : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt (fun s ↦ ρ s ^ 2)
      ((2 * ℓ * g_par / a ^ 2) * ρ x ^ 2 - (lam * ℓ / D) * signedSq φ_p) x) :
    Real.exp (inclinationBeta ℓ g_par L a) * ρ_j ^ 2 - ρ_i ^ 2 =
      -(lam * ℓ * L / D) * expRelSlope (inclinationBeta ℓ g_par L a) * signedSq φ_p := by
  set β : ℝ := inclinationBeta ℓ g_par L a
  have hint : IntervalIntegrable (fun x ↦ Real.exp (β * x / L) * signedSq φ_p) volume 0 L :=
    ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const L)).mul
      continuous_const).intervalIntegrable 0 L
  have hid := inclined_sq_density_integral_identity (φ := fun _ ↦ φ_p) hL hode hint
  rw [hρ₀, hρL, intervalIntegral.integral_mul_const,
    integral_exp_mul_div_eq_expRelSlope β L] at hid
  rw [hid]; ring

/-- Horizontal (`g_par = 0`) specialization of `inclined_sq_density_balance`. -/
theorem horizontal_sq_density_balance {ρ : ℝ → ℝ} {ℓ a lam D L φ_p ρ_i ρ_j : ℝ}
    (hL : L ≠ 0) (hρ₀ : ρ 0 = ρ_i) (hρL : ρ L = ρ_j)
    (hode : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt (fun s ↦ ρ s ^ 2) (-(lam * ℓ / D) * signedSq φ_p) x) :
    ρ_j ^ 2 - ρ_i ^ 2 = -(lam * ℓ * L / D) * signedSq φ_p := by
  have hode' : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt (fun s ↦ ρ s ^ 2)
      ((2 * ℓ * 0 / a ^ 2) * ρ x ^ 2 - (lam * ℓ / D) * signedSq φ_p) x := fun x hx ↦ by
    simpa only [mul_zero, zero_div, zero_mul, zero_sub, neg_mul] using hode x hx
  simpa only [inclinationBeta_zero_gravity, Real.exp_zero, one_mul, expRelSlope_zero, mul_one] using
    inclined_sq_density_balance hL hρ₀ hρL hode'

/-- **Horizontal limit** (`β → 0`): the inclined squared-density friction balance residual
converges to the horizontal balance residual `(ρ_j^2 - ρ_i^2) + (lam * ℓ * L / D) * signedSq φ_p`.
-/
theorem tendsto_inclined_sq_density_balance_zero (lam ℓ L D φ_p ρ_i ρ_j : ℝ) :
    Tendsto
      (fun β ↦ (Real.exp β * ρ_j ^ 2 - ρ_i ^ 2) +
        (lam * ℓ * L / D) * expRelSlope β * signedSq φ_p)
      (nhds 0) (nhds ((ρ_j ^ 2 - ρ_i ^ 2) + (lam * ℓ * L / D) * signedSq φ_p)) := by
  have h1 : Tendsto (fun β : ℝ ↦ Real.exp β * ρ_j ^ 2 - ρ_i ^ 2) (nhds 0)
      (nhds (ρ_j ^ 2 - ρ_i ^ 2)) := by
    simpa only [Real.exp_zero, one_mul] using
      ((Real.continuous_exp.tendsto 0).mul_const (ρ_j ^ 2)).sub_const (ρ_i ^ 2)
  have h2 : Tendsto (fun β : ℝ ↦ (lam * ℓ * L / D) * expRelSlope β * signedSq φ_p) (nhds 0)
      (nhds ((lam * ℓ * L / D) * signedSq φ_p)) := by
    simpa only [mul_one] using
      (tendsto_expRelSlope_zero.const_mul (lam * ℓ * L / D)).mul_const (signedSq φ_p)
  exact h1.add h2

/-- Direct trapezoidal quadrature bridge for the mass-conservation integral of an affine
time-derivative profile `x ↦ c * x + d`. -/
theorem trapezoidalRule_mass_balance_of_affine_density {φ : ℝ → ℝ} {c d L : ℝ}
    (hcont : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt φ (-(c * x + d)) x) :
    intervalIntegral.trapezoidalRule (fun x ↦ c * x + d) 0 L = -2 * diffFlux (φ 0) (φ L) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ -(c * x + d)) volume 0 L :=
    ((continuous_const.mul continuous_id).add continuous_const).neg.intervalIntegrable 0 L
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcont hint
  rw [intervalIntegral.integral_neg, ← intervalIntegral.trapezoidalRule_affine c d 0 L] at hftc
  rw [diffFlux_def]; linarith

/-- **Affine-density exact trapezoidal mass balance**: bridged directly to
`intervalIntegral.trapezoidalRule`, giving `L * (dρ_j + dρ_i) = -4 * diffFlux φ_in φ_out`. -/
theorem lumped_mass_balance_of_affine_density {φ : ℝ → ℝ} {c d L dρ_i dρ_j φ_in φ_out : ℝ}
    (hcont : ∀ x ∈ [[(0 : ℝ), L]], HasDerivAt φ (-(c * x + d)) x)
    (hdρ_i : c * 0 + d = dρ_i) (hdρ_j : c * L + d = dρ_j)
    (hφ_in : φ 0 = φ_in) (hφ_out : φ L = φ_out) :
    L * (dρ_j + dρ_i) = -4 * diffFlux φ_in φ_out := by
  have htrap := trapezoidalRule_mass_balance_of_affine_density hcont
  rw [intervalIntegral.trapezoidalRule_def, hdρ_i, hdρ_j, hφ_in, hφ_out] at htrap; linarith

/-- Single-panel (`N = 1`) midpoint friction sum on `[0, L]` via
`PaperLib.Quadrature.compositeMidpointSum`. -/
theorem midpoint_friction_one (φ : ℝ → ℝ) (L : ℝ) :
    PaperLib.Quadrature.compositeMidpointSum (fun x ↦ signedSq (φ x)) 0 L 1 =
      L * signedSq (φ (L / 2)) := by
  rw [PaperLib.Quadrature.compositeMidpointSum_one, sub_zero, zero_add]

/-- Single-panel midpoint friction sum for an affine flux profile evaluates `signedSq` at
`avgFlux (c * 0 + d) (c * L + d)`. -/
theorem midpoint_friction_affine_one (c d L : ℝ) :
    PaperLib.Quadrature.compositeMidpointSum (fun x ↦ signedSq (c * x + d)) 0 L 1 =
      L * signedSq (avgFlux (c * 0 + d) (c * L + d)) := by
  rw [midpoint_friction_one]; congr 2; rw [avgFlux_def]; ring

/-- Single-panel (`N = 1`) exponentially weighted midpoint friction sum on `[0, L]` (`L ≠ 0`). -/
theorem midpoint_weighted_friction_one (φ : ℝ → ℝ) (β : ℝ) {L : ℝ} (hL : L ≠ 0) :
    PaperLib.Quadrature.compositeMidpointSum
        (fun x ↦ Real.exp (β * x / L) * signedSq (φ x)) 0 L 1 =
      L * (Real.exp (β / 2) * signedSq (φ (L / 2))) := by
  rw [PaperLib.Quadrature.compositeMidpointSum_one, sub_zero, zero_add]
  congr 2; field_simp [hL]

private lemma fin_sum_sub_telescope {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep : ∀ k : Fin n, (k.castSucc : Fin (n + 1)).succ = k.succ.castSucc :=
      fun _ ↦ Fin.ext rfl
    have hsum : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        f (Fin.last n).castSucc - f 0 := by
      simpa only [hstep, Fin.castSucc_zero] using ih (fun i ↦ f i.castSucc)
    rw [hsum, show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl]; ring

/-- **Multi-segment horizontal series telescoping**: for arbitrary segment lengths `L : Fin N → ℝ`
summing to `L_tot` carrying common flux `φ_p`, the nodal squared-density drop depends only on
`L_tot`. -/
theorem horizontal_mesh_sq_density_drop {N : ℕ} {ρ : Fin (N + 1) → ℝ}
    {L : Fin N → ℝ} {L_tot lam ℓ D φ_p : ℝ} (hL : ∑ k : Fin N, L k = L_tot)
    (hseg : ∀ k : Fin N,
      ρ k.succ ^ 2 - ρ k.castSucc ^ 2 = -(lam * ℓ * L k / D) * signedSq φ_p) :
    ρ (Fin.last N) ^ 2 - ρ 0 ^ 2 = -(lam * ℓ * L_tot / D) * signedSq φ_p := by
  have htel := fin_sum_sub_telescope (fun i : Fin (N + 1) ↦ ρ i ^ 2)
  have hsum : ∑ k : Fin N, (ρ k.succ ^ 2 - ρ k.castSucc ^ 2) =
      -(lam * ℓ / D) * signedSq φ_p * ∑ k : Fin N, L k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hseg k]; ring
  rw [← htel, hsum, hL]; ring

/-- **Geometric-series invariance identity** for `expRelSlope`:
`expRelSlope β * ∑ k : Fin N, Real.exp ((k : ℝ) * β) = (N : ℝ) * expRelSlope ((N : ℝ) * β)`. -/
theorem expRelSlope_mul_sum_exp (N : ℕ) (β : ℝ) :
    expRelSlope β * ∑ k : Fin N, Real.exp ((k : ℝ) * β) =
      (N : ℝ) * expRelSlope ((N : ℝ) * β) := by
  by_cases hN : N = 0
  · subst hN; simp
  · by_cases hβ : β = 0
    · subst hβ; simp
    · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hsum : ∑ k : Fin N, Real.exp ((k : ℝ) * β) = ∑ k ∈ Finset.range N, (Real.exp β) ^ k := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Real.exp_natCast_mul]
      have hgeom : (Real.exp β - 1) * ∑ k : Fin N, Real.exp ((k : ℝ) * β) =
          Real.exp ((N : ℝ) * β) - 1 := by
        rw [hsum, mul_comm, geom_sum_mul (Real.exp β) N, ← Real.exp_natCast_mul]
      rw [expRelSlope_of_ne hβ, expRelSlope_of_ne (mul_ne_zero hN_ne hβ),
        div_mul_eq_mul_div, hgeom]
      field_simp [hβ, hN_ne]

/-- **Uniform inclined series telescoping**: `N` uniform segments of length `L_seg` and
inclination parameter `β_seg` carrying common flux `φ_p` telescope to the single-segment balance
with `L_tot = N * L_seg` and `β_tot = N * β_seg`. -/
theorem inclined_uniform_mesh_sq_density_drop {N : ℕ} {ρ : Fin (N + 1) → ℝ}
    {L_seg β_seg lam ℓ D φ_p : ℝ}
    (hseg : ∀ k : Fin N, Real.exp β_seg * ρ k.succ ^ 2 - ρ k.castSucc ^ 2 =
        -(lam * ℓ * L_seg / D) * expRelSlope β_seg * signedSq φ_p) :
    Real.exp ((N : ℝ) * β_seg) * ρ (Fin.last N) ^ 2 - ρ 0 ^ 2 =
      -(lam * ℓ * ((N : ℝ) * L_seg) / D) * expRelSlope ((N : ℝ) * β_seg) * signedSq φ_p := by
  have htel := fin_sum_sub_telescope
    (fun i : Fin (N + 1) ↦ Real.exp ((i : ℝ) * β_seg) * ρ i ^ 2)
  simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] at htel
  have hstep : ∑ k : Fin N, (Real.exp ((k.succ : ℝ) * β_seg) * ρ k.succ ^ 2 -
        Real.exp ((k.castSucc : ℝ) * β_seg) * ρ k.castSucc ^ 2) =
      (-(lam * ℓ * L_seg / D) * signedSq φ_p) *
        (expRelSlope β_seg * ∑ k : Fin N, Real.exp ((k : ℝ) * β_seg)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Real.exp (((k : ℝ) + 1) * β_seg) =
        Real.exp ((k : ℝ) * β_seg) * Real.exp β_seg := by rw [← Real.exp_add]; congr 1; ring
    have hmul := congrArg (fun t ↦ Real.exp ((k : ℝ) * β_seg) * t) (hseg k)
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [hexp]; linarith [hmul]
  rw [← htel, hstep, expRelSlope_mul_sum_exp N β_seg]; ring

end LumpedPipeAndTelescoping

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness on `ℝ` for `IsDimIsothermalEulerAt` with nontrivial nonzero data. -/
theorem exists_isDimIsothermalEulerAt : ∃ a lam D g_par ρ φ p dρdt dφdx dpdx : ℝ,
    a ≠ 0 ∧ D ≠ 0 ∧ ρ ≠ 0 ∧ φ ≠ 0 ∧
      IsDimIsothermalEulerAt a lam D g_par ρ φ p dρdt dφdx dpdx :=
  ⟨2, 1, 1, 2, 1, 2, 4, 1, -1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [isDimIsothermalEulerAt_iff, signedSq_def, isothermalPressure_def]; norm_num⟩

/-- Negative non-tautology witness on `ℝ` for `IsDimIsothermalEulerAt`. -/
theorem exists_not_isDimIsothermalEulerAt : ∃ a lam D g_par ρ φ p dρdt dφdx dpdx : ℝ,
    ¬ IsDimIsothermalEulerAt a lam D g_par ρ φ p dρdt dφdx dpdx :=
  ⟨2, 1, 1, 2, 1, 2, 4, 1, 1, 0, by rw [isDimIsothermalEulerAt_iff]; norm_num⟩

/-- Positive witness on `ℝ` for `IsNondimHatEulerAt` with nontrivial nonzero data. -/
theorem exists_isNondimHatEulerAt : ∃ ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx : ℝ,
    ℓ ≠ 0 ∧ a ≠ 0 ∧ D ≠ 0 ∧ ρh ≠ 0 ∧ φh ≠ 0 ∧
      IsNondimHatEulerAt ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx :=
  ⟨1, 2, 1, 1, 2, 1, 1, 1, 1, -1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [isNondimHatEulerAt_iff, signedSq_def]; norm_num⟩

/-- Negative non-tautology witness on `ℝ` for `IsNondimHatEulerAt`. -/
theorem exists_not_isNondimHatEulerAt : ∃ ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx : ℝ,
    ¬ IsNondimHatEulerAt ℓ a lam D g_par ρh φh ph dρhdt dφhdx dphdx :=
  ⟨1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 0, by rw [isNondimHatEulerAt_iff]; norm_num⟩

/-- Positive witness on `ℝ` for `IsNondimSqDensityEulerAt` with nontrivial nonzero data. -/
theorem exists_isNondimSqDensityEulerAt : ∃ ℓ a lam D g_par ρh φh dρhdt dφhdx dρhSqdx : ℝ,
    ℓ ≠ 0 ∧ a ≠ 0 ∧ D ≠ 0 ∧ ρh ≠ 0 ∧ φh ≠ 0 ∧
      IsNondimSqDensityEulerAt ℓ a lam D g_par ρh φh dρhdt dφhdx dρhSqdx :=
  ⟨1, 2, 1, 1, 2, 1, 1, 1, -1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by rw [isNondimSqDensityEulerAt_iff, signedSq_def]; norm_num⟩

/-- Negative non-tautology witness on `ℝ` for `IsNondimSqDensityEulerAt`. -/
theorem exists_not_isNondimSqDensityEulerAt : ∃ ℓ a lam D g_par ρh φh dρhdt dφhdx dρhSqdx : ℝ,
    ¬ IsNondimSqDensityEulerAt ℓ a lam D g_par ρh φh dρhdt dφhdx dρhSqdx :=
  ⟨1, 2, 1, 1, 2, 1, 1, 1, 1, 0, by rw [isNondimSqDensityEulerAt_iff]; norm_num⟩

end Witnesses

end PaperLib.IsothermalFlow

end
