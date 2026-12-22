module

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.Gronwall.Integrable

/-!
# Isentropic Compressible Euler Equations, Total Energy Entropy, and Weak-Strong Uniqueness

Layer 3 foundational theory of the multi-dimensional isentropic polytropic compressible Euler
equations ($p(\rho) = C \rho^\gamma$):

1. **Isentropic polytropic thermodynamics and conservative variables**:
   `isenPressure`, `isenSoundSpeedSq`, `isenSoundSpeed` (including the $n$-dimensional similarity
   specialization $\gamma = (n + 3)/(n + 1)$, $C = 1$), bridges to
   `CompressibleEuler.polytropicPressure` and `CompressibleEuler.polytropicSoundSpeedSq`,
   conservative state space `isenAdmissibleSet d = {U | 0 < U.1}`, velocity `isenVelocity`,
   isentropic Euler flux `isenFlux` with exact Fréchet Jacobian `isenFluxFDeriv`, and radial
   reduction bridging directly to `CompressibleEuler.radialMassResidual`,
   `CompressibleEuler.radialConservativeMassResidual`,
   `CompressibleEuler.radialConservativeMomentumResidual`, and
   `CompressibleEuler.IsRadialEulerSolution`.
2. **Total energy entropy pair $(\Phi, \Psi)$**:
   mechanical total energy `isenTotalEnergy`, primitive-variable total energy
   `isenPrimTotalEnergy`, entropy flux `isenEntropyFlux`, entropy variables `isenEntropyVar`,
   multivariable Fréchet derivative `hasFDerivAt_isenTotalEnergy`, strict convexity
   `strictConvexOn_isenTotalEnergy` on `isenAdmissibleSet d` (`0 < C`, `1 < γ`), primitive-variable
   vacuum non-strictness `not_strictConvexOn_isenPrimTotalEnergy_nonneg` on `{P | 0 ≤ P.1}` when
   `1 ≤ d`, conservative vacuum blowup `tendsto_isenTotalEnergy_zero_atTop` as $\rho \to 0^+$ for
   nonzero momentum, and exact Fréchet entropy-flux compatibility `hasFDerivAt_isenEntropyFlux`.
3. **Dafermos relative entropy and weak-strong uniqueness**:
   `isenRelEntropy`, kinetic-plus-internal energy decomposition, nonnegativity and positive
   definiteness, relative flux `isenRelFlux` and relative entropy flux `isenRelEntropyFlux`,
   pointwise Dafermos balance via Hessian symmetry, and Grönwall-based weak-strong uniqueness on
   general measure spaces and radial intervals.
4. **Domain-authentic 3D witnesses**:
   positive and negative witnesses on `ℝ × EuclideanSpace ℝ (Fin 3)` at `C = 1`, `γ = 5 / 3`.

## Main declarations

- `CompressibleEuler.isenPressure`, `CompressibleEuler.isenSoundSpeedSq`,
  `CompressibleEuler.isenSoundSpeed`, `CompressibleEuler.isenSoundSpeed_special_n`
- `CompressibleEuler.isenAdmissibleSet`, `CompressibleEuler.isenInner`,
  `CompressibleEuler.isenInnerCLM`, `CompressibleEuler.isenVelocity`,
  `CompressibleEuler.isenFlux`, `CompressibleEuler.isenFluxFDeriv`,
  `CompressibleEuler.hasFDerivAt_isenFlux`,
  `CompressibleEuler.isRadialEulerSolution_of_isenConservative`
- `CompressibleEuler.isenInternalEnergy`, `CompressibleEuler.isenTotalEnergy`,
  `CompressibleEuler.isenPrimTotalEnergy`, `CompressibleEuler.isenEntropyFlux`,
  `CompressibleEuler.isenEntropyVar`, `CompressibleEuler.hasFDerivAt_isenTotalEnergy`,
  `CompressibleEuler.strictConvexOn_isenTotalEnergy`,
  `CompressibleEuler.not_strictConvexOn_isenPrimTotalEnergy_nonneg`,
  `CompressibleEuler.tendsto_isenTotalEnergy_zero_atTop`,
  `CompressibleEuler.hasFDerivAt_isenEntropyFlux`
- `CompressibleEuler.isenRelInternalEnergy`, `CompressibleEuler.isenRelEntropy`,
  `CompressibleEuler.isenRelFlux`, `CompressibleEuler.isenRelEntropyFlux`,
  `CompressibleEuler.isenEntropyHessian`, `CompressibleEuler.dafermos_relEntropy_gronwall_le`,
  `CompressibleEuler.dafermos_weak_strong_uniqueness`,
  `CompressibleEuler.dafermos_weak_strong_uniqueness_radial`

## References

* Juhi Jang, Jiaqi Liu, Nader Masmoudi, *Waiting Time Solutions in gas dynamics*,
  arXiv:2501.07831 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace CompressibleEuler

open PaperLib.CompressibleEuler

/-! ### 1. Isentropic Polytropic Thermodynamics and Conservative Variables -/

section IsentropicThermodynamics

/-- Isentropic polytropic pressure law $p_{\mathrm{isen}}(C, \gamma, \rho) = C \rho^\gamma$. -/
def isenPressure (C γ ρ : ℝ) : ℝ := C * ρ ^ γ

theorem isenPressure_def (C γ ρ : ℝ) : isenPressure C γ ρ = C * ρ ^ γ := rfl

@[simp, grind =]
theorem isenPressure_zero_const (γ ρ : ℝ) : isenPressure 0 γ ρ = 0 := by simp [isenPressure_def]

@[simp, grind =]
theorem isenPressure_one (C γ : ℝ) : isenPressure C γ 1 = C := by simp [isenPressure_def]

@[simp, grind =]
theorem isenPressure_zero_density {C γ : ℝ} (hγ : γ ≠ 0) : isenPressure C γ 0 = 0 := by
  simp [isenPressure_def, Real.zero_rpow hγ]

/-- For $C > 0$ and $\rho > 0$, the isentropic pressure is strictly positive. -/
theorem isenPressure_pos {C γ ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) :
    0 < isenPressure C γ ρ := mul_pos hC (Real.rpow_pos_of_pos hρ γ)

/-- For $C \ge 0$ and $\rho \ge 0$, the isentropic pressure is nonnegative. -/
theorem isenPressure_nonneg {C γ ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) :
    0 ≤ isenPressure C γ ρ := mul_nonneg hC (Real.rpow_nonneg hρ γ)

/-- Bridge from `isenPressure` to `CompressibleEuler.polytropicPressure` via the isentropic
specific internal energy $e = \frac{C}{\gamma - 1}\rho^{\gamma - 1}$. -/
theorem isenPressure_eq_polytropicPressure {C γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : 0 < ρ) :
    isenPressure C γ ρ = polytropicPressure γ ρ (C / (γ - 1) * ρ ^ (γ - 1)) := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [isenPressure_def, polytropicPressure_def, show ρ ^ γ = ρ * ρ ^ (γ - 1) by
    rw [Real.rpow_sub_one hρ.ne']; field_simp [hρ.ne']]
  field_simp [hγ1]

/-- Squared isentropic sound speed
$c_{\mathrm{isen}}^2(C, \gamma, \rho) = C \gamma \rho^{\gamma - 1}$. -/
def isenSoundSpeedSq (C γ ρ : ℝ) : ℝ := C * γ * ρ ^ (γ - 1)

theorem isenSoundSpeedSq_def (C γ ρ : ℝ) : isenSoundSpeedSq C γ ρ = C * γ * ρ ^ (γ - 1) := rfl

@[simp, grind =]
theorem isenSoundSpeedSq_zero_const (γ ρ : ℝ) : isenSoundSpeedSq 0 γ ρ = 0 := by
  simp [isenSoundSpeedSq_def]

@[simp, grind =]
theorem isenSoundSpeedSq_zero_gamma (C ρ : ℝ) : isenSoundSpeedSq C 0 ρ = 0 := by
  simp [isenSoundSpeedSq_def]

@[simp, grind =]
theorem isenSoundSpeedSq_one (C γ : ℝ) : isenSoundSpeedSq C γ 1 = C * γ := by
  simp [isenSoundSpeedSq_def]

@[simp, grind =]
theorem isenSoundSpeedSq_zero_density {C γ : ℝ} (hγ : γ ≠ 1) : isenSoundSpeedSq C γ 0 = 0 := by
  simp [isenSoundSpeedSq_def, Real.zero_rpow (sub_ne_zero.mpr hγ)]

/-- For $C > 0$, $\gamma > 0$, and $\rho > 0$, `isenSoundSpeedSq` is strictly positive. -/
theorem isenSoundSpeedSq_pos {C γ ρ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hρ : 0 < ρ) :
    0 < isenSoundSpeedSq C γ ρ := mul_pos (mul_pos hC hγ) (Real.rpow_pos_of_pos hρ (γ - 1))

/-- Derivative of isentropic pressure with respect to positive density equals the squared sound
speed: $\frac{d}{d\rho}(C\rho^\gamma) = C \gamma \rho^{\gamma - 1}$. -/
theorem hasDerivAt_isenPressure {C γ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (isenPressure C γ) (isenSoundSpeedSq C γ ρ) ρ :=
  ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hρ.ne')).const_mul C).congr_deriv
    (by rw [isenSoundSpeedSq_def]; ring)

/-- Bridge from `CompressibleEuler.polytropicSoundSpeedSq` evaluated at `isenPressure` to
`isenSoundSpeedSq`. -/
theorem polytropicSoundSpeedSq_isenPressure {C γ ρ : ℝ} (hρ : 0 < ρ) :
    polytropicSoundSpeedSq γ ρ (isenPressure C γ ρ) = isenSoundSpeedSq C γ ρ := by
  rw [polytropicSoundSpeedSq_def, isenPressure_def, isenSoundSpeedSq_def,
    Real.rpow_sub_one hρ.ne']; field_simp [hρ.ne']

/-- Isentropic sound speed
$c_{\mathrm{isen}}(C, \gamma, \rho) = \sqrt{C\gamma}\,\rho^{(\gamma - 1)/2}$. -/
def isenSoundSpeed (C γ ρ : ℝ) : ℝ := Real.sqrt (C * γ) * ρ ^ ((γ - 1) / 2)

theorem isenSoundSpeed_def (C γ ρ : ℝ) :
    isenSoundSpeed C γ ρ = Real.sqrt (C * γ) * ρ ^ ((γ - 1) / 2) := rfl

@[simp, grind =]
theorem isenSoundSpeed_zero_const (γ ρ : ℝ) : isenSoundSpeed 0 γ ρ = 0 := by
  simp [isenSoundSpeed_def]

@[simp, grind =]
theorem isenSoundSpeed_zero_gamma (C ρ : ℝ) : isenSoundSpeed C 0 ρ = 0 := by
  simp [isenSoundSpeed_def]

@[simp, grind =]
theorem isenSoundSpeed_one (C γ : ℝ) : isenSoundSpeed C γ 1 = Real.sqrt (C * γ) := by
  simp [isenSoundSpeed_def]

@[simp, grind =]
theorem isenSoundSpeed_zero_density {C γ : ℝ} (hγ : γ ≠ 1) : isenSoundSpeed C γ 0 = 0 := by
  simp [isenSoundSpeed_def, Real.zero_rpow (div_ne_zero (sub_ne_zero.mpr hγ) two_ne_zero)]

/-- For $C > 0$, $\gamma > 0$, and $\rho > 0$, `isenSoundSpeed` is strictly positive. -/
theorem isenSoundSpeed_pos {C γ ρ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (hρ : 0 < ρ) :
    0 < isenSoundSpeed C γ ρ :=
  mul_pos (Real.sqrt_pos.mpr (mul_pos hC hγ)) (Real.rpow_pos_of_pos hρ _)

/-- Squaring `isenSoundSpeed` recovers `isenSoundSpeedSq` whenever $C\gamma \ge 0$ and
$\rho \ge 0$. -/
theorem isenSoundSpeed_sq {C γ ρ : ℝ} (hCγ : 0 ≤ C * γ) (hρ : 0 ≤ ρ) :
    isenSoundSpeed C γ ρ ^ 2 = isenSoundSpeedSq C γ ρ := by
  rw [isenSoundSpeed_def, isenSoundSpeedSq_def, mul_pow, Real.sq_sqrt hCγ,
    ← Real.rpow_natCast (ρ ^ ((γ - 1) / 2)) 2, ← Real.rpow_mul hρ]
  norm_num

/-- Bridge to `CompressibleEuler.specificEntropyFactor`: for an isentropic polytropic gas with
$C\gamma \ge 0$ and $\rho > 0$, $c^2 \rho^{1 - \gamma} = C \gamma$ is constant. -/
theorem specificEntropyFactor_isenSoundSpeed {C γ ρ : ℝ} (hCγ : 0 ≤ C * γ) (hρ : 0 < ρ) :
    specificEntropyFactor γ ρ (isenSoundSpeed C γ ρ) = C * γ := by
  rw [specificEntropyFactor_def, isenSoundSpeed_sq hCγ hρ.le, isenSoundSpeedSq_def, mul_assoc,
    ← Real.rpow_add hρ, sub_add_sub_cancel', sub_self, Real.rpow_zero, mul_one]

/-- Derivative of `isenSoundSpeed` at $\rho > 0$. -/
theorem hasDerivAt_isenSoundSpeed {C γ ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (isenSoundSpeed C γ) (((γ - 1) / 2) * isenSoundSpeed C γ ρ / ρ) ρ := by
  have h := (Real.hasDerivAt_rpow_const (p := (γ - 1) / 2) (Or.inl hρ.ne')).const_mul
    (Real.sqrt (C * γ))
  refine h.congr_deriv ?_
  rw [isenSoundSpeed_def, Real.rpow_sub_one hρ.ne']; ring

/-- Similarity-exponent specialization of the isentropic sound speed at $C = 1$ and
$\gamma = (n + 3)/(n + 1)$ for $n > -1$:
$c_{\mathrm{isen}}(1, \frac{n + 3}{n + 1}, \rho) = \sqrt{\frac{n + 3}{n + 1}}\,\rho^{1/(n + 1)}$. -/
theorem isenSoundSpeed_special_n {n : ℝ} (hn : -1 < n) (ρ : ℝ) :
    isenSoundSpeed 1 ((n + 3) / (n + 1)) ρ =
      Real.sqrt ((n + 3) / (n + 1)) * ρ ^ (1 / (n + 1)) := by
  have hn1 : n + 1 ≠ 0 := by linarith
  rw [isenSoundSpeed_def, one_mul]; congr 2; field_simp [hn1]; ring

end IsentropicThermodynamics

section IsentropicConservativeState

/-- Admissible conservative state set $\{(\rho, \mathbf{m}) \in \mathbb{R} \times \mathbb{R}^d :
\rho > 0\}$ for the isentropic compressible Euler equations. -/
def isenAdmissibleSet (d : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {U | 0 < U.1}

theorem isenAdmissibleSet_def (d : ℕ) :
    isenAdmissibleSet d = {U : ℝ × EuclideanSpace ℝ (Fin d) | 0 < U.1} := rfl

@[simp, grind =]
theorem mem_isenAdmissibleSet_iff {d : ℕ} {U : ℝ × EuclideanSpace ℝ (Fin d)} :
    U ∈ isenAdmissibleSet d ↔ 0 < U.1 := Iff.rfl

/-- `isenAdmissibleSet d` is convex. -/
theorem convex_isenAdmissibleSet (d : ℕ) : Convex ℝ (isenAdmissibleSet d) := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hU₂
  · rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      simpa [ha1] using hU₁
    · exact add_pos (mul_pos ha' hU₁) (mul_pos hb' hU₂)

/-- `isenAdmissibleSet d` is open. -/
theorem isOpen_isenAdmissibleSet (d : ℕ) : IsOpen (isenAdmissibleSet d) :=
  isOpen_lt continuous_const continuous_fst

/-- Canonical Euclidean pairing $\langle (\rho_1, \mathbf{m}_1), (\rho_2, \mathbf{m}_2)\rangle =
\rho_1 \rho_2 + \langle \mathbf{m}_1, \mathbf{m}_2\rangle$ on $\mathbb{R} \times \mathbb{R}^d$. -/
def isenInner {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  U.1 * V.1 + inner ℝ U.2 V.2

theorem isenInner_def {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner U V = U.1 * V.1 + inner ℝ U.2 V.2 := rfl

@[simp, grind =]
theorem isenInner_mk {d : ℕ} (ρ₁ : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    (ρ₂ : ℝ) (m₂ : EuclideanSpace ℝ (Fin d)) :
    isenInner (ρ₁, m₁) (ρ₂, m₂) = ρ₁ * ρ₂ + inner ℝ m₁ m₂ := rfl

/-- Symmetry of `isenInner`. -/
theorem isenInner_comm {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner U V = isenInner V U := by rw [isenInner_def, isenInner_def, real_inner_comm]; ring

@[simp, grind =]
theorem isenInner_zero_left {d : ℕ} (V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner 0 V = 0 := by simp [isenInner_def]

@[simp, grind =]
theorem isenInner_zero_right {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner U 0 = 0 := by simp [isenInner_def]

/-- Left additivity of `isenInner`. -/
theorem isenInner_add_left {d : ℕ} (U₁ U₂ V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner (U₁ + U₂) V = isenInner U₁ V + isenInner U₂ V := by
  change (U₁.1 + U₂.1) * V.1 + inner ℝ (U₁.2 + U₂.2) V.2 = _
  rw [inner_add_left, isenInner_def, isenInner_def]; ring

/-- Right additivity of `isenInner`. -/
theorem isenInner_add_right {d : ℕ} (U V₁ V₂ : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner U (V₁ + V₂) = isenInner U V₁ + isenInner U V₂ := by
  rw [isenInner_comm, isenInner_add_left, isenInner_comm V₁, isenInner_comm V₂]

/-- Left scalar homogeneity of `isenInner`. -/
theorem isenInner_smul_left {d : ℕ} (c : ℝ) (U V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner (c • U) V = c * isenInner U V := by
  change (c * U.1) * V.1 + inner ℝ (c • U.2) V.2 = _
  rw [real_inner_smul_left, isenInner_def]; ring

/-- Continuous linear functional $\mathbf{V} \mapsto \mathrm{isenInner}(\mathbf{W}, \mathbf{V})$. -/
def isenInnerCLM {d : ℕ} (W : ℝ × EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  W.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
    (innerSL ℝ W.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))

theorem isenInnerCLM_def {d : ℕ} (W : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInnerCLM W =
      W.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)) +
        (innerSL ℝ W.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))) := rfl

@[simp, grind =]
theorem isenInnerCLM_apply {d : ℕ} (W V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInnerCLM W V = isenInner W V := by simp [isenInnerCLM_def, isenInner_def, smul_eq_mul]

/-- Fluid velocity $\mathbf{u}(\mathbf{U}) = \rho^{-1}\mathbf{m}$ of an isentropic conservative
state $\mathbf{U} = (\rho, \mathbf{m})$. -/
def isenVelocity {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  U.1⁻¹ • U.2

theorem isenVelocity_def {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenVelocity U = U.1⁻¹ • U.2 := rfl

@[simp, grind =]
theorem isenVelocity_apply {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    isenVelocity U i = U.2 i / U.1 := by
  rw [isenVelocity_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

@[simp, grind =]
theorem isenVelocity_zero_momentum {d : ℕ} (ρ : ℝ) :
    isenVelocity (ρ, (0 : EuclideanSpace ℝ (Fin d))) = 0 := by simp [isenVelocity_def]

/-- For $\rho \ne 0$, scaling `isenVelocity U` by $\rho$ recovers $\mathbf{m}$. -/
theorem smul_isenVelocity {d : ℕ} {U : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : U.1 ≠ 0) :
    U.1 • isenVelocity U = U.2 := by
  rw [isenVelocity_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Isentropic compressible Euler flux in spatial direction `j : Fin d`:
$F_j(\rho, \mathbf{m}) = \bigl(m_j,\; \frac{m_j}{\rho}\mathbf{m} +
p_{\mathrm{isen}}(C, \gamma, \rho)\mathbf{e}_j\bigr)$. -/
def isenFlux (C γ : ℝ) {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (U.2 j, (U.2 j / U.1) • U.2 + isenPressure C γ U.1 • EuclideanSpace.single j (1 : ℝ))

theorem isenFlux_def (C γ : ℝ) {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenFlux C γ j U =
      (U.2 j, (U.2 j / U.1) • U.2 + isenPressure C γ U.1 • EuclideanSpace.single j (1 : ℝ)) := rfl

@[simp, grind =]
theorem isenFlux_fst (C γ : ℝ) {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    (isenFlux C γ j U).1 = U.2 j := rfl

theorem isenFlux_momentum (C γ : ℝ) {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    (isenFlux C γ j U).2 =
      (U.2 j / U.1) • U.2 + isenPressure C γ U.1 • EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem isenFlux_momentum_apply (C γ : ℝ) {d : ℕ} (j i : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    (isenFlux C γ j U).2 i =
      (U.2 i * U.2 j) / U.1 + if i = j then isenPressure C γ U.1 else 0 := by
  rw [isenFlux_momentum, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, PiLp.single_apply]
  split_ifs with h <;> ring

private abbrev isenFstCLM (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))

private abbrev isenMomCLM (d : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))

/-- Exact Fréchet Jacobian $DF_j(U)$ of `isenFlux C γ j` at $U = (\rho, \mathbf{m})$. -/
def isenFluxFDeriv (C γ : ℝ) {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
  let Lfst := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let Lmom := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let Lcoord := (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp Lmom
  Lcoord.prod
    (((U.1⁻¹ • Lcoord - (U.2 j / U.1 ^ 2) • Lfst).smulRight U.2 + (U.2 j / U.1) • Lmom) +
      ((isenSoundSpeedSq C γ U.1 • Lfst).smulRight (EuclideanSpace.single j (1 : ℝ))))

theorem isenFluxFDeriv_def (C γ : ℝ) {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenFluxFDeriv C γ j U =
      let Lfst := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
      let Lmom := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
      let Lcoord := (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp Lmom
      Lcoord.prod
        (((U.1⁻¹ • Lcoord - (U.2 j / U.1 ^ 2) • Lfst).smulRight U.2 + (U.2 j / U.1) • Lmom) +
          ((isenSoundSpeedSq C γ U.1 • Lfst).smulRight (EuclideanSpace.single j (1 : ℝ)))) := rfl

@[simp, grind =]
theorem isenFluxFDeriv_fst (C γ : ℝ) {d : ℕ} (j : Fin d)
    (U V : ℝ × EuclideanSpace ℝ (Fin d)) : (isenFluxFDeriv C γ j U V).1 = V.2 j := by
  simp [isenFluxFDeriv_def, EuclideanSpace.inner_single_left]

@[simp, grind =]
theorem isenFluxFDeriv_snd (C γ : ℝ) {d : ℕ} (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d)} (hU : U ∈ isenAdmissibleSet d)
    (V : ℝ × EuclideanSpace ℝ (Fin d)) :
    (isenFluxFDeriv C γ j U V).2 =
      ((V.2 j * U.1 - U.2 j * V.1) / U.1 ^ 2) • U.2 + (U.2 j / U.1) • V.2 +
        (isenSoundSpeedSq C γ U.1 * V.1) • EuclideanSpace.single j (1 : ℝ) := by
  have hρ : U.1 ≠ 0 := (mem_isenAdmissibleSet_iff.mp hU).ne'
  simp only [isenFluxFDeriv_def, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, smul_eq_mul]
  congr 2; field_simp [hρ]

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((g x)⁻¹ • f' - (f x / (g x) ^ 2) • g') x := by
  have hmul := hf.mul ((hasDerivAt_inv hgx).comp_hasFDerivAt x hg)
  rw [show (f * (fun y ↦ y⁻¹) ∘ g) = (fun y ↦ f y / g y) from
    funext fun y ↦ (div_eq_mul_inv (f y) (g y)).symm] at hmul
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp [hgx]; ring

/-- Multivariable Fréchet differentiability of `isenFlux C γ j` on `isenAdmissibleSet d`. -/
theorem hasFDerivAt_isenFlux {d : ℕ} (C γ : ℝ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d)} (hU : U ∈ isenAdmissibleSet d) :
    HasFDerivAt (isenFlux C γ j) (isenFluxFDeriv C γ j U) U := by
  have hρ : 0 < U.1 := hU
  let Lcoord : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp (isenMomCLM d)
  have hmj : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) ↦ V.2 j) Lcoord U := by
    rw [show (fun V : ℝ × EuclideanSpace ℝ (Fin d) ↦ V.2 j) = Lcoord by
      ext V; simp [Lcoord, isenMomCLM, EuclideanSpace.inner_single_left]]
    exact Lcoord.hasFDerivAt
  have huj := hasFDerivAt_div_real hmj (isenFstCLM d).hasFDerivAt hρ.ne'
  have hp : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) ↦ isenPressure C γ V.1)
      (isenSoundSpeedSq C γ U.1 • isenFstCLM d) U :=
    (hasDerivAt_isenPressure hρ).comp_hasFDerivAt U (isenFstCLM d).hasFDerivAt
  refine (hmj.prodMk ((huj.smul (isenMomCLM d).hasFDerivAt).add
    (hp.smul_const (EuclideanSpace.single j (1 : ℝ))))).congr_fderiv
    (ContinuousLinearMap.ext fun V ↦ ?_)
  simp only [isenFluxFDeriv_def, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, smul_eq_mul, Lcoord, isenMomCLM,
    isenFstCLM]
  exact Prod.ext rfl (by rw [add_comm ((U.2 j / U.1) • V.2)])

end IsentropicConservativeState

section IsentropicRadialReduction

/-- Radial reduction of the multi-dimensional mass conservation residual for radial fields on
`EuclideanSpace ℝ (Fin d)` at $\mathbf{x} \ne 0$ equals both `radialMassResidual` and
`radialConservativeMassResidual` with geometric parameter $m = d - 1$. -/
theorem multiDMassResidual_isen_radial_eq {d : ℕ} {ρ u : ℝ → ℝ} {ρt ρr ur : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hρ : HasDerivAt ρ ρr ‖x‖) (hu : HasDerivAt u ur ‖x‖) :
    multiDMassResidual (ρ ‖x‖) ρt (fun i ↦ (radialVectorField u x).ofLp i)
      (fun i ↦ fderiv ℝ (radialScalarField ρ) x (EuclideanSpace.single i 1))
      (fun i j ↦ (fderiv ℝ (radialVectorField u) x (EuclideanSpace.single j 1)).ofLp i) =
      radialConservativeMassResidual ((d : ℝ) - 1) ‖x‖ (ρ ‖x‖) (u ‖x‖) ρt ρr ur := by
  rw [multiDMassResidual_fderiv_radial_eq hx hρ hu,
    radialConservativeMassResidual_eq_radialMassResidual]

/-- Radial reduction of the multi-dimensional momentum conservation residual with isentropic
pressure $p(r) = C \rho(r)^\gamma$ at $\mathbf{x} \ne 0$ ($\rho(\|\mathbf{x}\|) > 0$) yields
$\omega_i(\mathbf{x})$ times `radialConservativeMomentumResidual` with $p_r = c^2 \rho_r$. -/
theorem multiDMomentumResidual_isen_radial_eq {d : ℕ} {C γ : ℝ} {ρ u : ℝ → ℝ}
    {ρt ρr ut ur : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hρpos : 0 < ρ ‖x‖) (hρ : HasDerivAt ρ ρr ‖x‖) (hu : HasDerivAt u ur ‖x‖) (i : Fin d) :
    multiDMomentumResidual (ρ ‖x‖) ρt (fun j ↦ (radialVectorField u x).ofLp j)
      (fun j ↦ ut * (radialUnitDir x).ofLp j)
      (fun j ↦ fderiv ℝ (radialScalarField ρ) x (EuclideanSpace.single j 1))
      (fun j ↦ fderiv ℝ (radialScalarField (fun r ↦ isenPressure C γ (ρ r))) x
        (EuclideanSpace.single j 1))
      (fun k j ↦ (fderiv ℝ (radialVectorField u) x (EuclideanSpace.single j 1)).ofLp k) i =
      (radialUnitDir x).ofLp i *
        radialConservativeMomentumResidual ((d : ℝ) - 1) ‖x‖ (ρ ‖x‖) (u ‖x‖) ρt ρr ut ur
          (isenSoundSpeedSq C γ (ρ ‖x‖) * ρr) :=
  multiDMomentumResidual_fderiv_radial_eq hx hρ hu ((hasDerivAt_isenPressure hρpos).comp ‖x‖ hρ) i

/-- Exact equivalence between isentropic radial conservative mass-momentum vanishing (with
$p_r = c_{\mathrm{isen}}^2 \rho_r$) and `CompressibleEuler.IsRadialEulerSolution`. -/
theorem isRadialEulerSolution_of_isenConservative {C γ m r ρ u ρt ρr ut ur : ℝ}
    (hC : 0 < C) (hγ : 0 < γ) (hρ : 0 < ρ) :
    (radialConservativeMassResidual m r ρ u ρt ρr ur = 0 ∧
      radialConservativeMomentumResidual m r ρ u ρt ρr ut ur
        (isenSoundSpeedSq C γ ρ * ρr) = 0) ↔
      IsRadialEulerSolution m γ r ρ u (isenSoundSpeed C γ ρ) ρt ρr ut ur
        (((γ - 1) / 2) * isenSoundSpeed C γ ρ * (ρt / ρ))
        (((γ - 1) / 2) * isenSoundSpeed C γ ρ * (ρr / ρ)) := by
  set c := isenSoundSpeed C γ ρ
  have hc2 : c ^ 2 = isenSoundSpeedSq C γ ρ := isenSoundSpeed_sq (mul_pos hC hγ).le hρ.le
  have hpr : (ρr * c ^ 2 + 2 * ρ * c * (((γ - 1) / 2) * c * (ρr / ρ))) / γ =
      isenSoundSpeedSq C γ ρ * ρr := by rw [← hc2]; field_simp [hγ.ne', hρ.ne']; ring
  have hsound : radialSoundSpeedResidual m γ r u c
      (((γ - 1) / 2) * c * (ρt / ρ)) (((γ - 1) / 2) * c * (ρr / ρ)) ur =
      ((γ - 1) / 2) * (c / ρ) * radialMassResidual m r ρ u ρt ρr ur := by
    rw [radialSoundSpeedResidual_def, radialMassResidual_def]; field_simp [hρ.ne']
  rw [radialConservativeMassResidual_eq_radialMassResidual, ← hpr,
    radialConservativeMomentumResidual_eq_linear_comb hγ.ne' hρ.ne', isRadialEulerSolution_iff,
    hsound]
  constructor
  · rintro ⟨hmass, hmom⟩
    rw [hmass, mul_zero, zero_add] at hmom
    exact ⟨hmass, (mul_eq_zero.mp hmom).resolve_left hρ.ne', by rw [hmass, mul_zero]⟩
  · rintro ⟨hmass, hmom, _⟩
    exact ⟨hmass, by rw [hmass, hmom, mul_zero, mul_zero, add_zero]⟩

end IsentropicRadialReduction

/-! ### 2. Total Energy Entropy Pair $(\Phi, \Psi)$ -/

section TotalEnergyEntropyPair

/-- Isentropic volumetric internal energy $\varepsilon_{\mathrm{isen}}(C, \gamma, \rho) =
\frac{C}{\gamma - 1}\rho^\gamma$. -/
def isenInternalEnergy (C γ ρ : ℝ) : ℝ := (C / (γ - 1)) * ρ ^ γ

theorem isenInternalEnergy_def (C γ ρ : ℝ) :
    isenInternalEnergy C γ ρ = (C / (γ - 1)) * ρ ^ γ := rfl

@[simp, grind =]
theorem isenInternalEnergy_zero_const (γ ρ : ℝ) : isenInternalEnergy 0 γ ρ = 0 := by
  simp [isenInternalEnergy_def]

@[simp, grind =]
theorem isenInternalEnergy_one (C γ : ℝ) : isenInternalEnergy C γ 1 = C / (γ - 1) := by
  simp [isenInternalEnergy_def]

@[simp, grind =]
theorem isenInternalEnergy_zero_density {C γ : ℝ} (hγ : γ ≠ 0) :
    isenInternalEnergy C γ 0 = 0 := by simp [isenInternalEnergy_def, Real.zero_rpow hγ]

/-- For $C > 0$, $\gamma > 1$, and $\rho > 0$, `isenInternalEnergy` is strictly positive. -/
theorem isenInternalEnergy_pos {C γ ρ : ℝ} (hC : 0 < C) (hγ : 1 < γ) (hρ : 0 < ρ) :
    0 < isenInternalEnergy C γ ρ :=
  mul_pos (div_pos hC (sub_pos.mpr hγ)) (Real.rpow_pos_of_pos hρ γ)

/-- Derivative of `isenInternalEnergy C γ` at $\rho > 0$ ($\gamma \ne 1$) equals
$\frac{C\gamma}{\gamma - 1}\rho^{\gamma - 1}$. -/
theorem hasDerivAt_isenInternalEnergy {C γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : 0 < ρ) :
    HasDerivAt (isenInternalEnergy C γ) ((C * γ / (γ - 1)) * ρ ^ (γ - 1)) ρ := by
  have h := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hρ.ne')).const_mul (C / (γ - 1))
  exact h.congr_deriv (by field_simp [sub_ne_zero.mpr hγ])

/-- Mechanical total energy entropy $\Phi(\rho, \mathbf{m}) =
\frac{\|\mathbf{m}\|^2}{2\rho} + \frac{C}{\gamma - 1}\rho^\gamma$ for isentropic Euler. -/
def isenTotalEnergy (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖U.2‖ ^ 2 / (2 * U.1) + (C / (γ - 1)) * U.1 ^ γ

theorem isenTotalEnergy_def (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenTotalEnergy C γ U = ‖U.2‖ ^ 2 / (2 * U.1) + (C / (γ - 1)) * U.1 ^ γ := rfl

@[simp, grind =]
theorem isenTotalEnergy_zero_momentum (C γ : ℝ) {d : ℕ} (ρ : ℝ) :
    isenTotalEnergy C γ (ρ, (0 : EuclideanSpace ℝ (Fin d))) = isenInternalEnergy C γ ρ := by
  simp [isenTotalEnergy_def, isenInternalEnergy_def]

/-- Primitive-variable mechanical total energy $\Phi_{\mathrm{prim}}(\rho, \mathbf{u}) =
\frac{1}{2}\rho\|\mathbf{u}\|^2 + \frac{C}{\gamma - 1}\rho^\gamma$, free of division by $\rho$. -/
def isenPrimTotalEnergy (C γ : ℝ) {d : ℕ} (P : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * P.1 * ‖P.2‖ ^ 2 + isenInternalEnergy C γ P.1

theorem isenPrimTotalEnergy_def (C γ : ℝ) {d : ℕ} (P : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenPrimTotalEnergy C γ P = (1 / 2 : ℝ) * P.1 * ‖P.2‖ ^ 2 + isenInternalEnergy C γ P.1 :=
  rfl

@[simp, grind =]
theorem isenPrimTotalEnergy_zero_momentum (C γ : ℝ) {d : ℕ} (ρ : ℝ) :
    isenPrimTotalEnergy C γ (ρ, (0 : EuclideanSpace ℝ (Fin d))) = isenInternalEnergy C γ ρ := by
  simp [isenPrimTotalEnergy_def]

@[simp, grind =]
theorem isenPrimTotalEnergy_zero_density {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) : isenPrimTotalEnergy C γ (0, u) = 0 := by
  simp [isenPrimTotalEnergy_def, hγ]

/-- For $\rho \ne 0$, `isenPrimTotalEnergy C γ (ρ, u)` agrees with the conservative total energy
`isenTotalEnergy C γ (ρ, ρ • u)`. -/
theorem isenPrimTotalEnergy_eq_isenTotalEnergy {d : ℕ} {C γ ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) :
    isenPrimTotalEnergy C γ (ρ, u) = isenTotalEnergy C γ (ρ, ρ • u) := by
  rw [isenPrimTotalEnergy_def, isenTotalEnergy_def, isenInternalEnergy_def, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, eq_comm, add_left_inj,
    div_eq_iff (mul_ne_zero two_ne_zero hρ)]
  ring

/-- For $C > 0$, $\gamma > 1$, and $U \in \mathrm{isenAdmissibleSet}\,d$, `isenTotalEnergy` is
strictly positive. -/
theorem isenTotalEnergy_pos {d : ℕ} {C γ : ℝ} (hC : 0 < C) (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d)} (hU : U ∈ isenAdmissibleSet d) :
    0 < isenTotalEnergy C γ U := by
  have hρ : 0 < U.1 := hU
  rw [isenTotalEnergy_def]
  have h1 : 0 ≤ ‖U.2‖ ^ 2 / (2 * U.1) := by positivity
  have h2 : 0 < (C / (γ - 1)) * U.1 ^ γ :=
    mul_pos (div_pos hC (sub_pos.mpr hγ)) (Real.rpow_pos_of_pos hρ γ)
  linarith

/-- Isentropic entropy flux $\Psi_j(U) = (\Phi(U) + p(U)) \frac{m_j}{\rho}$ in direction `j`. -/
def isenEntropyFlux (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  (isenTotalEnergy C γ U + isenPressure C γ U.1) * (U.2 j / U.1)

theorem isenEntropyFlux_def (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    isenEntropyFlux C γ U j = (isenTotalEnergy C γ U + isenPressure C γ U.1) * (U.2 j / U.1) :=
  rfl

@[simp, grind =]
theorem isenEntropyFlux_zero_momentum (C γ : ℝ) {d : ℕ} (ρ : ℝ) (j : Fin d) :
    isenEntropyFlux C γ (ρ, (0 : EuclideanSpace ℝ (Fin d))) j = 0 := by
  rw [isenEntropyFlux_def, PiLp.zero_apply, zero_div, mul_zero]

/-- Isentropic entropy variables $D\Phi(\rho, \mathbf{m}) =
\bigl(-\frac{\|\mathbf{m}\|^2}{2\rho^2} + \frac{C\gamma}{\gamma - 1}\rho^{\gamma - 1},\;
\rho^{-1}\mathbf{m}\bigr)$. -/
def isenEntropyVar (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (-‖U.2‖ ^ 2 / (2 * U.1 ^ 2) + (C * γ / (γ - 1)) * U.1 ^ (γ - 1), U.1⁻¹ • U.2)

theorem isenEntropyVar_def (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenEntropyVar C γ U =
      (-‖U.2‖ ^ 2 / (2 * U.1 ^ 2) + (C * γ / (γ - 1)) * U.1 ^ (γ - 1), U.1⁻¹ • U.2) := rfl

@[simp, grind =]
theorem isenEntropyVar_fst (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    (isenEntropyVar C γ U).1 =
      -‖U.2‖ ^ 2 / (2 * U.1 ^ 2) + (C * γ / (γ - 1)) * U.1 ^ (γ - 1) := rfl

@[simp, grind =]
theorem isenEntropyVar_snd (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    (isenEntropyVar C γ U).2 = U.1⁻¹ • U.2 := rfl

/-- Exact multivariable Fréchet derivative of `isenTotalEnergy` on `isenAdmissibleSet d`. -/
theorem hasFDerivAt_isenTotalEnergy {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 1)
    {U : ℝ × EuclideanSpace ℝ (Fin d)} (hU : U ∈ isenAdmissibleSet d) :
    HasFDerivAt (isenTotalEnergy C γ) (isenInnerCLM (isenEntropyVar C γ U)) U := by
  have hρ : 0 < U.1 := hU
  have hkin : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖V.2‖ ^ 2 / (2 * V.1))
      ((2 * U.1)⁻¹ • (2 • (innerSL ℝ U.2).comp (isenMomCLM d)) -
        (‖U.2‖ ^ 2 / (2 * U.1) ^ 2) • ((2 : ℝ) • isenFstCLM d)) U :=
    hasFDerivAt_div_real (isenMomCLM d).hasFDerivAt.norm_sq
      ((isenFstCLM d).hasFDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hρ.ne')
  have hint : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) ↦ isenInternalEnergy C γ V.1)
      (((C * γ / (γ - 1)) * U.1 ^ (γ - 1)) • isenFstCLM d) U :=
    (hasDerivAt_isenInternalEnergy hγ hρ).comp_hasFDerivAt U (isenFstCLM d).hasFDerivAt
  have hsum : HasFDerivAt (isenTotalEnergy C γ) _ U := hkin.add hint
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  simp only [isenInnerCLM_apply, isenInner_def, isenEntropyVar_fst, isenEntropyVar_snd,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul]
  field_simp [hρ.ne']; ring

private theorem isenKinetic_convex_identity {d : ℕ} {a b ρ₁ ρ₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    a * (‖m₁‖ ^ 2 / (2 * ρ₁)) + b * (‖m₂‖ ^ 2 / (2 * ρ₂)) -
        ‖a • m₁ + b • m₂‖ ^ 2 / (2 * (a * ρ₁ + b * ρ₂)) =
      (a * b) / (2 * ρ₁ * ρ₂ * (a * ρ₁ + b * ρ₂)) * ‖ρ₂ • m₁ - ρ₁ • m₂‖ ^ 2 := by
  have hρ : 0 < a * ρ₁ + b * ρ₂ := by positivity
  have h1 : ‖a • m₁ + b • m₂‖ ^ 2 =
      a ^ 2 * ‖m₁‖ ^ 2 + 2 * a * b * @inner ℝ _ _ m₁ m₂ + b ^ 2 * ‖m₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos hb, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  have h2 : ‖ρ₂ • m₁ - ρ₁ • m₂‖ ^ 2 =
      ρ₂ ^ 2 * ‖m₁‖ ^ 2 - 2 * ρ₁ * ρ₂ * @inner ℝ _ _ m₁ m₂ + ρ₁ ^ 2 * ‖m₂‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hρ₁, abs_of_pos hρ₂, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  rw [h1, h2]; field_simp [hρ₁.ne', hρ₂.ne', hρ.ne']; ring

/-- **Strict convexity of total mechanical energy** $\Phi$ on `isenAdmissibleSet d` for
$C > 0$ and $\gamma > 1$. -/
theorem strictConvexOn_isenTotalEnergy {d : ℕ} {C γ : ℝ} (hC : 0 < C) (hγ : 1 < γ) :
    StrictConvexOn ℝ (isenAdmissibleSet d) (isenTotalEnergy C γ) := by
  refine ⟨convex_isenAdmissibleSet d, fun U₁ hU₁ U₂ hU₂ hne a b ha hb hab ↦ ?_⟩
  have hρ₁ : 0 < U₁.1 := hU₁; have hρ₂ : 0 < U₂.1 := hU₂
  have hkin_id := isenKinetic_convex_identity ha hb hρ₁ hρ₂ U₁.2 U₂.2
  have hρ : 0 < a * U₁.1 + b * U₂.1 := by positivity
  have hkin_nn : 0 ≤ (a * b) / (2 * U₁.1 * U₂.1 * (a * U₁.1 + b * U₂.1)) *
      ‖U₂.1 • U₁.2 - U₁.1 • U₂.2‖ ^ 2 := by positivity
  have hc_pos : 0 < C / (γ - 1) := div_pos hC (sub_pos.mpr hγ)
  simp only [isenTotalEnergy_def, smul_eq_mul]
  change ‖a • U₁.2 + b • U₂.2‖ ^ 2 / (2 * (a * U₁.1 + b * U₂.1)) +
      (C / (γ - 1)) * (a * U₁.1 + b * U₂.1) ^ γ < _
  by_cases hρ_eq : U₁.1 = U₂.1
  · have hvel : U₂.1 • U₁.2 - U₁.1 • U₂.2 ≠ 0 := by
      rw [hρ_eq, ← smul_sub]
      exact smul_ne_zero hρ₂.ne' (sub_ne_zero.mpr fun hm ↦ hne (Prod.ext hρ_eq hm))
    have hkin_pos : 0 < (a * b) / (2 * U₁.1 * U₂.1 * (a * U₁.1 + b * U₂.1)) *
        ‖U₂.1 • U₁.2 - U₁.1 • U₂.2‖ ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hvel))
    have hr := (strictConvexOn_rpow hγ).convexOn.2 (Set.mem_Ici.mpr hρ₁.le)
      (Set.mem_Ici.mpr hρ₂.le) ha.le hb.le hab
    simp only [smul_eq_mul] at hr
    nlinarith [mul_le_mul_of_nonneg_left hr hc_pos.le]
  · have hr := (strictConvexOn_rpow hγ).2 (Set.mem_Ici.mpr hρ₁.le) (Set.mem_Ici.mpr hρ₂.le)
      hρ_eq ha hb hab
    simp only [smul_eq_mul] at hr
    nlinarith [mul_lt_mul_of_pos_left hr hc_pos]

/-- Sharpness at the vacuum boundary $\rho = 0$ in primitive variables: for any $d \ge 1$ and
$\gamma \ne 0$, `isenPrimTotalEnergy C γ` fails to be strictly convex on $\{P \mid 0 \le P_1\}$
because it vanishes identically along $\{0\} \times \mathbb{R}^d$. -/
theorem not_strictConvexOn_isenPrimTotalEnergy_nonneg {d : ℕ} (hd : 1 ≤ d) {C γ : ℝ} (hγ : γ ≠ 0) :
    ¬ StrictConvexOn ℝ {P : ℝ × EuclideanSpace ℝ (Fin d) | 0 ≤ P.1} (isenPrimTotalEnergy C γ) := by
  intro hsc
  let P₁ : ℝ × EuclideanSpace ℝ (Fin d) := (0, 0)
  let P₂ : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))
  have hne : P₁ ≠ P₂ := fun h ↦ by
    simpa [P₁, P₂] using congrArg (fun Q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Q.2 ⟨0, hd⟩) h
  have hlt := hsc.2 (show (0 : ℝ) ≤ P₁.1 from le_rfl) (show (0 : ℝ) ≤ P₂.1 from le_rfl) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hzm : isenPrimTotalEnergy C γ ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂) = 0 := by
    rw [← Prod.eta ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂),
      show ((1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂).1 = 0 by simp [P₁, P₂]]
    exact isenPrimTotalEnergy_zero_density hγ _
  rw [isenPrimTotalEnergy_zero_density hγ P₁.2, isenPrimTotalEnergy_zero_density hγ P₂.2,
    hzm] at hlt
  norm_num at hlt

/-- Vacuum blowup in conservative variables: for $\gamma > 0$ and any nonzero momentum
$\mathbf{m} \ne \mathbf{0}$, `isenTotalEnergy C γ (ρ, m)` diverges to $+\infty$ as
$\rho \to 0^+$. -/
theorem tendsto_isenTotalEnergy_zero_atTop {d : ℕ} {C γ : ℝ} (hγ : 0 < γ)
    {m : EuclideanSpace ℝ (Fin d)} (hm : m ≠ 0) :
    Filter.Tendsto (fun ρ ↦ isenTotalEnergy C γ (ρ, m))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h2ρ : Filter.Tendsto (fun ρ : ℝ ↦ 2 * ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (continuous_const_mul (2 : ℝ)).continuousAt (x := (0 : ℝ))
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact mul_pos two_pos hρ
  have hkin : Filter.Tendsto (fun ρ : ℝ ↦ ‖m‖ ^ 2 / (2 * ρ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [div_eq_mul_inv, Function.comp_def] using
      (tendsto_inv_nhdsGT_zero.comp h2ρ).const_mul_atTop (sq_pos_of_pos (norm_pos_iff.mpr hm))
  have hint : Filter.Tendsto (fun ρ : ℝ ↦ (C / (γ - 1)) * ρ ^ γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (Real.continuous_rpow_const hγ.le).continuousAt (x := (0 : ℝ))
    simpa [Real.zero_rpow hγ.ne'] using
      (h.tendsto.mono_left nhdsWithin_le_nhds).const_mul (C / (γ - 1))
  simpa [isenTotalEnergy_def] using hkin.atTop_add hint

/-- Exact potential identity: $\langle D\Phi(U), F_j(U)\rangle - \Psi_j(U) =
C \rho^{\gamma - 1} m_j = p(U) u_j(U)$ for $\gamma \ne 1$ and $\rho \ne 0$. -/
theorem isenInner_isenEntropyVar_isenFlux_sub {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 1) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : U.1 ≠ 0) :
    isenInner (isenEntropyVar C γ U) (isenFlux C γ j U) - isenEntropyFlux C γ U j =
      C * U.1 ^ (γ - 1) * U.2 j := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hpow : U.1 ^ γ = U.1 * U.1 ^ (γ - 1) := by
    rw [Real.rpow_sub_one hρ]; field_simp [hρ]
  rw [isenInner_def, isenEntropyVar_fst, isenEntropyVar_snd, isenFlux_fst, isenFlux_momentum,
    isenEntropyFlux_def, isenTotalEnergy_def, isenPressure_def, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul,
    hpow]
  simp only [conj_trivial, one_mul]
  field_simp [hρ, hγ1]; ring

/-- **Exact Fréchet Entropy-Flux Compatibility** on `isenAdmissibleSet d`:
$D\Psi_j(U) = D\Phi(U) \circ DF_j(U)$. -/
theorem hasFDerivAt_isenEntropyFlux {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 1) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d)} (hU : U ∈ isenAdmissibleSet d) :
    HasFDerivAt (fun V ↦ isenEntropyFlux C γ V j)
      ((isenInnerCLM (isenEntropyVar C γ U)).comp (isenFluxFDeriv C γ j U)) U := by
  have hρ : 0 < U.1 := hU
  let Lcoord : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).comp (isenMomCLM d)
  have hmj : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) ↦ V.2 j) Lcoord U := by
    rw [show (fun V : ℝ × EuclideanSpace ℝ (Fin d) ↦ V.2 j) = Lcoord by
      ext V; simp [Lcoord, isenMomCLM, EuclideanSpace.inner_single_left]]
    exact Lcoord.hasFDerivAt
  have huj := hasFDerivAt_div_real hmj (isenFstCLM d).hasFDerivAt hρ.ne'
  have hp : HasFDerivAt (fun V : ℝ × EuclideanSpace ℝ (Fin d) ↦ isenPressure C γ V.1)
      (isenSoundSpeedSq C γ U.1 • isenFstCLM d) U :=
    (hasDerivAt_isenPressure hρ).comp_hasFDerivAt U (isenFstCLM d).hasFDerivAt
  have hprod : HasFDerivAt (fun V ↦ isenEntropyFlux C γ V j) _ U :=
    ((hasFDerivAt_isenTotalEnergy (C := C) hγ hU).add hp).mul huj
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  have hpow : U.1 ^ γ = U.1 * U.1 ^ (γ - 1) := by
    rw [Real.rpow_sub_one hρ.ne']; field_simp [hρ.ne']
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  simp only [ContinuousLinearMap.comp_apply, isenInnerCLM_apply, isenInner_def,
    isenFluxFDeriv_fst, isenFluxFDeriv_snd C γ j hU, isenEntropyVar_fst, isenEntropyVar_snd,
    add_apply, sub_apply, smul_apply, Pi.add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, EuclideanSpace.inner_single_left,
    smul_eq_mul, isenTotalEnergy_def, isenPressure_def, isenSoundSpeedSq_def, Lcoord, isenMomCLM]
  rw [inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul,
    hpow]
  simp only [conj_trivial, one_mul]
  field_simp [hρ.ne', hγ1]; ring

end TotalEnergyEntropyPair

/-! ### 3. Dafermos Relative Entropy and Weak-Strong Uniqueness -/

section DafermosRelativeEntropy

/-- Relative internal energy $e(\rho_1 \mid \rho_2) = e(\rho_1) - e(\rho_2) -
e'(\rho_2)(\rho_1 - \rho_2)$. -/
def isenRelInternalEnergy (C γ ρ₁ ρ₂ : ℝ) : ℝ :=
  isenInternalEnergy C γ ρ₁ - isenInternalEnergy C γ ρ₂ -
    (C * γ / (γ - 1)) * ρ₂ ^ (γ - 1) * (ρ₁ - ρ₂)

theorem isenRelInternalEnergy_def (C γ ρ₁ ρ₂ : ℝ) :
    isenRelInternalEnergy C γ ρ₁ ρ₂ =
      isenInternalEnergy C γ ρ₁ - isenInternalEnergy C γ ρ₂ -
        (C * γ / (γ - 1)) * ρ₂ ^ (γ - 1) * (ρ₁ - ρ₂) := rfl

@[simp, grind =]
theorem isenRelInternalEnergy_self (C γ ρ : ℝ) : isenRelInternalEnergy C γ ρ ρ = 0 := by
  simp [isenRelInternalEnergy_def]

private lemma isenRelInternalEnergy_aux_eq {C γ ρ₁ ρ₂ : ℝ} (hγ : γ ≠ 1) (hρ₂ : 0 < ρ₂) :
    (1 + γ * (ρ₁ / ρ₂ - 1)) * ((C / (γ - 1)) * ρ₂ ^ γ) =
        (C / (γ - 1)) * ρ₂ ^ γ + (C * γ / (γ - 1)) * ρ₂ ^ (γ - 1) * (ρ₁ - ρ₂) ∧
      (ρ₁ ^ γ / ρ₂ ^ γ) * ((C / (γ - 1)) * ρ₂ ^ γ) = (C / (γ - 1)) * ρ₁ ^ γ := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hρ₂g : (ρ₂ ^ γ) ≠ 0 := (Real.rpow_pos_of_pos hρ₂ γ).ne'
  have hpow : ρ₂ ^ γ = ρ₂ * ρ₂ ^ (γ - 1) := by
    rw [Real.rpow_sub_one hρ₂.ne']; field_simp [hρ₂.ne']
  refine ⟨?_, by field_simp [hρ₂g]⟩
  rw [hpow]; field_simp [hρ₂.ne', hγ1]

/-- Nonnegativity of `isenRelInternalEnergy` for $C \ge 0$, $\gamma > 1$, $\rho_1 \ge 0$, and
$\rho_2 > 0$. -/
theorem isenRelInternalEnergy_nonneg {C γ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hγ : 1 < γ)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂) : 0 ≤ isenRelInternalEnergy C γ ρ₁ ρ₂ := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hs : -1 ≤ ρ₁ / ρ₂ - 1 := by linarith [div_nonneg hρ₁ hρ₂.le]
  have hineq := one_add_mul_self_le_rpow_one_add hs hγ.le
  rw [show (1 : ℝ) + (ρ₁ / ρ₂ - 1) = ρ₁ / ρ₂ by ring, Real.div_rpow hρ₁ hρ₂.le] at hineq
  have hmul := mul_le_mul_of_nonneg_right hineq
    (mul_nonneg (div_nonneg hC hγ1.le) (Real.rpow_pos_of_pos hρ₂ γ).le)
  rcases isenRelInternalEnergy_aux_eq (C := C) (ρ₁ := ρ₁) hγ.ne' hρ₂ with ⟨h1, h2⟩
  rw [isenRelInternalEnergy_def, isenInternalEnergy_def, isenInternalEnergy_def]; linarith

/-- Positive definiteness of `isenRelInternalEnergy`: for $C > 0$, $\gamma > 1$, $\rho_1 \ge 0$,
and $\rho_2 > 0$, `isenRelInternalEnergy C γ ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂`. -/
theorem isenRelInternalEnergy_eq_zero_iff {C γ ρ₁ ρ₂ : ℝ} (hC : 0 < C) (hγ : 1 < γ)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂) : isenRelInternalEnergy C γ ρ₁ ρ₂ = 0 ↔ ρ₁ = ρ₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ isenRelInternalEnergy_self C γ ρ₁⟩
  by_contra hne
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hs : -1 ≤ ρ₁ / ρ₂ - 1 := by linarith [div_nonneg hρ₁ hρ₂.le]
  have hs' : ρ₁ / ρ₂ - 1 ≠ 0 :=
    fun h0 ↦ hne ((div_eq_one_iff_eq hρ₂.ne').mp (sub_eq_zero.mp h0))
  have hineq := one_add_mul_self_lt_rpow_one_add hs hs' hγ
  rw [show (1 : ℝ) + (ρ₁ / ρ₂ - 1) = ρ₁ / ρ₂ by ring, Real.div_rpow hρ₁ hρ₂.le] at hineq
  have hmul := mul_lt_mul_of_pos_right hineq
    (mul_pos (div_pos hC hγ1) (Real.rpow_pos_of_pos hρ₂ γ))
  rcases isenRelInternalEnergy_aux_eq (C := C) (ρ₁ := ρ₁) hγ.ne' hρ₂ with ⟨h1, h2⟩
  rw [isenRelInternalEnergy_def, isenInternalEnergy_def, isenInternalEnergy_def] at heq; linarith

/-- Relative pressure identity: $p(\rho_1) - p(\rho_2) - p'(\rho_2)(\rho_1 - \rho_2) =
(\gamma - 1)\,e(\rho_1 \mid \rho_2)$ for $\gamma \ne 1$. -/
theorem isenRelPressure_eq_mul_isenRelInternalEnergy {C γ : ℝ} (hγ : γ ≠ 1) (ρ₁ ρ₂ : ℝ) :
    isenPressure C γ ρ₁ - isenPressure C γ ρ₂ - isenSoundSpeedSq C γ ρ₂ * (ρ₁ - ρ₂) =
      (γ - 1) * isenRelInternalEnergy C γ ρ₁ ρ₂ := by
  rw [isenPressure_def, isenPressure_def, isenSoundSpeedSq_def, isenRelInternalEnergy_def,
    isenInternalEnergy_def, isenInternalEnergy_def]
  field_simp [sub_ne_zero.mpr hγ]

/-- Dafermos relative entropy $\Phi(U \mid V) = \Phi(U) - \Phi(V) -
\langle D\Phi(V),\, U - V \rangle$. -/
def isenRelEntropy (C γ : ℝ) {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  isenTotalEnergy C γ U - isenTotalEnergy C γ V - isenInner (isenEntropyVar C γ V) (U - V)

theorem isenRelEntropy_def (C γ : ℝ) {d : ℕ} (U V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenRelEntropy C γ U V =
      isenTotalEnergy C γ U - isenTotalEnergy C γ V - isenInner (isenEntropyVar C γ V) (U - V) :=
  rfl

@[simp, grind =]
theorem isenRelEntropy_self (C γ : ℝ) {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenRelEntropy C γ U U = 0 := by simp [isenRelEntropy_def]

/-- Exact kinetic + internal energy decomposition of Dafermos relative entropy on
`isenAdmissibleSet d`:
$\Phi(U \mid V) = \frac{1}{2} \rho_U \|\mathbf{u}_U - \mathbf{u}_V\|^2 + e(\rho_U \mid \rho_V)$. -/
theorem isenRelEntropy_eq_kinetic_add_internal {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 1)
    {U V : ℝ × EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ isenAdmissibleSet d) (hV : V ∈ isenAdmissibleSet d) :
    isenRelEntropy C γ U V =
      (1 / 2) * U.1 * ‖isenVelocity U - isenVelocity V‖ ^ 2 +
        isenRelInternalEnergy C γ U.1 V.1 := by
  have hρU : 0 < U.1 := hU
  have hρV : 0 < V.1 := hV
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hpowV : V.1 ^ γ = V.1 * V.1 ^ (γ - 1) := by
    rw [Real.rpow_sub_one hρV.ne']; field_simp [hρV.ne']
  have hnorm : ‖isenVelocity U - isenVelocity V‖ ^ 2 =
      ‖U.2‖ ^ 2 / U.1 ^ 2 - 2 * inner ℝ U.2 V.2 / (U.1 * V.1) + ‖V.2‖ ^ 2 / V.1 ^ 2 := by
    rw [norm_sub_sq_real, isenVelocity_def, isenVelocity_def, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρU),
      abs_of_pos (inv_pos.mpr hρV), inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; field_simp [hρU.ne', hρV.ne']
  rw [isenRelEntropy_def, isenTotalEnergy_def, isenTotalEnergy_def, isenInner_def,
    isenEntropyVar_fst, isenEntropyVar_snd, isenRelInternalEnergy_def, isenInternalEnergy_def,
    isenInternalEnergy_def, hnorm]
  change _ - _ - (_ * (U.1 - V.1) + inner ℝ (V.1⁻¹ • V.2) (U.2 - V.2)) = _
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm V.2 U.2,
    hpowV]
  field_simp [hρU.ne', hρV.ne', hγ1]; ring

/-- Nonnegativity of Dafermos relative entropy for $C \ge 0$, $\gamma > 1$, and
$U, V \in \mathrm{isenAdmissibleSet}\,d$. -/
theorem isenRelEntropy_nonneg {d : ℕ} {C γ : ℝ} (hC : 0 ≤ C) (hγ : 1 < γ)
    {U V : ℝ × EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ isenAdmissibleSet d) (hV : V ∈ isenAdmissibleSet d) :
    0 ≤ isenRelEntropy C γ U V := by
  have hρU : 0 < U.1 := hU
  rw [isenRelEntropy_eq_kinetic_add_internal hγ.ne' hU hV]
  exact add_nonneg (by positivity) (isenRelInternalEnergy_nonneg hC hγ hρU.le hV)

/-- Positive definiteness of Dafermos relative entropy: for $C > 0$, $\gamma > 1$, and
$U, V \in \mathrm{isenAdmissibleSet}\,d$, $\Phi(U \mid V) = 0 \iff U = V$. -/
theorem isenRelEntropy_eq_zero_iff {d : ℕ} {C γ : ℝ} (hC : 0 < C) (hγ : 1 < γ)
    {U V : ℝ × EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ isenAdmissibleSet d) (hV : V ∈ isenAdmissibleSet d) :
    isenRelEntropy C γ U V = 0 ↔ U = V := by
  have hρU : 0 < U.1 := hU; have hρV : 0 < V.1 := hV
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ isenRelEntropy_self C γ U⟩
  rw [isenRelEntropy_eq_kinetic_add_internal hγ.ne' hU hV] at heq
  have h1 : 0 ≤ (1 / 2) * U.1 * ‖isenVelocity U - isenVelocity V‖ ^ 2 := by positivity
  have h2 := isenRelInternalEnergy_nonneg hC.le hγ hρU.le hρV
  have hρ := (isenRelInternalEnergy_eq_zero_iff hC hγ hρU.le hρV).mp (by linarith)
  have hk0 : (1 / 2) * U.1 * ‖isenVelocity U - isenVelocity V‖ ^ 2 = 0 := by linarith
  have hvel : isenVelocity U = isenVelocity V := sub_eq_zero.mp <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp <| (mul_eq_zero.mp hk0).resolve_left (by positivity)
  exact Prod.ext hρ (by rw [← smul_isenVelocity hρU.ne', ← smul_isenVelocity hρV.ne', hρ, hvel])

/-- Relative flux $F_j(U \mid V) = F_j(U) - F_j(V) - DF_j(V)(U - V)$. -/
def isenRelFlux (C γ : ℝ) {d : ℕ} (j : Fin d) (U V : ℝ × EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  isenFlux C γ j U - isenFlux C γ j V - isenFluxFDeriv C γ j V (U - V)

theorem isenRelFlux_def (C γ : ℝ) {d : ℕ} (j : Fin d) (U V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenRelFlux C γ j U V =
      isenFlux C γ j U - isenFlux C γ j V - isenFluxFDeriv C γ j V (U - V) := rfl

@[simp, grind =]
theorem isenRelFlux_self (C γ : ℝ) {d : ℕ} (j : Fin d) (U : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenRelFlux C γ j U U = 0 := by simp [isenRelFlux_def]

@[simp, grind =]
theorem isenRelFlux_fst (C γ : ℝ) {d : ℕ} (j : Fin d) (U V : ℝ × EuclideanSpace ℝ (Fin d)) :
    (isenRelFlux C γ j U V).1 = 0 := by
  change (isenFlux C γ j U).1 - (isenFlux C γ j V).1 - (isenFluxFDeriv C γ j V (U - V)).1 = 0
  simp [isenFlux_fst, isenFluxFDeriv_fst]

/-- Exact quadratic decomposition of the momentum component of `isenRelFlux` on
`isenAdmissibleSet d`:
$F_j^{\mathrm{mom}}(U \mid V) = \rho_U (u_{U, j} - u_{V, j})(\mathbf{u}_U - \mathbf{u}_V) +
(\gamma - 1)\,e(\rho_U \mid \rho_V)\,\mathbf{e}_j$. -/
theorem isenRelFlux_snd {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 1) (j : Fin d)
    {U V : ℝ × EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ isenAdmissibleSet d) (hV : V ∈ isenAdmissibleSet d) :
    (isenRelFlux C γ j U V).2 =
      ((U.2 j / U.1 - V.2 j / V.1) * U.1) • (isenVelocity U - isenVelocity V) +
        ((γ - 1) * isenRelInternalEnergy C γ U.1 V.1) • EuclideanSpace.single j (1 : ℝ) := by
  have hρU : 0 < U.1 := hU; have hρV : 0 < V.1 := hV
  have hp := isenRelPressure_eq_mul_isenRelInternalEnergy (C := C) hγ U.1 V.1
  ext i
  change (isenFlux C γ j U).2 i - (isenFlux C γ j V).2 i -
    (isenFluxFDeriv C γ j V (U - V)).2 i = _
  rw [isenFluxFDeriv_snd C γ j hV]
  simp only [isenFlux_momentum_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul, PiLp.single_apply, isenVelocity_apply]
  split_ifs with hij
  · rw [mul_one, mul_one, ← hp]; field_simp [hρU.ne', hρV.ne']; ring
  · rw [mul_zero, mul_zero]; field_simp [hρU.ne', hρV.ne']; ring

/-- Pointwise quadratic control of the relative flux by the Dafermos relative entropy on
`isenAdmissibleSet d`:
$\|F_j^{\mathrm{mom}}(U \mid V)\| \le \max(2, \gamma - 1)\,\Phi(U \mid V)$. -/
theorem norm_isenRelFlux_snd_le {d : ℕ} {C γ : ℝ} (hC : 0 ≤ C) (hγ : 1 < γ) (j : Fin d)
    {U V : ℝ × EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ isenAdmissibleSet d) (hV : V ∈ isenAdmissibleSet d) :
    ‖(isenRelFlux C γ j U V).2‖ ≤ max 2 (γ - 1) * isenRelEntropy C γ U V := by
  have hρU : 0 < U.1 := hU
  rw [isenRelFlux_snd hγ.ne' j hU hV, isenRelEntropy_eq_kinetic_add_internal hγ.ne' hU hV]
  have hcoord : |U.2 j / U.1 - V.2 j / V.1| ≤ ‖isenVelocity U - isenVelocity V‖ := by
    simpa [isenVelocity_apply] using PiLp.norm_apply_le (isenVelocity U - isenVelocity V) j
  have h1 : ‖((U.2 j / U.1 - V.2 j / V.1) * U.1) • (isenVelocity U - isenVelocity V)‖ ≤
      2 * ((1 / 2) * U.1 * ‖isenVelocity U - isenVelocity V‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hρU]
    nlinarith [mul_le_mul_of_nonneg_right hcoord (norm_nonneg (isenVelocity U - isenVelocity V)),
      mul_nonneg hρU.le (sq_nonneg ‖isenVelocity U - isenVelocity V‖)]
  have hint_nn := isenRelInternalEnergy_nonneg hC hγ hρU.le hV
  have h2 : ‖((γ - 1) * isenRelInternalEnergy C γ U.1 V.1) •
      EuclideanSpace.single j (1 : ℝ)‖ ≤ (γ - 1) * isenRelInternalEnergy C γ U.1 V.1 := by
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_of_nonneg (mul_nonneg (sub_pos.mpr hγ).le hint_nn)]
  have hkin_nn : 0 ≤ (1 / 2) * U.1 * ‖isenVelocity U - isenVelocity V‖ ^ 2 := by positivity
  have hle := (norm_add_le _ _).trans (add_le_add h1 h2)
  have hm1 := mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) (γ - 1)) hkin_nn
  have hm2 := mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) (γ - 1)) hint_nn
  linarith

/-- Dafermos relative entropy flux $\Psi_j(U \mid V) = \Psi_j(U) - \Psi_j(V) -
\langle D\Phi(V),\, F_j(U) - F_j(V) \rangle$. -/
def isenRelEntropyFlux (C γ : ℝ) {d : ℕ} (j : Fin d)
    (U V : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  isenEntropyFlux C γ U j - isenEntropyFlux C γ V j -
    isenInner (isenEntropyVar C γ V) (isenFlux C γ j U - isenFlux C γ j V)

theorem isenRelEntropyFlux_def (C γ : ℝ) {d : ℕ} (j : Fin d)
    (U V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenRelEntropyFlux C γ j U V =
      isenEntropyFlux C γ U j - isenEntropyFlux C γ V j -
        isenInner (isenEntropyVar C γ V) (isenFlux C γ j U - isenFlux C γ j V) := rfl

@[simp, grind =]
theorem isenRelEntropyFlux_self (C γ : ℝ) {d : ℕ} (j : Fin d)
    (U : ℝ × EuclideanSpace ℝ (Fin d)) : isenRelEntropyFlux C γ j U U = 0 := by
  simp [isenRelEntropyFlux_def]

/-- Exact formula for `isenRelEntropyFlux` on `isenAdmissibleSet d`:
$\Psi_j(U \mid V) = u_{U, j}\,\Phi(U \mid V) + (p(\rho_U) - p(\rho_V))(u_{U, j} - u_{V, j})$. -/
theorem isenRelEntropyFlux_eq {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 1) (j : Fin d)
    {U V : ℝ × EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ isenAdmissibleSet d) (hV : V ∈ isenAdmissibleSet d) :
    isenRelEntropyFlux C γ j U V =
      (U.2 j / U.1) * isenRelEntropy C γ U V +
        (isenPressure C γ U.1 - isenPressure C γ V.1) * (U.2 j / U.1 - V.2 j / V.1) := by
  have hρU : 0 < U.1 := hU
  have hρV : 0 < V.1 := hV
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hpowU : U.1 ^ γ = U.1 * U.1 ^ (γ - 1) := by
    rw [Real.rpow_sub_one hρU.ne']; field_simp [hρU.ne']
  have hpowV : V.1 ^ γ = V.1 * V.1 ^ (γ - 1) := by
    rw [Real.rpow_sub_one hρV.ne']; field_simp [hρV.ne']
  rw [isenRelEntropyFlux_def, isenRelEntropy_def, isenEntropyFlux_def, isenEntropyFlux_def,
    isenTotalEnergy_def, isenTotalEnergy_def, isenPressure_def, isenPressure_def,
    isenInner_def, isenInner_def, isenEntropyVar_fst, isenEntropyVar_snd]
  change _ - _ - (_ * ((isenFlux C γ j U).1 - (isenFlux C γ j V).1) +
      inner ℝ (V.1⁻¹ • V.2) ((isenFlux C γ j U).2 - (isenFlux C γ j V).2)) =
    (U.2 j / U.1) * (_ - _ - (_ * (U.1 - V.1) + inner ℝ (V.1⁻¹ • V.2) (U.2 - V.2))) + _
  simp only [isenFlux_fst, isenFlux_momentum, inner_sub_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_right, PiLp.smul_apply, smul_eq_mul, conj_trivial, one_mul,
    isenPressure_def]
  rw [hpowU, hpowV]
  field_simp [hρU.ne', hρV.ne', hγ1]; ring

/-- Hessian $D^2\Phi(V)$ of `isenTotalEnergy` as a continuous linear map on
$\mathbb{R} \times \mathbb{R}^d$. -/
def isenEntropyHessian (C γ : ℝ) {d : ℕ} (V : ℝ × EuclideanSpace ℝ (Fin d)) :
    (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin d)) :=
  let Lfst := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
  let Lmom := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
  ((‖V.2‖ ^ 2 / V.1 ^ 3 + C * γ * V.1 ^ (γ - 2)) • Lfst -
      (innerSL ℝ ((V.1 ^ 2)⁻¹ • V.2)).comp Lmom).prod
    (V.1⁻¹ • Lmom - Lfst.smulRight ((V.1 ^ 2)⁻¹ • V.2))

theorem isenEntropyHessian_def (C γ : ℝ) {d : ℕ} (V : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenEntropyHessian C γ V =
      let Lfst := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))
      let Lmom := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))
      ((‖V.2‖ ^ 2 / V.1 ^ 3 + C * γ * V.1 ^ (γ - 2)) • Lfst -
          (innerSL ℝ ((V.1 ^ 2)⁻¹ • V.2)).comp Lmom).prod
        (V.1⁻¹ • Lmom - Lfst.smulRight ((V.1 ^ 2)⁻¹ • V.2)) := rfl

@[simp, grind =]
theorem isenEntropyHessian_snd (C γ : ℝ) {d : ℕ} (V A : ℝ × EuclideanSpace ℝ (Fin d)) :
    (isenEntropyHessian C γ V A).2 = V.1⁻¹ • (A.2 - A.1 • isenVelocity V) := by
  ext i
  simp only [isenEntropyHessian_def, ContinuousLinearMap.prod_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', isenVelocity_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Pairing identity for `isenEntropyHessian` showing symmetry and positive semidefiniteness:
$\langle D^2\Phi(V) A, B\rangle =
\rho_V^{-1}\langle A_2 - A_1 \mathbf{u}_V, B_2 - B_1 \mathbf{u}_V\rangle +
C \gamma \rho_V^{\gamma - 2} A_1 B_1$. -/
theorem isenInner_isenEntropyHessian {d : ℕ} (C γ : ℝ) {V : ℝ × EuclideanSpace ℝ (Fin d)}
    (hV : V ∈ isenAdmissibleSet d) (A B : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner (isenEntropyHessian C γ V A) B =
      V.1⁻¹ * inner ℝ (A.2 - A.1 • isenVelocity V) (B.2 - B.1 • isenVelocity V) +
        C * γ * V.1 ^ (γ - 2) * A.1 * B.1 := by
  have hρV : 0 < V.1 := hV
  rw [isenInner_def, isenEntropyHessian_def]
  simp only [ContinuousLinearMap.prod_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    smul_eq_mul, isenVelocity_def, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm A.2 V.2]; field_simp [hρV.ne']; ring

/-- Symmetry of the Hessian bilinear form $\langle D^2\Phi(V) A, B\rangle =
\langle D^2\Phi(V) B, A\rangle$. -/
theorem isenInner_isenEntropyHessian_symm {d : ℕ} (C γ : ℝ)
    {V : ℝ × EuclideanSpace ℝ (Fin d)} (hV : V ∈ isenAdmissibleSet d)
    (A B : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner (isenEntropyHessian C γ V A) B = isenInner (isenEntropyHessian C γ V B) A := by
  rw [isenInner_isenEntropyHessian C γ hV A B, isenInner_isenEntropyHessian C γ hV B A,
    real_inner_comm]; ring

/-- Symmetry of $D^2\Phi(V) DF_j(V)$:
$\langle D^2\Phi(V)[DF_j(V) A], B\rangle = \langle D^2\Phi(V)[DF_j(V) B], A\rangle$. -/
theorem isenInner_isenEntropyHessian_isenFluxFDeriv_symm {d : ℕ} (C γ : ℝ) (j : Fin d)
    {V : ℝ × EuclideanSpace ℝ (Fin d)} (hV : V ∈ isenAdmissibleSet d)
    (A B : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner (isenEntropyHessian C γ V (isenFluxFDeriv C γ j V A)) B =
      isenInner (isenEntropyHessian C γ V (isenFluxFDeriv C γ j V B)) A := by
  have hρV : 0 < V.1 := hV
  have key : ∀ X Y : ℝ × EuclideanSpace ℝ (Fin d),
      isenInner (isenEntropyHessian C γ V (isenFluxFDeriv C γ j V X)) Y =
        (V.2 j / V.1 ^ 2) * inner ℝ (X.2 - X.1 • isenVelocity V) (Y.2 - Y.1 • isenVelocity V) +
          C * γ * V.1 ^ (γ - 2) *
            (X.2 j * Y.1 + Y.2 j * X.1 - (V.2 j / V.1) * X.1 * Y.1) := by
    intro X Y
    rw [isenInner_isenEntropyHessian C γ hV, isenFluxFDeriv_fst, isenFluxFDeriv_snd C γ j hV]
    have hdiff :
        (((X.2 j * V.1 - V.2 j * X.1) / V.1 ^ 2) • V.2 + (V.2 j / V.1) • X.2 +
            (isenSoundSpeedSq C γ V.1 * X.1) • EuclideanSpace.single j (1 : ℝ)) -
          X.2 j • isenVelocity V =
          (V.2 j / V.1) • (X.2 - X.1 • isenVelocity V) +
            (isenSoundSpeedSq C γ V.1 * X.1) • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp only [isenVelocity_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply]
      field_simp [hρV.ne']; ring
    rw [hdiff, inner_add_left, inner_smul_left, inner_smul_left,
      EuclideanSpace.inner_single_left, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      isenVelocity_apply, isenSoundSpeedSq_def]
    have hpow : V.1 ^ (γ - 1) = V.1 * V.1 ^ (γ - 2) := by
      have := Real.rpow_add hρV (γ - 2) 1
      rw [show γ - 2 + 1 = γ - 1 by ring, Real.rpow_one] at this; rw [this]; ring
    rw [hpow]; simp only [conj_trivial, one_mul]; field_simp [hρV.ne']; ring
  rw [key A B, key B A, real_inner_comm]; ring

/-- Fréchet derivative of `isenEntropyVar C γ` on `isenAdmissibleSet d`. -/
theorem hasFDerivAt_isenEntropyVar {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 1)
    {V : ℝ × EuclideanSpace ℝ (Fin d)} (hV : V ∈ isenAdmissibleSet d) :
    HasFDerivAt (isenEntropyVar C γ) (isenEntropyHessian C γ V) V := by
  have hρV : 0 < V.1 := hV
  have h1 : HasFDerivAt
      (fun W : ℝ × EuclideanSpace ℝ (Fin d) ↦
        -‖W.2‖ ^ 2 / (2 * W.1 ^ 2) + (C * γ / (γ - 1)) * W.1 ^ (γ - 1))
      ((‖V.2‖ ^ 2 / V.1 ^ 3 + C * γ * V.1 ^ (γ - 2)) • isenFstCLM d -
        (innerSL ℝ ((V.1 ^ 2)⁻¹ • V.2)).comp (isenMomCLM d)) V := by
    have hnum := ((isenMomCLM d).hasFDerivAt (x := V)).norm_sq.neg
    have hden := (((isenFstCLM d).hasFDerivAt (x := V)).pow 2).const_mul 2
    have hkin := hasFDerivAt_div_real hnum hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hρV.ne'))
    have hd := (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hρV.ne')).const_mul
      (C * γ / (γ - 1))
    rw [show γ - 1 - 1 = γ - 2 by ring] at hd
    have hpow := hd.comp_hasFDerivAt V (isenFstCLM d).hasFDerivAt
    refine (hkin.add hpow).congr_fderiv (ContinuousLinearMap.ext fun W ↦ ?_)
    simp only [add_apply, sub_apply, smul_apply, neg_apply, Pi.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, real_inner_smul_left, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hρV.ne', sub_ne_zero.mpr hγ]; ring
  have h2 : HasFDerivAt (fun W : ℝ × EuclideanSpace ℝ (Fin d) ↦ W.1⁻¹ • W.2)
      (V.1⁻¹ • isenMomCLM d - (isenFstCLM d).smulRight ((V.1 ^ 2)⁻¹ • V.2)) V := by
    have hinv := (hasDerivAt_inv hρV.ne').comp_hasFDerivAt V (isenFstCLM d).hasFDerivAt
    refine (hinv.smul (isenMomCLM d).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun W ↦ ?_)
    ext i
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact h1.prodMk h2

private lemma isenInner_sum_left {d : ℕ} (f : Fin d → ℝ × EuclideanSpace ℝ (Fin d))
    (B : ℝ × EuclideanSpace ℝ (Fin d)) :
    isenInner (∑ j : Fin d, f j) B = ∑ j : Fin d, isenInner (f j) B := by
  simp only [isenInner_def, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, sum_inner,
    Finset.sum_add_distrib]

/-- **Pointwise Dafermos Relative Entropy Identity**: along differentiable trajectories
$U(t), V(t) \in \mathrm{isenAdmissibleSet}\,d$ where $V$ satisfies the classical isentropic Euler
equations $V_t + \sum_j DF_j(V) V_{x_j} = 0$, the time derivative of $\Phi(U \mid V)$ splits into
entropy production, weak-solution residual, and the quadratic Hessian-flux error term. -/
theorem hasDerivAt_isenRelEntropy_pointwise {d : ℕ} {C γ : ℝ} (hγ : γ ≠ 1)
    {U V : ℝ → ℝ × EuclideanSpace ℝ (Fin d)}
    {Ut Vt : ℝ × EuclideanSpace ℝ (Fin d)}
    {Vx : Fin d → ℝ × EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hUt : HasDerivAt U Ut t) (hVt : HasDerivAt V Vt t)
    (hUmem : U t ∈ isenAdmissibleSet d) (hVmem : V t ∈ isenAdmissibleSet d)
    (hVPDE : Vt + ∑ j : Fin d, isenFluxFDeriv C γ j (V t) (Vx j) = 0) :
    HasDerivAt (fun s ↦ isenRelEntropy C γ (U s) (V s))
      (isenInner (isenEntropyVar C γ (U t)) Ut - isenInner (isenEntropyVar C γ (V t)) Ut +
        ∑ j : Fin d, isenInner (isenEntropyHessian C γ (V t) (Vx j))
          (isenFluxFDeriv C γ j (V t) (U t - V t))) t := by
  have hPhiU : HasDerivAt (fun s ↦ isenTotalEnergy C γ (U s))
      (isenInner (isenEntropyVar C γ (U t)) Ut) t := by
    simpa [Function.comp_def, isenInnerCLM_apply] using
      (hasFDerivAt_isenTotalEnergy (C := C) hγ hUmem).comp_hasDerivAt t hUt
  have hPhiV : HasDerivAt (fun s ↦ isenTotalEnergy C γ (V s))
      (isenInner (isenEntropyVar C γ (V t)) Vt) t := by
    simpa [Function.comp_def, isenInnerCLM_apply] using
      (hasFDerivAt_isenTotalEnergy (C := C) hγ hVmem).comp_hasDerivAt t hVt
  have hWt := (hasFDerivAt_isenEntropyVar (C := C) hγ hVmem).comp_hasDerivAt t hVt
  have hpair : HasDerivAt (fun s ↦ isenInner (isenEntropyVar C γ (V s)) (U s - V s))
      (isenInner (isenEntropyHessian C γ (V t) Vt) (U t - V t) +
        isenInner (isenEntropyVar C γ (V t)) (Ut - Vt)) t := by
    have hW1 := (isenFstCLM d).hasFDerivAt.comp_hasDerivAt t hWt
    have hW2 := (isenMomCLM d).hasFDerivAt.comp_hasDerivAt t hWt
    have hD1 := (isenFstCLM d).hasFDerivAt.comp_hasDerivAt t (hUt.sub hVt)
    have hD2 := (isenMomCLM d).hasFDerivAt.comp_hasDerivAt t (hUt.sub hVt)
    exact ((hW1.mul hD1).add (hW2.inner ℝ hD2)).congr_deriv (by
      simp only [isenInner_def, Function.comp_apply, Pi.sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub]
      ring)
  refine ((hPhiU.sub hPhiV).sub hpair).congr_deriv ?_
  have hVt_eq : Vt = -∑ j : Fin d, isenFluxFDeriv C γ j (V t) (Vx j) :=
    eq_neg_of_add_eq_zero_left hVPDE
  have hlin : isenInner (isenEntropyHessian C γ (V t) Vt) (U t - V t) =
      -∑ j : Fin d, isenInner (isenEntropyHessian C γ (V t) (Vx j))
        (isenFluxFDeriv C γ j (V t) (U t - V t)) := by
    rw [hVt_eq, map_neg, map_sum, isenInner_def, Prod.fst_neg, Prod.snd_neg, neg_mul,
      inner_neg_left, ← neg_add]
    change -isenInner (∑ j : Fin d,
      isenEntropyHessian C γ (V t) (isenFluxFDeriv C γ j (V t) (Vx j))) (U t - V t) = _
    rw [isenInner_sum_left]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact (isenInner_isenEntropyHessian_isenFluxFDeriv_symm C γ j hVmem (Vx j) (U t - V t)).trans
      (isenInner_isenEntropyHessian_symm C γ hVmem _ (Vx j))
  have hsub : isenInner (isenEntropyVar C γ (V t)) (Ut - Vt) =
      isenInner (isenEntropyVar C γ (V t)) Ut - isenInner (isenEntropyVar C γ (V t)) Vt := by
    simp only [isenInner_def, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring
  rw [hsub, hlin]; ring

/-- Pointwise bound on the Dafermos error pairing $\langle D^2\Phi(V) V_x,\, F_j(U \mid V)\rangle$
when $0 < \rho_0 \le \rho_V$, $\|\mathbf{u}_V\| \le M_u$, and $\|V_x\| \le M_g$. -/
theorem abs_isenInner_isenEntropyHessian_isenRelFlux_le {d : ℕ} {C γ ρ₀ M_u M_g : ℝ}
    (hC : 0 ≤ C) (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hMu : 0 ≤ M_u) (hMg : 0 ≤ M_g)
    (j : Fin d) {U V Vx : ℝ × EuclideanSpace ℝ (Fin d)}
    (hU : U ∈ isenAdmissibleSet d) (hV : V ∈ isenAdmissibleSet d)
    (hρV : ρ₀ ≤ V.1) (huV : ‖isenVelocity V‖ ≤ M_u) (hVx : ‖Vx‖ ≤ M_g) :
    |isenInner (isenEntropyHessian C γ V Vx) (isenRelFlux C γ j U V)| ≤
      ρ₀⁻¹ * (1 + M_u) * M_g * max 2 (γ - 1) * isenRelEntropy C γ U V := by
  have hρVpos : 0 < V.1 := hV
  rw [isenInner_def, isenRelFlux_fst, mul_zero, zero_add, isenEntropyHessian_snd]
  have hv1 : |Vx.1| ≤ M_g := (norm_fst_le Vx).trans hVx
  have hv2 : ‖Vx.2‖ ≤ M_g := (norm_snd_le Vx).trans hVx
  have hdiff : ‖Vx.2 - Vx.1 • isenVelocity V‖ ≤ (1 + M_u) * M_g := by
    have h1 := norm_sub_le Vx.2 (Vx.1 • isenVelocity V)
    rw [norm_smul, Real.norm_eq_abs] at h1
    nlinarith [mul_le_mul hv1 huV (norm_nonneg _) hMg]
  have hgrad : ‖V.1⁻¹ • (Vx.2 - Vx.1 • isenVelocity V)‖ ≤ ρ₀⁻¹ * (1 + M_u) * M_g := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρVpos)]
    nlinarith [mul_le_mul ((inv_le_inv₀ hρVpos hρ₀).mpr hρV) hdiff
      (norm_nonneg _) (inv_pos.mpr hρ₀).le]
  have hcs := abs_real_inner_le_norm (V.1⁻¹ • (Vx.2 - Vx.1 • isenVelocity V))
    (isenRelFlux C γ j U V).2
  have hm := mul_le_mul hgrad (norm_isenRelFlux_snd_le hC hγ j hU hV) (norm_nonneg _)
    (by positivity)
  linarith

/-- **Dafermos Relative Entropy Grönwall Stability Bound**: if the integrated relative entropy
$\eta(t) = \int_\Omega \Phi(U(t, x) \mid V(t, x))\,d\mu(x)$ is continuous on $[0, T]$ and
satisfies the integrated Dafermos relative entropy inequality with bounded $V$-gradient and
lower density bound $0 < \rho_0 \le V_1(t, x)$, then $\eta(t) \le \eta(0) e^{K t}$ for all
$t \in [0, T]$. -/
theorem dafermos_relEntropy_gronwall_le {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω)
    {d : ℕ} {C γ T ρ₀ M_u M_g : ℝ}
    (hC : 0 ≤ C) (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hMu : 0 ≤ M_u) (hMg : 0 ≤ M_g)
    (U V : ℝ → X → ℝ × EuclideanSpace ℝ (Fin d))
    (Vx : ℝ → X → Fin d → ℝ × EuclideanSpace ℝ (Fin d))
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, U t x ∈ isenAdmissibleSet d)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, V t x ∈ isenAdmissibleSet d)
    (hρV : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ρ₀ ≤ (V t x).1)
    (huV : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ‖isenVelocity (V t x)‖ ≤ M_u)
    (hVx : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ∀ j : Fin d, ‖Vx t x j‖ ≤ M_g)
    (hInt : ∀ t ∈ Set.Icc 0 T,
      MeasureTheory.IntegrableOn (fun x ↦ isenRelEntropy C γ (U t x) (V t x)) Ω μ)
    (hCont : ContinuousOn
      (fun t ↦ ∫ x in Ω, isenRelEntropy C γ (U t x) (V t x) ∂μ) (Set.Icc 0 T))
    (hDafermos : ∀ t ∈ Set.Icc 0 T,
      (∫ x in Ω, isenRelEntropy C γ (U t x) (V t x) ∂μ) ≤
        (∫ x in Ω, isenRelEntropy C γ (U 0 x) (V 0 x) ∂μ) +
          ∫ s in 0..t, ∑ j : Fin d, ∫ x in Ω,
            |isenInner (isenEntropyHessian C γ (V s x) (Vx s x j))
              (isenRelFlux C γ j (U s x) (V s x))| ∂μ)
    (hIntErr : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin d,
      MeasureTheory.IntegrableOn (fun x ↦
        |isenInner (isenEntropyHessian C γ (V t x) (Vx t x j))
          (isenRelFlux C γ j (U t x) (V t x))|) Ω μ)
    (hIntFlux : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s ↦ ∑ j : Fin d, ∫ x in Ω,
        |isenInner (isenEntropyHessian C γ (V s x) (Vx s x j))
          (isenRelFlux C γ j (U s x) (V s x))| ∂μ) MeasureTheory.volume 0 t) :
    ∀ t ∈ Set.Icc 0 T,
      (∫ x in Ω, isenRelEntropy C γ (U t x) (V t x) ∂μ) ≤
        (∫ x in Ω, isenRelEntropy C γ (U 0 x) (V 0 x) ∂μ) *
          Real.exp ((d : ℝ) * (ρ₀⁻¹ * (1 + M_u) * M_g * max 2 (γ - 1)) * t) := by
  let K₀ := ρ₀⁻¹ * (1 + M_u) * M_g * max 2 (γ - 1); let K := (d : ℝ) * K₀
  have hgronwall : ∀ t ∈ Set.Icc 0 T,
      (∫ x in Ω, isenRelEntropy C γ (U t x) (V t x) ∂μ) ≤
        (∫ x in Ω, isenRelEntropy C γ (U 0 x) (V 0 x) ∂μ) +
          K * ∫ s in 0..t, (∫ x in Ω, isenRelEntropy C γ (U s x) (V s x) ∂μ) := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hpt : ∀ s ∈ Set.Icc 0 t,
        (∑ j : Fin d, ∫ x in Ω, |isenInner (isenEntropyHessian C γ (V s x) (Vx s x j))
            (isenRelFlux C γ j (U s x) (V s x))| ∂μ) ≤
          K * ∫ x in Ω, isenRelEntropy C γ (U s x) (V s x) ∂μ := fun s hs ↦ by
      have hsT := hsub hs
      refine (Finset.sum_le_sum (g := fun _ ↦ K₀ * ∫ x in Ω, isenRelEntropy C γ (U s x) (V s x) ∂μ)
        fun j _ ↦ ?_).trans_eq (by simp [K, Finset.sum_const, nsmul_eq_mul, mul_assoc])
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_mono_on (hIntErr s hsT j) ((hInt s hsT).const_mul K₀) hΩ
        fun x hx ↦ abs_isenInner_isenEntropyHessian_isenRelFlux_le hC hγ hρ₀ hMu hMg j
          (hU s hsT x hx) (hV s hsT x hx) (hρV s hsT x hx) (huV s hsT x hx) (hVx s hsT x hx j)
    have hint_le := intervalIntegral.integral_mono_on ht.1 (hIntFlux t ht)
      (((hCont.mono hsub).intervalIntegrable_of_Icc ht.1).const_mul K) hpt
    rw [intervalIntegral.integral_const_mul] at hint_le
    exact (hDafermos t ht).trans (add_le_add_right hint_le _)
  intro t ht
  simpa [K₀, K, sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hCont.integrableOn_Icc
    (by positivity) (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hgronwall) ht
    (hgronwall t ht)

/-- **Dafermos Weak-Strong Uniqueness**: under the hypotheses of
`dafermos_relEntropy_gronwall_le` with $C > 0$, if $U$ and $V$ share initial data
$\int_\Omega \Phi(U(0, x) \mid V(0, x))\,d\mu(x) = 0$, then $U(t, x) = V(t, x)$ for
$\mu\text{-a.e. } x \in \Omega$ at every $t \in [0, T]$. -/
theorem dafermos_weak_strong_uniqueness {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω)
    {d : ℕ} {C γ T ρ₀ M_u M_g : ℝ}
    (hC : 0 < C) (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hMu : 0 ≤ M_u) (hMg : 0 ≤ M_g)
    (U V : ℝ → X → ℝ × EuclideanSpace ℝ (Fin d))
    (Vx : ℝ → X → Fin d → ℝ × EuclideanSpace ℝ (Fin d))
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, U t x ∈ isenAdmissibleSet d)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, V t x ∈ isenAdmissibleSet d)
    (hρV : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ρ₀ ≤ (V t x).1)
    (huV : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ‖isenVelocity (V t x)‖ ≤ M_u)
    (hVx : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ∀ j : Fin d, ‖Vx t x j‖ ≤ M_g)
    (hInt : ∀ t ∈ Set.Icc 0 T,
      MeasureTheory.IntegrableOn (fun x ↦ isenRelEntropy C γ (U t x) (V t x)) Ω μ)
    (hCont : ContinuousOn
      (fun t ↦ ∫ x in Ω, isenRelEntropy C γ (U t x) (V t x) ∂μ) (Set.Icc 0 T))
    (hDafermos : ∀ t ∈ Set.Icc 0 T,
      (∫ x in Ω, isenRelEntropy C γ (U t x) (V t x) ∂μ) ≤
        (∫ x in Ω, isenRelEntropy C γ (U 0 x) (V 0 x) ∂μ) +
          ∫ s in 0..t, ∑ j : Fin d, ∫ x in Ω,
            |isenInner (isenEntropyHessian C γ (V s x) (Vx s x j))
              (isenRelFlux C γ j (U s x) (V s x))| ∂μ)
    (hIntErr : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin d,
      MeasureTheory.IntegrableOn (fun x ↦
        |isenInner (isenEntropyHessian C γ (V t x) (Vx t x j))
          (isenRelFlux C γ j (U t x) (V t x))|) Ω μ)
    (hIntFlux : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s ↦ ∑ j : Fin d, ∫ x in Ω,
        |isenInner (isenEntropyHessian C γ (V s x) (Vx s x j))
          (isenRelFlux C γ j (U s x) (V s x))| ∂μ) MeasureTheory.volume 0 t)
    (hInit : ∫ x in Ω, isenRelEntropy C γ (U 0 x) (V 0 x) ∂μ = 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂(μ.restrict Ω), U t x = V t x := by
  intro t ht
  have hle := dafermos_relEntropy_gronwall_le hΩ hC.le hγ hρ₀ hMu hMg U V Vx
    hU hV hρV huV hVx hInt hCont hDafermos hIntErr hIntFlux t ht
  rw [hInit, zero_mul] at hle
  have hnn : ∀ᵐ x ∂(μ.restrict Ω), 0 ≤ isenRelEntropy C γ (U t x) (V t x) := by
    filter_upwards [MeasureTheory.ae_restrict_mem hΩ] with x hx
    exact isenRelEntropy_nonneg hC.le hγ (hU t ht x hx) (hV t ht x hx)
  have hzero := le_antisymm hle (MeasureTheory.integral_nonneg_of_ae hnn)
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn (hInt t ht)).mp hzero
  filter_upwards [hae, MeasureTheory.ae_restrict_mem hΩ] with x hxeq hx
  exact (isenRelEntropy_eq_zero_iff hC hγ (hU t ht x hx) (hV t ht x hx)).mp hxeq

/-- Specialization of `dafermos_weak_strong_uniqueness` to radial intervals
$[r_1, r_2] \subseteq \mathbb{R}$ with Lebesgue measure. -/
theorem dafermos_weak_strong_uniqueness_radial {d : ℕ} {C γ T r₁ r₂ ρ₀ M_u M_g : ℝ}
    (hC : 0 < C) (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hMu : 0 ≤ M_u) (hMg : 0 ≤ M_g)
    (U V : ℝ → ℝ → ℝ × EuclideanSpace ℝ (Fin d))
    (Vx : ℝ → ℝ → Fin d → ℝ × EuclideanSpace ℝ (Fin d))
    (hU : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc r₁ r₂, U t r ∈ isenAdmissibleSet d)
    (hV : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc r₁ r₂, V t r ∈ isenAdmissibleSet d)
    (hρV : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc r₁ r₂, ρ₀ ≤ (V t r).1)
    (huV : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc r₁ r₂, ‖isenVelocity (V t r)‖ ≤ M_u)
    (hVx : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc r₁ r₂, ∀ j : Fin d, ‖Vx t r j‖ ≤ M_g)
    (hInt : ∀ t ∈ Set.Icc 0 T,
      MeasureTheory.IntegrableOn (fun r ↦ isenRelEntropy C γ (U t r) (V t r))
        (Set.Icc r₁ r₂) MeasureTheory.volume)
    (hCont : ContinuousOn
      (fun t ↦ ∫ r in Set.Icc r₁ r₂, isenRelEntropy C γ (U t r) (V t r)) (Set.Icc 0 T))
    (hDafermos : ∀ t ∈ Set.Icc 0 T,
      (∫ r in Set.Icc r₁ r₂, isenRelEntropy C γ (U t r) (V t r)) ≤
        (∫ r in Set.Icc r₁ r₂, isenRelEntropy C γ (U 0 r) (V 0 r)) +
          ∫ s in 0..t, ∑ j : Fin d, ∫ r in Set.Icc r₁ r₂,
            |isenInner (isenEntropyHessian C γ (V s r) (Vx s r j))
              (isenRelFlux C γ j (U s r) (V s r))|)
    (hIntErr : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin d,
      MeasureTheory.IntegrableOn (fun r ↦
        |isenInner (isenEntropyHessian C γ (V t r) (Vx t r j))
          (isenRelFlux C γ j (U t r) (V t r))|) (Set.Icc r₁ r₂) MeasureTheory.volume)
    (hIntFlux : ∀ t ∈ Set.Icc 0 T,
      IntervalIntegrable (fun s ↦ ∑ j : Fin d, ∫ r in Set.Icc r₁ r₂,
        |isenInner (isenEntropyHessian C γ (V s r) (Vx s r j))
          (isenRelFlux C γ j (U s r) (V s r))|) MeasureTheory.volume 0 t)
    (hInit : ∫ r in Set.Icc r₁ r₂, isenRelEntropy C γ (U 0 r) (V 0 r) = 0) :
    ∀ t ∈ Set.Icc 0 T,
      ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Icc r₁ r₂)), U t r = V t r :=
  dafermos_weak_strong_uniqueness measurableSet_Icc hC hγ hρ₀ hMu hMg U V Vx
    hU hV hρV huV hVx hInt hCont hDafermos hIntErr hIntFlux hInit

end DafermosRelativeEntropy

/-! ### 4. Domain-Authentic 3D Witnesses (`Fin 3`, $C = 1$, $\gamma = 5 / 3$) -/

section Witnesses

/-- Concrete 3D admissible monatomic isentropic state ($\rho = 1$, $\mathbf{m} = (1, 0, 0)$). -/
def sampleIsenState3D : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (1, EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

theorem sampleIsenState3D_def :
    sampleIsenState3D = (1, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := rfl

/-- Positive non-vacuity witness for `isenAdmissibleSet 3`. -/
theorem sampleIsenState3D_mem_isenAdmissibleSet :
    sampleIsenState3D ∈ isenAdmissibleSet 3 := by
  rw [mem_isenAdmissibleSet_iff, sampleIsenState3D_def]; norm_num

/-- Negative non-tautology witness for `isenAdmissibleSet 3`: vacuum state with nonzero momentum
is inadmissible. -/
theorem vacuumState3D_not_mem_isenAdmissibleSet :
    ((0 : ℝ), EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∉ isenAdmissibleSet 3 := by simp

/-- Non-vacuity witness for `strictConvexOn_isenTotalEnergy` on 3D monatomic gas
($C = 1$, $\gamma = 5 / 3$). -/
theorem strictConvexOn_isenTotalEnergy_witness_3D :
    let U₁ : ℝ × EuclideanSpace ℝ (Fin 3) := sampleIsenState3D
    let U₂ : ℝ × EuclideanSpace ℝ (Fin 3) := (2, EuclideanSpace.single (0 : Fin 3) (2 : ℝ))
    isenTotalEnergy 1 (5 / 3) ((1 / 2 : ℝ) • U₁ + (1 / 2 : ℝ) • U₂) <
      (1 / 2 : ℝ) * isenTotalEnergy 1 (5 / 3) U₁ + (1 / 2 : ℝ) * isenTotalEnergy 1 (5 / 3) U₂ := by
  intro U₁ U₂
  have hU₂ : U₂ ∈ isenAdmissibleSet 3 := by rw [mem_isenAdmissibleSet_iff]; norm_num [U₂]
  have hne : U₁ ≠ U₂ := fun h ↦ by
    have hρ := congrArg Prod.fst h; norm_num [U₁, U₂, sampleIsenState3D_def] at hρ
  simpa only [smul_eq_mul] using
    (strictConvexOn_isenTotalEnergy (d := 3) (C := 1) (γ := 5 / 3) zero_lt_one (by norm_num)).2
      sampleIsenState3D_mem_isenAdmissibleSet hU₂ hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)

/-- Negative witness on `Fin 3` ($C = 1$, $\gamma = 5 / 3$): `isenPrimTotalEnergy` is not
strictly convex on $\{P \mid 0 \le P_1\}$. -/
theorem not_strictConvexOn_isenPrimTotalEnergy_nonneg_witness_3D :
    ¬ StrictConvexOn ℝ {P : ℝ × EuclideanSpace ℝ (Fin 3) | 0 ≤ P.1}
      (isenPrimTotalEnergy 1 (5 / 3)) :=
  not_strictConvexOn_isenPrimTotalEnergy_nonneg (by norm_num : 1 ≤ 3) (by norm_num)

/-- Vacuum blowup witness on `Fin 3` ($C = 1$, $\gamma = 5 / 3$): `isenTotalEnergy` diverges
to $+\infty$ as $\rho \to 0^+$ at nonzero momentum $\mathbf{e}_0$. -/
theorem tendsto_isenTotalEnergy_zero_atTop_witness_3D :
    Filter.Tendsto (fun ρ ↦ isenTotalEnergy 1 (5 / 3)
      (ρ, EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine tendsto_isenTotalEnergy_zero_atTop (by norm_num) (fun h ↦ ?_)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h

/-- Positive non-vacuity witness for `isenRelEntropy` on distinct 3D admissible states
($C = 1$, $\gamma = 5 / 3$). -/
theorem isenRelEntropy_pos_witness_3D :
    0 < isenRelEntropy 1 (5 / 3) sampleIsenState3D
      (2, EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) := by
  let V : ℝ × EuclideanSpace ℝ (Fin 3) := (2, EuclideanSpace.single (0 : Fin 3) (2 : ℝ))
  have hV : V ∈ isenAdmissibleSet 3 := by rw [mem_isenAdmissibleSet_iff]; norm_num [V]
  have hnn := isenRelEntropy_nonneg (C := 1) (γ := 5 / 3) zero_le_one (by norm_num)
    sampleIsenState3D_mem_isenAdmissibleSet hV
  have hne : sampleIsenState3D ≠ V := fun h ↦ by
    have hρ := congrArg Prod.fst h; norm_num [sampleIsenState3D_def, V] at hρ
  exact lt_of_le_of_ne hnn (Ne.symm
    ((isenRelEntropy_eq_zero_iff (C := 1) (γ := 5 / 3) zero_lt_one (by norm_num)
      sampleIsenState3D_mem_isenAdmissibleSet hV).not.mpr hne))

/-- Active witness for `isenSoundSpeed_special_n` at $n = 2$ ($\gamma = 5 / 3$, $\rho = 8$). -/
theorem isenSoundSpeed_special_n_witness_3D :
    isenSoundSpeed 1 ((2 + 3 : ℝ) / (2 + 1)) 8 = Real.sqrt (5 / 3) * (8 : ℝ) ^ (1 / 3 : ℝ) := by
  have h := isenSoundSpeed_special_n (n := 2) (by norm_num) 8
  norm_num at h ⊢; exact h

end Witnesses

end CompressibleEuler
