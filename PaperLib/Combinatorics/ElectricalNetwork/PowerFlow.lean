module

public import PaperLib.Combinatorics.ElectricalNetwork.AdmittanceMatrix
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Bus-Injection AC Power Flow, Quadratic Admittance Factorization, and Gauge Invariance

Bus complex power injections, power-flow admittance coupling matrices, branch and shunt currents,
polar sending-end branch power flow equations, and global $\mathrm{U}(1)$ phase-rotation gauge
invariance on complex electrical networks under standard Lean axioms.

## Main declarations

- `ElectricalNetwork.busPowerInjection`, `ElectricalNetwork.star_busPowerInjection_apply`,
  `ElectricalNetwork.powerFlowMatrix`, `ElectricalNetwork.branchShuntCurrent`,
  `ElectricalNetwork.linePowerFlow`, `ElectricalNetwork.polarVoltage`: nodal complex power
  injections $s(Y, x)_i = x_i \overline{(Yx)_i}$, admittance coupling matrix
  $F(A, x) = \mathrm{diag}(\bar{x}) A^{\mathrm{H}} \mathrm{diag}(Ax)$, branch/shunt currents,
  sending-end branch power flows, and polar bus voltage vectors.
- `ElectricalNetwork.branchShuntCurrent_eq_diagonal_mulVec`,
  `ElectricalNetwork.star_busPowerInjection_eq_powerFlowMatrix_mulVec`: linear factorization of
  branch/shunt currents and conjugated nodal power injections in terms of admittance weights $w$.
- `ElectricalNetwork.linePowerFlow_polar_eq`, `ElectricalNetwork.linePowerFlow_re_polar`,
  `ElectricalNetwork.linePowerFlow_im_polar`: polar active and reactive sending-end branch power
  flow equations.
- `ElectricalNetwork.polarVoltage_add_const`, `ElectricalNetwork.powerFlowMatrix_exp_smul`,
  `ElectricalNetwork.busPowerInjection_exp_smul`,
  `ElectricalNetwork.powerFlowMatrix_polarVoltage_add_const`,
  `ElectricalNetwork.busPowerInjection_polarVoltage_add_const`: global $\mathrm{U}(1)$
  phase-rotation invariance.
- `ElectricalNetwork.twoBus_admittance_witness`,
  `ElectricalNetwork.twoBus_phaseShifter_witness`,
  `ElectricalNetwork.triangle_admittance_witness`: concrete two-bus, phase-shifting, and three-bus
  triangle power-flow witnesses.

## References

* Samuel Talkington, Daniel Turizo, Sergio A. Dorado-Rojas, Rahul K. Gupta, Daniel K. Molzahn,
  *Differentiating Through Power Flow Solutions for Admittance and Topology Control*,
  arXiv:2510.17071 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace ElectricalNetwork

/-! ### 1. Power Injections, Coupling Matrix, Currents, and Polar Voltages -/

section Definitions

/-- The vector of net complex power injections `s(Y, x)_i = x_i * star ((Y *ᵥ x) i)` for nodal
admittance matrix `Y ∈ ℂ^{V × V}` and complex bus voltage vector `x : V → ℂ`. -/
def busPowerInjection {V : Type*} [Fintype V] (Y : Matrix V V ℂ) (x : V → ℂ) : V → ℂ :=
  fun i ↦ x i * star ((Y *ᵥ x) i)

theorem busPowerInjection_def {V : Type*} [Fintype V] (Y : Matrix V V ℂ) (x : V → ℂ) :
    busPowerInjection Y x = fun i ↦ x i * star ((Y *ᵥ x) i) := by rfl

@[simp, grind =]
theorem busPowerInjection_apply {V : Type*} [Fintype V] (Y : Matrix V V ℂ) (x : V → ℂ) (i : V) :
    busPowerInjection Y x i = x i * star ((Y *ᵥ x) i) := by rfl

/-- Complex conjugate of a nodal power injection component. -/
theorem star_busPowerInjection_apply {V : Type*} [Fintype V] (Y : Matrix V V ℂ) (x : V → ℂ)
    (i : V) : star (busPowerInjection Y x i) = star (x i) * (Y *ᵥ x) i := by
  simp [busPowerInjection_apply, mul_comm]

/-- The power-flow admittance coupling matrix `F(A, x) = diag(star ∘ x) * Aᴴ * diag(A *ᵥ x)`. -/
def powerFlowMatrix {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    (A : Matrix R V ℂ) (x : V → ℂ) : Matrix V R ℂ :=
  Matrix.diagonal (star ∘ x) * Aᴴ * Matrix.diagonal (A *ᵥ x)

theorem powerFlowMatrix_def {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    (A : Matrix R V ℂ) (x : V → ℂ) :
    powerFlowMatrix A x = Matrix.diagonal (star ∘ x) * Aᴴ * Matrix.diagonal (A *ᵥ x) := by rfl

@[simp, grind =]
theorem powerFlowMatrix_apply {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    (A : Matrix R V ℂ) (x : V → ℂ) (i : V) (r : R) :
    powerFlowMatrix A x i r = star (x i) * star (A r i) * (A *ᵥ x) r := by
  simp [powerFlowMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The branch/shunt current vector `diag(w) *ᵥ (A *ᵥ x)` induced by incidence matrix `A`,
admittance weights `w`, and complex bus voltages `x`. -/
def branchShuntCurrent {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R]
    (A : Matrix R V ℂ) (w : R → ℂ) (x : V → ℂ) : R → ℂ :=
  Matrix.diagonal w *ᵥ (A *ᵥ x)

theorem branchShuntCurrent_def {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R]
    (A : Matrix R V ℂ) (w : R → ℂ) (x : V → ℂ) :
    branchShuntCurrent A w x = Matrix.diagonal w *ᵥ (A *ᵥ x) := by rfl

@[simp, grind =]
theorem branchShuntCurrent_apply {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R]
    (A : Matrix R V ℂ) (w : R → ℂ) (x : V → ℂ) (r : R) :
    branchShuntCurrent A w x r = w r * (A *ᵥ x) r := by
  rw [branchShuntCurrent_def, Matrix.mulVec_diagonal]

/-- Sending-end complex power flow `s_{ij} = x_i * star (w_{ij} * (x_i - x_j))` from bus `i` to
bus `j` across a series branch of admittance `w_{ij}`. -/
def linePowerFlow (x_i x_j w_ij : ℂ) : ℂ := x_i * star (w_ij * (x_i - x_j))

theorem linePowerFlow_def :
    linePowerFlow = fun x_i x_j w_ij ↦ x_i * star (w_ij * (x_i - x_j)) := by rfl

@[simp, grind =]
theorem linePowerFlow_apply (x_i x_j w_ij : ℂ) :
    linePowerFlow x_i x_j w_ij = x_i * star (w_ij * (x_i - x_j)) := by rfl

/-- Complex bus voltage vector `x_i = v_i * exp (I * δ_i)` parameterized by real voltage
magnitudes `v` and phase angles `δ`. -/
noncomputable def polarVoltage {V : Type*} (v δ : V → ℝ) : V → ℂ :=
  fun i ↦ (v i : ℂ) * Complex.exp (Complex.I * δ i)

theorem polarVoltage_def {V : Type*} (v δ : V → ℝ) :
    polarVoltage v δ = fun i ↦ (v i : ℂ) * Complex.exp (Complex.I * δ i) := by rfl

@[simp, grind =]
theorem polarVoltage_apply {V : Type*} (v δ : V → ℝ) (i : V) :
    polarVoltage v δ i = (v i : ℂ) * Complex.exp (Complex.I * δ i) := by rfl

end Definitions

/-! ### 2. Quadratic Factorization, Polar Branch Flows, and Gauge Invariance -/

section FactorizationAndGauge

/-- Componentwise commutativity of branch/shunt currents:
`diag(w) *ᵥ (A *ᵥ x) = diag(A *ᵥ x) *ᵥ w`. -/
theorem branchShuntCurrent_eq_diagonal_mulVec {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R]
    (A : Matrix R V ℂ) (w : R → ℂ) (x : V → ℂ) :
    branchShuntCurrent A w x = Matrix.diagonal (A *ᵥ x) *ᵥ w := by
  ext r; rw [branchShuntCurrent_apply, Matrix.mulVec_diagonal, mul_comm]

/-- Quadratic admittance power-flow factorization:
`star ∘ busPowerInjection (admittanceMatrix A w) x = powerFlowMatrix A x *ᵥ w`. -/
theorem star_busPowerInjection_eq_powerFlowMatrix_mulVec {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R] (A : Matrix R V ℂ) (w : R → ℂ) (x : V → ℂ) :
    star ∘ busPowerInjection (admittanceMatrix A w) x = powerFlowMatrix A x *ᵥ w := by
  ext i
  rw [Function.comp_apply, star_busPowerInjection_apply, admittanceMatrix_def,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← branchShuntCurrent_def, branchShuntCurrent_eq_diagonal_mulVec,
    powerFlowMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Function.comp_apply]

private lemma star_exp_I_mul (θ : ℝ) :
    star (Complex.exp (Complex.I * θ)) = Complex.exp (Complex.I * (-θ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * θ)) = Complex.exp (Complex.I * (-θ))
  rw [← Complex.exp_conj]
  simp [mul_comm]

private lemma exp_I_mul_re (θ : ℝ) : (Complex.exp (Complex.I * θ)).re = Real.cos θ := by
  rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re θ

private lemma exp_I_mul_im (θ : ℝ) : (Complex.exp (Complex.I * θ)).im = Real.sin θ := by
  rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im θ

/-- Polar decomposition of the sending-end complex branch power flow `linePowerFlow`. -/
theorem linePowerFlow_polar_eq (v_i v_j δ_i δ_j r_ij φ_ij : ℝ) :
    linePowerFlow ((v_i : ℂ) * Complex.exp (Complex.I * δ_i))
      ((v_j : ℂ) * Complex.exp (Complex.I * δ_j))
      ((r_ij : ℂ) * Complex.exp (Complex.I * φ_ij)) =
      (v_i * r_ij : ℂ) *
        (Complex.exp (Complex.I * ((-φ_ij : ℝ) : ℂ)) * v_i -
          Complex.exp (Complex.I * ((δ_i - δ_j - φ_ij : ℝ) : ℂ)) * v_j) := by
  rw [linePowerFlow_apply]
  simp only [star_mul', star_sub, Complex.star_def, Complex.conj_ofReal]
  simp only [← Complex.star_def, star_exp_I_mul]
  have h1 : Complex.exp (Complex.I * δ_i) *
      (Complex.exp (Complex.I * (-φ_ij)) * Complex.exp (Complex.I * (-δ_i))) =
      Complex.exp (Complex.I * ((-φ_ij : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * δ_i) *
      (Complex.exp (Complex.I * (-φ_ij)) * Complex.exp (Complex.I * (-δ_j))) =
      Complex.exp (Complex.I * ((δ_i - δ_j - φ_ij : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [show (v_i : ℂ) * Complex.exp (Complex.I * δ_i) *
      ((r_ij : ℂ) * Complex.exp (Complex.I * (-φ_ij)) *
        ((v_i : ℂ) * Complex.exp (Complex.I * (-δ_i)) -
          (v_j : ℂ) * Complex.exp (Complex.I * (-δ_j)))) =
    (v_i * r_ij : ℂ) *
      (Complex.exp (Complex.I * δ_i) *
        (Complex.exp (Complex.I * (-φ_ij)) * Complex.exp (Complex.I * (-δ_i))) * v_i -
       Complex.exp (Complex.I * δ_i) *
        (Complex.exp (Complex.I * (-φ_ij)) * Complex.exp (Complex.I * (-δ_j))) * v_j) by ring,
    h1, h2]

private lemma linePowerFlow_polar_norm_eq (v_i v_j δ_i δ_j φ_ij : ℝ) (w_ij : ℂ)
    (hw : w_ij = (‖w_ij‖ : ℂ) * Complex.exp (Complex.I * φ_ij)) :
    linePowerFlow ((v_i : ℂ) * Complex.exp (Complex.I * δ_i))
      ((v_j : ℂ) * Complex.exp (Complex.I * δ_j)) w_ij =
      ((v_i * ‖w_ij‖ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((-φ_ij : ℝ) : ℂ)) * v_i -
          Complex.exp (Complex.I * ((δ_i - δ_j - φ_ij : ℝ) : ℂ)) * v_j) := by
  conv_lhs => rw [hw, linePowerFlow_polar_eq]
  push_cast; rfl

/-- Active (real) branch power flow in polar coordinates. -/
theorem linePowerFlow_re_polar (v_i v_j δ_i δ_j φ_ij : ℝ) (w_ij : ℂ)
    (hw : w_ij = (‖w_ij‖ : ℂ) * Complex.exp (Complex.I * φ_ij)) :
    (linePowerFlow ((v_i : ℂ) * Complex.exp (Complex.I * δ_i))
      ((v_j : ℂ) * Complex.exp (Complex.I * δ_j)) w_ij).re =
      v_i * ‖w_ij‖ * (v_i * Real.cos φ_ij - v_j * Real.cos (δ_i - δ_j - φ_ij)) := by
  rw [linePowerFlow_polar_norm_eq v_i v_j δ_i δ_j φ_ij w_ij hw]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mul_zero, exp_I_mul_re, Real.cos_neg]
  ring

/-- Reactive (imaginary) branch power flow in polar coordinates. -/
theorem linePowerFlow_im_polar (v_i v_j δ_i δ_j φ_ij : ℝ) (w_ij : ℂ)
    (hw : w_ij = (‖w_ij‖ : ℂ) * Complex.exp (Complex.I * φ_ij)) :
    (linePowerFlow ((v_i : ℂ) * Complex.exp (Complex.I * δ_i))
      ((v_j : ℂ) * Complex.exp (Complex.I * δ_j)) w_ij).im =
      -(v_i * ‖w_ij‖ * (v_i * Real.sin φ_ij + v_j * Real.sin (δ_i - δ_j - φ_ij))) := by
  rw [linePowerFlow_polar_norm_eq v_i v_j δ_i δ_j φ_ij w_ij hw]
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, mul_zero, exp_I_mul_im, Real.sin_neg]
  ring

/-- Shifting all bus voltage angles by `θ` multiplies `polarVoltage v δ` by `exp (I * θ)`. -/
theorem polarVoltage_add_const {V : Type*} (v δ : V → ℝ) (θ : ℝ) :
    polarVoltage v (fun i ↦ δ i + θ) = Complex.exp (Complex.I * θ) • polarVoltage v δ := by
  ext i
  simp only [polarVoltage_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; rw [mul_add, Complex.exp_add]; ring

private lemma star_exp_mul_exp (θ : ℝ) :
    star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
  rw [star_exp_I_mul, ← Complex.exp_add]; simp

/-- Global $\mathrm{U}(1)$ phase-rotation invariance of the power-flow coupling matrix `F(A, x)`.
-/
theorem powerFlowMatrix_exp_smul {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]
    [DecidableEq R] (A : Matrix R V ℂ) (x : V → ℂ) (θ : ℝ) :
    powerFlowMatrix A (Complex.exp (Complex.I * θ) • x) = powerFlowMatrix A x := by
  ext i r
  simp only [powerFlowMatrix_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [show star (Complex.exp (Complex.I * θ)) * star (x i) * star (A r i) *
      (Complex.exp (Complex.I * θ) * (A *ᵥ x) r) =
    (star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) *
      (star (x i) * star (A r i) * (A *ᵥ x) r) by ring, star_exp_mul_exp, one_mul]

/-- Global $\mathrm{U}(1)$ phase-rotation invariance of the nodal complex power injection vector
`s(Y, x)`. -/
theorem busPowerInjection_exp_smul {V : Type*} [Fintype V] (Y : Matrix V V ℂ) (x : V → ℂ)
    (θ : ℝ) :
    busPowerInjection Y (Complex.exp (Complex.I * θ) • x) = busPowerInjection Y x := by
  ext i
  simp only [busPowerInjection_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  rw [show Complex.exp (Complex.I * θ) * x i *
      (star (Complex.exp (Complex.I * θ)) * star ((Y *ᵥ x) i)) =
    (star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ)) *
      (x i * star ((Y *ᵥ x) i)) by ring, star_exp_mul_exp, one_mul]

/-- Shifting all bus voltage angles by a uniform constant `θ` leaves `powerFlowMatrix` invariant.
-/
theorem powerFlowMatrix_polarVoltage_add_const {V R : Type*} [Fintype V] [Fintype R]
    [DecidableEq V] [DecidableEq R] (A : Matrix R V ℂ) (v δ : V → ℝ) (θ : ℝ) :
    powerFlowMatrix A (polarVoltage v (fun i ↦ δ i + θ)) =
      powerFlowMatrix A (polarVoltage v δ) := by
  rw [polarVoltage_add_const, powerFlowMatrix_exp_smul]

/-- Shifting all bus voltage angles by a uniform constant `θ` leaves `busPowerInjection`
invariant. -/
theorem busPowerInjection_polarVoltage_add_const {V : Type*} [Fintype V] (Y : Matrix V V ℂ)
    (v δ : V → ℝ) (θ : ℝ) :
    busPowerInjection Y (polarVoltage v (fun i ↦ δ i + θ)) =
      busPowerInjection Y (polarVoltage v δ) := by
  rw [polarVoltage_add_const, busPowerInjection_exp_smul]

end FactorizationAndGauge

/-! ### 3. Concrete Power-Flow Witnesses -/

section Witnesses

private lemma witness_polar_pi_div_six (v₀ c : ℝ) (hc : 0 ≤ c) :
    let w₀₁ : ℂ := (c : ℂ) * Complex.exp (Complex.I * (Real.pi / 6))
    (linePowerFlow ((v₀ : ℂ) * Complex.exp (Complex.I * (Real.pi / 2)))
      ((1 : ℂ) * Complex.exp (Complex.I * 0)) w₀₁).re =
      v₀ * c * (v₀ * (Real.sqrt 3 / 2) - 1 / 2) ∧
    (linePowerFlow ((v₀ : ℂ) * Complex.exp (Complex.I * (Real.pi / 2)))
      ((1 : ℂ) * Complex.exp (Complex.I * 0)) w₀₁).im =
      -(v₀ * c * (v₀ * (1 / 2) + Real.sqrt 3 / 2)) := by
  intro w₀₁
  have hnorm : ‖w₀₁‖ = c := by
    rw [show w₀₁ = (c : ℂ) * Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) from by
      push_cast; rfl, norm_mul, Complex.norm_of_nonneg hc, mul_comm (Complex.I : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_eq : w₀₁ = (‖w₀₁‖ : ℂ) * Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) := by
    rw [hnorm]; push_cast; rfl
  have hang : Real.pi / 2 - 0 - Real.pi / 6 = Real.pi / 3 := by ring
  constructor
  · have hre := linePowerFlow_re_polar v₀ 1 (Real.pi / 2) 0 (Real.pi / 6) w₀₁ hw_eq
    push_cast at hre; rw [hre, hnorm, hang, Real.cos_pi_div_six, Real.cos_pi_div_three]; ring
  · have him := linePowerFlow_im_polar v₀ 1 (Real.pi / 2) 0 (Real.pi / 6) w₀₁ hw_eq
    push_cast at him; rw [him, hnorm, hang, Real.sin_pi_div_six, Real.sin_pi_div_three]; ring

/-- Concrete two-bus network witness verifying `admittanceMatrix` entries, the quadratic
factorization `star ∘ busPowerInjection = powerFlowMatrix *ᵥ w`, and exact polar active/reactive
branch power flows. -/
theorem twoBus_admittance_witness (w_br : OrderedPair 2 → ℂ) (w_sh : Fin 2 → ℂ)
    (x : Fin 2 → ℂ) :
    let e₀₁ : OrderedPair 2 := ⟨(0, 1), by decide⟩
    let w : OrderedPair 2 ⊕ Fin 2 → ℂ := Sum.elim w_br w_sh
    let Y := admittanceMatrix (completeAugmentedIncidence 2) w
    Fintype.card (OrderedPair 2 ⊕ Fin 2) = 3 ∧
      Y 0 0 = w_sh 0 + w_br e₀₁ ∧ Y 0 1 = -w_br e₀₁ ∧
      Y 1 0 = -w_br e₀₁ ∧ Y 1 1 = w_sh 1 + w_br e₀₁ ∧
      star ∘ busPowerInjection Y x = powerFlowMatrix (completeAugmentedIncidence 2) x *ᵥ w ∧
      (let w₀₁ : ℂ := (2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 6))
       (linePowerFlow ((1 : ℂ) * Complex.exp (Complex.I * (Real.pi / 2)))
         ((1 : ℂ) * Complex.exp (Complex.I * 0)) w₀₁).re = Real.sqrt 3 - 1 ∧
       (linePowerFlow ((1 : ℂ) * Complex.exp (Complex.I * (Real.pi / 2)))
         ((1 : ℂ) * Complex.exp (Complex.I * 0)) w₀₁).im = -(1 + Real.sqrt 3)) := by
  intro e₀₁ w Y
  obtain ⟨hcard, h00, h01, h10, h11⟩ := twoBus_completeAdmittance_entries w_br w_sh
  refine ⟨hcard, h00, h01, h10, h11,
    star_busPowerInjection_eq_powerFlowMatrix_mulVec (completeAugmentedIncidence 2) w x, ?_⟩
  obtain ⟨hre, him⟩ := witness_polar_pi_div_six 1 2 (by norm_num)
  norm_num at hre him ⊢; exact ⟨by rw [hre]; ring, by rw [him]; ring⟩

/-- Concrete two-bus phase-shifting transformer witness using `generalizedIncidenceMatrix` with
non-unit complex tap `exp (I * α)` on the sending bus, producing asymmetric Hermitian off-diagonal
admittance entries while preserving `star ∘ busPowerInjection = powerFlowMatrix *ᵥ w`. -/
theorem twoBus_phaseShifter_witness (α : ℝ) (w_line : ℂ) (x : Fin 2 → ℂ) :
    let fromNode : Fin 1 → Fin 2 := fun _ ↦ 0
    let toNode : Fin 1 → Fin 2 := fun _ ↦ 1
    let tapFrom : Fin 1 → ℂ := fun _ ↦ Complex.exp (Complex.I * α)
    let tapTo : Fin 1 → ℂ := fun _ ↦ 1
    let A := generalizedIncidenceMatrix fromNode toNode tapFrom tapTo
    let w : Fin 1 → ℂ := fun _ ↦ w_line
    let Y := admittanceMatrix A w
    Y 0 0 = w_line ∧ Y 0 1 = -Complex.exp (Complex.I * (-α)) * w_line ∧
      Y 1 0 = -Complex.exp (Complex.I * α) * w_line ∧ Y 1 1 = w_line ∧
      star ∘ busPowerInjection Y x = powerFlowMatrix A x *ᵥ w := by
  intro fromNode toNode tapFrom tapTo A w Y
  obtain ⟨h00, h01, h10, h11⟩ :=
    singleBranch_tap_admittance_entries (Complex.exp (Complex.I * α)) w_line
  refine ⟨?_, ?_, ?_, h11, star_busPowerInjection_eq_powerFlowMatrix_mulVec A w x⟩
  · dsimp only [Y, A, w, fromNode, toNode, tapFrom, tapTo]
    rw [h00, mul_right_comm, star_exp_mul_exp, one_mul]
  · dsimp only [Y, A, w, fromNode, toNode, tapFrom, tapTo]
    rw [h01, star_exp_I_mul]
  · dsimp only [Y, A, w, fromNode, toNode, tapFrom, tapTo]
    rw [h10]; ring

/-- Concrete three-bus triangle network witness verifying `admittanceMatrix` diagonal and
off-diagonal entries, `star ∘ busPowerInjection = powerFlowMatrix *ᵥ w`, polar branch power flow,
and global $\mathrm{U}(1)$ phase-rotation invariance. -/
theorem triangle_admittance_witness (w_br : OrderedPair 3 → ℂ) (w_sh : Fin 3 → ℂ)
    (v δ : Fin 3 → ℝ) (θ : ℝ) :
    let e₀₁ : OrderedPair 3 := ⟨(0, 1), by decide⟩
    let e₀₂ : OrderedPair 3 := ⟨(0, 2), by decide⟩
    let e₁₂ : OrderedPair 3 := ⟨(1, 2), by decide⟩
    let w : OrderedPair 3 ⊕ Fin 3 → ℂ := Sum.elim w_br w_sh
    let Y := admittanceMatrix (completeAugmentedIncidence 3) w
    Fintype.card (OrderedPair 3 ⊕ Fin 3) = 6 ∧
      Y 0 0 = w_sh 0 + w_br e₀₁ + w_br e₀₂ ∧ Y 1 1 = w_sh 1 + w_br e₀₁ + w_br e₁₂ ∧
      Y 2 2 = w_sh 2 + w_br e₀₂ + w_br e₁₂ ∧ Y 0 1 = -w_br e₀₁ ∧
      Y 0 2 = -w_br e₀₂ ∧ Y 1 2 = -w_br e₁₂ ∧
      star ∘ busPowerInjection Y (polarVoltage v δ) =
        powerFlowMatrix (completeAugmentedIncidence 3) (polarVoltage v δ) *ᵥ w ∧
      busPowerInjection Y (polarVoltage v (fun i ↦ δ i + θ)) =
        busPowerInjection Y (polarVoltage v δ) ∧
      (let w₀₁ : ℂ := (3 : ℂ) * Complex.exp (Complex.I * (Real.pi / 6))
       (linePowerFlow ((2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 2)))
         ((1 : ℂ) * Complex.exp (Complex.I * 0)) w₀₁).re = 6 * Real.sqrt 3 - 3 ∧
       (linePowerFlow ((2 : ℂ) * Complex.exp (Complex.I * (Real.pi / 2)))
         ((1 : ℂ) * Complex.exp (Complex.I * 0)) w₀₁).im = -(6 + 3 * Real.sqrt 3)) := by
  intro e₀₁ e₀₂ e₁₂ w Y
  have herase0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by ext j; fin_cases j <;> simp
  have herase1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by ext j; fin_cases j <;> simp
  have herase2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by ext j; fin_cases j <;> simp
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have hYself : ∀ i, Y i i = w_sh i + ∑ j ∈ Finset.univ.erase i, symBranchWeight w_br i j :=
    fun i ↦ admittanceMatrix_complete_apply_self w_br w_sh i
  have hYne : ∀ {i j}, i ≠ j → Y i j = -symBranchWeight w_br i j :=
    fun hij ↦ admittanceMatrix_complete_apply_ne w_br w_sh hij
  refine ⟨by rw [card_orderedPair_add_fin], ?_, ?_, ?_, ?_, ?_, ?_,
    star_busPowerInjection_eq_powerFlowMatrix_mulVec (completeAugmentedIncidence 3) w
      (polarVoltage v δ),
    busPowerInjection_polarVoltage_add_const Y v δ θ, ?_⟩
  · rw [hYself, herase0]; simp [h01, h02, e₀₁, e₀₂, add_assoc]
  · rw [hYself, herase1]; simp [not_lt_of_gt h01, h12, e₀₁, e₁₂, add_assoc]
  · rw [hYself, herase2]; simp [not_lt_of_gt h02, not_lt_of_gt h12, e₀₂, e₁₂, add_assoc]
  · rw [hYne (by decide)]; simp [h01, e₀₁]
  · rw [hYne (by decide)]; simp [h02, e₀₂]
  · rw [hYne (by decide)]; simp [h12, e₁₂]
  · obtain ⟨hre, him⟩ := witness_polar_pi_div_six 2 3 (by norm_num)
    norm_num at hre him ⊢; exact ⟨by rw [hre]; ring, by rw [him]; ring⟩

end Witnesses

end ElectricalNetwork
