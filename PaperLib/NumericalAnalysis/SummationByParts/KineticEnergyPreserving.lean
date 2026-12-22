module

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.Analysis.Real.LogarithmicMean
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kinetic-Energy-Preserving and Chandrashekar Entropy-Conservative Two-Point Euler Fluxes

This module develops the theory of kinetic-energy-preserving (KEP) two-point numerical fluxes in
the sense of Jameson and Ranocha and Chandrashekar's calorically-perfect kinetic-energy-preserving
and Tadmor entropy-conservative two-point flux for the multi-dimensional compressible Euler
equations in general spatial dimension `d : ℕ`, proved under standard Lean axioms.

## Mathematical overview

1. **Kinetic-energy conservative gradient and jump pairing**:
   For a conservative state `U = (ρ, m, E)` with velocity `u = ρ⁻¹ • m` and volumetric kinetic
   energy `K(U) = ‖m‖² / (2 ρ)`, the conservative gradient is
   `kineticEnergyGrad U = (-(1 / 2) ‖u‖², u, 0)`. We prove its multivariable Fréchet derivative
   identity `hasFDerivAt_kineticEnergyOfCons`, Euler's homogeneity pairing
   `consInner_kineticEnergyGrad_self`, the continuous kinetic-energy flux balance
   `consInner_kineticEnergyGrad_eulerFlux`, and the exact two-state jump factorization
   `consInner_kineticEnergyGrad_sub`.
2. **Jameson–Ranocha kinetic-energy-preserving two-point Euler fluxes**:
   `IsKineticEnergyPreservingEulerFlux Ω p fNum pNum` requires consistency and symmetry of the
   scalar pressure average `pNum`, symmetry of each directional mass flux `(fNum j · ·).1`, and
   the momentum-flux decomposition
   `(fNum j uL uR).2.1 = (fNum j uL uR).1 • ((1 / 2) • (u_L + u_R)) + pNum uL uR • e_j`.
   We prove automatic momentum-flux symmetry, the one-sided conservative kinetic-energy split
   `IsKineticEnergyPreservingEulerFlux.consInner_kineticEnergyGrad_left`, the discrete
   pressure-work jump identity
   `IsKineticEnergyPreservingEulerFlux.consInner_kineticEnergyGrad_sub`, and the one-dimensional
   off-diagonal converse `consInner_kineticEnergyGrad_sub_eq_iff_fin_one`.
3. **Chandrashekar's calorically-perfect two-point Euler flux**:
   Using the inverse-temperature parameter `chandrashekarBeta γ U = ρ / (2 p(U))` and density /
   inverse-temperature logarithmic means (`Real.logarithmicMean`), we define
   `chandrashekarPressureAvg`, `chandrashekarEulerFlux`, and the coordinate-vector wrapper
   `chandrashekarEulerFluxFin`, and prove consistency, symmetry, the Jameson–Ranocha KEP property,
   and Tadmor's exact entropy-conservation identity in arbitrary spatial dimension `d : ℕ`.
4. **Domain-authentic witnesses and non-tautology counterexamples**:
   We provide a three-dimensional diatomic-gas (`γ = 7 / 5`) witness on `eulerAdmissibleSet 3`
   together with counterexamples proving that the componentwise arithmetic-mean Euler flux fails
   the KEP condition (for arithmetic-mean pressure in 1D and for *every* scalar pressure average
   in 2D) and fails Tadmor entropy conservation in 1D.

## References

* A. Jameson, "Formulation of kinetic energy preserving conservative schemes for gas dynamics and
  direct numerical simulation of one-dimensional viscous compressible flow in a shock tube using
  entropy and kinetic energy preserving schemes," *J. Sci. Comput.* 34 (2008), 188–208.
* P. Chandrashekar, "Kinetic energy preserving and entropy stable finite volume schemes for
  compressible Euler and Navier–Stokes equations," *Commun. Comput. Phys.* 14 (2013), 1252–1286.
* H. Ranocha, "Comparison of some entropy conservative numerical fluxes for the Euler equations,"
  *J. Sci. Comput.* 76 (2018), 216–242.
* Georgii Oblapenko, Manuel Torrilhon, *Entropy-conservative high-order methods for
  high-enthalpy gas flows*, arXiv:2403.16882 (2024) (source licensed under CC BY 4.0).

## Main declarations

* `kineticEnergyGrad`, `hasFDerivAt_kineticEnergyOfCons`, `consInner_kineticEnergyGrad_sub`
* `IsKineticEnergyPreservingEulerFlux`,
  `IsKineticEnergyPreservingEulerFlux.consInner_kineticEnergyGrad_sub`,
  `consInner_kineticEnergyGrad_sub_eq_iff_fin_one`
* `chandrashekarBeta`, `chandrashekarPressureAvg`, `chandrashekarEulerFlux`,
  `chandrashekarEulerFluxFin`
* `isConsistentFlux_chandrashekarEulerFlux`, `isSymmetricFlux_chandrashekarEulerFlux`,
  `isKineticEnergyPreservingEulerFlux_chandrashekar`,
  `consInner_tadmorEntropyVar_chandrashekarEulerFlux`,
  `isEntropyConservativeFlux_chandrashekarEulerFluxFin`
* `chandrashekar_kep_ec_witness_3D`,
  `not_isKineticEnergyPreservingEulerFlux_arithmeticMean_pressure`,
  `not_isKineticEnergyPreservingEulerFlux_arithmeticMean`,
  `not_isEntropyConservativeFlux_euler_arithmeticMean`
-/

public section

namespace NumericalAnalysis.SummationByParts

open CompressibleEuler

/-! ### 1. Kinetic-Energy Conservative Gradient and Jump Identity -/

section KineticEnergyGrad

/-- Conservative-state gradient
`∂K / ∂U = (-(1 / 2) * ‖u(U)‖², u(U), 0)` of the volumetric kinetic energy
`K(U) = ‖m‖² / (2 * ρ)`. -/
noncomputable def kineticEnergyGrad {d : ℕ}
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (-(2⁻¹ : ℝ) * ‖velocityOfCons U‖ ^ 2, velocityOfCons U, 0)

theorem kineticEnergyGrad_def {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    kineticEnergyGrad U = (-(2⁻¹ : ℝ) * ‖velocityOfCons U‖ ^ 2, velocityOfCons U, 0) := by
  rfl

@[simp, grind =]
theorem kineticEnergyGrad_fst {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (kineticEnergyGrad U).1 = -(2⁻¹ : ℝ) * ‖velocityOfCons U‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem kineticEnergyGrad_momentum {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (kineticEnergyGrad U).2.1 = velocityOfCons U := by
  rfl

@[simp, grind =]
theorem kineticEnergyGrad_energy {d : ℕ} (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (kineticEnergyGrad U).2.2 = 0 := by
  rfl

/-- Zero-momentum conservative states have vanishing kinetic-energy gradient. -/
theorem kineticEnergyGrad_zero_momentum {d : ℕ} (ρ E : ℝ) :
    kineticEnergyGrad (ρ, (0 : EuclideanSpace ℝ (Fin d)), E) = 0 := by
  ext <;> simp [kineticEnergyGrad_def]

/-- Multivariable Fréchet derivative of `kineticEnergyOfCons` at any conservative state `U` with
`U.1 ≠ 0`. -/
theorem hasFDerivAt_kineticEnergyOfCons {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    HasFDerivAt kineticEnergyOfCons (consInnerCLM (kineticEnergyGrad U)) U := by
  let energyCLM : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d) × ℝ))
  have hsub := energyCLM.hasFDerivAt.sub (hasFDerivAt_internalEnergyOfCons hρ)
  rw [show (⇑energyCLM - internalEnergyOfCons) = kineticEnergyOfCons from
    funext fun V ↦ by simp [energyCLM, internalEnergyOfCons_def]] at hsub
  refine hsub.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  simp only [sub_apply, consInnerCLM_apply, consInner_def,
    kineticEnergyGrad_fst, kineticEnergyGrad_momentum, kineticEnergyGrad_energy,
    energyCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    inner_neg_left, zero_mul, add_zero]
  ring

/-- Explicit `fderiv` formula for `kineticEnergyOfCons` when `U.1 ≠ 0`. -/
theorem fderiv_kineticEnergyOfCons {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    fderiv ℝ kineticEnergyOfCons U = consInnerCLM (kineticEnergyGrad U) :=
  (hasFDerivAt_kineticEnergyOfCons hρ).fderiv

/-- Degree-one Euler homogeneity identity `<∂K/∂U(U), U> = K(U)` for `U.1 ≠ 0`. -/
theorem consInner_kineticEnergyGrad_self {d : ℕ}
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    consInner (kineticEnergyGrad U) U = kineticEnergyOfCons U := by
  rw [consInner_def, kineticEnergyGrad_fst, kineticEnergyGrad_momentum, kineticEnergyGrad_energy,
    ← smul_velocityOfCons hρ, real_inner_smul_right, real_inner_self_eq_norm_sq,
    kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ]
  ring

/-- Continuous kinetic-energy flux balance: pairing `kineticEnergyGrad U` with the physical Euler
flux `eulerFlux γ j U` yields `(kineticEnergyOfCons U + eulerPressureOfCons γ U) * u_j(U)`. -/
theorem consInner_kineticEnergyGrad_eulerFlux {d : ℕ} (γ : ℝ) (j : Fin d)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hρ : U.1 ≠ 0) :
    consInner (kineticEnergyGrad U) (eulerFlux γ j U) =
      (kineticEnergyOfCons U + eulerPressureOfCons γ U) * velocityOfCons U j := by
  have hm : U.2.1 = U.1 • velocityOfCons U := (smul_velocityOfCons hρ).symm
  rw [consInner_def, kineticEnergyGrad_fst, kineticEnergyGrad_momentum, kineticEnergyGrad_energy,
    eulerFlux_fst, eulerFlux_momentum, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ]
  conv_lhs => rw [hm]
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, PiLp.smul_apply, smul_eq_mul]
  field_simp [hρ]
  ring

private lemma real_inner_sub_add_eq_norm_sq_sub {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (v - u) (u + v) = ‖v‖ ^ 2 - ‖u‖ ^ 2 := by
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm v u,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Exact two-state jump factorization for the conservative kinetic-energy gradient: for any two
states `uL, uR` and flux triple `F = (F_ρ, F_m, F_E)`,
`<kineticEnergyGrad uR - kineticEnergyGrad uL, F> = <u_R - u_L, F_m - F_ρ • ((u_L + u_R) / 2)>`. -/
theorem consInner_kineticEnergyGrad_sub {d : ℕ}
    (uL uR F : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner (kineticEnergyGrad uR - kineticEnergyGrad uL) F =
      inner ℝ (velocityOfCons uR - velocityOfCons uL)
        (F.2.1 - F.1 • ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR))) := by
  change ((kineticEnergyGrad uR).1 - (kineticEnergyGrad uL).1) * F.1 +
      inner ℝ ((kineticEnergyGrad uR).2.1 - (kineticEnergyGrad uL).2.1) F.2.1 +
      ((kineticEnergyGrad uR).2.2 - (kineticEnergyGrad uL).2.2) * F.2.2 = _
  simp only [kineticEnergyGrad_fst, kineticEnergyGrad_momentum, kineticEnergyGrad_energy,
    inner_sub_right, real_inner_smul_right, real_inner_sub_add_eq_norm_sq_sub]
  ring

/-- When two conservative states share the same velocity vector, the jump of `kineticEnergyGrad`
is orthogonal to every flux triple `F`. -/
theorem consInner_kineticEnergyGrad_sub_eq_zero_of_velocity_eq {d : ℕ}
    {uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (hv : velocityOfCons uL = velocityOfCons uR)
    (F : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    consInner (kineticEnergyGrad uR - kineticEnergyGrad uL) F = 0 := by
  rw [consInner_kineticEnergyGrad_sub, hv, sub_self, inner_zero_left]

/-- Residual identity subtracting scalar pressure work `pAvg * (u_R j - u_L j)` from the
kinetic-energy gradient jump pairing. -/
theorem consInner_kineticEnergyGrad_sub_sub_pressure {d : ℕ} (j : Fin d)
    (uL uR F : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (pAvg : ℝ) :
    consInner (kineticEnergyGrad uR - kineticEnergyGrad uL) F -
        pAvg * (velocityOfCons uR j - velocityOfCons uL j) =
      inner ℝ (velocityOfCons uR - velocityOfCons uL)
        (F.2.1 - (F.1 • ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)) +
          pAvg • EuclideanSpace.single j (1 : ℝ))) := by
  rw [consInner_kineticEnergyGrad_sub, sub_add_eq_sub_sub]
  simp only [inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
    PiLp.sub_apply, conj_trivial, one_mul]

end KineticEnergyGrad

/-! ### 2. Jameson–Ranocha Kinetic-Energy-Preserving Two-Point Euler Fluxes -/

section KineticEnergyPreserving

/-- A directional family of two-point numerical Euler fluxes `fNum : Fin d → ...` paired with a
scalar two-point pressure average `pNum` is **kinetic-energy-preserving** (in the sense of Jameson
and Ranocha) on the state set `Ω` with respect to physical pressure `p` if `pNum` is consistent
with `p` and symmetric on `Ω`, each directional mass flux `(fNum j · ·).1` is symmetric on `Ω`,
and each directional momentum flux decomposes into the arithmetic-mean velocity advected by the
mass flux plus `pNum` along coordinate `j`. -/
def IsKineticEnergyPreservingEulerFlux {d : ℕ}
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (p : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (fNum : Fin d → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (pNum : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) : Prop :=
  IsConsistentFlux Ω p pNum ∧
    IsSymmetricFlux Ω pNum ∧
    (∀ j : Fin d, IsSymmetricFlux Ω (fun uL uR ↦ (fNum j uL uR).1)) ∧
    ∀ j : Fin d, ∀ uL ∈ Ω, ∀ uR ∈ Ω,
      (fNum j uL uR).2.1 =
        (fNum j uL uR).1 • ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)) +
          pNum uL uR • EuclideanSpace.single j (1 : ℝ)

theorem isKineticEnergyPreservingEulerFlux_def {d : ℕ}
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (p : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (fNum : Fin d → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (pNum : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) :
    IsKineticEnergyPreservingEulerFlux Ω p fNum pNum =
      (IsConsistentFlux Ω p pNum ∧
        IsSymmetricFlux Ω pNum ∧
        (∀ j : Fin d, IsSymmetricFlux Ω (fun uL uR ↦ (fNum j uL uR).1)) ∧
        ∀ j : Fin d, ∀ uL ∈ Ω, ∀ uR ∈ Ω,
          (fNum j uL uR).2.1 =
            (fNum j uL uR).1 • ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)) +
              pNum uL uR • EuclideanSpace.single j (1 : ℝ)) := by
  rfl

@[simp, grind =]
theorem isKineticEnergyPreservingEulerFlux_iff {d : ℕ}
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (p : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (fNum : Fin d → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ))
    (pNum : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) :
    IsKineticEnergyPreservingEulerFlux Ω p fNum pNum ↔
      IsConsistentFlux Ω p pNum ∧
        IsSymmetricFlux Ω pNum ∧
        (∀ j : Fin d, IsSymmetricFlux Ω (fun uL uR ↦ (fNum j uL uR).1)) ∧
        ∀ j : Fin d, ∀ uL ∈ Ω, ∀ uR ∈ Ω,
          (fNum j uL uR).2.1 =
            (fNum j uL uR).1 • ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)) +
              pNum uL uR • EuclideanSpace.single j (1 : ℝ) := by
  rfl

section IsKineticEnergyPreservingEulerFluxProps

variable {d : ℕ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)}
  {p : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
  {fNum : Fin d → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)}
  {pNum : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
    (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}

theorem IsKineticEnergyPreservingEulerFlux.isConsistent_pressure
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) :
    IsConsistentFlux Ω p pNum := by
  exact h.1

theorem IsKineticEnergyPreservingEulerFlux.isSymmetric_pressure
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) :
    IsSymmetricFlux Ω pNum := by
  exact h.2.1

theorem IsKineticEnergyPreservingEulerFlux.isSymmetric_mass
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) (j : Fin d) :
    IsSymmetricFlux Ω (fun uL uR ↦ (fNum j uL uR).1) := by
  exact h.2.2.1 j

theorem IsKineticEnergyPreservingEulerFlux.momentum_eq
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) (j : Fin d)
    {uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    (fNum j uL uR).2.1 =
      (fNum j uL uR).1 • ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)) +
        pNum uL uR • EuclideanSpace.single j (1 : ℝ) := by
  exact h.2.2.2 j uL huL uR huR

/-- Every kinetic-energy-preserving two-point Euler flux automatically has symmetric momentum
fluxes on `Ω`. -/
theorem IsKineticEnergyPreservingEulerFlux.isSymmetric_momentum
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) (j : Fin d) :
    IsSymmetricFlux Ω (fun uL uR ↦ (fNum j uL uR).2.1) := by
  intro uL huL uR huR
  dsimp only
  rw [h.momentum_eq j huL huR, h.momentum_eq j huR huL,
    (h.isSymmetric_mass j).apply huL huR, h.isSymmetric_pressure.apply huL huR,
    add_comm (velocityOfCons uL) (velocityOfCons uR)]

/-- Left-state pairing of `kineticEnergyGrad` with a kinetic-energy-preserving flux splits into
the symmetric two-point kinetic-energy advection flux `(1 / 2) f_ρ <u_L, u_R>` plus pressure
work `pNum uL uR * u_L j`. -/
theorem IsKineticEnergyPreservingEulerFlux.consInner_kineticEnergyGrad_left
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) (j : Fin d)
    {uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    consInner (kineticEnergyGrad uL) (fNum j uL uR) =
      (2⁻¹ : ℝ) * (fNum j uL uR).1 * inner ℝ (velocityOfCons uL) (velocityOfCons uR) +
        pNum uL uR * velocityOfCons uL j := by
  rw [consInner_def, kineticEnergyGrad_fst, kineticEnergyGrad_momentum, kineticEnergyGrad_energy,
    h.momentum_eq j huL huR]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, zero_mul, add_zero]
  ring

/-- Right-state pairing of `kineticEnergyGrad` with a kinetic-energy-preserving flux splits into
the same symmetric kinetic-energy advection flux `(1 / 2) f_ρ <u_L, u_R>` plus pressure work
`pNum uL uR * u_R j`. -/
theorem IsKineticEnergyPreservingEulerFlux.consInner_kineticEnergyGrad_right
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) (j : Fin d)
    {uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    consInner (kineticEnergyGrad uR) (fNum j uL uR) =
      (2⁻¹ : ℝ) * (fNum j uL uR).1 * inner ℝ (velocityOfCons uL) (velocityOfCons uR) +
        pNum uL uR * velocityOfCons uR j := by
  rw [consInner_def, kineticEnergyGrad_fst, kineticEnergyGrad_momentum, kineticEnergyGrad_energy,
    h.momentum_eq j huL huR]
  simp only [inner_add_right, real_inner_smul_right,
    real_inner_comm (velocityOfCons uR) (velocityOfCons uL), real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, zero_mul, add_zero]
  ring

/-- **Discrete Kinetic-Energy Pairing Theorem** (Jameson, Ranocha): for a kinetic-energy-preserving
two-point Euler flux, the conservative kinetic-energy gradient jump paired with `fNum j uL uR`
cancels all advective kinetic-energy terms and equals pure discrete pressure work
`pNum uL uR * (u_R j - u_L j)`. -/
theorem IsKineticEnergyPreservingEulerFlux.consInner_kineticEnergyGrad_sub
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) (j : Fin d)
    {uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    consInner (kineticEnergyGrad uR - kineticEnergyGrad uL) (fNum j uL uR) =
      pNum uL uR * (velocityOfCons uR j - velocityOfCons uL j) := by
  have hres := consInner_kineticEnergyGrad_sub_sub_pressure j uL uR (fNum j uL uR) (pNum uL uR)
  rw [h.momentum_eq j huL huR, sub_self, inner_zero_right] at hres
  exact sub_eq_zero.mp hres

end IsKineticEnergyPreservingEulerFluxProps

/-- Kinetic-energy preservation is preserved under shrinking the state set `Ω' ⊆ Ω`. -/
theorem IsKineticEnergyPreservingEulerFlux.mono {d : ℕ}
    {Ω Ω' : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)}
    {p : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    {fNum : Fin d → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)}
    {pNum : (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) →
      (ℝ × EuclideanSpace ℝ (Fin d) × ℝ) → ℝ}
    (h : IsKineticEnergyPreservingEulerFlux Ω p fNum pNum) (hsub : Ω' ⊆ Ω) :
    IsKineticEnergyPreservingEulerFlux Ω' p fNum pNum := by
  exact ⟨h.isConsistent_pressure.mono hsub, h.isSymmetric_pressure.mono hsub,
    fun j ↦ (h.isSymmetric_mass j).mono hsub,
    fun j _ huL _ huR ↦ h.momentum_eq j (hsub huL) (hsub huR)⟩

/-- One-dimensional off-diagonal equivalence (`d = 1`): whenever `velocityOfCons uL ≠
velocityOfCons uR`, the discrete kinetic-energy pairing identity holds at `(uL, uR)` if and only if
the momentum flux satisfies Jameson's decomposition. -/
theorem consInner_kineticEnergyGrad_sub_eq_iff_fin_one
    {uL uR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (hv : velocityOfCons uL ≠ velocityOfCons uR)
    (F : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (pAvg : ℝ) :
    consInner (kineticEnergyGrad uR - kineticEnergyGrad uL) F =
        pAvg * (velocityOfCons uR 0 - velocityOfCons uL 0) ↔
      F.2.1 =
        F.1 • ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)) +
          pAvg • EuclideanSpace.single 0 (1 : ℝ) := by
  have hv0 : velocityOfCons uR 0 - velocityOfCons uL 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    rw [Fin.eq_zero i]
    linarith
  rw [← sub_eq_zero, consInner_kineticEnergyGrad_sub_sub_pressure 0 uL uR F pAvg]
  let dVec : EuclideanSpace ℝ (Fin 1) :=
    F.2.1 - (F.1 • ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)) +
      pAvg • EuclideanSpace.single 0 (1 : ℝ))
  change inner ℝ (velocityOfCons uR - velocityOfCons uL) dVec = 0 ↔ _
  constructor
  · intro hinner
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      mul_eq_zero] at hinner
    have hcomp : dVec 0 = 0 := hinner.resolve_right hv0
    ext i
    rw [Fin.eq_zero i, ← sub_eq_zero]
    exact hcomp
  · intro hmom
    have hd : dVec = 0 := by dsimp [dVec]; rw [hmom, sub_self]
    rw [hd, inner_zero_right]

end KineticEnergyPreserving

/-! ### 3. Chandrashekar's Calorically-Perfect Two-Point Flux -/

section ChandrashekarFlux

/-- Chandrashekar's inverse-temperature parameter `β(U) = ρ / (2 * p(U))` for a calorically perfect
gas with adiabatic index `γ`. -/
noncomputable def chandrashekarBeta {d : ℕ} (γ : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  U.1 / (2 * eulerPressureOfCons γ U)

theorem chandrashekarBeta_def {d : ℕ} (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    chandrashekarBeta γ U = U.1 / (2 * eulerPressureOfCons γ U) := by
  rfl

@[simp, grind =]
theorem chandrashekarBeta_zero_density {d : ℕ} (γ : ℝ)
    (m : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    chandrashekarBeta γ (0, m, E) = 0 := by
  simp [chandrashekarBeta_def]

/-- Strict positivity of `chandrashekarBeta γ U` on `eulerAdmissibleSet d` for `1 < γ`. -/
theorem chandrashekarBeta_pos {d : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin d) × ℝ} (hU : U ∈ eulerAdmissibleSet d) :
    0 < chandrashekarBeta γ U :=
  div_pos hU.1 (mul_pos two_pos (eulerPressureOfCons_pos hγ hU))

/-- Chandrashekar's two-point pressure average
`p̂(uL, uR) = (ρ_L + ρ_R) / (2 * (β(uL) + β(uR)))`. -/
noncomputable def chandrashekarPressureAvg {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (uL.1 + uR.1) / (2 * (chandrashekarBeta γ uL + chandrashekarBeta γ uR))

theorem chandrashekarPressureAvg_def {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    chandrashekarPressureAvg γ uL uR =
      (uL.1 + uR.1) / (2 * (chandrashekarBeta γ uL + chandrashekarBeta γ uR)) := by
  rfl

/-- Symmetry of `chandrashekarPressureAvg` for all conservative state pairs. -/
theorem chandrashekarPressureAvg_comm {d : ℕ} (γ : ℝ)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    chandrashekarPressureAvg γ uL uR = chandrashekarPressureAvg γ uR uL := by
  rw [chandrashekarPressureAvg_def, chandrashekarPressureAvg_def, add_comm uL.1 uR.1,
    add_comm (chandrashekarBeta γ uL) (chandrashekarBeta γ uR)]

/-- Consistency of `chandrashekarPressureAvg` with `eulerPressureOfCons γ` on
`eulerAdmissibleSet d` for `1 < γ`. -/
theorem isConsistentFlux_chandrashekarPressureAvg {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    IsConsistentFlux (eulerAdmissibleSet d) (eulerPressureOfCons γ)
      (chandrashekarPressureAvg γ) := by
  intro u hu
  have hρ : u.1 ≠ 0 := hu.1.ne'
  have hp : eulerPressureOfCons γ u ≠ 0 := (eulerPressureOfCons_pos hγ hu).ne'
  rw [chandrashekarPressureAvg_def, chandrashekarBeta_def]
  field_simp [hρ, hp]

/-- Symmetry of `chandrashekarPressureAvg` as a two-point numerical flux on any state set `Ω`. -/
theorem isSymmetricFlux_chandrashekarPressureAvg {d : ℕ} (γ : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d) × ℝ)) :
    IsSymmetricFlux Ω (chandrashekarPressureAvg γ) :=
  fun uL _ uR _ ↦ chandrashekarPressureAvg_comm γ uL uR

/-- Chandrashekar's kinetic-energy-preserving and Tadmor entropy-conservative two-point numerical
flux in coordinate direction `j : Fin d` for the calorically-perfect compressible Euler equations
with adiabatic index `γ`. -/
noncomputable def chandrashekarEulerFlux {d : ℕ} (γ : ℝ) (j : Fin d)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  let fMass :=
    Real.logarithmicMean uL.1 uR.1 *
      ((2⁻¹ : ℝ) * (velocityOfCons uL j + velocityOfCons uR j))
  let vAvg := (2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)
  let fMom :=
    fMass • vAvg +
      chandrashekarPressureAvg γ uL uR • EuclideanSpace.single j (1 : ℝ)
  let fE :=
    fMass *
        (1 / (2 * (γ - 1) *
            Real.logarithmicMean (chandrashekarBeta γ uL) (chandrashekarBeta γ uR)) -
          (4⁻¹ : ℝ) * (‖velocityOfCons uL‖ ^ 2 + ‖velocityOfCons uR‖ ^ 2)) +
      inner ℝ vAvg fMom
  (fMass, fMom, fE)

theorem chandrashekarEulerFlux_def {d : ℕ} (γ : ℝ) (j : Fin d)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    chandrashekarEulerFlux γ j uL uR =
      let fMass :=
        Real.logarithmicMean uL.1 uR.1 *
          ((2⁻¹ : ℝ) * (velocityOfCons uL j + velocityOfCons uR j))
      let vAvg := (2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)
      let fMom :=
        fMass • vAvg +
          chandrashekarPressureAvg γ uL uR • EuclideanSpace.single j (1 : ℝ)
      let fE :=
        fMass *
            (1 / (2 * (γ - 1) *
                Real.logarithmicMean (chandrashekarBeta γ uL) (chandrashekarBeta γ uR)) -
              (4⁻¹ : ℝ) * (‖velocityOfCons uL‖ ^ 2 + ‖velocityOfCons uR‖ ^ 2)) +
          inner ℝ vAvg fMom
      (fMass, fMom, fE) := by
  rfl

@[simp, grind =]
theorem chandrashekarEulerFlux_fst {d : ℕ} (γ : ℝ) (j : Fin d)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (chandrashekarEulerFlux γ j uL uR).1 =
      Real.logarithmicMean uL.1 uR.1 *
        ((2⁻¹ : ℝ) * (velocityOfCons uL j + velocityOfCons uR j)) := by
  rfl

@[simp, grind =]
theorem chandrashekarEulerFlux_momentum {d : ℕ} (γ : ℝ) (j : Fin d)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (chandrashekarEulerFlux γ j uL uR).2.1 =
      (chandrashekarEulerFlux γ j uL uR).1 •
          ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR)) +
        chandrashekarPressureAvg γ uL uR • EuclideanSpace.single j (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem chandrashekarEulerFlux_energy {d : ℕ} (γ : ℝ) (j : Fin d)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    (chandrashekarEulerFlux γ j uL uR).2.2 =
      (chandrashekarEulerFlux γ j uL uR).1 *
          (1 / (2 * (γ - 1) *
              Real.logarithmicMean (chandrashekarBeta γ uL) (chandrashekarBeta γ uR)) -
            (4⁻¹ : ℝ) * (‖velocityOfCons uL‖ ^ 2 + ‖velocityOfCons uR‖ ^ 2)) +
        inner ℝ ((2⁻¹ : ℝ) • (velocityOfCons uL + velocityOfCons uR))
          (chandrashekarEulerFlux γ j uL uR).2.1 := by
  rfl

/-- Coordinate-vector representation of `chandrashekarEulerFlux` on `Fin (d + 2) → ℝ` via
`consToFin` and `finToCons`. -/
noncomputable def chandrashekarEulerFluxFin {d : ℕ} (γ : ℝ) (j : Fin d)
    (qL qR : Fin (d + 2) → ℝ) : Fin (d + 2) → ℝ :=
  consToFin (chandrashekarEulerFlux γ j (finToCons qL) (finToCons qR))

theorem chandrashekarEulerFluxFin_def {d : ℕ} (γ : ℝ) (j : Fin d) :
    chandrashekarEulerFluxFin γ j =
      fun qL qR ↦ consToFin (chandrashekarEulerFlux γ j (finToCons qL) (finToCons qR)) := by
  rfl

@[simp, grind =]
theorem chandrashekarEulerFluxFin_apply {d : ℕ} (γ : ℝ) (j : Fin d)
    (qL qR : Fin (d + 2) → ℝ) :
    chandrashekarEulerFluxFin γ j qL qR =
      consToFin (chandrashekarEulerFlux γ j (finToCons qL) (finToCons qR)) := by
  rfl

/-- Symmetry of `chandrashekarEulerFlux` for all conservative state pairs. -/
theorem chandrashekarEulerFlux_comm {d : ℕ} (γ : ℝ) (j : Fin d)
    (uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    chandrashekarEulerFlux γ j uL uR = chandrashekarEulerFlux γ j uR uL := by
  have hmass : (chandrashekarEulerFlux γ j uL uR).1 =
      (chandrashekarEulerFlux γ j uR uL).1 := by
    rw [chandrashekarEulerFlux_fst, chandrashekarEulerFlux_fst,
      Real.logarithmicMean_comm uL.1 uR.1, add_comm (velocityOfCons uL j) (velocityOfCons uR j)]
  have hmom : (chandrashekarEulerFlux γ j uL uR).2.1 =
      (chandrashekarEulerFlux γ j uR uL).2.1 := by
    rw [chandrashekarEulerFlux_momentum, chandrashekarEulerFlux_momentum, hmass,
      chandrashekarPressureAvg_comm, add_comm (velocityOfCons uL) (velocityOfCons uR)]
  refine Prod.ext hmass (Prod.ext hmom ?_)
  rw [chandrashekarEulerFlux_energy, chandrashekarEulerFlux_energy, hmass, hmom,
    Real.logarithmicMean_comm (chandrashekarBeta γ uL) (chandrashekarBeta γ uR),
    add_comm (‖velocityOfCons uL‖ ^ 2) (‖velocityOfCons uR‖ ^ 2),
    add_comm (velocityOfCons uL) (velocityOfCons uR)]

/-- Consistency of `chandrashekarEulerFlux γ j` with `eulerFlux γ j` on `eulerAdmissibleSet d`
for `1 < γ`. -/
theorem isConsistentFlux_chandrashekarEulerFlux {d : ℕ} {γ : ℝ} (hγ : 1 < γ) (j : Fin d) :
    IsConsistentFlux (eulerAdmissibleSet d) (eulerFlux γ j) (chandrashekarEulerFlux γ j) := by
  intro u hu
  have hρ : 0 < u.1 := hu.1
  have hp : 0 < eulerPressureOfCons γ u := eulerPressureOfCons_pos hγ hu
  have hβ : 0 < chandrashekarBeta γ u := chandrashekarBeta_pos hγ hu
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hvAvg : (2⁻¹ : ℝ) • (velocityOfCons u + velocityOfCons u) = velocityOfCons u := by
    rw [← two_smul ℝ (velocityOfCons u), smul_smul]; norm_num
  have hmass : (chandrashekarEulerFlux γ j u u).1 = (eulerFlux γ j u).1 := by
    rw [chandrashekarEulerFlux_fst, Real.logarithmicMean_self hρ.le, eulerFlux_fst,
      velocityOfCons_apply]
    field_simp [hρ.ne']
    ring
  have hpAvg : chandrashekarPressureAvg γ u u = eulerPressureOfCons γ u :=
    (isConsistentFlux_chandrashekarPressureAvg hγ).apply hu
  have hmom : (chandrashekarEulerFlux γ j u u).2.1 = (eulerFlux γ j u).2.1 := by
    rw [chandrashekarEulerFlux_momentum, hmass, hvAvg, hpAvg, eulerFlux_fst, eulerFlux_momentum,
      velocityOfCons_def, smul_smul, div_eq_mul_inv]
  refine Prod.ext hmass (Prod.ext hmom ?_)
  have hE_decomp : u.2.2 =
      eulerPressureOfCons γ u / (γ - 1) + (2⁻¹ : ℝ) * u.1 * ‖velocityOfCons u‖ ^ 2 := by
    rw [eulerPressureOfCons_eq_mul_internalEnergyOfCons, internalEnergyOfCons_def,
      kineticEnergyOfCons_eq_half_mul_norm_velocity_sq hρ.ne']
    field_simp [hγ1]
    ring
  rw [chandrashekarEulerFlux_energy, hmass, hmom, hvAvg, Real.logarithmicMean_self hβ.le,
    chandrashekarBeta_def, eulerFlux_fst, eulerFlux_momentum, eulerFlux_energy,
    inner_add_right, real_inner_smul_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  conv_lhs => rw [show u.2.1 = u.1 • velocityOfCons u from (smul_velocityOfCons hρ.ne').symm]
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, PiLp.smul_apply, smul_eq_mul,
    velocityOfCons_apply]
  rw [hE_decomp]
  field_simp [hρ.ne', hp.ne', hγ1]
  ring

/-- Symmetry of `chandrashekarEulerFlux γ j` on `eulerAdmissibleSet d`. -/
theorem isSymmetricFlux_chandrashekarEulerFlux {d : ℕ} (γ : ℝ) (j : Fin d) :
    IsSymmetricFlux (eulerAdmissibleSet d) (chandrashekarEulerFlux γ j) :=
  fun uL _ uR _ ↦ chandrashekarEulerFlux_comm γ j uL uR

/-- Chandrashekar's two-point flux paired with `chandrashekarPressureAvg` satisfies the
Jameson–Ranocha kinetic-energy-preserving Euler flux conditions on `eulerAdmissibleSet d`
for `1 < γ`. -/
theorem isKineticEnergyPreservingEulerFlux_chandrashekar {d : ℕ} {γ : ℝ} (hγ : 1 < γ) :
    IsKineticEnergyPreservingEulerFlux (eulerAdmissibleSet d) (eulerPressureOfCons γ)
      (chandrashekarEulerFlux γ) (chandrashekarPressureAvg γ) := by
  refine ⟨isConsistentFlux_chandrashekarPressureAvg hγ,
    isSymmetricFlux_chandrashekarPressureAvg γ (eulerAdmissibleSet d),
    fun j uL _ uR _ ↦ by dsimp only; rw [chandrashekarEulerFlux_comm γ j uL uR],
    fun j uL _ uR _ ↦ chandrashekarEulerFlux_momentum γ j uL uR⟩

private lemma tadmorEntropyVar_fst_sub_eq {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef)
    {uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (huL : uL ∈ eulerAdmissibleSet d) (huR : uR ∈ eulerAdmissibleSet d) :
    (tadmorEntropyVar γ ρRef pRef uR).1 - (tadmorEntropyVar γ ρRef pRef uL).1 =
      (Real.log uR.1 - Real.log uL.1) +
        (Real.log (chandrashekarBeta γ uR) - Real.log (chandrashekarBeta γ uL)) / (γ - 1) -
        (chandrashekarBeta γ uR * ‖velocityOfCons uR‖ ^ 2 -
          chandrashekarBeta γ uL * ‖velocityOfCons uL‖ ^ 2) := by
  have hρL : 0 < uL.1 := huL.1
  have hρR : 0 < uR.1 := huR.1
  have hpL : 0 < eulerPressureOfCons γ uL := eulerPressureOfCons_pos hγ huL
  have hpR : 0 < eulerPressureOfCons γ uR := eulerPressureOfCons_pos hγ huR
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [tadmorEntropyVar_fst, tadmorEntropyVar_fst, thermoEntropy_def, thermoEntropy_def,
    chandrashekarBeta_def, chandrashekarBeta_def,
    Real.log_div hpR.ne' hpRef.ne', Real.log_div hpL.ne' hpRef.ne',
    Real.log_div hρR.ne' hρRef.ne', Real.log_div hρL.ne' hρRef.ne',
    Real.log_div hρR.ne' (mul_pos two_pos hpR).ne',
    Real.log_div hρL.ne' (mul_pos two_pos hpL).ne',
    Real.log_mul two_ne_zero hpR.ne', Real.log_mul two_ne_zero hpL.ne']
  field_simp [hγ1, hpL.ne', hpR.ne']
  ring

/-- **Tadmor Entropy Conservation of Chandrashekar's Two-Point Euler Flux**: on
`eulerAdmissibleSet d` with `1 < γ`, `0 < ρRef`, and `0 < pRef`, pairing the Tadmor entropy
variable jump with `chandrashekarEulerFlux γ j uL uR` equals the Tadmor entropy-potential jump
`tadmorEntropyPotential j uR - tadmorEntropyPotential j uL`. -/
theorem consInner_tadmorEntropyVar_chandrashekarEulerFlux {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef) (j : Fin d)
    {uL uR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ}
    (huL : uL ∈ eulerAdmissibleSet d) (huR : uR ∈ eulerAdmissibleSet d) :
    consInner (tadmorEntropyVar γ ρRef pRef uR - tadmorEntropyVar γ ρRef pRef uL)
        (chandrashekarEulerFlux γ j uL uR) =
      tadmorEntropyPotential j uR - tadmorEntropyPotential j uL := by
  have hρL : 0 < uL.1 := huL.1
  have hρR : 0 < uR.1 := huR.1
  have hβL : 0 < chandrashekarBeta γ uL := chandrashekarBeta_pos hγ huL
  have hβR : 0 < chandrashekarBeta γ uR := chandrashekarBeta_pos hγ huR
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hβsum : chandrashekarBeta γ uL + chandrashekarBeta γ uR ≠ 0 := (add_pos hβL hβR).ne'
  have hβln_pos : 0 < Real.logarithmicMean (chandrashekarBeta γ uL) (chandrashekarBeta γ uR) :=
    Real.logarithmicMean_pos hβL hβR
  have hρ_log : Real.logarithmicMean uL.1 uR.1 * (Real.log uR.1 - Real.log uL.1) =
      uR.1 - uL.1 := by
    rw [Real.logarithmicMean_comm]
    exact Real.logarithmicMean_mul_sub_log hρR hρL
  have hβ_log : (chandrashekarBeta γ uR - chandrashekarBeta γ uL) /
      Real.logarithmicMean (chandrashekarBeta γ uL) (chandrashekarBeta γ uR) =
      Real.log (chandrashekarBeta γ uR) - Real.log (chandrashekarBeta γ uL) := by
    rw [Real.logarithmicMean_comm]
    refine (div_eq_iff (Real.logarithmicMean_pos hβR hβL).ne').mpr ?_
    rw [mul_comm]
    exact (Real.logarithmicMean_mul_sub_log hβR hβL).symm
  let vL := velocityOfCons uL
  let vR := velocityOfCons uR
  let βL := chandrashekarBeta γ uL
  let βR := chandrashekarBeta γ uR
  let vAvg := (2⁻¹ : ℝ) • (vL + vR)
  let fMass := Real.logarithmicMean uL.1 uR.1 * ((2⁻¹ : ℝ) * (vL j + vR j))
  let fMom := fMass • vAvg + chandrashekarPressureAvg γ uL uR • EuclideanSpace.single j (1 : ℝ)
  have hmom_var_L : (tadmorEntropyVar γ ρRef pRef uL).2.1 = (2 * βL) • vL := by
    rw [tadmorEntropyVar_momentum]; congr 1
    dsimp [βL]; rw [chandrashekarBeta_def]; ring
  have hmom_var_R : (tadmorEntropyVar γ ρRef pRef uR).2.1 = (2 * βR) • vR := by
    rw [tadmorEntropyVar_momentum]; congr 1
    dsimp [βR]; rw [chandrashekarBeta_def]; ring
  have hener_var_L : (tadmorEntropyVar γ ρRef pRef uL).2.2 = -2 * βL := by
    rw [tadmorEntropyVar_energy]; dsimp [βL]; rw [chandrashekarBeta_def]; ring
  have hener_var_R : (tadmorEntropyVar γ ρRef pRef uR).2.2 = -2 * βR := by
    rw [tadmorEntropyVar_energy]; dsimp [βR]; rw [chandrashekarBeta_def]; ring
  have hvec_shift : ((2 * βR) • vR - (2 * βL) • vL) - (2 * (βR - βL)) • vAvg =
      (βL + βR) • (vR - vL) := by
    dsimp [vAvg]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hinner_comb : inner ℝ ((2 * βR) • vR - (2 * βL) • vL) fMom +
      (-2 * βR - -2 * βL) * inner ℝ vAvg fMom =
      (βL + βR) * inner ℝ (vR - vL) fMom := by
    have hneg : (-2 * βR - -2 * βL) * inner ℝ vAvg fMom =
        -inner ℝ ((2 * (βR - βL)) • vAvg) fMom := by
      simp only [vAvg, real_inner_smul_left]; ring
    rw [hneg, ← sub_eq_add_neg, ← inner_sub_left, hvec_shift, real_inner_smul_left]
  have hinner_fMom : inner ℝ (vR - vL) fMom =
      fMass * ((2⁻¹ : ℝ) * (‖vR‖ ^ 2 - ‖vL‖ ^ 2)) +
        chandrashekarPressureAvg γ uL uR * (vR j - vL j) := by
    dsimp [fMom, vAvg]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_sub_add_eq_norm_sq_sub, EuclideanSpace.inner_single_right]
    simp only [PiLp.sub_apply, conj_trivial, one_mul]
  change ((tadmorEntropyVar γ ρRef pRef uR).1 - (tadmorEntropyVar γ ρRef pRef uL).1) * fMass +
      inner ℝ ((tadmorEntropyVar γ ρRef pRef uR).2.1 -
        (tadmorEntropyVar γ ρRef pRef uL).2.1) fMom +
      ((tadmorEntropyVar γ ρRef pRef uR).2.2 - (tadmorEntropyVar γ ρRef pRef uL).2.2) *
        (fMass * (1 / (2 * (γ - 1) * Real.logarithmicMean βL βR) -
            (4⁻¹ : ℝ) * (‖vL‖ ^ 2 + ‖vR‖ ^ 2)) + inner ℝ vAvg fMom) = _
  rw [tadmorEntropyVar_fst_sub_eq hγ hρRef hpRef huL huR, hmom_var_L, hmom_var_R,
    hener_var_L, hener_var_R]
  have hsplit : ((Real.log uR.1 - Real.log uL.1) + (Real.log βR - Real.log βL) / (γ - 1) -
        (βR * ‖vR‖ ^ 2 - βL * ‖vL‖ ^ 2)) * fMass +
      inner ℝ ((2 * βR) • vR - (2 * βL) • vL) fMom +
      (-2 * βR - -2 * βL) * (fMass * (1 / (2 * (γ - 1) * Real.logarithmicMean βL βR) -
          (4⁻¹ : ℝ) * (‖vL‖ ^ 2 + ‖vR‖ ^ 2)) + inner ℝ vAvg fMom) =
      (Real.log uR.1 - Real.log uL.1) * fMass +
        (fMass * ((Real.log βR - Real.log βL) / (γ - 1)) -
          fMass * ((βR - βL) / ((γ - 1) * Real.logarithmicMean βL βR))) +
        ((inner ℝ ((2 * βR) • vR - (2 * βL) • vL) fMom +
            (-2 * βR - -2 * βL) * inner ℝ vAvg fMom) -
          fMass * (βR * ‖vR‖ ^ 2 - βL * ‖vL‖ ^ 2) +
          (2⁻¹ : ℝ) * (βR - βL) * fMass * (‖vL‖ ^ 2 + ‖vR‖ ^ 2)) := by
    have hβ_term : (-2 * βR - -2 * βL) *
        (fMass * (1 / (2 * (γ - 1) * Real.logarithmicMean βL βR))) =
        -(fMass * ((βR - βL) / ((γ - 1) * Real.logarithmicMean βL βR))) := by
      dsimp [βL, βR]
      field_simp [hγ1, hβln_pos.ne']
      ring
    linarith [hβ_term]
  rw [hsplit, hinner_comb, hinner_fMom]
  have hβ_cancel : (βR - βL) / ((γ - 1) * Real.logarithmicMean βL βR) =
      (Real.log βR - Real.log βL) / (γ - 1) := by
    dsimp [βL, βR]
    rw [← hβ_log]
    field_simp [hγ1, hβln_pos.ne']
  have hmass_log : (Real.log uR.1 - Real.log uL.1) * fMass =
      (uR.1 - uL.1) * ((2⁻¹ : ℝ) * (vL j + vR j)) := by
    dsimp [fMass]
    calc (Real.log uR.1 - Real.log uL.1) *
          (Real.logarithmicMean uL.1 uR.1 * ((2⁻¹ : ℝ) * (vL j + vR j)))
        = (Real.logarithmicMean uL.1 uR.1 * (Real.log uR.1 - Real.log uL.1)) *
            ((2⁻¹ : ℝ) * (vL j + vR j)) := by ring
      _ = (uR.1 - uL.1) * ((2⁻¹ : ℝ) * (vL j + vR j)) := by rw [hρ_log]
  have hp_prod : (βL + βR) * chandrashekarPressureAvg γ uL uR =
      (2⁻¹ : ℝ) * (uL.1 + uR.1) := by
    rw [chandrashekarPressureAvg_def]; dsimp [βL, βR]
    field_simp [hβsum]
  rw [hβ_cancel, sub_self, add_zero, hmass_log, tadmorEntropyPotential_def,
    tadmorEntropyPotential_def]
  have hvL_mul : uL.1 * vL j = uL.2.1 j := by
    dsimp [vL]; rw [velocityOfCons_apply]; field_simp [hρL.ne']
  have hvR_mul : uR.1 * vR j = uR.2.1 j := by
    dsimp [vR]; rw [velocityOfCons_apply]; field_simp [hρR.ne']
  calc (uR.1 - uL.1) * (2⁻¹ * (vL j + vR j)) +
        ((βL + βR) * (fMass * (2⁻¹ * (‖vR‖ ^ 2 - ‖vL‖ ^ 2)) +
            chandrashekarPressureAvg γ uL uR * (vR j - vL j)) -
          fMass * (βR * ‖vR‖ ^ 2 - βL * ‖vL‖ ^ 2) +
          2⁻¹ * (βR - βL) * fMass * (‖vL‖ ^ 2 + ‖vR‖ ^ 2))
      = (uR.1 - uL.1) * (2⁻¹ * (vL j + vR j)) +
          ((βL + βR) * chandrashekarPressureAvg γ uL uR) * (vR j - vL j) := by ring
    _ = (uR.1 - uL.1) * (2⁻¹ * (vL j + vR j)) +
          (2⁻¹ * (uL.1 + uR.1)) * (vR j - vL j) := by rw [hp_prod]
    _ = uR.1 * vR j - uL.1 * vL j := by ring
    _ = uR.2.1 j - uL.2.1 j := by rw [hvL_mul, hvR_mul]

/-- Coordinate-vector Tadmor entropy conservation (`IsEntropyConservativeFlux`) of
`chandrashekarEulerFluxFin γ j` on `consToFin '' eulerAdmissibleSet d` for `1 < γ`,
`0 < ρRef`, and `0 < pRef`. -/
theorem isEntropyConservativeFlux_chandrashekarEulerFluxFin {d : ℕ} {γ ρRef pRef : ℝ}
    (hγ : 1 < γ) (hρRef : 0 < ρRef) (hpRef : 0 < pRef) (j : Fin d) :
    IsEntropyConservativeFlux (consToFin '' eulerAdmissibleSet d)
      (fun q ↦ consToFin (eulerFlux γ j (finToCons q)))
      (fun q ↦ tadmorEntropyFlux γ ρRef pRef j (finToCons q))
      (fun q ↦ consToFin (tadmorEntropyVar γ ρRef pRef (finToCons q)))
      (chandrashekarEulerFluxFin γ j) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [chandrashekarEulerFluxFin_apply, finToCons_consToFin,
      (isConsistentFlux_chandrashekarEulerFlux hγ j).apply hu]
  · rintro _ ⟨uL, huL, rfl⟩ _ ⟨uR, huR, rfl⟩
    rw [chandrashekarEulerFluxFin_apply, chandrashekarEulerFluxFin_apply,
      finToCons_consToFin, finToCons_consToFin,
      (isSymmetricFlux_chandrashekarEulerFlux γ j).apply huL huR]
  · rintro _ ⟨uL, huL, rfl⟩ _ ⟨uR, huR, rfl⟩
    simp only [chandrashekarEulerFluxFin_apply, finToCons_consToFin]
    rw [← map_sub consToFin, consToFin_dotProduct, chandrashekarEulerFlux_comm γ j uL uR,
      consInner_tadmorEntropyVar_chandrashekarEulerFlux hγ hρRef hpRef j huR huL,
      fluxPotential_eulerFlux_eq_tadmorEntropyPotential hγ.ne' j
        (by rw [finToCons_consToFin]; exact huL.1.ne')
        (by rw [finToCons_consToFin]; exact (eulerPressureOfCons_pos hγ huL).ne'),
      fluxPotential_eulerFlux_eq_tadmorEntropyPotential hγ.ne' j
        (by rw [finToCons_consToFin]; exact huR.1.ne')
        (by rw [finToCons_consToFin]; exact (eulerPressureOfCons_pos hγ huR).ne'),
      finToCons_consToFin, finToCons_consToFin]

end ChandrashekarFlux

/-! ### 4. Concrete Witnesses and Non-Tautology Counterexamples -/

section Witnesses

private lemma mem_eulerAdmissibleSet_single {d : ℕ} (i : Fin d) {ρ m E : ℝ}
    (hρ : 0 < ρ) (hE : 0 < E - |m| ^ 2 / (2 * ρ)) :
    (ρ, EuclideanSpace.single i m, E) ∈ eulerAdmissibleSet d := by
  rw [mem_eulerAdmissibleSet_iff]
  change 0 < ρ ∧ 0 < E - ‖EuclideanSpace.single i m‖ ^ 2 / (2 * ρ)
  rw [PiLp.norm_single, Real.norm_eq_abs]
  exact ⟨hρ, hE⟩

/-- Domain-authentic 3D witness on diatomic air (`γ = 7 / 5`, `d = 3`) verifying joint
satisfiability and non-trivial evaluation of both the Jameson–Ranocha kinetic-energy pairing and
Tadmor entropy conservation for `chandrashekarEulerFlux` between two distinct 3D states. -/
theorem chandrashekar_kep_ec_witness_3D :
    let uL : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ := sampleAirState3D
    let uR : ℝ × EuclideanSpace ℝ (Fin 3) × ℝ :=
      (2, EuclideanSpace.single (0 : Fin 3) (-2 : ℝ), 6)
    uL ∈ eulerAdmissibleSet 3 ∧
      uR ∈ eulerAdmissibleSet 3 ∧
      consInner (kineticEnergyGrad uR - kineticEnergyGrad uL)
          (chandrashekarEulerFlux (7 / 5) 0 uL uR) ≠ 0 ∧
      consInner (tadmorEntropyVar (7 / 5) 1 1 uR - tadmorEntropyVar (7 / 5) 1 1 uL)
          (chandrashekarEulerFlux (7 / 5) 0 uL uR) = -3 := by
  intro uL uR
  have huL : uL ∈ eulerAdmissibleSet 3 := sampleAirState3D_mem_eulerAdmissibleSet
  have huR : uR ∈ eulerAdmissibleSet 3 :=
    mem_eulerAdmissibleSet_single 0 (by norm_num) (by norm_num)
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  refine ⟨huL, huR, ?_, ?_⟩
  · rw [(isKineticEnergyPreservingEulerFlux_chandrashekar hγ).consInner_kineticEnergyGrad_sub
      0 huL huR]
    have hp_pos : 0 < chandrashekarPressureAvg (7 / 5) uL uR :=
      div_pos (add_pos huL.1 huR.1)
        (mul_pos two_pos (add_pos (chandrashekarBeta_pos hγ huL) (chandrashekarBeta_pos hγ huR)))
    have hv_ne : velocityOfCons uR 0 - velocityOfCons uL 0 ≠ 0 := by
      simp [uL, uR, sampleAirState3D_def, velocityOfCons_apply]; norm_num
    exact mul_ne_zero hp_pos.ne' hv_ne
  · rw [consInner_tadmorEntropyVar_chandrashekarEulerFlux hγ zero_lt_one zero_lt_one 0 huL huR,
      tadmorEntropyPotential_def, tadmorEntropyPotential_def]
    simp [uL, uR, sampleAirState3D_def]; norm_num

/-- Non-tautology in 1D: the arithmetic-mean two-point Euler flux paired with the arithmetic-mean
pressure fails `IsKineticEnergyPreservingEulerFlux` on `eulerAdmissibleSet 1` (`γ = 7 / 5`). -/
theorem not_isKineticEnergyPreservingEulerFlux_arithmeticMean_pressure :
    ¬ IsKineticEnergyPreservingEulerFlux (eulerAdmissibleSet 1) (eulerPressureOfCons (7 / 5))
        (fun j ↦ arithmeticMeanFlux (eulerFlux (7 / 5) j))
        (arithmeticMeanFlux (eulerPressureOfCons (7 / 5))) := by
  intro h
  have huL := mem_eulerAdmissibleSet_single (0 : Fin 1) (ρ := 1) (m := 1) (E := 3)
    (by norm_num) (by norm_num)
  have huR := mem_eulerAdmissibleSet_single (0 : Fin 1) (ρ := 3) (m := -3) (E := 4)
    (by norm_num) (by norm_num)
  have hmom := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (h.momentum_eq 0 huL huR)
  simp only [arithmeticMeanFlux_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    eulerFlux_fst, eulerFlux_momentum, eulerPressureOfCons_def, velocityOfCons_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.norm_single, smul_eq_mul] at hmom
  norm_num at hmom

/-- Non-tautology in 2D: the componentwise arithmetic-mean two-point Euler flux fails
`IsKineticEnergyPreservingEulerFlux` on `eulerAdmissibleSet 2` (`γ = 7 / 5`) for **every** scalar
two-point pressure average `pNum`. -/
theorem not_isKineticEnergyPreservingEulerFlux_arithmeticMean
    (pNum : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ) :
    ¬ IsKineticEnergyPreservingEulerFlux (eulerAdmissibleSet 2) (eulerPressureOfCons (7 / 5))
        (fun j ↦ arithmeticMeanFlux (eulerFlux (7 / 5) j)) pNum := by
  intro h
  have huL := mem_eulerAdmissibleSet_single (0 : Fin 2) (ρ := 1) (m := 1) (E := 3)
    (by norm_num) (by norm_num)
  have huR := mem_eulerAdmissibleSet_single (0 : Fin 2) (ρ := 3) (m := -3) (E := 4)
    (by norm_num) (by norm_num)
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h.momentum_eq 0 huL huR)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (h.momentum_eq 1 huL huR)
  simp only [arithmeticMeanFlux_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    eulerFlux_fst, eulerFlux_momentum, eulerPressureOfCons_def, velocityOfCons_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, PiLp.norm_single, smul_eq_mul] at h0 h1
  norm_num at h0 h1
  linarith

/-- Non-tautology of Tadmor entropy conservation for compressible Euler: the arithmetic-mean
two-point Euler flux is not entropy-conservative on `consToFin '' eulerAdmissibleSet 1`
(`γ = 7 / 5`, `ρRef = 1`, `pRef = 1`). -/
theorem not_isEntropyConservativeFlux_euler_arithmeticMean :
    ¬ IsEntropyConservativeFlux (consToFin '' eulerAdmissibleSet 1)
        (fun q ↦ consToFin (eulerFlux (7 / 5) 0 (finToCons q)))
        (fun q ↦ tadmorEntropyFlux (7 / 5) 1 1 0 (finToCons q))
        (fun q ↦ consToFin (tadmorEntropyVar (7 / 5) 1 1 (finToCons q)))
        (arithmeticMeanFlux (fun q ↦ consToFin (eulerFlux (7 / 5) 0 (finToCons q)))) := by
  intro hEC
  let uL : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (1, EuclideanSpace.single 0 (1 : ℝ), 3)
  let uR : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (2, EuclideanSpace.single 0 (2 : ℝ), 7 / 2)
  have huL : uL ∈ eulerAdmissibleSet 1 :=
    mem_eulerAdmissibleSet_single 0 (by norm_num) (by norm_num)
  have huR : uR ∈ eulerAdmissibleSet 1 :=
    mem_eulerAdmissibleSet_single 0 (by norm_num) (by norm_num)
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have htad := hEC.tadmor_eq_right_sub_left ⟨uL, huL, rfl⟩ ⟨uR, huR, rfl⟩
  rw [arithmeticMeanFlux_apply, finToCons_consToFin, finToCons_consToFin,
    ← map_add consToFin, ← map_smul consToFin, ← map_sub consToFin, consToFin_dotProduct,
    fluxPotential_eulerFlux_eq_tadmorEntropyPotential hγ.ne' 0
      (by rw [finToCons_consToFin]; exact huR.1.ne')
      (by rw [finToCons_consToFin]; exact (eulerPressureOfCons_pos hγ huR).ne'),
    fluxPotential_eulerFlux_eq_tadmorEntropyPotential hγ.ne' 0
      (by rw [finToCons_consToFin]; exact huL.1.ne')
      (by rw [finToCons_consToFin]; exact (eulerPressureOfCons_pos hγ huL).ne'),
    finToCons_consToFin, finToCons_consToFin, tadmorEntropyPotential_def,
    tadmorEntropyPotential_def] at htad
  change ((tadmorEntropyVar (7 / 5) 1 1 uR).1 - (tadmorEntropyVar (7 / 5) 1 1 uL).1) *
        ((2⁻¹ : ℝ) * ((eulerFlux (7 / 5) 0 uL).1 + (eulerFlux (7 / 5) 0 uR).1)) +
      inner ℝ ((tadmorEntropyVar (7 / 5) 1 1 uR).2.1 - (tadmorEntropyVar (7 / 5) 1 1 uL).2.1)
        ((2⁻¹ : ℝ) • ((eulerFlux (7 / 5) 0 uL).2.1 + (eulerFlux (7 / 5) 0 uR).2.1)) +
      ((tadmorEntropyVar (7 / 5) 1 1 uR).2.2 - (tadmorEntropyVar (7 / 5) 1 1 uL).2.2) *
        ((2⁻¹ : ℝ) * ((eulerFlux (7 / 5) 0 uL).2.2 + (eulerFlux (7 / 5) 0 uR).2.2)) =
      uR.2.1 0 - uL.2.1 0 at htad
  have hpL : eulerPressureOfCons (7 / 5) uL = 1 := by
    rw [eulerPressureOfCons_def]
    change (7 / 5 - 1 : ℝ) * (3 - ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 / (2 * 1)) = 1
    rw [PiLp.norm_single]; norm_num
  have hpR : eulerPressureOfCons (7 / 5) uR = 1 := by
    rw [eulerPressureOfCons_def]
    change (7 / 5 - 1 : ℝ) *
      (7 / 2 - ‖EuclideanSpace.single (0 : Fin 1) (2 : ℝ)‖ ^ 2 / (2 * 2)) = 1
    rw [PiLp.norm_single]; norm_num
  simp only [tadmorEntropyVar_fst, tadmorEntropyVar_momentum, tadmorEntropyVar_energy,
    thermoEntropy_def, eulerFlux_fst, eulerFlux_momentum, eulerFlux_energy, hpL, hpR,
    PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at htad
  have hnorm_vL : ‖velocityOfCons uL‖ = 1 := by
    rw [velocityOfCons_def]
    change ‖(1 : ℝ)⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1
    rw [inv_one, one_smul, PiLp.norm_single]; norm_num
  have hnorm_vR : ‖velocityOfCons uR‖ = 1 := by
    rw [velocityOfCons_def]
    change ‖(2 : ℝ)⁻¹ • EuclideanSpace.single (0 : Fin 1) (2 : ℝ)‖ = 1
    rw [norm_smul, PiLp.norm_single]; norm_num
  rw [hnorm_vL, hnorm_vR] at htad
  simp only [uL, uR, velocityOfCons_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, ↓reduceIte, smul_eq_mul, div_one, Real.log_one] at htad
  norm_num at htad
  linarith [Real.log_two_gt_d9]

end Witnesses

end NumericalAnalysis.SummationByParts
