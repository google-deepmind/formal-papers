module

public import PaperLib.Analysis.PDE.CompleteElectrode.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Complete Electrode Model: Impedance Pairing, Sensitivity, Derivative, and Monotonicity

This module develops the forward-to-inverse operator identities of the Complete Electrode Model on
bounded Lipschitz domains `\Omega \subset \mathbb{R} \times E` under standard Lean axioms:

1. **Electrode potential map, reciprocity, power decomposition, and nonvanishing gradients**:
   - `CompleteElectrode.electrodePotential` and `CompleteElectrode.impedancePairing`: discrete
     electrode voltage vector `U_\sigma(I) \in \mathbb{R}^\iota` and current-to-voltage pairing
     `\Lambda_\sigma(I_1, I_2) = \langle I_1, U_\sigma(I_2)\rangle`.
   - `CompleteElectrode.impedancePairing_eq_cemBilinForm`,
     `CompleteElectrode.impedancePairing_symm`,
     `CompleteElectrode.impedancePairing_eq_interior_add_boundary`,
     `CompleteElectrode.impedancePairing_self_nonneg`, and
     `CompleteElectrode.impedancePairing_self_pos`: variational identity, reciprocity, Joule power
     decomposition, nonnegativity, and strict positivity on nonzero grounded currents.
   - `CompleteElectrode.gradient_cemSolution_ne_zero`,
     `CompleteElectrode.gradient_cemSolution_ne_zero_of_disjoint_closure`, and
     `CompleteElectrode.gradient_cemSolution_ne_zero_of_ball_electrodes`: nonvanishing interior
     potential gradient `\nabla u_\sigma(I) \ne 0` for nonzero grounded currents on trace-separated,
     closure-disjoint, or `2\delta`-separated spherical-cap electrodes.
2. **Calderón--Geselowitz sensitivity, Lipschitz stability, Fréchet derivative, and monotonicity**:
   - `CompleteElectrode.impedancePairing_sub_eq_neg_integral`: exact Calderón--Geselowitz
     sensitivity identity across two conductivities `\sigma` and `\sigma_0` sharing electrodes and
     contact impedances.
   - `CompleteElectrode.cemBilinForm_cemSolution_sub_eq`,
     `CompleteElectrode.norm_cemSolution_sub_le`, and
     `CompleteElectrode.impedancePairing_linearization_remainder`: variational resolvent difference
     equation, uniform Lipschitz stability in `H^1(\Omega) \times \mathbb{R}^\iota_\diamond`, and
     exact quadratic Taylor remainder identity.
   - `CompleteElectrode.hasDerivAt_impedancePairing_perturbation`: directional derivative of
     `t \mapsto \Lambda_{\sigma_0 + t\eta}(I_1, I_2)` at `t = 0` along bounded measurable
     perturbations `\eta`.
   - `CompleteElectrode.neg_integral_le_impedancePairing_diff`,
     `CompleteElectrode.impedancePairing_diff_le_neg_integral`, and
     `CompleteElectrode.impedancePairing_diff_nonpos_of_le`: two-sided Harrach--Seo
     localized-potential monotonicity bounds.

## Main declarations

* `CompleteElectrode.electrodePotential`, `CompleteElectrode.impedancePairing`
* `CompleteElectrode.impedancePairing_eq_cemBilinForm`, `CompleteElectrode.impedancePairing_symm`,
  `CompleteElectrode.impedancePairing_eq_interior_add_boundary`,
  `CompleteElectrode.impedancePairing_self_nonneg`, `CompleteElectrode.impedancePairing_self_pos`
* `CompleteElectrode.gradient_cemSolution_ne_zero`,
  `CompleteElectrode.gradient_cemSolution_ne_zero_of_disjoint_closure`,
  `CompleteElectrode.gradient_cemSolution_ne_zero_of_ball_electrodes`
* `CompleteElectrode.impedancePairing_sub_eq_neg_integral`,
  `CompleteElectrode.norm_cemSolution_sub_le`,
  `CompleteElectrode.impedancePairing_linearization_remainder`
* `CompleteElectrode.hasDerivAt_impedancePairing_perturbation`
* `CompleteElectrode.neg_integral_le_impedancePairing_diff`,
  `CompleteElectrode.impedancePairing_diff_le_neg_integral`,
  `CompleteElectrode.impedancePairing_diff_nonpos_of_le`

## References

* E. Somersalo, M. Cheney, and D. Isaacson, *"Existence and uniqueness for electrode models for
  electric current computed tomography"*, SIAM J. Appl. Math. 52(4), 1023--1040 (1992).
* B. Harrach and J. K. Seo, *"Exact shape-reconstruction by one-step linearization in electrical
  impedance tomography"*, SIAM J. Math. Anal. 42(4), 1505--1518 (2010).
* Yizhuang Song, Yanying Wang, Dong Liu, *A nonlinear weighted anisotropic total variation
  regularization for electrical impedance tomography*, arXiv:2203.00250 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

universe u v

namespace CompleteElectrode

/-! ### Electrode potential vector, impedance pairing, reciprocity, and power decomposition -/

section FixedConductivity

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
  (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)

/-- Discrete electrode potential vector `U_\sigma(I) \in \mathbb{R}^\iota` extracted from the weak
CEM solution `cemSolution`. -/
def electrodePotential (Ipat : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat).snd : EuclideanSpace ℝ ι)

theorem electrodePotential_def (Ipat : EuclideanSpace ℝ ι) :
    electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd Ipat =
      ((cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat).snd : EuclideanSpace ℝ ι) := by rfl

theorem electrodePotential_mem_meanZeroSubmodule (Ipat : EuclideanSpace ℝ ι) :
    electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd Ipat ∈ meanZeroSubmodule ι :=
  (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat).snd.property

@[simp]
theorem sum_electrodePotential_eq_zero (Ipat : EuclideanSpace ℝ ι) :
    ∑ i : ι, electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd Ipat i = 0 :=
  sum_coe_meanZeroSubmodule (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat).snd

@[simp]
theorem electrodePotential_zero :
    electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd 0 = 0 := by
  rw [electrodePotential_def, cemSolution_zero]; rfl

@[simp]
theorem electrodePotential_add (I₁ I₂ : EuclideanSpace ℝ ι) :
    electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd (I₁ + I₂) =
      electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I₁ +
        electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I₂ := by
  rw [electrodePotential_def, electrodePotential_def, electrodePotential_def, cemSolution_add]; rfl

@[simp]
theorem electrodePotential_smul (c : ℝ) (Ipat : EuclideanSpace ℝ ι) :
    electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd (c • Ipat) =
      c • electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd Ipat := by
  rw [electrodePotential_def, electrodePotential_def, cemSolution_smul]; rfl

/-- Current-to-voltage impedance pairing
`\Lambda_\sigma(I_1, I_2) = \langle I_1, U_\sigma(I_2)\rangle_{\mathbb{R}}`. -/
def impedancePairing (I₁ I₂ : EuclideanSpace ℝ ι) : ℝ :=
  ⟪I₁, electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I₂⟫_ℝ

theorem impedancePairing_def (I₁ I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ =
      ⟪I₁, electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I₂⟫_ℝ := by rfl

theorem impedancePairing_eq_sum (I₁ I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ =
      ∑ i : ι, I₁ i * electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I₂ i := by
  rw [impedancePairing_def, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp]
theorem impedancePairing_add_left (I₁ I₁' I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd (I₁ + I₁') I₂ =
      impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ +
        impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁' I₂ := by
  rw [impedancePairing_def, impedancePairing_def, impedancePairing_def, inner_add_left]

@[simp]
theorem impedancePairing_add_right (I₁ I₂ I₂' : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ (I₂ + I₂') =
      impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ +
        impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂' := by
  rw [impedancePairing_def, impedancePairing_def, impedancePairing_def, electrodePotential_add,
    inner_add_right]

@[simp]
theorem impedancePairing_smul_left (c : ℝ) (I₁ I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd (c • I₁) I₂ =
      c * impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ := by
  rw [impedancePairing_def, impedancePairing_def, inner_smul_left, RCLike.conj_to_real]

@[simp]
theorem impedancePairing_smul_right (c : ℝ) (I₁ I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ (c • I₂) =
      c * impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ := by
  rw [impedancePairing_def, impedancePairing_def, electrodePotential_smul, inner_smul_right]

/-- Pure common-mode currents `i \mapsto c` pair to zero against grounded electrode potentials. -/
theorem impedancePairing_const_left_eq_zero (c : ℝ) (I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd (WithLp.toLp 2 fun _ : ι ↦ c) I₂ = 0 := by
  rw [impedancePairing_eq_sum]
  have hpull : ∑ i : ι, (WithLp.toLp 2 fun _ : ι ↦ c) i *
      electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I₂ i =
      c * ∑ i : ι, electrodePotential hΩ hb elec z σ hσ_meas hσ_bdd I₂ i := by
    rw [Finset.mul_sum]
  rw [hpull, sum_electrodePotential_eq_zero, mul_zero]

end FixedConductivity

section CoerciveIdentities

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
  (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
  (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)

/-- Variational representation of `impedancePairing` via `cemBilinForm`. -/
theorem impedancePairing_eq_cemBilinForm
    (hB : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    (I₁ I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ =
      cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd
        (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₁)
        (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₂) := by
  rw [impedancePairing_def, electrodePotential_def, ← currentFunctional_apply,
    ← (isWeakCemSolution_iff hΩ hb elec z σ hσ_meas hσ_bdd I₁ _).mp
      (isWeakCemSolution_cemSolution_of_isCoercive hB I₁)
      (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₂)]

/-- **Reciprocity Theorem**: `\Lambda_\sigma(I_1, I_2) = \Lambda_\sigma(I_2, I_1)`. -/
theorem impedancePairing_symm
    (hB : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    (I₁ I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ =
      impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₂ I₁ := by
  rw [impedancePairing_eq_cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd hB I₁ I₂,
    impedancePairing_eq_cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd hB I₂ I₁,
    cemBilinForm_symm]

/-- **Exact Power Decomposition**: decomposes `\Lambda_\sigma(I_1, I_2)` into the interior
Dirichlet integral plus the boundary contact-impedance sum. -/
theorem impedancePairing_eq_interior_add_boundary
    (hB : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    (I₁ I₂ : EuclideanSpace ℝ ι) :
    let sol₁ := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₁
    let sol₂ := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₂
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ⟪W1p.gradient sol₁.fst x, W1p.gradient sol₂.fst x⟫_ℝ) +
      ∑ i : ι, (z i)⁻¹ * ∫ x in elec i,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb sol₁.fst x -
          (sol₁.snd : EuclideanSpace ℝ ι) i) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb sol₂.fst x -
          (sol₂.snd : EuclideanSpace ℝ ι) i) ∂frontierMeasure Ω := by
  intro sol₁ sol₂
  rw [impedancePairing_eq_cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd hB I₁ I₂, cemBilinForm_apply]

/-- Nonnegativity of dissipated electrical power `\Lambda_\sigma(I, I) \ge 0`. -/
theorem impedancePairing_self_nonneg
    (hB : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    (Ipat : EuclideanSpace ℝ ι) :
    0 ≤ impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd Ipat Ipat := by
  rw [impedancePairing_eq_cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd hB]
  exact hB.apply_self_nonneg _

/-- **Strict Power Positivity**: for any nonzero grounded current pattern
`Ipat \in \mathbb{R}^\iota_\diamond \setminus \{0\}`,
`\Lambda_\sigma(I_{\mathrm{pat}}, I_{\mathrm{pat}}) > 0`. -/
theorem impedancePairing_self_pos
    (hB : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd))
    {Ipat : EuclideanSpace ℝ ι} (hI : Ipat ∈ meanZeroSubmodule ι) (hI_ne : Ipat ≠ 0) :
    0 < impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd Ipat Ipat := by
  set sol := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat
  have hsol_ne : sol ≠ 0 := fun h0 ↦ by
    have htest := (isWeakCemSolution_iff hΩ hb elec z σ hσ_meas hσ_bdd Ipat sol).mp
      (isWeakCemSolution_cemSolution_of_isCoercive hB Ipat) (WithLp.toLp 2 (0, ⟨Ipat, hI⟩))
    rw [h0, map_zero, zero_apply, currentFunctional_apply] at htest
    have hsq0 : ‖Ipat‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact htest.symm
    exact hI_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  obtain ⟨C, hC, hle⟩ := hB
  have hB' : IsCoercive (E := CemSpace Ω ι) (cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd) :=
    ⟨C, hC, hle⟩
  rw [impedancePairing_eq_cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd hB']
  exact (mul_pos (mul_pos hC (norm_pos_iff.mpr hsol_ne)) (norm_pos_iff.mpr hsol_ne)).trans_le
    (hle sol)

end CoerciveIdentities

/-! ### Nonvanishing interior potential gradient on separated boundary electrodes -/

section NonvanishingGradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

private lemma w1p_const_zero_sens
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))] :
    (W1p.const 0 : W1p volume Ω 2) = 0 := by
  refine W1p.ext_value ?_
  rw [Lp.ext_iff]
  exact (W1p.value_const_ae 0).trans W1p.value_zero_ae.symm

private lemma cemBilinForm_zero_grad_test_eq
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ) (σ : WithLp 2 (ℝ × E) → ℝ)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    {sol : CemSpace Ω ι} (hgrad0 : W1p.gradient sol.fst = 0) {c : ℝ}
    (htr_const : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb sol.fst
      =ᵐ[frontierMeasure Ω] (fun _ ↦ c))
    {i : ι} {v : W1p volume Ω 2}
    (hvk_zero : ∀ k : ι, k ≠ i → ∫ x in elec k,
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x ∂frontierMeasure Ω = 0) :
    cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd sol (WithLp.toLp 2 (v, 0)) =
      (z i)⁻¹ * (c - (sol.snd : EuclideanSpace ℝ ι) i) *
        ∫ x in elec i, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x
          ∂frontierMeasure Ω := by
  rw [cemBilinForm_apply]
  have hint0 : ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      σ x * ⟪W1p.gradient sol.fst x,
        W1p.gradient (WithLp.toLp 2 (v, (0 : meanZeroSubmodule ι))).fst x⟫_ℝ = 0 := by
    rw [hgrad0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (WithLp 2 (ℝ × E)) 2
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))] with x hx
    rw [hx, Pi.zero_apply, inner_zero_left, mul_zero]; rfl
  have hterm_eq : ∀ k : ι,
      (z k)⁻¹ * ∫ x in elec k,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb sol.fst x -
          (sol.snd : EuclideanSpace ℝ ι) k) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x - 0) ∂frontierMeasure Ω =
      (z k)⁻¹ * (c - (sol.snd : EuclideanSpace ℝ ι) k) *
        ∫ x in elec k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x
          ∂frontierMeasure Ω := fun k ↦ by
    have hae : ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec k),
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb sol.fst x -
          (sol.snd : EuclideanSpace ℝ ι) k) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x - 0) =
        (c - (sol.snd : EuclideanSpace ℝ ι) k) *
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x := by
      filter_upwards [ae_mono Measure.restrict_le_self htr_const] with x hx
      rw [hx, sub_zero]
    rw [integral_congr_ae hae, integral_const_mul, mul_assoc]
  have hsum_collapse : ∑ k : ι,
      (z k)⁻¹ * ∫ x in elec k,
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb sol.fst x -
          (sol.snd : EuclideanSpace ℝ ι) k) *
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
          (WithLp.toLp 2 (v, (0 : meanZeroSubmodule ι))).fst x -
          ((WithLp.toLp 2 (v, (0 : meanZeroSubmodule ι))).snd : EuclideanSpace ℝ ι) k)
        ∂frontierMeasure Ω =
      (z i)⁻¹ * (c - (sol.snd : EuclideanSpace ℝ ι) i) *
        ∫ x in elec i, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x
          ∂frontierMeasure Ω := by
    classical
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Submodule.coe_zero, PiLp.zero_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k,
      Finset.sum_eq_single i
        (fun k _ hki ↦ by rw [hvk_zero k hki, mul_zero])
        (fun hi_abs ↦ False.elim (hi_abs (Finset.mem_univ i)))]
  exact (congrArg₂ HAdd.hAdd hint0 hsum_collapse).trans (zero_add _)

/-- **Abstract trace-separation nonvanishing gradient theorem**: if every electrode `elec i` admits
`v_i \in H^1(\Omega)` whose frontier trace has nonzero integral on `elec i` and zero integral on
`elec k` for all `k \ne i`, then every nonzero grounded current produces a weak CEM solution with
nonvanishing interior gradient `\nabla u \ne 0`. -/
theorem gradient_cemSolution_ne_zero [Nonempty ι]
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (hsep : ∀ i : ι, ∃ v : W1p volume Ω 2,
      ∫ x in elec i, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x
        ∂frontierMeasure Ω ≠ 0 ∧
      ∀ k : ι, k ≠ i → ∫ x in elec k,
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x ∂frontierMeasure Ω = 0)
    {Ipat : EuclideanSpace ℝ ι} (hI : Ipat ∈ meanZeroSubmodule ι) (hI_ne : Ipat ≠ 0) :
    W1p.gradient (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat).fst ≠ 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let sol := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat
  intro hgrad0
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected hgrad0
  have hu_const : sol.fst = W1p.const c := W1p.ext_value <| by
    rw [W1p.value_const, Lp.ext_iff]
    exact Filter.EventuallyEq.trans hc (Lp.coeFn_const 2 _ c).symm
  have htr_const : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb sol.fst
      =ᵐ[frontierMeasure Ω] (fun _ ↦ c) := by
    rw [hu_const]
    refine W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb continuousOn_const ?_
    rw [W1p.value_const]; exact Lp.coeFn_const 2 _ c
  have hUi_eq_c : ∀ i : ι, (sol.snd : EuclideanSpace ℝ ι) i = c := fun i ↦ by
    obtain ⟨v, hvi_ne, hvk_zero⟩ := hsep i
    have hweak := (isWeakCemSolution_iff hΩ hb elec z σ hσ_meas hσ_bdd Ipat sol).mp
      (isWeakCemSolution_cemSolution hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb Ipat)
      (WithLp.toLp 2 (v, 0))
    have hrhs : currentFunctional Ω Ipat (WithLp.toLp 2 (v, (0 : meanZeroSubmodule ι))) = 0 := by
      rw [currentFunctional_apply, WithLp.toLp_snd, Submodule.coe_zero, inner_zero_right]
    have hweak0 : (z i)⁻¹ * (c - (sol.snd : EuclideanSpace ℝ ι) i) *
        ∫ x in elec i, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x
          ∂frontierMeasure Ω = 0 :=
      (cemBilinForm_zero_grad_test_eq hΩ hb elec z σ hσ_meas hσ_bdd hgrad0 htr_const
        hvk_zero).symm.trans (hweak.trans hrhs)
    have hprod0 := (mul_eq_zero.mp hweak0).resolve_right hvi_ne
    have hsub0 := (mul_eq_zero.mp hprod0).resolve_left (inv_ne_zero (hz i).ne')
    linarith
  have hc0 : c = 0 := by
    have hsum0 : ∑ i : ι, (sol.snd : EuclideanSpace ℝ ι) i = 0 :=
      sum_coe_meanZeroSubmodule sol.snd
    simp only [hUi_eq_c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left (Nat.cast_pos.mpr (Fintype.card_pos (α := ι))).ne'
  have hsnd0 : sol.snd = 0 := Subtype.ext (PiLp.ext fun i ↦ by
    rw [Submodule.coe_zero, PiLp.zero_apply, hUi_eq_c i, hc0])
  have hfst0 : sol.fst = 0 :=
    hu_const.trans ((congrArg W1p.const hc0).trans w1p_const_zero_sens)
  have hsol0 : sol = 0 := (WithLp.equiv 2 _).injective (Prod.ext hfst0 hsnd0)
  have hpos : 0 < ⟪Ipat, (sol.snd : EuclideanSpace ℝ ι)⟫_ℝ :=
    impedancePairing_self_pos hΩ hb elec z σ hσ_meas hσ_bdd
      (isCoercive_cemBilinForm hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb) hI hI_ne
  have hpos0 : ⟪Ipat, (sol.snd : EuclideanSpace ℝ ι)⟫_ℝ = 0 := by
    rw [hsol0, WithLp.zero_snd, Submodule.coe_zero, inner_zero_right]
  exact lt_irrefl 0 (hpos.trans_eq hpos0)

/-- Smooth cutoff construction producing `H^1(\Omega)` boundary-separating test functions for any
family of positive-measure boundary electrodes with pairwise disjoint closures. -/
theorem exists_trace_separating_w1p_of_disjoint_closure {ι' : Type v} [Finite ι']
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι' → Set (WithLp 2 (ℝ × E))}
    (helec_sub : ∀ i : ι', elec i ⊆ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (helec_pos : ∀ i : ι', 0 < frontierMeasure Ω (elec i))
    (hdisj : Pairwise fun i k ↦ Disjoint (closure (elec i)) (closure (elec k)))
    (i : ι') :
    ∃ v : W1p volume Ω 2,
      ∫ x in elec i, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x
        ∂frontierMeasure Ω ≠ 0 ∧
      ∀ k : ι', k ≠ i → ∫ x in elec k,
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x ∂frontierMeasure Ω = 0 := by
  classical
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  have hKi : IsCompact (closure (elec i)) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (hb.closure.subset (closure_minimal ((helec_sub i).trans frontier_subset_closure)
        isClosed_closure))
  set F : Set (WithLp 2 (ℝ × E)) := ⋃ k ∈ Finset.univ.erase i, closure (elec k)
  have hF_closed : IsClosed F :=
    isClosed_biUnion_finset fun k _ ↦ isClosed_closure
  have hKU : closure (elec i) ⊆ Fᶜ := by
    intro x hx hxF
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxF
    exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hk).1.symm) hx hxk
  obtain ⟨ψ, hψ_diff, _, hψ_one, _, hψ_supp⟩ :=
    hKi.exists_contDiff_cutoff hF_closed.isOpen_compl hKU
  have hKΩ : IsCompact (closure (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  obtain ⟨v, hv_val, _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
    (hψ_diff.of_le (by norm_cast)).contDiffOn hKΩ subset_closure (subset_univ _)
  have htr : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v =ᵐ[frontierMeasure Ω] ψ :=
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      hψ_diff.continuous.continuousOn hv_val
  have hmem_cl : ∀ s : Set (WithLp 2 (ℝ × E)),
      ∀ᵐ x ∂(frontierMeasure Ω).restrict s, x ∈ closure s := fun s ↦
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  refine ⟨v, ?_, ?_⟩
  · have hae1 : ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec i),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x = 1 := by
      filter_upwards [ae_mono Measure.restrict_le_self htr, hmem_cl (elec i)] with x hx hcl
      exact hx.trans (mem_singleton_iff.mp (mem_preimage.mp (interior_subset (hψ_one hcl))))
    rw [integral_congr_ae hae1, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one]
    exact (ENNReal.toReal_pos (helec_pos i).ne' (frontierMeasure_lt_top hΩ hb (elec i)).ne).ne'
  · intro k hki
    have hae0 : ∀ᵐ x ∂(frontierMeasure Ω).restrict (elec k),
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x = 0 := by
      filter_upwards [ae_mono Measure.restrict_le_self htr, hmem_cl (elec k)] with x hx hcl
      have hxF : x ∈ F :=
        mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, hcl⟩
      exact hx.trans (image_eq_zero_of_notMem_tsupport fun hxt ↦ hψ_supp hxt hxF)
    exact integral_eq_zero_of_ae hae0

/-- **Closure-disjoint nonvanishing gradient theorem**: if boundary electrodes
`elec i \subseteq \partial\Omega` have strictly positive frontier measure and pairwise disjoint
closures, every nonzero grounded current pattern produces a weak CEM solution with nonvanishing
interior gradient. -/
theorem gradient_cemSolution_ne_zero_of_disjoint_closure [Nonempty ι]
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))}
    (helec_sub : ∀ i : ι, elec i ⊆ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (helec_pos : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    (hdisj : Pairwise fun i k ↦ Disjoint (closure (elec i)) (closure (elec k)))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    {Ipat : EuclideanSpace ℝ ι} (hI : Ipat ∈ meanZeroSubmodule ι) (hI_ne : Ipat ≠ 0) :
    W1p.gradient (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat).fst ≠ 0 :=
  gradient_cemSolution_ne_zero hconn hΩ hb helec_pos hz hσmin hσ_meas hσ_bdd hσ_lb
    (exists_trace_separating_w1p_of_disjoint_closure hΩ hb helec_sub helec_pos hdisj) hI hI_ne

/-- **Spherical-cap nonvanishing gradient theorem**: for `2\delta`-separated boundary centers
`p_i \in \partial\Omega` with `\delta > 0`, the spherical-cap electrodes
`\partial\Omega \cap B(p_i, \delta)` yield nonvanishing interior potential gradient for every
nonzero grounded current pattern. -/
theorem gradient_cemSolution_ne_zero_of_ball_electrodes [Nonempty ι]
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p : ι → WithLp 2 (ℝ × E)} (hp : ∀ i : ι, p i ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))))
    {δ : ℝ} (hδ : 0 < δ) (hdist : Pairwise fun i k ↦ 2 * δ < dist (p i) (p k))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    {Ipat : EuclideanSpace ℝ ι} (hI : Ipat ∈ meanZeroSubmodule ι) (hI_ne : Ipat ≠ 0) :
    W1p.gradient
      (cemSolution hΩ hb
        (fun i ↦ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ ball (p i) δ)
        z σ hσ_meas hσ_bdd Ipat).fst ≠ 0 := by
  refine gradient_cemSolution_ne_zero_of_disjoint_closure hconn hΩ hb
    (fun _ ↦ inter_subset_left)
    (fun i ↦ frontierMeasure_frontier_inter_ball_pos hΩ (hp i) hδ)
    (fun i k hik ↦ ?_) hz hσmin hσ_meas hσ_bdd hσ_lb hI hI_ne
  exact Disjoint.mono
    ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)
    ((closure_mono inter_subset_right).trans closure_ball_subset_closedBall)
    (closedBall_disjoint_closedBall (by linarith [hdist hik]))

end NonvanishingGradient

/-! ### Calderón--Geselowitz sensitivity, Lipschitz stability, derivative, and monotonicity -/

section SensitivityHelpers

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

private lemma norm_fst_le_cemSpace_sens (p : CemSpace Ω ι) : ‖p.fst‖ ≤ ‖p‖ := by
  have hsq : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_cemSpace]
    linarith [sq_nonneg ‖(p.snd : EuclideanSpace ℝ ι)‖]
  nlinarith [norm_nonneg p.fst, norm_nonneg p]

private lemma integrable_weighted_inner_gradient_sens
    (w : WithLp 2 (ℝ × E) → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hw_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |w x| ≤ M)
    (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ w x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by
  obtain ⟨M, hM⟩ := hw_bdd
  have hM' : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), ‖w x‖ ≤ M :=
    hM.mono fun _ hx ↦ by rwa [Real.norm_eq_abs]
  exact ((Lp.memLp (W1p.gradient u)).integrable_inner (Lp.memLp (W1p.gradient v))).bdd_mul
    hw_meas hM'

private lemma abs_integral_weighted_inner_gradient_le_sens
    (w : WithLp 2 (ℝ × E) → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |w x| ≤ M)
    (u v : W1p volume Ω 2) :
    |∫ x in (Ω : Set (WithLp 2 (ℝ × E))), w x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ| ≤
      M * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
  set μ := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
  have hgu : MemLp (fun x ↦ ‖W1p.gradient u x‖) 2 μ := (Lp.memLp (W1p.gradient u)).norm
  have hgv : MemLp (fun x ↦ ‖W1p.gradient v x‖) 2 μ := (Lp.memLp (W1p.gradient v)).norm
  have hprod_int : Integrable (fun x ↦ M * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖)) μ :=
    (hgu.integrable_mul hgv).const_mul M
  have hbound : ∀ᵐ x ∂μ,
      ‖w x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ ≤
        M * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) := by
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hx (abs_real_inner_le_norm _ _) (abs_nonneg _) hM0
  have hcs : ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ ≤
      ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
    have heq : ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ =
        ⟪hgv.toLp (fun x ↦ ‖W1p.gradient v x‖), hgu.toLp (fun x ↦ ‖W1p.gradient u x‖)⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hgu.coeFn_toLp, hgv.coeFn_toLp] with x hu hv
      rw [RCLike.inner_apply, RCLike.conj_to_real, hu, hv]
    have hnu : ‖hgu.toLp (fun x ↦ ‖W1p.gradient u x‖)‖ = ‖W1p.gradient u‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient u)))
    have hnv : ‖hgv.toLp (fun x ↦ ‖W1p.gradient v x‖)‖ = ‖W1p.gradient v‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient v)))
    rw [heq]; exact (real_inner_le_norm _ _).trans_eq (by rw [hnu, hnv, mul_comm])
  calc
    |∫ x, w x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ|
        = ‖∫ x, w x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, M * (‖W1p.gradient u x‖ * ‖W1p.gradient v x‖) ∂μ :=
        norm_integral_le_of_norm_le hprod_int hbound
    _ = M * ∫ x, ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ ∂μ := integral_const_mul M _
    _ ≤ M * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) := mul_le_mul_of_nonneg_left hcs hM0
    _ = M * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := (mul_assoc _ _ _).symm

private lemma cemBilinForm_sub_apply
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (elec : ι → Set (WithLp 2 (ℝ × E))) (z : ι → ℝ)
    {σ₁ σ₂ : WithLp 2 (ℝ × E) → ℝ}
    (hσ₁_meas : AEStronglyMeasurable σ₁ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₁_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₁ x| ≤ M)
    (hσ₂_meas : AEStronglyMeasurable σ₂ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₂_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₂ x| ≤ M)
    (p q : CemSpace Ω ι) :
    cemBilinForm hΩ hb elec z σ₁ hσ₁_meas hσ₁_bdd p q -
        cemBilinForm hΩ hb elec z σ₂ hσ₂_meas hσ₂_bdd p q =
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (σ₁ x - σ₂ x) * ⟪W1p.gradient p.fst x, W1p.gradient q.fst x⟫_ℝ := by
  rw [cemBilinForm_apply, cemBilinForm_apply, add_sub_add_right_eq_sub,
    ← integral_sub (integrable_weighted_inner_gradient_sens σ₁ hσ₁_meas hσ₁_bdd p.fst q.fst)
      (integrable_weighted_inner_gradient_sens σ₂ hσ₂_meas hσ₂_bdd p.fst q.fst)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sub_mul ..).symm)

private lemma integral_weighted_inner_gradient_sub_left
    (w : WithLp 2 (ℝ × E) → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hw_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |w x| ≤ M)
    (u₁ u₂ v : W1p volume Ω 2) :
    (∫ x in (Ω : Set (WithLp 2 (ℝ × E))), w x * ⟪W1p.gradient u₁ x, W1p.gradient v x⟫_ℝ) -
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))), w x * ⟪W1p.gradient u₂ x, W1p.gradient v x⟫_ℝ) =
    ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      w x * ⟪W1p.gradient (u₁ - u₂) x, W1p.gradient v x⟫_ℝ := by
  rw [← integral_sub (integrable_weighted_inner_gradient_sens w hw_meas hw_bdd u₁ v)
    (integrable_weighted_inner_gradient_sens w hw_meas hw_bdd u₂ v), map_sub]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₂)] with x hx
  rw [hx, Pi.sub_apply, inner_sub_left, mul_sub]

end SensitivityHelpers

section SensitivityAndMonotonicity

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type v} [Fintype ι] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} [Nonempty ι]

/-- **Calderón--Geselowitz Sensitivity Identity**: for two admissible conductivities `\sigma` and
`\sigma_0` sharing electrodes and contact impedances, `\Lambda_\sigma(I_1, I_2) -
\Lambda_{\sigma_0}(I_1, I_2)` equals the negative interior integral of `(\sigma - \sigma_0)`
against `\langle\nabla u_\sigma(I_1), \nabla u_{\sigma_0}(I_2)\rangle`. -/
theorem impedancePairing_sub_eq_neg_integral
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ σ₀ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ₀ x)
    (I₁ I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ -
        impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁ I₂ =
      -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (σ x - σ₀ x) *
          ⟪W1p.gradient (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₁).fst x,
            W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₂).fst x⟫_ℝ := by
  let s₁ := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₁
  let s₂ := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₂
  have hw₁ : cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd s₁ s₂ =
      impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁ I₂ :=
    ((isWeakCemSolution_iff hΩ hb elec z σ hσ_meas hσ_bdd I₁ s₁).mp
      (isWeakCemSolution_cemSolution hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb I₁) s₂).trans
      (currentFunctional_apply Ω I₁ s₂)
  have hw₂ : cemBilinForm hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd s₁ s₂ =
      impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ :=
    (cemBilinForm_symm hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd s₁ s₂).trans <|
      ((isWeakCemSolution_iff hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₂ s₂).mp
        (isWeakCemSolution_cemSolution hconn hΩ hb helec hz hσmin hσ₀_meas hσ₀_bdd hσ₀_lb I₂)
        s₁).trans <|
      (currentFunctional_apply Ω I₂ s₁).trans <|
      impedancePairing_symm hΩ hb elec z σ hσ_meas hσ_bdd
        (isCoercive_cemBilinForm hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb) I₂ I₁
  calc
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ -
        impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁ I₂
        = cemBilinForm hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd s₁ s₂ -
            cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd s₁ s₂ := by rw [hw₁, hw₂]
    _ = -(cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd s₁ s₂ -
            cemBilinForm hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd s₁ s₂) := (neg_sub _ _).symm
    _ = -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
          (σ x - σ₀ x) * ⟪W1p.gradient s₁.fst x, W1p.gradient s₂.fst x⟫_ℝ :=
        congrArg Neg.neg
          (cemBilinForm_sub_apply hΩ hb elec z hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd s₁ s₂)

/-- **Variational resolvent difference identity**: `cemBilinForm` at conductivity `\sigma` applied
to `\mathrm{sol}_\sigma(I) - \mathrm{sol}_{\sigma_0}(I)` equals the negative interior pairing of
`(\sigma - \sigma_0) \nabla u_{\sigma_0}(I)`. -/
theorem cemBilinForm_cemSolution_sub_eq
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ σ₀ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ₀ x)
    (Ipat : EuclideanSpace ℝ ι) (q : CemSpace Ω ι) :
    cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd
        (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat -
          cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat) q =
      -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (σ x - σ₀ x) *
          ⟪W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat).fst x,
            W1p.gradient q.fst x⟫_ℝ := by
  let s := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat
  let s₀ := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat
  have hw := (isWeakCemSolution_iff hΩ hb elec z σ hσ_meas hσ_bdd Ipat s).mp
    (isWeakCemSolution_cemSolution hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb Ipat) q
  have hw₀ := (isWeakCemSolution_iff hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat s₀).mp
    (isWeakCemSolution_cemSolution hconn hΩ hb helec hz hσmin hσ₀_meas hσ₀_bdd hσ₀_lb Ipat) q
  rw [map_sub, sub_apply, hw, ← hw₀, ← neg_sub,
    cemBilinForm_sub_apply hΩ hb elec z hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd s₀ q]

/-- **Uniform Lipschitz stability of weak CEM solutions** with respect to `L^\infty(\Omega)`
conductivity perturbations. -/
theorem norm_cemSolution_sub_le
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ σ₀ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ₀ x)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x - σ₀ x| ≤ ε)
    (Ipat : EuclideanSpace ℝ ι) :
    ‖cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat -
        cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat‖ ≤
      (ε / (min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz)) *
        ‖cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat‖ := by
  set s := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat
  set s₀ := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat
  set d : CemSpace Ω ι := s - s₀
  set c := min σmin 1 * cemCoercivityConst hconn hΩ hb helec hz
  have hc : 0 < c :=
    mul_pos (lt_min hσmin zero_lt_one) (cemCoercivityConst_pos hconn hΩ hb helec hz)
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero (E := CemSpace Ω ι)]; positivity
  · have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hcoerc := cemBilinForm_self_ge_mul_norm_sq hconn hΩ hb helec hz hσmin
      hσ_meas hσ_bdd hσ_lb d
    have hres := cemBilinForm_cemSolution_sub_eq hconn hΩ hb helec hz hσmin
      hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb Ipat d
    have hs₀_grad : ‖W1p.gradient s₀.fst‖ ≤ ‖s₀‖ :=
      (W1p.norm_gradient_le s₀.fst).trans (norm_fst_le_cemSpace_sens s₀)
    have hd_grad : ‖W1p.gradient d.fst‖ ≤ ‖d‖ :=
      (W1p.norm_gradient_le d.fst).trans (norm_fst_le_cemSpace_sens d)
    have hub : cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd d d ≤ ε * ‖s₀‖ * ‖d‖ := by
      refine (le_abs_self _).trans ?_
      rw [hres, abs_neg]
      exact (abs_integral_weighted_inner_gradient_le_sens _ hε hdiff s₀.fst d.fst).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hs₀_grad hε) hd_grad
          (norm_nonneg _) (mul_nonneg hε (norm_nonneg _)))
    have hcd : c * ‖d‖ ≤ ε * ‖s₀‖ := le_of_mul_le_mul_right (hcoerc.trans hub) hnd
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith

private lemma neg_add_eq_neg_sub_real (a b : ℝ) : -a + b = -(a - b) := by ring

/-- **Exact Quadratic Linearization Remainder Identity** for `impedancePairing`. -/
theorem impedancePairing_linearization_remainder
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ σ₀ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ₀ x)
    (I₁ I₂ : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd I₁ I₂ -
        impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁ I₂ +
        (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
          (σ x - σ₀ x) *
            ⟪W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁).fst x,
              W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₂).fst x⟫_ℝ) =
      cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd
        (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₁ -
          cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁)
        (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₂ -
          cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₂) := by
  let s₁ := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₁
  let s₀₁ := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁
  let s₂ := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd I₂
  let s₀₂ := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₂
  have hw_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
      |σ x - σ₀ x| ≤ M :=
    hσ_bdd.elim fun M hM ↦ hσ₀_bdd.elim fun M₀ hM₀ ↦
      ⟨M + M₀, hM.mp (hM₀.mono fun x hx₀ hx ↦ (abs_sub _ _).trans (add_le_add hx hx₀))⟩
  rw [impedancePairing_sub_eq_neg_integral hconn hΩ hb helec hz hσmin
      hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb I₁ I₂,
    neg_add_eq_neg_sub_real,
    integral_weighted_inner_gradient_sub_left (fun x ↦ σ x - σ₀ x) (hσ_meas.sub hσ₀_meas) hw_bdd
      s₁.fst s₀₁.fst s₀₂.fst,
    cemBilinForm_symm hΩ hb elec z σ hσ_meas hσ_bdd (s₁ - s₀₁) (s₂ - s₀₂),
    cemBilinForm_cemSolution_sub_eq hconn hΩ hb helec hz hσmin
      hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb I₂ (s₁ - s₀₁)]
  exact congrArg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_comm]; rfl))

/-- **Directional Derivative of the CEM Impedance Pairing**: along any bounded measurable
perturbation `\eta`, `t \mapsto \Lambda_{\sigma_0 + t\eta}(I_1, I_2)` is differentiable at `t = 0`
with derivative
`-\int_\Omega \eta \langle\nabla u_{\sigma_0}(I_1), \nabla u_{\sigma_0}(I_2)\rangle`. -/
theorem hasDerivAt_impedancePairing_perturbation
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ₀ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ₀ x)
    {η : WithLp 2 (ℝ × E) → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hη_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |η x| ≤ M)
    (I₁ I₂ : EuclideanSpace ℝ ι) :
    HasDerivAt
      (fun t : ℝ ↦ impedancePairing hΩ hb elec z (fun x ↦ σ₀ x + t * η x)
        (hσ₀_meas.add (hη_meas.const_mul t))
        (hσ₀_bdd.elim fun M₀ hM₀ ↦ hη_bdd.elim fun Mη hMη ↦
          ⟨M₀ + |t| * Mη, hM₀.mp (hMη.mono fun x hxη hx₀ ↦
            (abs_add_le _ _).trans (add_le_add hx₀
              ((abs_mul t (η x)).le.trans
                (mul_le_mul_of_nonneg_left hxη (abs_nonneg t)))))⟩) I₁ I₂)
      (-∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        η x *
          ⟪W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁).fst x,
            W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₂).fst x⟫_ℝ)
      0 := by
  set μ := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
  let s₀₁ := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁
  let s₀₂ := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₂
  let hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun x ↦ σ₀ x + t * η x) μ :=
    fun t ↦ hσ₀_meas.add (hη_meas.const_mul t)
  let hbdd : ∀ t : ℝ, ∃ M : ℝ, ∀ᵐ x ∂μ, |σ₀ x + t * η x| ≤ M :=
    fun t ↦ hσ₀_bdd.elim fun M₀ hM₀ ↦ hη_bdd.elim fun Mη hMη ↦
      ⟨M₀ + |t| * Mη, hM₀.mp (hMη.mono fun x hxη hx₀ ↦
        (abs_add_le _ _).trans (add_le_add hx₀
          ((abs_mul t (η x)).le.trans (mul_le_mul_of_nonneg_left hxη (abs_nonneg t)))))⟩
  set f : ℝ → ℝ := fun t ↦ impedancePairing hΩ hb elec z _ (hmeas t) (hbdd t) I₁ I₂
  set f' : ℝ := -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      η x * ⟪W1p.gradient s₀₁.fst x, W1p.gradient s₀₂.fst x⟫_ℝ
  have hf0 : f 0 = impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd I₁ I₂ := by
    dsimp only [f]
    have hfn : (fun x ↦ σ₀ x + (0 : ℝ) * η x) = σ₀ := funext fun x ↦ by simp
    rw [impedancePairing_def, impedancePairing_def, electrodePotential_def,
      electrodePotential_def, cemSolution_congr_ae hΩ hb elec z (hmeas 0) (hbdd 0)
        hσ₀_meas hσ₀_bdd (Filter.Eventually.of_forall (congrFun hfn)) I₂]
  obtain ⟨Mη, hMη⟩ := hη_bdd
  set M' : ℝ := |Mη| + 1
  have hM'_pos : 0 < M' := by positivity
  have hη_M' : ∀ᵐ x ∂μ, |η x| ≤ M' :=
    hMη.mono fun x hx ↦ hx.trans ((le_abs_self Mη).trans (by linarith))
  set δ : ℝ := σmin / (2 * M')
  have hδ : 0 < δ := div_pos hσmin (by positivity)
  set c_half : ℝ := min (σmin / 2) 1 * cemCoercivityConst hconn hΩ hb helec hz
  have hc_half : 0 < c_half :=
    mul_pos (lt_min (half_pos hσmin) zero_lt_one) (cemCoercivityConst_pos hconn hΩ hb helec hz)
  set K : ℝ := (M' ^ 2 / c_half) * ‖s₀₁‖ * ‖s₀₂‖
  have hK_nn : 0 ≤ K := by positivity
  have hrem_le : ∀ {t : ℝ}, |t| < δ → |f t - f 0 - t • f'| ≤ K * |t| ^ 2 := by
    intro t ht
    have hdiff_t : ∀ᵐ x ∂μ, |(σ₀ x + t * η x) - σ₀ x| ≤ |t| * M' := by
      filter_upwards [hη_M'] with x hx
      rw [add_sub_cancel_left, abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg t)
    have hlb_t : ∀ᵐ x ∂μ, σmin / 2 ≤ σ₀ x + t * η x := by
      have htM' : |t| * M' < σmin / 2 :=
        (mul_lt_mul_of_pos_right ht hM'_pos).trans_eq (by dsimp only [δ]; field_simp [hM'_pos.ne'])
      filter_upwards [hσ₀_lb, hη_M'] with x hx₀ hxη
      have htabs : |t * η x| ≤ |t| * M' := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxη (abs_nonneg t)
      linarith [neg_abs_le (t * η x)]
    have hlb₀ : ∀ᵐ x ∂μ, σmin / 2 ≤ σ₀ x := hσ₀_lb.mono fun _ hx ↦ by linarith
    let s₁t := cemSolution hΩ hb elec z (fun x ↦ σ₀ x + t * η x) (hmeas t) (hbdd t) I₁
    have hsub_eq := impedancePairing_sub_eq_neg_integral hconn hΩ hb helec hz (half_pos hσmin)
      (hmeas t) (hbdd t) hlb_t hσ₀_meas hσ₀_bdd hlb₀ I₁ I₂
    have htf' : -(t • f') = ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        ((σ₀ x + t * η x) - σ₀ x) * ⟪W1p.gradient s₀₁.fst x, W1p.gradient s₀₂.fst x⟫_ℝ := by
      dsimp only [f']
      rw [smul_eq_mul, mul_neg, neg_neg, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hrem_id : f t - f 0 - t • f' =
        -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
          ((σ₀ x + t * η x) - σ₀ x) *
            ⟪W1p.gradient (s₁t - s₀₁).fst x, W1p.gradient s₀₂.fst x⟫_ℝ := by
      rw [hf0, sub_eq_add_neg _ (t • f'), hsub_eq, htf', neg_add_eq_neg_sub_real,
        integral_weighted_inner_gradient_sub_left (fun x ↦ (σ₀ x + t * η x) - σ₀ x)
          ((hmeas t).sub hσ₀_meas) ⟨|t| * M', hdiff_t⟩ s₁t.fst s₀₁.fst s₀₂.fst]
      rfl
    have hnorm_d : ‖s₁t - s₀₁‖ ≤ ((|t| * M') / c_half) * ‖s₀₁‖ :=
      norm_cemSolution_sub_le hconn hΩ hb helec hz (half_pos hσmin)
        (hmeas t) (hbdd t) hlb_t hσ₀_meas hσ₀_bdd hlb₀ (by positivity) hdiff_t I₁
    have hd_grad : ‖W1p.gradient (s₁t - s₀₁).fst‖ ≤ ((|t| * M') / c_half) * ‖s₀₁‖ :=
      ((W1p.norm_gradient_le _).trans (norm_fst_le_cemSpace_sens _)).trans hnorm_d
    have hs₀₂_grad : ‖W1p.gradient s₀₂.fst‖ ≤ ‖s₀₂‖ :=
      (W1p.norm_gradient_le _).trans (norm_fst_le_cemSpace_sens _)
    rw [hrem_id, abs_neg]
    refine (abs_integral_weighted_inner_gradient_le_sens _ (by positivity) hdiff_t
      (s₁t - s₀₁).fst s₀₂.fst).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hd_grad (by positivity)) hs₀₂_grad
      (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [K]; ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set r : ℝ := min δ (ε / (K + 1))
  have hr : 0 < r := lt_min hδ (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
  rw [zero_add, Real.norm_eq_abs, Real.norm_eq_abs]
  have htδ : |t| < δ := ht.trans_le (min_le_left _ _)
  have htK : K * |t| ≤ ε := by
    have htr : |t| ≤ ε / (K + 1) := ht.le.trans (min_le_right _ _)
    calc
      K * |t| ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left htr hK_nn
      _ ≤ (K + 1) * (ε / (K + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  calc
    |f t - f 0 - t • f'| ≤ K * |t| ^ 2 := hrem_le htδ
    _ = (K * |t|) * |t| := by ring
    _ ≤ ε * |t| := mul_le_mul_of_nonneg_right htK (abs_nonneg t)

/-- **Harrach--Seo Lower Monotonicity Bound**: `-\int_\Omega (\sigma - \sigma_0) \|\nabla u_0\|^2`
lower-bounds `\Lambda_\sigma(I, I) - \Lambda_{\sigma_0}(I, I)`. -/
theorem neg_integral_le_impedancePairing_diff
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ σ₀ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ₀ x)
    (Ipat : EuclideanSpace ℝ ι) :
    -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (σ x - σ₀ x) *
          ‖W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat).fst x‖ ^ 2 ≤
      impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd Ipat Ipat -
        impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat Ipat := by
  have hrem := impedancePairing_linearization_remainder hconn hΩ hb helec hz hσmin
    hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb Ipat Ipat
  have hnn := cemBilinForm_self_nonneg hΩ hb elec z σ hσ_meas hσ_bdd hz
    (hσ_lb.mono fun _ hx ↦ hσmin.le.trans hx)
    (cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat -
      cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat)
  have hint_eq : (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      (σ x - σ₀ x) *
        ⟪W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat).fst x,
          W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat).fst x⟫_ℝ) =
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (σ x - σ₀ x) *
          ‖W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat).fst x‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq])
  linarith

private lemma harrach_seo_pointwise_le {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {s s₀ : ℝ} (hs : 0 < s) (a b : V) :
    (s₀ / s) * (s - s₀) * ‖b‖ ^ 2 ≤ s₀ * ‖a - b‖ ^ 2 + (s - s₀) * ⟪a, a⟫_ℝ := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hsq_nn : 0 ≤ s * ‖a - (s₀ / s) • b‖ ^ 2 := mul_nonneg hs.le (sq_nonneg _)
  have hid : (s₀ * ‖a - b‖ ^ 2 + (s - s₀) * ⟪a, a⟫_ℝ) - (s₀ / s) * (s - s₀) * ‖b‖ ^ 2 =
      s * ‖a - (s₀ / s) • b‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_self_eq_norm_sq, inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hs_ne]
    ring
  linarith

private lemma harrach_seo_quad_real {q a b c d x : ℝ} (hq : q = (a - c) - (b - d)) (hbc : b = c)
    (hc : c = x) : q = a - 2 * x + d := by linarith

private lemma harrach_seo_diff_real {u v x y z q : ℝ} (hu : u = x) (hv : v = z)
    (hq : q = y - 2 * x + z) : u - v = -q - (x - y) := by linarith

/-- **Harrach--Seo Upper Monotonicity Bound**: `\Lambda_\sigma(I, I) - \Lambda_{\sigma_0}(I, I)`
is bounded above by `-\int_\Omega (\sigma_0 / \sigma)(\sigma - \sigma_0) \|\nabla u_0\|^2`. -/
theorem impedancePairing_diff_le_neg_integral
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ σ₀ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ₀ x)
    (Ipat : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd Ipat Ipat -
        impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat Ipat ≤
      -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (σ₀ x / σ x) * (σ x - σ₀ x) *
          ‖W1p.gradient (cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat).fst x‖ ^ 2 := by
  let μ := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
  let B := cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd
  let B₀ := cemBilinForm hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd
  let s := cemSolution hΩ hb elec z σ hσ_meas hσ_bdd Ipat
  let s₀ := cemSolution hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat
  have hB := isCoercive_cemBilinForm hconn hΩ hb helec hz hσmin hσ_meas hσ_bdd hσ_lb
  have hB₀ := isCoercive_cemBilinForm hconn hΩ hb helec hz hσmin hσ₀_meas hσ₀_bdd hσ₀_lb
  have hcross : B₀ s₀ s = B s s :=
    ((isWeakCemSolution_iff hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat s₀).mp
      (isWeakCemSolution_cemSolution hconn hΩ hb helec hz hσmin hσ₀_meas hσ₀_bdd hσ₀_lb Ipat)
      s).trans <|
    (currentFunctional_apply Ω Ipat s).trans <|
    impedancePairing_eq_cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd hB Ipat Ipat
  have hquad : B₀ (s - s₀) (s - s₀) = B₀ s s - 2 * B s s + B₀ s₀ s₀ :=
    harrach_seo_quad_real (by simp only [map_sub, sub_apply]; rfl)
      (cemBilinForm_symm hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd s s₀) hcross
  have hdiff_id : impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd Ipat Ipat -
      impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat Ipat =
      -B₀ (s - s₀) (s - s₀) - (B s s - B₀ s s) :=
    harrach_seo_diff_real
      (impedancePairing_eq_cemBilinForm hΩ hb elec z σ hσ_meas hσ_bdd hB Ipat Ipat)
      (impedancePairing_eq_cemBilinForm hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd hB₀ Ipat Ipat) hquad
  have hbdy_nn : 0 ≤ ∑ i : ι, (z i)⁻¹ * ‖electrodeGapL hΩ hb elec i (s - s₀)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hz i).le) (sq_nonneg _)
  have hB₀_ge : (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
      σ₀ x * ‖W1p.gradient (s - s₀).fst x‖ ^ 2) ≤ B₀ (s - s₀) (s - s₀) := by
    rw [cemBilinForm_self_eq hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd (s - s₀)]
    exact le_add_of_nonneg_right hbdy_nn
  have hB_sub : B s s - B₀ s s =
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (σ x - σ₀ x) * ⟪W1p.gradient s.fst x, W1p.gradient s.fst x⟫_ℝ :=
    cemBilinForm_sub_apply hΩ hb elec z hσ_meas hσ_bdd hσ₀_meas hσ₀_bdd s s
  have hint_d : Integrable (fun x ↦ σ₀ x * ‖W1p.gradient (s - s₀).fst x‖ ^ 2) μ :=
    (integrable_weighted_inner_gradient_sens σ₀ hσ₀_meas hσ₀_bdd (s - s₀).fst (s - s₀).fst).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])
  have hint_s : Integrable
      (fun x ↦ (σ x - σ₀ x) * ⟪W1p.gradient s.fst x, W1p.gradient s.fst x⟫_ℝ) μ :=
    integrable_weighted_inner_gradient_sens _ (hσ_meas.sub hσ₀_meas)
      (hσ_bdd.elim fun M hM ↦ hσ₀_bdd.elim fun M₀ hM₀ ↦
        ⟨M + M₀, hM.mp (hM₀.mono fun _ hx₀ hx ↦ (abs_sub _ _).trans (add_le_add hx hx₀))⟩)
      s.fst s.fst
  have hrat_meas : AEStronglyMeasurable (fun x ↦ (σ₀ x / σ x) * (σ x - σ₀ x)) μ :=
    ((hσ₀_meas.aemeasurable.div hσ_meas.aemeasurable).aestronglyMeasurable).mul
      (hσ_meas.sub hσ₀_meas)
  have hrat_bdd : ∃ M : ℝ, ∀ᵐ x ∂μ, |(σ₀ x / σ x) * (σ x - σ₀ x)| ≤ M := by
    obtain ⟨M, hM⟩ := hσ_bdd
    obtain ⟨M₀, hM₀⟩ := hσ₀_bdd
    refine ⟨(max M₀ 0 / σmin) * (max M 0 + max M₀ 0), ?_⟩
    filter_upwards [hM, hM₀, hσ_lb] with x hx hx₀ hlb
    have hσx_pos : 0 < σ x := hσmin.trans_le hlb
    rw [abs_mul, abs_div, abs_of_pos hσx_pos]
    have h1 : |σ₀ x| / σ x ≤ max M₀ 0 / σmin :=
      (div_le_div_of_nonneg_left (abs_nonneg _) hσmin hlb).trans
        (div_le_div_of_nonneg_right (hx₀.trans (le_max_left _ _)) hσmin.le)
    have h2 : |σ x - σ₀ x| ≤ max M 0 + max M₀ 0 :=
      (abs_sub _ _).trans (add_le_add (hx.trans (le_max_left _ _)) (hx₀.trans (le_max_left _ _)))
    exact mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (le_max_right _ _) hσmin.le)
  have hint_lhs : Integrable
      (fun x ↦ (σ₀ x / σ x) * (σ x - σ₀ x) * ‖W1p.gradient s₀.fst x‖ ^ 2) μ :=
    (integrable_weighted_inner_gradient_sens _ hrat_meas hrat_bdd s₀.fst s₀.fst).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [real_inner_self_eq_norm_sq])
  have hpw : ∀ᵐ x ∂μ,
      (σ₀ x / σ x) * (σ x - σ₀ x) * ‖W1p.gradient s₀.fst x‖ ^ 2 ≤
        σ₀ x * ‖W1p.gradient (s - s₀).fst x‖ ^ 2 +
          (σ x - σ₀ x) * ⟪W1p.gradient s.fst x, W1p.gradient s.fst x⟫_ℝ := by
    have hgrad_sub : W1p.gradient (s - s₀).fst = W1p.gradient s.fst - W1p.gradient s₀.fst :=
      map_sub W1p.gradient s.fst s₀.fst
    filter_upwards [hσ_lb, hgrad_sub ▸ Lp.coeFn_sub (W1p.gradient s.fst) (W1p.gradient s₀.fst)]
      with x hlb hgx
    rw [hgx, Pi.sub_apply]
    exact harrach_seo_pointwise_le (hσmin.trans_le hlb) _ _
  calc
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd Ipat Ipat -
        impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat Ipat
        = -B₀ (s - s₀) (s - s₀) - (B s s - B₀ s s) := hdiff_id
    _ ≤ -(∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ₀ x * ‖W1p.gradient (s - s₀).fst x‖ ^ 2) -
          (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
            (σ x - σ₀ x) * ⟪W1p.gradient s.fst x, W1p.gradient s.fst x⟫_ℝ) :=
        sub_le_sub (neg_le_neg hB₀_ge) hB_sub.ge
    _ = -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
          (σ₀ x * ‖W1p.gradient (s - s₀).fst x‖ ^ 2 +
            (σ x - σ₀ x) * ⟪W1p.gradient s.fst x, W1p.gradient s.fst x⟫_ℝ) := by
        rw [integral_add hint_d hint_s, neg_add_rev, sub_eq_add_neg, add_comm]
    _ ≤ -∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
          (σ₀ x / σ x) * (σ x - σ₀ x) * ‖W1p.gradient s₀.fst x‖ ^ 2 :=
        neg_le_neg (integral_mono_ae hint_lhs (hint_d.add hint_s) hpw)

/-- **Harrach--Seo Monotonicity Corollary**: if `\sigma_0 \le \sigma` almost everywhere on `\Omega`,
then `\Lambda_\sigma(I, I) - \Lambda_{\sigma_0}(I, I) \le 0` (higher interior conductivity lowers
boundary power dissipation at fixed injected currents). -/
theorem impedancePairing_diff_nonpos_of_le
    (hconn : IsConnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {elec : ι → Set (WithLp 2 (ℝ × E))} (helec : ∀ i : ι, 0 < frontierMeasure Ω (elec i))
    {z : ι → ℝ} (hz : ∀ i : ι, 0 < z i)
    {σ σ₀ : WithLp 2 (ℝ × E) → ℝ} {σmin : ℝ} (hσmin : 0 < σmin)
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ x| ≤ M)
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ x)
    (hσ₀_meas : AEStronglyMeasurable σ₀ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ₀_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |σ₀ x| ≤ M)
    (hσ₀_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σmin ≤ σ₀ x)
    (h_le : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σ₀ x ≤ σ x)
    (Ipat : EuclideanSpace ℝ ι) :
    impedancePairing hΩ hb elec z σ hσ_meas hσ_bdd Ipat Ipat -
      impedancePairing hΩ hb elec z σ₀ hσ₀_meas hσ₀_bdd Ipat Ipat ≤ 0 := by
  refine (impedancePairing_diff_le_neg_integral hconn hΩ hb helec hz hσmin
    hσ_meas hσ_bdd hσ_lb hσ₀_meas hσ₀_bdd hσ₀_lb Ipat).trans (neg_nonpos.mpr ?_)
  refine integral_nonneg_of_ae ?_
  filter_upwards [hσ_lb, hσ₀_lb, h_le] with x hx hx₀ hxle
  exact mul_nonneg
    (mul_nonneg (div_nonneg (hσmin.le.trans hx₀) (hσmin.le.trans hx)) (sub_nonneg.mpr hxle))
    (sq_nonneg _)

end SensitivityAndMonotonicity

end CompleteElectrode
