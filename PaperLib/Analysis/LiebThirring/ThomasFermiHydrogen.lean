/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LiebThirring.ThomasFermi

import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Spin-$1/2$ Thomas--Fermi Hydrogen Theory and the Schwinger Constant

This module develops the spin-$1/2$ Thomas--Fermi functional $\mathcal{E}_Z^{\mathrm{TF}}(\rho)$,
the hydrogen ground state energy $e_{\mathrm{TF}}$, the Dirac exchange constant
$c_{\mathrm{D}} = \frac{3}{4}(3/\pi)^{1/3}$, the $\varepsilon$-perturbed
Thomas--Fermi--Dirac--Schwinger functional, and the variational Schwinger constant
$c_{\mathrm{S}}$ governing the $Z^{5/3}$ exchange--semiclassical atomic energy correction.

## Main declarations

* `LiebThirring.thomasFermiKineticConst`, `LiebThirring.thomasFermiKineticConst_pos`,
  `LiebThirring.thomasFermiKineticConst_eq_thomasFermiConst`: spin-$1/2$ kinetic constant and
  bridge to `LiebThirring.thomasFermiConst 3`.
* `LiebThirring.IsThomasFermiDensity`, `LiebThirring.IsThomasFermiDensity.integrable_div_norm`,
  `LiebThirring.IsThomasFermiDensity.integrable_rpow_four_thirds`: admissible densities and
  Coulomb/$L^{4/3}$ integrability.
* `LiebThirring.thomasFermiEnergy`, `LiebThirring.thomasFermiHydrogenEnergy`,
  `LiebThirring.bddBelow_thomasFermiHydrogenEnergy`, `LiebThirring.thomasFermiHydrogenEnergy_neg`:
  Thomas--Fermi functional and boundedness below and strict negativity of $e_{\mathrm{TF}}$.
* `LiebThirring.diracExchangeConst`, `LiebThirring.thomasFermiDiracSchwingerFunctional`,
  `LiebThirring.thomasFermiDiracSchwingerInf`, `LiebThirring.bddBelow_thomasFermiDiracSchwingerSet`,
  `LiebThirring.schwingerConst`, `LiebThirring.tendsto_thomasFermiDiracSchwinger_quotient`,
  `LiebThirring.le_schwingerConst_of_isThomasFermiMinimizer`, `LiebThirring.schwingerConst_pos`:
  Dirac exchange constant, perturbed variational problem, and properties of $c_{\mathrm{S}}$.

## References

* Heinz Siedentop, *On Csanyi's and Arias' Functional for Ground States Energy of Multi-Particle
  Fermion Systems: Asymptotics*, arXiv:2603.15301 (2026) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace LiebThirring

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Spin-$1/2$ Thomas--Fermi Kinetic Constant and Admissible Densities -/

/-- The spin-$1/2$ Thomas--Fermi kinetic constant $c_{\mathrm{TF}} = \frac{3}{10}(3\pi^2)^{2/3}$. -/
def thomasFermiKineticConst : ℝ := (3 / 10 : ℝ) * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `LiebThirring.thomasFermiKineticConst`. -/
theorem thomasFermiKineticConst_def :
    thomasFermiKineticConst = (3 / 10 : ℝ) * (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ) := by
  rw [thomasFermiKineticConst]

/-- `thomasFermiKineticConst` is strictly positive. -/
theorem thomasFermiKineticConst_pos : 0 < thomasFermiKineticConst := by
  rw [thomasFermiKineticConst_def]; positivity

/-- Bridge between `thomasFermiKineticConst` and `thomasFermiConst 3`. -/
theorem thomasFermiKineticConst_eq_thomasFermiConst :
    thomasFermiKineticConst = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * thomasFermiConst 3 := by
  rw [thomasFermiKineticConst_def, thomasFermiConst_def]
  have hG : Real.Gamma (1 + ((3 : ℕ) : ℝ) / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (1 : ℝ) + ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have lhs_eq : (3 * Real.pi ^ 2) ^ (2 / 3 : ℝ) =
      (3 : ℝ) ^ (2 / 3 : ℝ) * Real.pi ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg Real.pi), ← Real.rpow_natCast Real.pi 2,
      ← Real.rpow_mul hpi.le, show ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = (4 / 3 : ℝ) by norm_num]
  have rhs_eq : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ (2 / ((3 : ℕ) : ℝ)) =
      (3 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹ * Real.pi ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (2 : ℝ) / ((3 : ℕ) : ℝ) = (2 / 3 : ℝ) by norm_num,
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hpi.le,
      show (1 / 2 : ℝ) * (2 / 3 : ℝ) = (1 / 3 : ℝ) by norm_num,
      show (3 / 4 : ℝ) = (3 : ℝ) * ((2 : ℝ) ^ (2 : ℝ))⁻¹ by norm_num,
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (2 / 3 : ℝ) = (4 / 3 : ℝ) by norm_num]
  rw [hG, lhs_eq, rhs_eq]
  have hpi43 : Real.pi * Real.pi ^ (1 / 3 : ℝ) = Real.pi ^ (4 / 3 : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one Real.pi]
    rw [← Real.rpow_add hpi]; norm_num
  have h2pow : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 4 * ((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹ = 1 := by
    have h4 : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * 4 = (2 : ℝ) ^ (4 / 3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [h4, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne']
  calc (3 / 10 : ℝ) * ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.pi ^ (4 / 3 : ℝ))
      = (3 / 10 : ℝ) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * 4 * ((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹) *
          (3 : ℝ) ^ (2 / 3 : ℝ) * (Real.pi * Real.pi ^ (1 / 3 : ℝ)) := by rw [h2pow, hpi43]; ring
    _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ)) *
          (4 * Real.pi * (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 2)) *
            ((3 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹ * Real.pi ^ (1 / 3 : ℝ))) := by
        norm_num; ring

/-- Admissible single-particle density $\rho : \mathbb{R}^3 \to \mathbb{R}$ at parameter `N`:
$\rho \ge 0$, $\rho \in L^1 \cap L^{5/3}$, and $\int_{\mathbb{R}^3} \rho \le N$. -/
def IsThomasFermiDensity (N : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ volume ∧
    Integrable (fun x ↦ ρ x ^ (5 / 3 : ℝ)) volume ∧ (∫ x, ρ x) ≤ N

/-- Definitional unfolding of `LiebThirring.IsThomasFermiDensity`. -/
theorem isThomasFermiDensity_def (N : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsThomasFermiDensity N ρ ↔ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ volume ∧
      Integrable (fun x ↦ ρ x ^ (5 / 3 : ℝ)) volume ∧ (∫ x, ρ x) ≤ N := by
  rw [IsThomasFermiDensity]

/-- Characterization of `LiebThirring.IsThomasFermiDensity`. -/
@[simp, grind =]
theorem isThomasFermiDensity_iff (N : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsThomasFermiDensity N ρ ↔ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ volume ∧
      Integrable (fun x ↦ ρ x ^ (5 / 3 : ℝ)) volume ∧ (∫ x, ρ x) ≤ N := by
  rw [IsThomasFermiDensity]

/-- The zero density is admissible whenever `0 ≤ N`. -/
theorem isThomasFermiDensity_zero {N : ℝ} (hN : 0 ≤ N) : IsThomasFermiDensity N 0 := by
  rw [isThomasFermiDensity_iff]
  refine ⟨fun _ ↦ le_rfl, integrable_zero _ _ _, ?_, by simp [hN]⟩
  simp only [Pi.zero_apply, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]
  exact integrable_zero _ _ _

private lemma div_le_young_five_thirds {t r s : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 < s) :
    t / r ≤ (3 / 5 : ℝ) * s ^ (5 / 3 : ℝ) * t ^ (5 / 3 : ℝ) +
      (2 / 5 : ℝ) * s ^ (-(5 / 2 : ℝ)) * r ^ (-(5 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [div_zero]
    have h1 := Real.rpow_nonneg ht (5 / 3 : ℝ)
    have h2 := Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) (-(5 / 2 : ℝ))
    positivity
  · have ha : 0 ≤ s * t := mul_nonneg hs.le ht
    have hb : 0 ≤ s⁻¹ * r⁻¹ := mul_nonneg (inv_nonneg.mpr hs.le) (inv_nonneg.mpr hr_pos.le)
    have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := (3 / 5 : ℝ)) (w₂ := (2 / 5 : ℝ))
      (p₁ := (s * t) ^ (5 / 3 : ℝ)) (p₂ := (s⁻¹ * r⁻¹) ^ (5 / 2 : ℝ))
      (by norm_num) (by norm_num) (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) (by norm_num)
    rw [← Real.rpow_mul ha, ← Real.rpow_mul hb, show (5 / 3 : ℝ) * (3 / 5 : ℝ) = 1 by norm_num,
      show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
      show (s * t) * (s⁻¹ * r⁻¹) = t / r by field_simp [hs.ne'], Real.mul_rpow hs.le ht,
      Real.mul_rpow (inv_nonneg.mpr hs.le) (inv_nonneg.mpr hr_pos.le),
      Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, Real.inv_rpow hr_pos.le,
      ← Real.rpow_neg hr_pos.le, ← mul_assoc, ← mul_assoc] at hw
    exact hw

/-- Every admissible Thomas--Fermi density has integrable Coulomb density `x ↦ ρ x / ‖x‖`. -/
theorem IsThomasFermiDensity.integrable_div_norm {N : ℝ} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : IsThomasFermiDensity N ρ) : Integrable (fun x ↦ ρ x / ‖x‖) volume := by
  rcases (isThomasFermiDensity_iff N ρ).mp hρ with ⟨hρ_nn, hρ_int, hρ53_int, -⟩
  let B : Set R3 := Metric.ball 0 1
  have hmeas : AEStronglyMeasurable (fun x : R3 ↦ ρ x / ‖x‖) volume := by
    simp only [div_eq_mul_inv]
    exact hρ_int.aestronglyMeasurable.mul continuous_norm.measurable.inv.aestronglyMeasurable
  have hB_rpow : IntegrableOn (fun x : R3 ↦ ‖x‖ ^ (-(5 / 2 : ℝ))) B volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
  have h_on_B : IntegrableOn (fun x ↦ ρ x / ‖x‖) B volume := by
    refine ((hρ53_int.integrableOn.const_mul ((3 / 5 : ℝ) * (1 : ℝ) ^ (5 / 3 : ℝ))).add
      (hB_rpow.const_mul ((2 / 5 : ℝ) * (1 : ℝ) ^ (-(5 / 2 : ℝ))))).mono' hmeas.restrict ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (div_nonneg (hρ_nn x) (norm_nonneg x))]
    exact div_le_young_five_thirds (hρ_nn x) (norm_nonneg x) zero_lt_one
  have h_on_Bc : IntegrableOn (fun x ↦ ρ x / ‖x‖) Bᶜ volume := by
    refine hρ_int.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
    rw [Real.norm_of_nonneg (div_nonneg (hρ_nn x) (norm_nonneg x))]; exact div_le_self (hρ_nn x) hx
  rw [← integrableOn_univ, ← Set.union_compl_self B]; exact h_on_B.union h_on_Bc

private lemma rpow_four_thirds_le_weighted {t η : ℝ} (ht : 0 ≤ t) (hη : 0 < η) :
    t ^ (4 / 3 : ℝ) ≤ (1 / (4 * η)) * t + η * t ^ (5 / 3 : ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]
  · have hu2 : (t ^ (1 / 2 : ℝ)) ^ 2 = t := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; norm_num
    have hv2 : (t ^ (5 / 6 : ℝ)) ^ 2 = t ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_pos.le]; norm_num
    have huv : t ^ (1 / 2 : ℝ) * t ^ (5 / 6 : ℝ) = t ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have hsq : 4 * η * t ^ (4 / 3 : ℝ) ≤ t + 4 * η ^ 2 * t ^ (5 / 3 : ℝ) := by
      nlinarith [sq_nonneg (t ^ (1 / 2 : ℝ) - 2 * η * t ^ (5 / 6 : ℝ)), hu2, hv2, huv]
    refine ((le_div_iff₀ (by positivity)).mpr (by linarith :
      t ^ (4 / 3 : ℝ) * (4 * η) ≤ t + 4 * η ^ 2 * t ^ (5 / 3 : ℝ))).trans_eq ?_
    field_simp [hη.ne']

/-- Every admissible Thomas--Fermi density belongs to $L^{4/3}(\mathbb{R}^3)$. -/
theorem IsThomasFermiDensity.integrable_rpow_four_thirds {N : ℝ}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : IsThomasFermiDensity N ρ) :
    Integrable (fun x ↦ ρ x ^ (4 / 3 : ℝ)) volume := by
  rcases (isThomasFermiDensity_iff N ρ).mp hρ with ⟨hρ_nn, hρ_int, hρ53_int, -⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ ρ x ^ (4 / 3 : ℝ)) volume :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
      hρ_int.aestronglyMeasurable
  refine ((hρ_int.const_mul (1 / (4 * (1 / 2 : ℝ)))).add
    (hρ53_int.const_mul (1 / 2 : ℝ))).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρ_nn x) _)]
  exact rpow_four_thirds_le_weighted (hρ_nn x) (by norm_num)

private lemma integral_rpow_four_thirds_le {N : ℝ} {ρ : R3 → ℝ}
    (hρ : IsThomasFermiDensity N ρ) {η : ℝ} (hη : 0 < η) :
    (∫ x, ρ x ^ (4 / 3 : ℝ)) ≤ (1 / (4 * η)) * N + η * ∫ x, ρ x ^ (5 / 3 : ℝ) := by
  have h43_int := hρ.integrable_rpow_four_thirds
  rcases (isThomasFermiDensity_iff N ρ).mp hρ with ⟨hρ_nn, hρ_int, hρ53_int, hρ_mass⟩
  have h1 : (∫ x, ρ x ^ (4 / 3 : ℝ)) ≤ ∫ x, ((1 / (4 * η)) * ρ x + η * ρ x ^ (5 / 3 : ℝ)) :=
    integral_mono h43_int ((hρ_int.const_mul (1 / (4 * η))).add (hρ53_int.const_mul η))
      fun x ↦ rpow_four_thirds_le_weighted (hρ_nn x) hη
  rw [integral_add (hρ_int.const_mul _) (hρ53_int.const_mul _),
    integral_const_mul, integral_const_mul] at h1
  linarith [mul_le_mul_of_nonneg_left hρ_mass (show 0 ≤ 1 / (4 * η) by positivity)]

/-! ### Spin-$1/2$ Thomas--Fermi Functional and Hydrogen Ground State Energy -/

/-- The spin-$1/2$ Thomas--Fermi energy functional $\mathcal{E}_Z^{\mathrm{TF}}(\rho)$. -/
def thomasFermiEnergy (Z : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  thomasFermiKineticConst * (∫ x, ρ x ^ (5 / 3 : ℝ)) -
    Z * (∫ x, ρ x / ‖x‖) + (1 / 2 : ℝ) * ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖

/-- Definitional unfolding of `LiebThirring.thomasFermiEnergy`. -/
theorem thomasFermiEnergy_def (Z : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    thomasFermiEnergy Z ρ = thomasFermiKineticConst * (∫ x, ρ x ^ (5 / 3 : ℝ)) -
      Z * (∫ x, ρ x / ‖x‖) + (1 / 2 : ℝ) * ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖ := by
  rw [thomasFermiEnergy]

/-- The Thomas--Fermi energy of the zero density vanishes for every `Z`. -/
@[simp]
theorem thomasFermiEnergy_zero (Z : ℝ) : thomasFermiEnergy Z 0 = 0 := by
  rw [thomasFermiEnergy_def]; simp [Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)]

/-- The spin-$1/2$ hydrogen Thomas--Fermi ground state energy $e_{\mathrm{TF}}$. -/
def thomasFermiHydrogenEnergy : ℝ :=
  sInf (thomasFermiEnergy 1 '' {ρ | IsThomasFermiDensity 1 ρ})

/-- Definitional unfolding of `LiebThirring.thomasFermiHydrogenEnergy`. -/
theorem thomasFermiHydrogenEnergy_def :
    thomasFermiHydrogenEnergy = sInf (thomasFermiEnergy 1 '' {ρ | IsThomasFermiDensity 1 ρ}) := by
  rw [thomasFermiHydrogenEnergy]

private def coulombBallRemainder (κ : ℝ) : ℝ :=
  (2 / 5 : ℝ) * (((5 / 3 : ℝ) * κ) ^ (3 / 5 : ℝ)) ^ (-(5 / 2 : ℝ)) *
    ∫ x in Metric.ball (0 : R3) 1, ‖x‖ ^ (-(5 / 2 : ℝ))

private lemma integral_div_norm_le_of_pos {N : ℝ} {ρ : R3 → ℝ}
    (hρ : IsThomasFermiDensity N ρ) {κ : ℝ} (hκ : 0 < κ) :
    (∫ x, ρ x / ‖x‖) ≤ κ * (∫ x, ρ x ^ (5 / 3 : ℝ)) + coulombBallRemainder κ + N := by
  let B : Set R3 := Metric.ball 0 1
  let s : ℝ := ((5 / 3 : ℝ) * κ) ^ (3 / 5 : ℝ)
  have hs_pos : 0 < s := by positivity
  have hs_eq : (3 / 5 : ℝ) * s ^ (5 / 3 : ℝ) = κ := by
    dsimp [s]; rw [← Real.rpow_mul (by positivity),
      show (3 / 5 : ℝ) * (5 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]; ring
  have hB_rpow : IntegrableOn (fun x : R3 ↦ ‖x‖ ^ (-(5 / 2 : ℝ))) B volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hdiv_int := hρ.integrable_div_norm
  rcases (isThomasFermiDensity_iff N ρ).mp hρ with ⟨hρ_nn, hρ_int, hρ53_int, hρ_mass⟩
  have hsplit : (∫ x, ρ x / ‖x‖) = (∫ x in B, ρ x / ‖x‖) + ∫ x in Bᶜ, ρ x / ‖x‖ := by
    rw [← integral_add_compl measurableSet_ball hdiv_int]
  have hBc_le : (∫ x in Bᶜ, ρ x / ‖x‖) ≤ N := by
    have h1 : (∫ x in Bᶜ, ρ x / ‖x‖) ≤ ∫ x in Bᶜ, ρ x :=
      setIntegral_mono_on hdiv_int.integrableOn hρ_int.integrableOn measurableSet_ball.compl
        fun x hx ↦ div_le_self (hρ_nn x) (not_lt.mp (mem_ball_zero_iff.not.mp hx))
    linarith [setIntegral_le_integral (s := Bᶜ) hρ_int (ae_of_all _ hρ_nn)]
  have hB1 : (∫ x in B, ρ x / ‖x‖) ≤
      (∫ x in B, κ * ρ x ^ (5 / 3 : ℝ)) + coulombBallRemainder κ := by
    dsimp [coulombBallRemainder, B, s]
    rw [← integral_const_mul, ← integral_add (hρ53_int.integrableOn.const_mul _)
      (hB_rpow.const_mul _)]
    refine setIntegral_mono hdiv_int.integrableOn
      ((hρ53_int.integrableOn.const_mul _).add (hB_rpow.const_mul _)) fun x ↦ ?_
    have hy := div_le_young_five_thirds (hρ_nn x) (norm_nonneg x) hs_pos
    rwa [hs_eq] at hy
  have hB2 : (∫ x in B, κ * ρ x ^ (5 / 3 : ℝ)) ≤ κ * ∫ x, ρ x ^ (5 / 3 : ℝ) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := B) hρ53_int
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hρ_nn x) _)) hκ.le
  linarith

private lemma hartree_nonneg {ρ : R3 → ℝ} (hρ_nn : ∀ x, 0 ≤ ρ x) :
    0 ≤ (1 / 2 : ℝ) * ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖ :=
  mul_nonneg (by norm_num) (integral_nonneg fun x ↦ integral_nonneg fun y ↦
    div_nonneg (mul_nonneg (hρ_nn x) (hρ_nn y)) (norm_nonneg _))

private lemma le_thomasFermiEnergy_one_of_pos {ρ : R3 → ℝ}
    (hρ : IsThomasFermiDensity 1 ρ) {κ : ℝ} (hκ : 0 < κ) :
    (thomasFermiKineticConst - κ) * (∫ x, ρ x ^ (5 / 3 : ℝ)) -
      (coulombBallRemainder κ + 1) ≤ thomasFermiEnergy 1 ρ := by
  have hnuc := integral_div_norm_le_of_pos hρ hκ
  have hhart := hartree_nonneg ((isThomasFermiDensity_iff 1 ρ).mp hρ).1
  rw [thomasFermiEnergy_def, one_mul]; linarith

/-- The hydrogen Thomas--Fermi energy set is bounded below on admissible densities. -/
theorem bddBelow_thomasFermiHydrogenEnergy :
    BddBelow (thomasFermiEnergy 1 '' {ρ | IsThomasFermiDensity 1 ρ}) := by
  refine ⟨-(coulombBallRemainder thomasFermiKineticConst + 1), ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩; linarith [le_thomasFermiEnergy_one_of_pos hρ thomasFermiKineticConst_pos]

private lemma thomasFermiHydrogenEnergy_le {ρ : R3 → ℝ} (hρ : IsThomasFermiDensity 1 ρ) :
    thomasFermiHydrogenEnergy ≤ thomasFermiEnergy 1 ρ := by
  rw [thomasFermiHydrogenEnergy_def]; exact csInf_le bddBelow_thomasFermiHydrogenEnergy ⟨ρ, hρ, rfl⟩

private lemma integral_le_of_nonneg_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) (hg : Integrable g μ) :
    (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hfg
  · rw [integral_undef hf]; exact integral_nonneg fun x ↦ (hf0 x).trans (hfg x)

/-- The spin-$1/2$ hydrogen Thomas--Fermi ground state energy is strictly negative. -/
theorem thomasFermiHydrogenEnergy_neg : thomasFermiHydrogenEnergy < 0 := by
  let V₁ : ℝ := (volume : Measure R3).real (Metric.ball 0 1)
  have hV₁_pos : 0 < V₁ := by
    dsimp [V₁]; rw [Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      measure_ball_lt_top.ne
  let m : ℝ := 1 / 4
  let Kconst : ℝ := thomasFermiKineticConst * m ^ (5 / 3 : ℝ) * V₁ ^ (-(2 / 3 : ℝ))
  have hKconst_pos : 0 < Kconst := by
    dsimp [Kconst, m]; have := thomasFermiKineticConst_pos; positivity
  let R : ℝ := 16 * Kconst / 3 + 1
  have hR_pos : 0 < R := by positivity
  let B : Set R3 := Metric.ball 0 R
  have hvol_B : (volume : Measure R3).real B = V₁ * R ^ 3 := by
    dsimp [B, V₁]; rw [Measure.real, Measure.real, EuclideanSpace.volume_ball,
      EuclideanSpace.volume_ball, Fintype.card_fin]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR_pos.le, mul_comm]
  let c : ℝ := m / (V₁ * R ^ 3)
  have hc_pos : 0 < c := by positivity
  let ρ : R3 → ℝ := B.indicator (fun _ ↦ c)
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hc_pos.le) x
  have hρ53_eq : (fun x ↦ ρ x ^ (5 / 3 : ℝ)) = B.indicator (fun _ ↦ c ^ (5 / 3 : ℝ)) := by
    ext x; by_cases hx : x ∈ B <;> simp [ρ, hx]
  have hρ_mass : ∫ x, ρ x = m := by
    dsimp [ρ, c]; rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, hvol_B]
    field_simp [hV₁_pos.ne', hR_pos.ne']
  have hρ_adm : IsThomasFermiDensity 1 ρ := (isThomasFermiDensity_iff 1 ρ).mpr
    ⟨hρ_nn, (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball,
      hρ53_eq ▸ (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball,
      by rw [hρ_mass]; norm_num [m]⟩
  have hkin_val : thomasFermiKineticConst * (∫ x, ρ x ^ (5 / 3 : ℝ)) = Kconst / R ^ 2 := by
    rw [hρ53_eq, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, hvol_B]
    dsimp [c, Kconst]
    have hR5 : (R ^ 3) ^ (5 / 3 : ℝ) = R ^ 5 := by
      rw [← Real.rpow_natCast R 3, ← Real.rpow_mul hR_pos.le,
        show ((3 : ℕ) : ℝ) * (5 / 3 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hV_pow : V₁ ^ (-(2 / 3 : ℝ)) = V₁ / V₁ ^ (5 / 3 : ℝ) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hV₁_pos _).ne', ← Real.rpow_add hV₁_pos,
        show -(2 / 3 : ℝ) + (5 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [Real.div_rpow (by norm_num [m]) (by positivity),
      Real.mul_rpow hV₁_pos.le (pow_nonneg hR_pos.le 3), hR5, hV_pow]
    field_simp [(Real.rpow_pos_of_pos hV₁_pos (5 / 3 : ℝ)).ne', hR_pos.ne']
  have hnuc_val : ∫ x, ρ x / ‖x‖ = 3 * m / (2 * R) := by
    have hind : (fun x : R3 ↦ ρ x / ‖x‖) = B.indicator (fun x ↦ c * ‖x‖ ^ (-1 : ℝ)) := by
      ext x; by_cases hx : x ∈ B <;> simp [ρ, hx, Real.rpow_neg_one, div_eq_mul_inv]
    rw [hind, integral_indicator measurableSet_ball, integral_const_mul,
      TauCeti.integral_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num) hR_pos.le]
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    change c * (3 * V₁ * (R ^ (3 + (-1 : ℝ)) / (3 + (-1 : ℝ)))) = _
    rw [show (3 : ℝ) + (-1 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two]
    dsimp [c]; field_simp [hV₁_pos.ne', hR_pos.ne']
  have hhartree_le : (1 / 2 : ℝ) * (∫ x, ∫ y, ρ x * ρ y / ‖x - y‖) ≤ 3 * m ^ 2 / R := by
    let g : R3 → ℝ := fun x ↦ ∫ y, ρ x * ρ y / ‖x - y‖
    let h : R3 → ℝ := B.indicator (fun _ ↦ c ^ 2 * (6 * V₁ * R ^ 2))
    have hh_int : Integrable h volume :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
      integral_nonneg fun y ↦ div_nonneg (mul_nonneg (hρ_nn x) (hρ_nn y)) (norm_nonneg _)
    have hgh : ∀ x, g x ≤ h x := fun x ↦ by
      by_cases hxB : x ∈ B
      · simp only [h, indicator_of_mem hxB]
        have hgy_eq : (fun y ↦ ρ x * ρ y / ‖x - y‖) =
            B.indicator (fun y ↦ c ^ 2 * ‖x - y‖ ^ (-1 : ℝ)) := by
          ext y; by_cases hyB : y ∈ B <;> simp [ρ, hxB, hyB, Real.rpow_neg_one, div_eq_mul_inv, sq]
        dsimp only [g]; rw [hgy_eq, integral_indicator measurableSet_ball, integral_const_mul]
        have hsub : B ⊆ Metric.ball x (2 * R) := fun y hy ↦ by
          rw [mem_ball_zero_iff] at hxB hy; rw [mem_ball, dist_eq_norm]; linarith [norm_sub_le y x]
        have hint_2R : IntegrableOn (fun y : R3 ↦ ‖x - y‖ ^ (-1 : ℝ)) (Metric.ball x (2 * R))
            volume :=
          TauCeti.integrableOn_norm_sub_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num) x
        have hmono := setIntegral_mono_set hint_2R
          (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _) hsub.eventuallySubset
        have heval := TauCeti.integral_norm_sub_rpow_ball (mu := volume) (s := (-1 : ℝ))
          (by rw [finrank_euclideanSpace_fin]; norm_num) (R := 2 * R) (by positivity) x
        simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat] at heval
        change (∫ y in Metric.ball x (2 * R), ‖x - y‖ ^ (-1 : ℝ)) =
          3 * V₁ * ((2 * R) ^ (3 + (-1 : ℝ)) / (3 + (-1 : ℝ))) at heval
        rw [show (3 : ℝ) + (-1 : ℝ) = (2 : ℝ) by norm_num, Real.rpow_two] at heval
        exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg c)).trans_eq (by rw [heval]; ring)
      · simp [h, g, ρ, hxB]
    have hint_le := integral_le_of_nonneg_of_le hg_nn hgh hh_int
    have hh_val : ∫ x, h x = c ^ 2 * (6 * V₁ * R ^ 2) * (V₁ * R ^ 3) := by
      dsimp [h]
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, hvol_B, mul_comm]
    have hcalc : (1 / 2 : ℝ) * (c ^ 2 * (6 * V₁ * R ^ 2) * (V₁ * R ^ 3)) = 3 * m ^ 2 / R := by
      dsimp [c]; field_simp [hV₁_pos.ne', hR_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hint_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hE_neg : thomasFermiEnergy 1 ρ < 0 := by
    rw [thomasFermiEnergy_def, one_mul, hkin_val, hnuc_val]
    have h1 : Kconst / R ^ 2 - 3 * m / (2 * R) + 3 * m ^ 2 / R < 0 := by
      dsimp [m]
      rw [show Kconst / R ^ 2 - 3 * (1 / 4 : ℝ) / (2 * R) + 3 * (1 / 4 : ℝ) ^ 2 / R =
          (Kconst * 16 - 3 * R) / (16 * R ^ 2) by field_simp [hR_pos.ne']; ring]
      exact div_neg_of_neg_of_pos (by dsimp [R]; linarith) (by positivity)
    linarith
  exact lt_of_le_of_lt (thomasFermiHydrogenEnergy_le hρ_adm) hE_neg

/-! ### Dirac Exchange Constant and Perturbed Schwinger Functional -/

/-- The spin-$1/2$ Dirac exchange constant $c_{\mathrm{D}} = \frac{3}{4}(3/\pi)^{1/3}$. -/
def diracExchangeConst : ℝ := (3 / 4 : ℝ) * (3 / Real.pi) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `LiebThirring.diracExchangeConst`. -/
theorem diracExchangeConst_def :
    diracExchangeConst = (3 / 4 : ℝ) * (3 / Real.pi) ^ (1 / 3 : ℝ) := by rw [diracExchangeConst]

/-- `diracExchangeConst` is strictly positive. -/
theorem diracExchangeConst_pos : 0 < diracExchangeConst := by
  rw [diracExchangeConst_def]; have := Real.pi_pos; positivity

/-- The $\varepsilon$-perturbed Thomas--Fermi--Dirac--Schwinger functional at $Z = 1$. -/
def thomasFermiDiracSchwingerFunctional (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  thomasFermiEnergy 1 ρ - ε * ((11 / 9 : ℝ) * diracExchangeConst) * ∫ x, ρ x ^ (4 / 3 : ℝ)

/-- Definitional unfolding of `LiebThirring.thomasFermiDiracSchwingerFunctional`. -/
theorem thomasFermiDiracSchwingerFunctional_def (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    thomasFermiDiracSchwingerFunctional ε ρ = thomasFermiEnergy 1 ρ -
      ε * ((11 / 9 : ℝ) * diracExchangeConst) * ∫ x, ρ x ^ (4 / 3 : ℝ) := by
  rw [thomasFermiDiracSchwingerFunctional]

/-- Variational infimum of `thomasFermiDiracSchwingerFunctional ε` over admissible densities. -/
def thomasFermiDiracSchwingerInf (ε : ℝ) : ℝ :=
  sInf (thomasFermiDiracSchwingerFunctional ε '' {ρ | IsThomasFermiDensity 1 ρ})

/-- Definitional unfolding of `LiebThirring.thomasFermiDiracSchwingerInf`. -/
theorem thomasFermiDiracSchwingerInf_def (ε : ℝ) :
    thomasFermiDiracSchwingerInf ε =
      sInf (thomasFermiDiracSchwingerFunctional ε '' {ρ | IsThomasFermiDensity 1 ρ}) := by
  rw [thomasFermiDiracSchwingerInf]

/-- At $\varepsilon = 0$, `thomasFermiDiracSchwingerInf 0 = thomasFermiHydrogenEnergy`. -/
@[simp]
theorem thomasFermiDiracSchwingerInf_zero :
    thomasFermiDiracSchwingerInf 0 = thomasFermiHydrogenEnergy := by
  rw [thomasFermiDiracSchwingerInf_def, thomasFermiHydrogenEnergy_def]
  congr 1; ext y; simp [thomasFermiDiracSchwingerFunctional_def]

/-- For every $\varepsilon \in \mathbb{R}$, `thomasFermiDiracSchwingerFunctional ε` is bounded
below on admissible densities with $N = 1$. -/
theorem bddBelow_thomasFermiDiracSchwingerSet (ε : ℝ) :
    BddBelow (thomasFermiDiracSchwingerFunctional ε '' {ρ | IsThomasFermiDensity 1 ρ}) := by
  by_cases hε : ε ≤ 0
  · rcases bddBelow_thomasFermiHydrogenEnergy with ⟨B₀, hB₀⟩
    refine ⟨B₀, ?_⟩; rintro _ ⟨ρ, hρ, rfl⟩
    have hE : B₀ ≤ thomasFermiEnergy 1 ρ := hB₀ ⟨ρ, hρ, rfl⟩
    have hnn : 0 ≤ -ε * ((11 / 9 : ℝ) * diracExchangeConst) * ∫ x, ρ x ^ (4 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hε)
        (mul_nonneg (by norm_num) diracExchangeConst_pos.le))
        (integral_nonneg fun x ↦ Real.rpow_nonneg (((isThomasFermiDensity_iff 1 ρ).mp hρ).1 x) _)
    rw [thomasFermiDiracSchwingerFunctional_def]; linarith
  · push Not at hε
    have hc_pos : 0 < thomasFermiKineticConst := thomasFermiKineticConst_pos
    let α : ℝ := ε * ((11 / 9 : ℝ) * diracExchangeConst)
    have hα_pos : 0 < α := mul_pos hε (mul_pos (by norm_num) diracExchangeConst_pos)
    let η : ℝ := (thomasFermiKineticConst / 2) / α
    have hη_pos : 0 < η := div_pos (by positivity) hα_pos
    refine ⟨-(coulombBallRemainder (thomasFermiKineticConst / 2) + 1 + α * (1 / (4 * η))), ?_⟩
    rintro _ ⟨ρ, hρ, rfl⟩
    have hE := le_thomasFermiEnergy_one_of_pos hρ (by positivity : 0 < thomasFermiKineticConst / 2)
    have hm := mul_le_mul_of_nonneg_left (integral_rpow_four_thirds_le hρ hη_pos) hα_pos.le
    rw [show α * (1 / (4 * η) * 1 + η * ∫ x, ρ x ^ (5 / 3 : ℝ)) =
      α * (1 / (4 * η)) + (α * η) * ∫ x, ρ x ^ (5 / 3 : ℝ) by ring,
      mul_div_cancel₀ _ hα_pos.ne'] at hm
    rw [thomasFermiDiracSchwingerFunctional_def]
    change _ ≤ thomasFermiEnergy 1 ρ - α * ∫ x, ρ x ^ (4 / 3 : ℝ); linarith

private lemma thomasFermiDiracSchwingerInf_le (ε : ℝ) {ρ : R3 → ℝ} (hρ : IsThomasFermiDensity 1 ρ) :
    thomasFermiDiracSchwingerInf ε ≤ thomasFermiDiracSchwingerFunctional ε ρ := by
  rw [thomasFermiDiracSchwingerInf_def]
  exact csInf_le (bddBelow_thomasFermiDiracSchwingerSet ε) ⟨ρ, hρ, rfl⟩

/-! ### The Schwinger Constant $c_{\mathrm{S}}$ -/

/-- The variational Schwinger constant
$c_{\mathrm{S}} = \inf_{\varepsilon > 0} (e_{\mathrm{TF}} - F(\varepsilon)) / \varepsilon$. -/
def schwingerConst : ℝ :=
  sInf ((fun ε : ℝ ↦ (thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε) / ε) ''
    Set.Ioi 0)

/-- Definitional unfolding of `LiebThirring.schwingerConst`. -/
theorem schwingerConst_def :
    schwingerConst =
      sInf ((fun ε : ℝ ↦ (thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε) / ε) ''
        Set.Ioi 0) := by rw [schwingerConst]

private lemma thomasFermiDiracSchwingerInf_le_hydrogen {ε : ℝ} (hε : 0 ≤ ε) :
    thomasFermiDiracSchwingerInf ε ≤ thomasFermiHydrogenEnergy := by
  rw [thomasFermiHydrogenEnergy_def]
  refine le_csInf ⟨0, 0, isThomasFermiDensity_zero zero_le_one, thomasFermiEnergy_zero 1⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  have h1 := thomasFermiDiracSchwingerInf_le ε hρ
  have hpert : 0 ≤ ε * ((11 / 9 : ℝ) * diracExchangeConst) * ∫ x, ρ x ^ (4 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg hε (mul_nonneg (by norm_num) diracExchangeConst_pos.le))
      (integral_nonneg fun x ↦ Real.rpow_nonneg (((isThomasFermiDensity_iff 1 ρ).mp hρ).1 x) _)
  rw [thomasFermiDiracSchwingerFunctional_def] at h1; linarith

private lemma bddBelow_schwingerQuotientSet :
    BddBelow ((fun ε : ℝ ↦ (thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε) / ε) ''
      Set.Ioi 0) := by
  refine ⟨0, ?_⟩; rintro _ ⟨ε, hε : 0 < ε, rfl⟩
  exact div_nonneg (sub_nonneg.mpr (thomasFermiDiracSchwingerInf_le_hydrogen hε.le)) hε.le

private lemma monotoneOn_schwingerQuotient :
    MonotoneOn (fun ε : ℝ ↦ (thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε) / ε)
      (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h12; rw [mem_Ioi] at hε₁ hε₂
  let t : ℝ := ε₁ / ε₂
  have ht_nn : 0 ≤ t := div_nonneg hε₁.le hε₂.le
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hε₂).mpr h12)
  have hconv : (1 - t) * thomasFermiHydrogenEnergy + t * thomasFermiDiracSchwingerInf ε₂ ≤
      thomasFermiDiracSchwingerInf ε₁ := by
    rw [thomasFermiDiracSchwingerInf_def ε₁]
    refine le_csInf ⟨_, 0, isThomasFermiDensity_zero zero_le_one, rfl⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    have hE := thomasFermiHydrogenEnergy_le hρ
    have hF := thomasFermiDiracSchwingerInf_le ε₂ hρ
    have hid : thomasFermiDiracSchwingerFunctional ε₁ ρ =
        (1 - t) * thomasFermiEnergy 1 ρ + t * thomasFermiDiracSchwingerFunctional ε₂ ρ := by
      dsimp [t]; rw [thomasFermiDiracSchwingerFunctional_def,
        thomasFermiDiracSchwingerFunctional_def]; field_simp [hε₂.ne']; ring
    rw [hid]; nlinarith
  have hsub : thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε₁ ≤
      ε₁ * ((thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε₂) / ε₂) :=
    (by linarith : thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε₁ ≤
      t * (thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε₂)).trans_eq
      (by dsimp [t]; ring)
  exact (div_le_iff₀ hε₁).mpr (by linarith)

/-- As $\varepsilon \to 0^+$, $(e_{\mathrm{TF}} - F(\varepsilon)) / \varepsilon$ converges
monotonically to `schwingerConst`. -/
theorem tendsto_thomasFermiDiracSchwinger_quotient :
    Tendsto (fun ε : ℝ ↦ (thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 schwingerConst) := by
  let q : ℝ → ℝ := fun ε ↦ (thomasFermiHydrogenEnergy - thomasFermiDiracSchwingerInf ε) / ε
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ
  have hlt : schwingerConst < schwingerConst + δ := by linarith
  rw [schwingerConst_def] at hlt
  rcases exists_lt_of_csInf_lt (Set.nonempty_Ioi.image q) hlt with ⟨_, ⟨ε₀, hε₀ : 0 < ε₀, rfl⟩, hq₀⟩
  rw [← schwingerConst_def] at hq₀
  refine ⟨ε₀, hε₀, fun {ε} hε hdist ↦ ?_⟩
  rw [mem_Ioi] at hε; rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist
  have hlow : schwingerConst ≤ q ε := by
    rw [schwingerConst_def]; exact csInf_le bddBelow_schwingerQuotientSet ⟨ε, hε, rfl⟩
  have hhigh : q ε ≤ q ε₀ := monotoneOn_schwingerQuotient hε hε₀ hdist.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]; linarith

/-- Any minimizer `ρ` of the hydrogen Thomas--Fermi problem satisfies
$\frac{11}{9} c_{\mathrm{D}} \int_{\mathbb{R}^3} \rho(x)^{4/3}\,dx \le c_{\mathrm{S}}$. -/
theorem le_schwingerConst_of_isThomasFermiMinimizer {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : IsThomasFermiDensity 1 ρ) (hmin : thomasFermiEnergy 1 ρ = thomasFermiHydrogenEnergy) :
    (11 / 9 : ℝ) * diracExchangeConst * (∫ x, ρ x ^ (4 / 3 : ℝ)) ≤ schwingerConst := by
  rw [schwingerConst_def]; refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨ε, hε : 0 < ε, rfl⟩
  have hle := thomasFermiDiracSchwingerInf_le ε hρ
  rw [thomasFermiDiracSchwingerFunctional_def, hmin] at hle
  exact (le_div_iff₀ hε).mpr (by linarith)

private lemma geom_mean_le_arith_mean3_schwinger {X Y Z : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    X ^ (1 / 4 : ℝ) * Y ^ (2 / 5 : ℝ) * Z ^ (7 / 20 : ℝ) ≤
      (1 / 4 : ℝ) * X + (2 / 5 : ℝ) * Y + (7 / 20 : ℝ) * Z := by
  let U : ℝ := X ^ (5 / 13 : ℝ) * Y ^ (8 / 13 : ℝ)
  have h1 := Real.geom_mean_le_arith_mean2_weighted (w₁ := (5 / 13 : ℝ)) (w₂ := (8 / 13 : ℝ))
    (p₁ := X) (p₂ := Y) (by norm_num) (by norm_num) hX hY (by norm_num)
  have h2 := Real.geom_mean_le_arith_mean2_weighted (w₁ := (13 / 20 : ℝ)) (w₂ := (7 / 20 : ℝ))
    (p₁ := U) (p₂ := Z) (by norm_num) (by norm_num)
    (mul_nonneg (Real.rpow_nonneg hX _) (Real.rpow_nonneg hY _)) hZ (by norm_num)
  have hU : U ^ (13 / 20 : ℝ) = X ^ (1 / 4 : ℝ) * Y ^ (2 / 5 : ℝ) := by
    dsimp [U]; rw [Real.mul_rpow (Real.rpow_nonneg hX _) (Real.rpow_nonneg hY _),
      ← Real.rpow_mul hX, ← Real.rpow_mul hY]; norm_num
  rw [hU] at h2; linarith

private lemma div_le_three_term_schwinger {t r A η : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hA : 0 < A) (hη : 0 < η) :
    t / r ≤ (1 / 4 : ℝ) * A ^ (4 : ℝ) * t ^ (4 / 3 : ℝ) +
      (2 / 5 : ℝ) * η ^ (5 / 2 : ℝ) * t ^ (5 / 3 : ℝ) +
      (7 / 20 : ℝ) * (A * η) ^ (-(20 / 7 : ℝ)) * r ^ (-(20 / 7 : ℝ)) := by
  by_cases htr : t = 0 ∨ r = 0
  · rcases htr with rfl | rfl <;> simp only [zero_div, div_zero]
    · have h1 := Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) (4 / 3 : ℝ)
      have h2 := Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) (5 / 3 : ℝ)
      have h3 := Real.rpow_nonneg hr (-(20 / 7 : ℝ)); positivity
    · have h1 := Real.rpow_nonneg ht (4 / 3 : ℝ)
      have h2 := Real.rpow_nonneg ht (5 / 3 : ℝ)
      have h3 := Real.rpow_nonneg (le_rfl : (0 : ℝ) ≤ 0) (-(20 / 7 : ℝ)); positivity
  · push Not at htr
    have ht_pos : 0 < t := lt_of_le_of_ne ht htr.1.symm
    have hr_pos : 0 < r := lt_of_le_of_ne hr htr.2.symm
    have hAη : 0 < A * η := mul_pos hA hη
    have h3 := geom_mean_le_arith_mean3_schwinger
      (X := A ^ (4 : ℝ) * t ^ (4 / 3 : ℝ)) (Y := η ^ (5 / 2 : ℝ) * t ^ (5 / 3 : ℝ))
      (Z := (A * η) ^ (-(20 / 7 : ℝ)) * r ^ (-(20 / 7 : ℝ)))
      (by positivity) (by positivity) (by positivity)
    have hX : (A ^ (4 : ℝ) * t ^ (4 / 3 : ℝ)) ^ (1 / 4 : ℝ) = A * t ^ (1 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le,
        ← Real.rpow_mul ht_pos.le, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      norm_num
    have hY : (η ^ (5 / 2 : ℝ) * t ^ (5 / 3 : ℝ)) ^ (2 / 5 : ℝ) = η * t ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hη.le,
        ← Real.rpow_mul ht_pos.le, show (5 / 2 : ℝ) * (2 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
      norm_num
    have hZ : ((A * η) ^ (-(20 / 7 : ℝ)) * r ^ (-(20 / 7 : ℝ))) ^ (7 / 20 : ℝ) =
        (A * η)⁻¹ * r⁻¹ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hAη.le,
        ← Real.rpow_mul hr_pos.le, show -(20 / 7 : ℝ) * (7 / 20 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, Real.rpow_neg_one]
    have ht1 : t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ) = t := by
      rw [← Real.rpow_add ht_pos, show (1 / 3 : ℝ) + (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hprod : A * t ^ (1 / 3 : ℝ) * (η * t ^ (2 / 3 : ℝ)) * ((A * η)⁻¹ * r⁻¹) = t / r := by
      calc A * t ^ (1 / 3 : ℝ) * (η * t ^ (2 / 3 : ℝ)) * ((A * η)⁻¹ * r⁻¹)
          = ((A * η) * (A * η)⁻¹) * (t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) * r⁻¹ := by ring
        _ = t / r := by rw [mul_inv_cancel₀ hAη.ne', one_mul, ht1, div_eq_mul_inv]
    rw [hX, hY, hZ, hprod] at h3; linarith

private lemma exists_lower_bound_rpow_four_thirds :
    ∃ δ₀ > 0, ∀ ρ : R3 → ℝ, IsThomasFermiDensity 1 ρ →
      thomasFermiEnergy 1 ρ ≤ thomasFermiHydrogenEnergy / 2 → δ₀ ≤ ∫ x, ρ x ^ (4 / 3 : ℝ) := by
  let E0 : ℝ := -thomasFermiHydrogenEnergy
  have hE0_pos : 0 < E0 := neg_pos.mpr thomasFermiHydrogenEnergy_neg
  have hc_pos : 0 < thomasFermiKineticConst := thomasFermiKineticConst_pos
  let C_rem : ℝ := coulombBallRemainder (thomasFermiKineticConst / 2)
  have hC_rem_nn : 0 ≤ C_rem :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
  let M : ℝ := 2 * (C_rem + 1) / thomasFermiKineticConst + 1
  have hM_pos : 0 < M := by positivity
  let R : ℝ := 4 / E0 + 1
  have hR_pos : 0 < R := by positivity
  let BR : Set R3 := Metric.ball 0 R
  have hBR_rpow : IntegrableOn (fun x : R3 ↦ ‖x‖ ^ (-(20 / 7 : ℝ))) BR volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
  let I_R : ℝ := ∫ x in BR, ‖x‖ ^ (-(20 / 7 : ℝ))
  let I_R' : ℝ := I_R + 1
  have hIR'_pos : 0 < I_R' := by
    have : 0 ≤ I_R := integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) _
    dsimp [I_R']; linarith
  let η : ℝ := ((5 / 2 : ℝ) * (E0 / 16) / M) ^ (2 / 5 : ℝ)
  have hη_pos : 0 < η := by positivity
  have hη_eq : (2 / 5 : ℝ) * η ^ (5 / 2 : ℝ) * M = E0 / 16 := by
    dsimp [η]; rw [← Real.rpow_mul (by positivity),
      show (2 / 5 : ℝ) * (5 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]; field_simp [hM_pos.ne']
  let B_p : ℝ := ((20 / 7 : ℝ) * (E0 / 16) / I_R') ^ (-(7 / 20 : ℝ))
  have hBp_pos : 0 < B_p := by positivity
  let A : ℝ := B_p / η
  have hA_pos : 0 < A := div_pos hBp_pos hη_pos
  have hA_le : (7 / 20 : ℝ) * (A * η) ^ (-(20 / 7 : ℝ)) * I_R ≤ E0 / 16 := by
    have hBp_eq : (7 / 20 : ℝ) * B_p ^ (-(20 / 7 : ℝ)) * I_R' = E0 / 16 := by
      dsimp [B_p]; rw [← Real.rpow_mul (by positivity),
        show -(7 / 20 : ℝ) * -(20 / 7 : ℝ) = 1 by norm_num, Real.rpow_one]
      field_simp [hIR'_pos.ne']
    rw [div_mul_cancel₀ B_p hη_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (by dsimp [I_R']; linarith : I_R ≤ I_R')
      (show 0 ≤ (7 / 20 : ℝ) * B_p ^ (-(20 / 7 : ℝ)) by positivity)]
  refine ⟨E0 / (2 * A ^ (4 : ℝ)), by positivity, fun ρ hρ hE_le ↦ ?_⟩
  have hE_half : thomasFermiEnergy 1 ρ ≤ -E0 / 2 := by dsimp [E0]; linarith
  have hkin_bound : ∫ x, ρ x ^ (5 / 3 : ℝ) ≤ M := by
    have hlow := le_thomasFermiEnergy_one_of_pos hρ (half_pos hc_pos)
    have h2 : ∫ x, ρ x ^ (5 / 3 : ℝ) ≤ 2 * (C_rem + 1) / thomasFermiKineticConst := by
      rw [le_div_iff₀ hc_pos]; dsimp [C_rem]; linarith
    dsimp [M]; linarith
  have hdiv_int := hρ.integrable_div_norm
  have h43_int := hρ.integrable_rpow_four_thirds
  rcases (isThomasFermiDensity_iff 1 ρ).mp hρ with ⟨hρ_nn, hρ_int, hρ53_int, hρ_mass⟩
  have hnuc_ge : E0 / 2 ≤ ∫ x, ρ x / ‖x‖ := by
    have hkin_nn : 0 ≤ thomasFermiKineticConst * ∫ x, ρ x ^ (5 / 3 : ℝ) :=
      mul_nonneg hc_pos.le (integral_nonneg fun x ↦ Real.rpow_nonneg (hρ_nn x) _)
    rw [thomasFermiEnergy_def, one_mul] at hE_half; linarith [hartree_nonneg hρ_nn]
  have hsplit : (∫ x, ρ x / ‖x‖) = (∫ x in BR, ρ x / ‖x‖) + ∫ x in BRᶜ, ρ x / ‖x‖ := by
    rw [← integral_add_compl measurableSet_ball hdiv_int]
  have hBRc_le : (∫ x in BRᶜ, ρ x / ‖x‖) ≤ E0 / 4 := by
    have hle1 : (∫ x in BRᶜ, ρ x / ‖x‖) ≤ ∫ x in BRᶜ, (1 / R) * ρ x := by
      refine setIntegral_mono_on hdiv_int.integrableOn (hρ_int.integrableOn.const_mul _)
        measurableSet_ball.compl fun x hx ↦ ?_
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (hρ_nn x) hR_pos (not_lt.mp (mem_ball_zero_iff.not.mp hx))
    rw [integral_const_mul] at hle1
    have hle2 := (setIntegral_le_integral (s := BRᶜ) hρ_int (ae_of_all _ hρ_nn)).trans hρ_mass
    have h1R : 1 / R ≤ E0 / 4 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]
      linarith [(div_lt_iff₀ hE0_pos).mp (show 4 / E0 < R by dsimp [R]; linarith)]
    linarith [mul_le_mul_of_nonneg_left hle2 (show 0 ≤ 1 / R by positivity)]
  have hBR_upper : (∫ x in BR, ρ x / ‖x‖) ≤
      (1 / 4 : ℝ) * A ^ (4 : ℝ) * (∫ x, ρ x ^ (4 / 3 : ℝ)) +
        (2 / 5 : ℝ) * η ^ (5 / 2 : ℝ) * M + (7 / 20 : ℝ) * (A * η) ^ (-(20 / 7 : ℝ)) * I_R := by
    have hdom1 := h43_int.integrableOn (s := BR).const_mul ((1 / 4 : ℝ) * A ^ (4 : ℝ))
    have hdom2 := hρ53_int.integrableOn (s := BR).const_mul ((2 / 5 : ℝ) * η ^ (5 / 2 : ℝ))
    have hdom3 := hBR_rpow.const_mul ((7 / 20 : ℝ) * (A * η) ^ (-(20 / 7 : ℝ)))
    have hdom12 : IntegrableOn (fun x ↦ (1 / 4 : ℝ) * A ^ (4 : ℝ) * ρ x ^ (4 / 3 : ℝ) +
        (2 / 5 : ℝ) * η ^ (5 / 2 : ℝ) * ρ x ^ (5 / 3 : ℝ)) BR volume := hdom1.add hdom2
    have hmono : (∫ x in BR, ρ x / ‖x‖) ≤
        ∫ x in BR, ((1 / 4 : ℝ) * A ^ (4 : ℝ) * ρ x ^ (4 / 3 : ℝ) +
          (2 / 5 : ℝ) * η ^ (5 / 2 : ℝ) * ρ x ^ (5 / 3 : ℝ)) +
          (7 / 20 : ℝ) * (A * η) ^ (-(20 / 7 : ℝ)) * ‖x‖ ^ (-(20 / 7 : ℝ)) :=
      setIntegral_mono hdiv_int.integrableOn (hdom12.add hdom3) fun x ↦
        div_le_three_term_schwinger (hρ_nn x) (norm_nonneg x) hA_pos hη_pos
    rw [integral_add hdom12 hdom3, integral_add hdom1 hdom2,
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hm1 := mul_le_mul_of_nonneg_left (setIntegral_le_integral (s := BR) h43_int
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hρ_nn x) _))
      (show 0 ≤ (1 / 4 : ℝ) * A ^ (4 : ℝ) by positivity)
    have hm2 := mul_le_mul_of_nonneg_left ((setIntegral_le_integral (s := BR) hρ53_int
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hρ_nn x) _)).trans hkin_bound)
      (show 0 ≤ (2 / 5 : ℝ) * η ^ (5 / 2 : ℝ) by positivity)
    dsimp [I_R]; linarith
  rw [div_le_iff₀ (by positivity)]; linarith

/-- The Schwinger constant $c_{\mathrm{S}}$ is strictly positive. -/
theorem schwingerConst_pos : 0 < schwingerConst := by
  rcases exists_lower_bound_rpow_four_thirds with ⟨δ₀, hδ₀_pos, hδ₀⟩
  let E0 : ℝ := -thomasFermiHydrogenEnergy
  have hE0_pos : 0 < E0 := neg_pos.mpr thomasFermiHydrogenEnergy_neg
  let β : ℝ := (1 / 2 : ℝ) * ((11 / 9 : ℝ) * diracExchangeConst) * δ₀
  have hβ_pos : 0 < β := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (mul_pos (by norm_num : (0 : ℝ) < 11 / 9) diracExchangeConst_pos)) hδ₀_pos
  refine lt_of_lt_of_le hβ_pos ?_
  rw [schwingerConst_def]; refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨ε, hε : 0 < ε, rfl⟩
  let τ : ℝ := min (E0 / 2) (ε * β)
  have hlt : thomasFermiHydrogenEnergy < thomasFermiHydrogenEnergy + τ := by
    linarith [lt_min (show 0 < E0 / 2 by positivity) (mul_pos hε hβ_pos)]
  rw [thomasFermiHydrogenEnergy_def] at hlt
  rcases exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨0, isThomasFermiDensity_zero zero_le_one⟩)
    hlt with ⟨_, ⟨ρ, hρ, rfl⟩, hEρ⟩
  rw [← thomasFermiHydrogenEnergy_def] at hEρ
  have hEρ_half : thomasFermiEnergy 1 ρ ≤ thomasFermiHydrogenEnergy / 2 := by
    have hτ_E0 : τ ≤ E0 / 2 := min_le_left _ _; dsimp [E0] at hτ_E0; linarith
  have hpert_ge :
      2 * (ε * β) ≤ ε * ((11 / 9 : ℝ) * diracExchangeConst) * ∫ x, ρ x ^ (4 / 3 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left (hδ₀ ρ hρ hEρ_half)
      (mul_pos hε (mul_pos (by norm_num : (0 : ℝ) < 11 / 9) diracExchangeConst_pos)).le
    dsimp [β]; linarith
  have hF_le := thomasFermiDiracSchwingerInf_le ε hρ
  rw [thomasFermiDiracSchwingerFunctional_def] at hF_le
  exact (le_div_iff₀ hε).mpr (by linarith [min_le_right (E0 / 2) (ε * β)])

end LiebThirring
