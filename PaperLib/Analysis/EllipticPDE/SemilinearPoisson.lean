/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.DirichletBall
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.LowerOrder
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.SignChangingMass
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness.SmallLowerOrder

/-!
# Semilinear Poisson Equations, Point-Charge Potentials, and Interface Flux Jumps

Textbook-general elliptic PDE theory for semilinear Poisson equations with finite point-charge
singularities, discontinuous interface coefficients, bilateral `L^∞`-bounded closed convex Sobolev
subsets, odd monotone `sinh` reaction forms, additive weak splittings, Gâteaux linearizations,
and weak existence with Stampacchia `L^∞` a priori bounds, proved under standard Lean axioms.

## Main declarations
* Point-charge sums: `PaperLib.Analysis.EllipticPDE.pointChargePotential`
  (`_def`, `_eq_sum_div_norm`), `hasFDerivAt_pointChargePotential`,
  `fderiv_pointChargePotential_apply`, `contDiffAt_pointChargePotential`,
  `harmonicAt_pointChargePotential`, `harmonicOnNhd_pointChargePotential`,
  `laplacian_pointChargePotential`, `abs_pointChargePotential_le_of_dist`,
  `norm_fderiv_pointChargePotential_le_of_dist`, `abs_pointChargePotential_le_of_norm_gt`,
  `tendsto_pointChargePotential_cobounded`, `tendsto_pointChargePotential_cocompact`.
* Interface flux & jumps: `PaperLib.Analysis.EllipticPDE.normalFlux`, `HasNormalJumpAt`
  (`.unique`, `.tendsto_diff`, `hasNormalJumpAt_of_continuousAt`,
  `hasNormalJumpAt_mul_of_continuousAt`, `hasNormalJumpAt_normalFlux_add_iff`,
  `hasNormalJumpAt_normalFlux_oneSidedAdd_iff`, `hasNormalJumpAt_normalFlux_piecewise_coeff`).
* Bilateral Sobolev box set & `sinh` reaction: `isClosed_ae_mem_Icc_Lp`, `bilateralBoundSet`,
  `convex_bilateralBoundSet`, `isClosed_bilateralBoundSet`, `self_mem_bilateralBoundSet_of_ae`,
  `bilateralBoundSet_nonempty_of_ae`, `clamp_mem_bilateralBoundSet_of_mem_w1p0`,
  `bilateralBoundSet_eq_empty_of_lt`, `sinhReactionForm`, `mul_monotone_sub_mul_sub_nonneg`,
  `mul_sinh_sub_mul_sub_nonneg`, `integral_monotone_sub_mul_sub_nonneg`,
  `sinhReactionForm_sub_self_nonneg`, `hasDerivAt_sinh_add_mul`,
  `abs_sinh_sub_self_le_half_sinh_mul_sq`, `eq_of_monotone_weak_eq`,
  `eq_of_energyFormH1_add_sinhReactionForm_eq`.
* Additive weak splittings, Gâteaux Jacobian & existence: `additiveSplit_weak_iff`,
  `additiveSplit_coeffDiff_iff`, `sinhReactionForm_add_indicator_eq`,
  `decoupled_weak_system_iff`, `sinhWeakResidual`, `sinhJacobianForm`,
  `hasDerivAt_sinhWeakResidual_zero`, `neg_sinhJacobianForm_ge`,
  `sinhJacobianForm_zero_eq_linear`, `posPartAbove_mem_w1p0Submodule_of_sub_mem`,
  `existsUnique_eq_zero_of_stronglyMonotone_lipschitz`,
  `existsUnique_forall_apply_eq_zero_of_stronglyMonotone_lipschitz`,
  `integrable_sinhReaction_of_mem_bilateralBoundSet`,
  `existsUnique_mem_bilateralBoundSet_zero_energyFormH1_add_sinhReactionForm_eq`,
  `existsUnique_mem_bilateralBoundSet_energyFormH1_add_sinhReactionForm_eq`,
  `exists_bilateral_existsUnique_weak_semilinear_divergence` (`_of_norm_le`, `_of_subset_ball`).

## References
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010. DOI: 10.1090/gsm/019.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, Mathematical Surveys and Monographs 49, AMS, 2013. DOI: 10.1090/surv/049.
* P. A. Markowich, C. A. Ringhofer, C. Schmeiser, *Semiconductor Equations*, Springer, 1990.
  DOI: 10.1007/978-3-7091-6961-2.
-/

public section
noncomputable section

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory Metric Set
  TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Analysis.EllipticPDE

/-! ### 1. Finite point-charge Coulomb potential sums on `ℝ³` -/

section PointChargePotential
variable {ι : Type*} [Fintype ι]

/-- Finite point-charge Coulomb potential sum on `EuclideanSpace ℝ (Fin 3)` built from
`TauCeti.newtonianKernel 3`. Each summand totalizes to `0` at its pole `x = centers i`. -/
def pointChargePotential (c : ℝ) (centers : ι → EuclideanSpace ℝ (Fin 3))
    (charges : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c * ∑ i, charges i * TauCeti.newtonianKernel 3 (x - centers i)
theorem pointChargePotential_def (c : ℝ) (centers : ι → EuclideanSpace ℝ (Fin 3))
    (charges : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : pointChargePotential c centers charges x =
      c * ∑ i, charges i * TauCeti.newtonianKernel 3 (x - centers i) := by rw [pointChargePotential]
@[simp, grind =] theorem pointChargePotential_zero_coeff (centers : ι → EuclideanSpace ℝ (Fin 3))
    (charges : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pointChargePotential 0 centers charges x = 0 := by simp [pointChargePotential_def]
@[simp, grind =] theorem pointChargePotential_zero_charges (c : ℝ)
    (centers : ι → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    pointChargePotential c centers 0 x = 0 := by simp [pointChargePotential_def]
@[simp] theorem pointChargePotential_add_charges (c : ℝ) (centers : ι → EuclideanSpace ℝ (Fin 3))
    (q₁ q₂ : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pointChargePotential c centers (q₁ + q₂) x =
      pointChargePotential c centers q₁ x + pointChargePotential c centers q₂ x := by
  simp only [pointChargePotential_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
@[simp] theorem pointChargePotential_smul_charges (a c : ℝ)
    (centers : ι → EuclideanSpace ℝ (Fin 3)) (charges : ι → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pointChargePotential c centers (a • charges) x =
      a * pointChargePotential c centers charges x := by
  simp only [pointChargePotential_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring
section FixedCharges
variable (c : ℝ) (centers : ι → EuclideanSpace ℝ (Fin 3)) (charges : ι → ℝ)
/-- Explicit 3D Coulomb formula via `TauCeti.newtonianKernel_three` (totalizes to `0` at poles). -/
theorem pointChargePotential_eq_sum_div_norm (x : EuclideanSpace ℝ (Fin 3)) :
    pointChargePotential c centers charges x =
      (c / (4 * Real.pi)) * ∑ i, charges i / ‖x - centers i‖ := by
  rw [pointChargePotential_def, div_eq_mul_inv, mul_assoc]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.newtonianKernel_three, mul_inv, div_eq_mul_inv]; ring
/-- Fréchet derivative of `pointChargePotential` at any point `x ∉ Set.range centers`. -/
theorem hasFDerivAt_pointChargePotential {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ range centers) :
    HasFDerivAt (pointChargePotential c centers charges)
      ((-(c / (4 * Real.pi))) • ∑ i,
        (charges i * ‖x - centers i‖ ^ (-(3 : ℝ))) • innerSL ℝ (x - centers i)) x := by
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]; rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [show pointChargePotential c centers charges = fun y ↦
      c * ∑ i, charges i * TauCeti.newtonianKernel 3 (y - centers i) from
    funext (pointChargePotential_def c centers charges)]
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (TauCeti.hasFDerivAt_newtonianKernel_sub 3 (by norm_num)
      fun h ↦ hx ⟨i, h.symm⟩).const_mul (charges i)
  refine (hsum.const_mul c).congr_fderiv ?_; ext v
  simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply, hvol, Nat.cast_ofNat]
  rw [Finset.mul_sum, Finset.mul_sum]
  have h3 : (3 : ℝ) * (4 * Real.pi / 3) = 4 * Real.pi := by ring
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h3]; ring

theorem fderiv_pointChargePotential_apply {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ range centers)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (pointChargePotential c centers charges) x v = -(c / (4 * Real.pi)) *
      ∑ i, charges i * ‖x - centers i‖ ^ (-(3 : ℝ)) * ⟪x - centers i, v⟫_ℝ := by
  rw [(hasFDerivAt_pointChargePotential c centers charges hx).fderiv]
  simp only [smul_apply, sum_apply, smul_eq_mul, innerSL_apply_apply]

/-- Away from `Set.range centers`, `pointChargePotential` is twice continuously differentiable. -/
theorem contDiffAt_pointChargePotential {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ range centers) :
    ContDiffAt ℝ 2 (pointChargePotential c centers charges) x := by
  rw [show pointChargePotential c centers charges = fun y ↦
      c * ∑ i, charges i * TauCeti.newtonianKernel 3 (y - centers i) from
    funext (pointChargePotential_def c centers charges)]
  exact contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul
    (TauCeti.contDiffAt_newtonianKernel_sub 3 fun h ↦ hx ⟨i, h.symm⟩))

/-- Away from `Set.range centers`, `pointChargePotential` is harmonic. -/
theorem harmonicAt_pointChargePotential {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ range centers) :
    HarmonicAt (pointChargePotential c centers charges) x := by
  rw [show pointChargePotential c centers charges = c • (fun y ↦
      ∑ i, (charges i • fun z ↦ TauCeti.newtonianKernel 3 (z - centers i)) y) by
    funext y; simp only [pointChargePotential_def, Pi.smul_apply, smul_eq_mul]]
  exact HarmonicAt.const_smul (c := c) (HarmonicAt.sum fun i _ ↦
    HarmonicAt.const_smul (c := charges i)
      (TauCeti.harmonicAt_newtonianKernel_sub 3 fun h ↦ hx ⟨i, h.symm⟩))
theorem harmonicOnNhd_pointChargePotential :
    HarmonicOnNhd (pointChargePotential c centers charges) (range centers)ᶜ :=
  fun _ hx ↦ harmonicAt_pointChargePotential c centers charges hx
@[simp] theorem laplacian_pointChargePotential {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ range centers) : Δ (pointChargePotential c centers charges) x = 0 :=
  (harmonicAt_pointChargePotential c centers charges hx).2.self_of_nhds

/-- Uniform pointwise bound at distance at least `r > 0` from all charge centers. -/
theorem abs_pointChargePotential_le_of_dist {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i, r ≤ ‖x - centers i‖) :
    |pointChargePotential c centers charges x| ≤ (|c| / (4 * Real.pi * r)) * ∑ i, |charges i| := by
  rw [pointChargePotential_eq_sum_div_norm, abs_mul, abs_div,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  calc |c| / (4 * Real.pi) * |∑ i, charges i / ‖x - centers i‖|
      ≤ |c| / (4 * Real.pi) * ∑ i, |charges i / ‖x - centers i‖| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |c| / (4 * Real.pi) * ∑ i, |charges i| / r := by
        gcongr with i _; rw [abs_div, abs_of_nonneg (norm_nonneg _)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hr (hx i)
    _ = |c| / (4 * Real.pi * r) * ∑ i, |charges i| := by rw [← Finset.sum_div]; ring

/-- Operator-norm bound on `fderiv ℝ (pointChargePotential c centers charges) x` for
`‖x - centers i‖ ≥ r > 0`. -/
theorem norm_fderiv_pointChargePotential_le_of_dist {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i, r ≤ ‖x - centers i‖) :
    ‖fderiv ℝ (pointChargePotential c centers charges) x‖ ≤
      (|c| / (4 * Real.pi)) * (∑ i, |charges i|) / r ^ 2 := by
  have hx_not : x ∉ range centers := by
    rintro ⟨i, hi⟩; linarith [hx i, show ‖x - centers i‖ = 0 by rw [hi, sub_self, norm_zero]]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv_pointChargePotential_apply c centers charges hx_not v, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  calc |c| / (4 * Real.pi) * |∑ i, charges i * ‖x - centers i‖ ^ (-(3 : ℝ)) * ⟪x - centers i, v⟫_ℝ|
      ≤ |c| / (4 * Real.pi) *
          ∑ i, |charges i * ‖x - centers i‖ ^ (-(3 : ℝ)) * ⟪x - centers i, v⟫_ℝ| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |c| / (4 * Real.pi) * ∑ i, (|charges i| / r ^ 2) * ‖v‖ := by
        gcongr with i
        have hdi : 0 < ‖x - centers i‖ := hr.trans_le (hx i)
        rw [abs_mul, abs_mul, Real.rpow_neg hdi.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, abs_of_pos (inv_pos.mpr (pow_pos hdi 3))]
        calc |charges i| * (‖x - centers i‖ ^ 3)⁻¹ * |⟪x - centers i, v⟫_ℝ|
            ≤ |charges i| * (‖x - centers i‖ ^ 3)⁻¹ * (‖x - centers i‖ * ‖v‖) := by
              gcongr; exact abs_real_inner_le_norm _ _
          _ = (|charges i| / ‖x - centers i‖ ^ 2) * ‖v‖ := by field_simp
          _ ≤ (|charges i| / r ^ 2) * ‖v‖ := mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hr 2)
                (pow_le_pow_left₀ hr.le (hx i) 2)) (norm_nonneg v)
    _ = (|c| / (4 * Real.pi)) * (∑ i, |charges i|) / r ^ 2 * ‖v‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_div]; ring

/-- Exterior decay bound when all charge centers lie in `closedBall 0 R` and `R < ‖x‖`. -/
theorem abs_pointChargePotential_le_of_norm_gt {R : ℝ} (hR : ∀ i, ‖centers i‖ ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : R < ‖x‖) :
    |pointChargePotential c centers charges x| ≤
      (|c| / (4 * Real.pi * (‖x‖ - R))) * ∑ i, |charges i| :=
  abs_pointChargePotential_le_of_dist c centers charges (sub_pos.mpr hx) fun i ↦ by
    have htri : ‖x‖ ≤ ‖x - centers i‖ + ‖centers i‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - centers i) (centers i)
    linarith [hR i]

/-- Every finite point-charge Coulomb potential vanishes along `cobounded`. -/
theorem tendsto_pointChargePotential_cobounded :
    Tendsto (pointChargePotential c centers charges)
      (cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set R : ℝ := ∑ i, ‖centers i‖; set Q : ℝ := ∑ i, |charges i|
  have hR_le : ∀ i, ‖centers i‖ ≤ R := fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (centers j)) (Finset.mem_univ i)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop
    (R + (|c| * Q) / (4 * Real.pi * ε) + 1)] with x hx
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpos : 0 ≤ (|c| * Q) / (4 * Real.pi * ε) := by positivity
  have hxR : R < ‖x‖ := by linarith
  rw [Real.dist_eq, sub_zero]
  refine (abs_pointChargePotential_le_of_norm_gt c centers charges hR_le hxR).trans_lt ?_
  rw [show |c| / (4 * Real.pi * (‖x‖ - R)) * Q = (|c| * Q) / (4 * Real.pi * (‖x‖ - R)) by ring,
    div_lt_iff₀ (mul_pos (by positivity) (sub_pos.mpr hxR))]
  linarith [(div_lt_iff₀' (by positivity : 0 < 4 * Real.pi * ε)).mp
    (by linarith : (|c| * Q) / (4 * Real.pi * ε) < ‖x‖ - R)]
/-- Every finite point-charge Coulomb potential vanishes along `cocompact`. -/
theorem tendsto_pointChargePotential_cocompact :
    Tendsto (pointChargePotential c centers charges)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  simpa [Metric.cobounded_eq_cocompact] using
    tendsto_pointChargePotential_cobounded c centers charges
end FixedCharges

example :
    ∃ (centers : Fin 1 → EuclideanSpace ℝ (Fin 3)) (charges : Fin 1 → ℝ)
      (x : EuclideanSpace ℝ (Fin 3)),
      x ∉ range centers ∧ pointChargePotential (4 * Real.pi) centers charges x = 1 := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, EuclideanSpace.single (0 : Fin 3) 1, fun ⟨_, hi⟩ ↦ ?_, ?_⟩
  · have h : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    rw [← hi, norm_zero] at h; norm_num at h
  · rw [pointChargePotential_eq_sum_div_norm, div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
    simp
end PointChargePotential

/-! ### 2. Genuine interface flux jump across a surface -/

section NormalFluxAndJump
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional normal flux `a(x) * Du(x)(n(x))`. Where `u` is not Fréchet differentiable,
`fderiv ℝ u x` defaults to `0`; linearity theorems carry explicit `DifferentiableAt` guards. -/
def normalFlux (a : E → ℝ) (n : E → E) (u : E → ℝ) (x : E) : ℝ := a x * fderiv ℝ u x (n x)
theorem normalFlux_def (a : E → ℝ) (n : E → E) (u : E → ℝ) (x : E) :
    normalFlux a n u x = a x * fderiv ℝ u x (n x) := by rw [normalFlux]
@[simp, grind =] theorem normalFlux_zero_coeff (n : E → E) (u : E → ℝ) (x : E) :
    normalFlux 0 n u x = 0 := by simp [normalFlux_def]
@[simp, grind =] theorem normalFlux_zero_normal (a : E → ℝ) (u : E → ℝ) (x : E) :
    normalFlux a 0 u x = 0 := by simp [normalFlux_def]
@[simp, grind =] theorem normalFlux_zero_fun (a : E → ℝ) (n : E → E) (x : E) :
    normalFlux a n 0 x = 0 := by simp [normalFlux_def]
@[simp] theorem normalFlux_const_fun (a : E → ℝ) (n : E → E) (c : ℝ) (x : E) :
    normalFlux a n (fun _ ↦ c) x = 0 := by simp [normalFlux_def]

section NormalFluxOps
variable {a a' : E → ℝ} {n n' : E → E} {u v : E → ℝ} {x : E}
theorem normalFlux_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    normalFlux a n (u + v) x = normalFlux a n u x + normalFlux a n v x := by
  rw [normalFlux_def, fderiv_add hu hv, normalFlux_def, normalFlux_def]; exact mul_add _ _ _
theorem normalFlux_smul (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    normalFlux a n (c • u) x = c * normalFlux a n u x := by
  rw [normalFlux_def, fderiv_const_smul hu, normalFlux_def]
  change a x * (c * fderiv ℝ u x (n x)) = c * (a x * fderiv ℝ u x (n x)); ring
theorem normalFlux_congr_nhds (ha : a x = a' x) (hn : n x = n' x) (huv : u =ᶠ[𝓝 x] v) :
    normalFlux a n u x = normalFlux a' n' v x := by
  rw [normalFlux_def, normalFlux_def, ha, hn, huv.fderiv_eq]
end NormalFluxOps

/-- Genuine one-sided normal jump predicate: both one-sided limits
`l⁺ = lim_{ζ → 0⁺} f(x + ζ v)` and `l⁻ = lim_{ζ → 0⁻} f(x + ζ v)` exist with `l⁺ - l⁻ = j`. -/
def HasNormalJumpAt (f : E → ℝ) (v x : E) (j : ℝ) : Prop :=
  ∃ lPlus lMinus : ℝ,
    Tendsto (fun ζ : ℝ ↦ f (x + ζ • v)) (𝓝[>] 0) (𝓝 lPlus) ∧
    Tendsto (fun ζ : ℝ ↦ f (x + ζ • v)) (𝓝[<] 0) (𝓝 lMinus) ∧ lPlus - lMinus = j
theorem hasNormalJumpAt_def (f : E → ℝ) (v x : E) (j : ℝ) :
    HasNormalJumpAt f v x j ↔ ∃ lPlus lMinus : ℝ,
      Tendsto (fun ζ : ℝ ↦ f (x + ζ • v)) (𝓝[>] 0) (𝓝 lPlus) ∧
      Tendsto (fun ζ : ℝ ↦ f (x + ζ • v)) (𝓝[<] 0) (𝓝 lMinus) ∧
      lPlus - lMinus = j := by rw [HasNormalJumpAt]
private theorem tendsto_line_zero {f : E → ℝ} {x : E} (hf : ContinuousAt f x) (v : E) :
    Tendsto (fun ζ : ℝ ↦ f (x + ζ • v)) (𝓝 0) (𝓝 (f x)) :=
  hf.tendsto.comp (by simpa using (continuousAt_const.fun_add
    (continuousAt_id.smul continuousAt_const) : ContinuousAt (fun ζ : ℝ ↦ x + ζ • v) 0).tendsto)
section JumpOps
variable {f g : E → ℝ} {v x : E} {j j₁ j₂ : ℝ}
theorem HasNormalJumpAt.unique (h₁ : HasNormalJumpAt f v x j₁) (h₂ : HasNormalJumpAt f v x j₂) :
    j₁ = j₂ := by
  rcases h₁ with ⟨_, _, hp₁, hm₁, rfl⟩; rcases h₂ with ⟨_, _, hp₂, hm₂, rfl⟩
  rw [tendsto_nhds_unique hp₁ hp₂, tendsto_nhds_unique hm₁ hm₂]
/-- Symmetric difference bridge: `lim_{ζ → 0⁺} (f(x + ζ v) - f(x - ζ v)) = j`. -/
theorem HasNormalJumpAt.tendsto_diff (h : HasNormalJumpAt f v x j) :
    Tendsto (fun ζ : ℝ ↦ f (x + ζ • v) - f (x - ζ • v)) (𝓝[>] 0) (𝓝 j) := by
  rcases h with ⟨_, _, hp, hm, rfl⟩
  have hneg : Tendsto (fun ζ : ℝ ↦ -ζ) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [neg_zero] using
      (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ hζ ↦ neg_lt_zero.mpr hζ⟩
  exact hp.sub ((show (fun ζ : ℝ ↦ f (x - ζ • v)) = (fun ζ ↦ f (x + ζ • v)) ∘ fun ζ ↦ -ζ by
    funext ζ; simp [sub_eq_add_neg, neg_smul]) ▸ hm.comp hneg)

theorem HasNormalJumpAt.congr_eventually (hf : HasNormalJumpAt f v x j)
    (hp : (fun ζ : ℝ ↦ f (x + ζ • v)) =ᶠ[𝓝[>] 0] (fun ζ : ℝ ↦ g (x + ζ • v)))
    (hm : (fun ζ : ℝ ↦ f (x + ζ • v)) =ᶠ[𝓝[<] 0] (fun ζ : ℝ ↦ g (x + ζ • v))) :
    HasNormalJumpAt g v x j := by
  rcases hf with ⟨p, m, hfp, hfm, rfl⟩; exact ⟨p, m, hfp.congr' hp, hfm.congr' hm, rfl⟩
theorem HasNormalJumpAt.add (hf : HasNormalJumpAt f v x j₁) (hg : HasNormalJumpAt g v x j₂) :
    HasNormalJumpAt (f + g) v x (j₁ + j₂) := by
  rcases hf with ⟨p₁, m₁, hp₁, hm₁, rfl⟩; rcases hg with ⟨p₂, m₂, hp₂, hm₂, rfl⟩
  exact ⟨p₁ + p₂, m₁ + m₂, hp₁.add hp₂, hm₁.add hm₂, by ring⟩
theorem HasNormalJumpAt.sub (hf : HasNormalJumpAt f v x j₁) (hg : HasNormalJumpAt g v x j₂) :
    HasNormalJumpAt (f - g) v x (j₁ - j₂) := by
  rcases hf with ⟨p₁, m₁, hp₁, hm₁, rfl⟩; rcases hg with ⟨p₂, m₂, hp₂, hm₂, rfl⟩
  exact ⟨p₁ - p₂, m₁ - m₂, hp₁.sub hp₂, hm₁.sub hm₂, by ring⟩
theorem HasNormalJumpAt.const_mul (c : ℝ) (hf : HasNormalJumpAt f v x j) :
    HasNormalJumpAt (fun y ↦ c * f y) v x (c * j) := by
  rcases hf with ⟨p, m, hp, hm, rfl⟩; exact ⟨c * p, c * m, hp.const_mul c, hm.const_mul c, by ring⟩
end JumpOps

/-- Any function continuous at `x` has zero normal jump along every direction `v`. -/
theorem hasNormalJumpAt_of_continuousAt {f : E → ℝ} {x : E} (hf : ContinuousAt f x) (v : E) :
    HasNormalJumpAt f v x 0 :=
  have hl := tendsto_line_zero hf v
  ⟨f x, f x, hl.mono_left nhdsWithin_le_nhds, hl.mono_left nhdsWithin_le_nhds, sub_self _⟩

@[simp] theorem hasNormalJumpAt_const_iff (c : ℝ) (v x : E) (j : ℝ) :
    HasNormalJumpAt (fun _ ↦ c) v x j ↔ j = 0 :=
  ⟨fun h ↦ h.unique (hasNormalJumpAt_of_continuousAt continuousAt_const v),
    fun hj ↦ hj ▸ hasNormalJumpAt_of_continuousAt continuousAt_const v⟩

/-- Product jump rule: `⟦a · g⟧ = (aPlus - aMinus) * g(x)` when `g` is continuous at `x`. -/
theorem hasNormalJumpAt_mul_of_continuousAt {a g : E → ℝ} {v x : E} {aPlus aMinus : ℝ}
    (ha_plus : Tendsto (fun ζ : ℝ ↦ a (x + ζ • v)) (𝓝[>] 0) (𝓝 aPlus))
    (ha_minus : Tendsto (fun ζ : ℝ ↦ a (x + ζ • v)) (𝓝[<] 0) (𝓝 aMinus))
    (hg : ContinuousAt g x) : HasNormalJumpAt (fun y ↦ a y * g y) v x ((aPlus - aMinus) * g x) :=
  have hl := tendsto_line_zero hg v
  ⟨aPlus * g x, aMinus * g x, ha_plus.mul (hl.mono_left nhdsWithin_le_nhds),
    ha_minus.mul (hl.mono_left nhdsWithin_le_nhds), by ring⟩

/-- Additive flux jump equivalence: `⟦a ∂(u₁ + u₂)/∂n⟧ = 0` iff
`⟦a ∂u₁/∂n⟧ = (aMinus - aPlus) * ∂u₂/∂n(x)`. -/
theorem hasNormalJumpAt_normalFlux_add_iff {a : E → ℝ} {n : E → E} {u₁ u₂ : E → ℝ} {x : E}
    {aPlus aMinus : ℝ}
    (ha_plus : Tendsto (fun ζ : ℝ ↦ a (x + ζ • n x)) (𝓝[>] 0) (𝓝 aPlus))
    (ha_minus : Tendsto (fun ζ : ℝ ↦ a (x + ζ • n x)) (𝓝[<] 0) (𝓝 aMinus))
    (hd₂ : ContinuousAt (fun y ↦ fderiv ℝ u₂ y (n y)) x)
    (hd_plus : ∀ᶠ ζ in 𝓝[>] (0 : ℝ),
      DifferentiableAt ℝ u₁ (x + ζ • n x) ∧ DifferentiableAt ℝ u₂ (x + ζ • n x))
    (hd_minus : ∀ᶠ ζ in 𝓝[<] (0 : ℝ),
      DifferentiableAt ℝ u₁ (x + ζ • n x) ∧ DifferentiableAt ℝ u₂ (x + ζ • n x)) :
    HasNormalJumpAt (normalFlux a n (u₁ + u₂)) (n x) x 0 ↔
      HasNormalJumpAt (normalFlux a n u₁) (n x) x ((aMinus - aPlus) * fderiv ℝ u₂ x (n x)) := by
  have hc_jump : HasNormalJumpAt (normalFlux a n u₂) (n x) x
      ((aPlus - aMinus) * fderiv ℝ u₂ x (n x)) := (funext (normalFlux_def a n u₂)).symm ▸
    hasNormalJumpAt_mul_of_continuousAt ha_plus ha_minus hd₂
  have hp : (fun ζ : ℝ ↦ normalFlux a n (u₁ + u₂) (x + ζ • n x)) =ᶠ[𝓝[>] 0]
      (fun ζ : ℝ ↦ (normalFlux a n u₁ + normalFlux a n u₂) (x + ζ • n x)) :=
    hd_plus.mono fun _ ⟨hr, hc⟩ ↦ normalFlux_add hr hc
  have hm : (fun ζ : ℝ ↦ normalFlux a n (u₁ + u₂) (x + ζ • n x)) =ᶠ[𝓝[<] 0]
      (fun ζ : ℝ ↦ (normalFlux a n u₁ + normalFlux a n u₂) (x + ζ • n x)) :=
    hd_minus.mono fun _ ⟨hr, hc⟩ ↦ normalFlux_add hr hc
  refine ⟨fun htot ↦ ?_, fun hr ↦ ?_⟩
  · have h := (htot.congr_eventually (g := normalFlux a n u₁ + normalFlux a n u₂) hp hm).sub
      hc_jump
    rw [add_sub_cancel_right] at h; simpa [sub_mul, neg_sub] using h
  · have h := hr.add hc_jump
    rw [show (aMinus - aPlus) * fderiv ℝ u₂ x (n x) + (aPlus - aMinus) * fderiv ℝ u₂ x (n x) = 0 by
      ring] at h
    exact h.congr_eventually hp.symm hm.symm

/-- One-sided additive flux jump equivalence: if `u = u₀` on the `+` side and `u = u₀ + w` on the
`-` side near `x`, then `⟦a ∂u/∂n⟧ = 0 ↔ ⟦a ∂u₀/∂n⟧ = L_w`. -/
theorem hasNormalJumpAt_normalFlux_oneSidedAdd_iff {a : E → ℝ} {n : E → E}
    {u u₀ w : E → ℝ} {x : E} {L_w : ℝ}
    (hplus : ∀ᶠ ζ in 𝓝[>] (0 : ℝ), u =ᶠ[𝓝 (x + ζ • n x)] u₀)
    (hminus : ∀ᶠ ζ in 𝓝[<] (0 : ℝ), u =ᶠ[𝓝 (x + ζ • n x)] (u₀ + w) ∧
      DifferentiableAt ℝ u₀ (x + ζ • n x) ∧ DifferentiableAt ℝ w (x + ζ • n x))
    (hw_lim : Tendsto (fun ζ : ℝ ↦ normalFlux a n w (x + ζ • n x)) (𝓝[<] 0) (𝓝 L_w)) :
    HasNormalJumpAt (normalFlux a n u) (n x) x 0 ↔
      HasNormalJumpAt (normalFlux a n u₀) (n x) x L_w := by
  have heq_p : (fun ζ : ℝ ↦ normalFlux a n u (x + ζ • n x)) =ᶠ[𝓝[>] 0]
      (fun ζ : ℝ ↦ normalFlux a n u₀ (x + ζ • n x)) :=
    hplus.mono fun _ hζ ↦ normalFlux_congr_nhds rfl rfl hζ
  have heq_m : (fun ζ : ℝ ↦ normalFlux a n u (x + ζ • n x)) =ᶠ[𝓝[<] 0]
      (fun ζ : ℝ ↦ normalFlux a n u₀ (x + ζ • n x) + normalFlux a n w (x + ζ • n x)) :=
    hminus.mono fun _ ⟨hloc, h3, hw⟩ ↦ by
      dsimp only; rw [normalFlux_congr_nhds rfl rfl hloc, normalFlux_add h3 hw]
  refine ⟨fun ⟨lp, lm, hp, hm, _⟩ ↦ ⟨lp, lm - L_w, hp.congr' heq_p,
      (hm.sub hw_lim).congr' (heq_m.mono fun _ hζ ↦ by dsimp only at hζ ⊢; linarith), by linarith⟩,
    fun ⟨lp, lm, hp, hm, _⟩ ↦
      ⟨lp, lm + L_w, hp.congr' heq_p.symm, (hm.add hw_lim).congr' heq_m.symm, by linarith⟩⟩

example :
    HasNormalJumpAt (normalFlux (fun _ : ℝ ↦ 1) (fun _ ↦ 1) (fun x : ℝ ↦ x ^ 2)) 1 0 0 ∧
      ¬HasNormalJumpAt (normalFlux (fun _ : ℝ ↦ 1) (fun _ ↦ 1) (fun x : ℝ ↦ x ^ 2)) 1 0 1 := by
  have hflux : normalFlux (fun _ : ℝ ↦ 1) (fun _ ↦ 1) (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    funext x; simp [normalFlux_def, (by simpa using hasDerivAt_pow 2 x :
      HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x).deriv]
  have h0 : HasNormalJumpAt (normalFlux (fun _ : ℝ ↦ 1) (fun _ ↦ 1) (fun x : ℝ ↦ x ^ 2)) 1 0 0 :=
    hflux ▸ hasNormalJumpAt_of_continuousAt (by fun_prop : ContinuousAt (fun x : ℝ ↦ 2 * x) 0) 1
  exact ⟨h0, fun h1 ↦ by have h := h0.unique h1; norm_num at h⟩

example :
    HasNormalJumpAt (normalFlux (fun _ : ℝ ↦ 1) (fun _ ↦ 1) (fun x : ℝ ↦ |x|)) 1 0 2 ∧
      ¬HasNormalJumpAt (normalFlux (fun _ : ℝ ↦ 1) (fun _ ↦ 1) (fun x : ℝ ↦ |x|)) 1 0 0 := by
  have h2 : HasNormalJumpAt (normalFlux (fun _ : ℝ ↦ 1) (fun _ ↦ 1) (fun x : ℝ ↦ |x|)) 1 0 2 := by
    refine ⟨1, -1, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_, by norm_num⟩
    · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
      have hfd : HasDerivAt (fun y : ℝ ↦ |y|) 1 ζ := (hasDerivAt_id ζ).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hζ) fun _ hy ↦ abs_of_pos hy)
      simp [normalFlux_def, hfd.deriv]
    · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ < 0)
      have hfd : HasDerivAt (fun y : ℝ ↦ |y|) (-1) ζ := (hasDerivAt_id ζ).neg.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hζ) fun _ hy ↦ abs_of_neg hy)
      simp [normalFlux_def, hfd.deriv]
  exact ⟨h2, fun h0 ↦ by have h := h2.unique h0; norm_num at h⟩

/-- Piecewise-constant coefficient jump on `ℝ`: `id` with jump from `aMinus` to `aPlus`. -/
theorem hasNormalJumpAt_normalFlux_piecewise_coeff (aMinus aPlus : ℝ) :
    HasNormalJumpAt
      (normalFlux (fun x : ℝ ↦ if 0 < x then aPlus else aMinus) (fun _ ↦ 1) id) 1 0
      (aPlus - aMinus) := by
  rw [show normalFlux (fun x : ℝ ↦ if 0 < x then aPlus else aMinus) (fun _ ↦ 1) id =
      fun x : ℝ ↦ if 0 < x then aPlus else aMinus by
    funext x; rw [normalFlux_def, fderiv_id, ContinuousLinearMap.id_apply, mul_one]]
  refine ⟨aPlus, aMinus, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_, rfl⟩
  · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ) using by simp [hζ]
  · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ < 0) using by simp [not_lt.mpr hζ.le]
end NormalFluxAndJump

/-! ### 3. Bilateral `L^∞`-bounded closed convex Sobolev subset -/

section BilateralBoundSet
/-- The set of `Lᵖ` functions taking values a.e. in `[α, β]` is closed in `Lᵖ(ν)`. -/
theorem isClosed_ae_mem_Icc_Lp {α_sp : Type*} [MeasurableSpace α_sp] {ν : Measure α_sp}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (α β : ℝ) :
    IsClosed {f : Lp ℝ p ν | ∀ᵐ x ∂ν, α ≤ f x ∧ f x ≤ β} := by
  refine IsSeqClosed.isClosed fun u f hu hlim ↦ ?_
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun k ↦ hu (ns k), hns] with x hkx hconv
  exact ⟨ge_of_tendsto hconv (Eventually.of_forall fun k ↦ (hkx k).1),
    le_of_tendsto hconv (Eventually.of_forall fun k ↦ (hkx k).2)⟩

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Bilateral `L^∞`-bounded closed convex Sobolev box subset:
`{v ∈ W^{1,p}(Ω, μ) | α ≤ v ≤ β a.e. on Ω ∧ v - g ∈ W^{1,p}_0(Ω, μ)}`. -/
def bilateralBoundSet (g : W1p mu Omega p) (α β : ℝ) : Set (W1p mu Omega p) :=
  {v | (∀ᵐ x ∂mu.restrict Omega, α ≤ W1p.value v x ∧ W1p.value v x ≤ β) ∧
    v - g ∈ w1p0Submodule mu Omega p}

@[grind =] theorem mem_bilateralBoundSet_iff {g : W1p mu Omega p} {α β : ℝ}
    {v : W1p mu Omega p} : v ∈ bilateralBoundSet g α β ↔
      (∀ᵐ x ∂mu.restrict Omega, α ≤ W1p.value v x ∧ W1p.value v x ≤ β) ∧
        v - g ∈ w1p0Submodule mu Omega p := by rw [bilateralBoundSet]; rfl
theorem sub_mem_w1p0Submodule_of_mem_bilateralBoundSet {g : W1p mu Omega p} {α β : ℝ}
    {u v : W1p mu Omega p} (hu : u ∈ bilateralBoundSet g α β) (hv : v ∈ bilateralBoundSet g α β) :
    u - v ∈ w1p0Submodule mu Omega p := by
  rw [show u - v = (u - g) - (v - g) by abel]; exact (w1p0Submodule mu Omega p).sub_mem hu.2 hv.2
/-- The bilateral `L^∞`-bounded Sobolev set `bilateralBoundSet g α β` is convex. -/
theorem convex_bilateralBoundSet (g : W1p mu Omega p) (α β : ℝ) :
    Convex ℝ (bilateralBoundSet g α β) := by
  intro u hu v hv a b ha hb hab; refine ⟨?_, ?_⟩
  · filter_upwards [hu.1, hv.1, W1p.value_add_ae (a • u) (b • v),
      W1p.value_smul_ae a u, W1p.value_smul_ae b v] with x hux hvx hadd hsmu hsmv
    rw [hadd, Pi.add_apply, hsmu, Pi.smul_apply, smul_eq_mul, hsmv, Pi.smul_apply, smul_eq_mul]
    have hα : a * α + b * α = α := by linear_combination α * hab
    have hβ : a * β + b * β = β := by linear_combination β * hab
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hux.1 ha, mul_le_mul_of_nonneg_left hvx.1 hb],
      by linarith [mul_le_mul_of_nonneg_left hux.2 ha, mul_le_mul_of_nonneg_left hvx.2 hb]⟩
  · rw [show a • u + b • v - g = a • (u - g) + b • (v - g) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]]
    exact (w1p0Submodule mu Omega p).add_mem
      ((w1p0Submodule mu Omega p).smul_mem a hu.2) ((w1p0Submodule mu Omega p).smul_mem b hv.2)
/-- The bilateral `L^∞`-bounded Sobolev set `bilateralBoundSet g α β` is closed in `W^{1,p}`. -/
theorem isClosed_bilateralBoundSet (g : W1p mu Omega p) (α β : ℝ) :
    IsClosed (bilateralBoundSet g α β) := by
  rw [show bilateralBoundSet g α β =
      (W1p.value ⁻¹' {f : Lp ℝ p (mu.restrict Omega) |
          ∀ᵐ x ∂mu.restrict Omega, α ≤ f x ∧ f x ≤ β}) ∩
      ((fun v : W1p mu Omega p ↦ v - g) ⁻¹' (w1p0Submodule mu Omega p : Set _)) by
    ext v; simp [mem_bilateralBoundSet_iff]]
  exact ((isClosed_ae_mem_Icc_Lp α β).preimage W1p.value.continuous).inter
    ((w1p0Submodule mu Omega p).isClosed.preimage (continuous_sub_right g))
theorem self_mem_bilateralBoundSet_of_ae {g : W1p mu Omega p} {α β : ℝ}
    (hg : ∀ᵐ x ∂mu.restrict Omega, α ≤ W1p.value g x ∧ W1p.value g x ≤ β) :
    g ∈ bilateralBoundSet g α β := ⟨hg, by rw [sub_self]; exact (w1p0Submodule mu Omega p).zero_mem⟩
theorem bilateralBoundSet_nonempty_of_ae {g : W1p mu Omega p} {α β : ℝ}
    (hg : ∀ᵐ x ∂mu.restrict Omega, α ≤ W1p.value g x ∧ W1p.value g x ≤ β) :
    (bilateralBoundSet g α β).Nonempty := ⟨g, self_mem_bilateralBoundSet_of_ae hg⟩
/-- Stampacchia clamping maps `w1p0Submodule` into `bilateralBoundSet g α β` when `α ≤ 0 ≤ β`. -/
theorem clamp_mem_bilateralBoundSet_of_mem_w1p0 (hp : p ≠ ∞) {g u : W1p mu Omega p}
    {α β : ℝ} (hα : α ≤ 0) (hβ : 0 ≤ β)
    (hg : g ∈ w1p0Submodule mu Omega p) (hu : u ∈ w1p0Submodule mu Omega p) :
    W1p.clamp hp hα hβ u ∈ bilateralBoundSet g α β := by
  refine ⟨?_, (w1p0Submodule mu Omega p).sub_mem (W1p.clamp_mem_w1p0Submodule hp hα hβ hu) hg⟩
  filter_upwards [W1p.value_clamp_ae hp hα hβ u] with x hx
  rw [hx]; exact ⟨le_min (le_max_right _ _) (hα.trans hβ), min_le_right _ _⟩
/-- On any nonempty open domain `Ω`, if `β < α`, then `bilateralBoundSet g α β = ∅`. -/
theorem bilateralBoundSet_eq_empty_of_lt (hΩ : (Omega : Set E).Nonempty)
    (g : W1p mu Omega p) {α β : ℝ} (h : β < α) : bilateralBoundSet g α β = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro v hv
  have hne : mu.restrict (Omega : Set E) ≠ 0 := fun hz ↦ (Omega.isOpen.measure_pos mu hΩ).ne'
    (by simpa [Measure.restrict_apply_univ] using congrArg (fun m : Measure E ↦ m univ) hz)
  have : (ae (mu.restrict (Omega : Set E))).NeBot := ae_neBot.mpr hne
  obtain ⟨_, hx⟩ := hv.1.exists; linarith [hx.1, hx.2]

example :
    (0 : W1p (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2) ∈
        bilateralBoundSet (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) (-1) 1 ∧
      bilateralBoundSet (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) 1 (-1) = ∅ := by
  refine ⟨self_mem_bilateralBoundSet_of_ae ?_,
    bilateralBoundSet_eq_empty_of_lt ⟨0, Set.mem_univ _⟩ 0 (by norm_num)⟩
  rw [show W1p.value (0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin 3))) 2) = 0 from map_zero _]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict
    ((⊤ : Opens (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))))] with x hx
  rw [hx]; norm_num
end BilateralBoundSet

/-! ### 4. Monotone `sinh` reaction form and scalar Taylor bounds -/

section ReactionForms
variable {E : Type*} [MeasurableSpace E] {mu : Measure E} {Omega : Set E}

/-- Hyperbolic sine reaction pairing `∫ x in Omega, κ x * Real.sinh (u x + c_s x) * v x ∂mu`.
Bochner integration defaults to `0` when non-integrable; theorems carry `Integrable` guards. -/
def sinhReactionForm (mu : Measure E) (Omega : Set E) (κ u c_s v : E → ℝ) : ℝ :=
  ∫ x in Omega, κ x * Real.sinh (u x + c_s x) * v x ∂mu

theorem sinhReactionForm_def (mu : Measure E) (Omega : Set E) (κ u c_s v : E → ℝ) :
    sinhReactionForm mu Omega κ u c_s v =
      ∫ x in Omega, κ x * Real.sinh (u x + c_s x) * v x ∂mu := by rw [sinhReactionForm]
@[simp, grind =] theorem sinhReactionForm_zero_kappa (mu : Measure E) (Omega : Set E)
    (u c_s v : E → ℝ) : sinhReactionForm mu Omega 0 u c_s v = 0 := by simp [sinhReactionForm_def]
@[simp, grind =] theorem sinhReactionForm_zero_test (mu : Measure E) (Omega : Set E)
    (κ u c_s : E → ℝ) : sinhReactionForm mu Omega κ u c_s 0 = 0 := by simp [sinhReactionForm_def]
theorem sinhReactionForm_add_test {κ u c_s v₁ v₂ : E → ℝ}
    (hv₁ : Integrable (fun x ↦ κ x * Real.sinh (u x + c_s x) * v₁ x) (mu.restrict Omega))
    (hv₂ : Integrable (fun x ↦ κ x * Real.sinh (u x + c_s x) * v₂ x) (mu.restrict Omega)) :
    sinhReactionForm mu Omega κ u c_s (v₁ + v₂) =
      sinhReactionForm mu Omega κ u c_s v₁ + sinhReactionForm mu Omega κ u c_s v₂ := by
  rw [sinhReactionForm_def, sinhReactionForm_def, sinhReactionForm_def, ← integral_add hv₁ hv₂]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_add])
theorem sinhReactionForm_smul_test (mu : Measure E) (Omega : Set E) (κ u c_s v : E → ℝ) (a : ℝ) :
    sinhReactionForm mu Omega κ u c_s (a • v) = a * sinhReactionForm mu Omega κ u c_s v := by
  rw [sinhReactionForm_def, sinhReactionForm_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Pi.smul_apply, mul_left_comm])
theorem sinhReactionForm_congr_ae {κ κ' u u' c_s c_s' v v' : E → ℝ}
    (hκ : κ =ᵐ[mu.restrict Omega] κ') (hu : u =ᵐ[mu.restrict Omega] u')
    (hc : c_s =ᵐ[mu.restrict Omega] c_s') (hv : v =ᵐ[mu.restrict Omega] v') :
    sinhReactionForm mu Omega κ u c_s v = sinhReactionForm mu Omega κ' u' c_s' v' := by
  rw [sinhReactionForm_def, sinhReactionForm_def]; refine integral_congr_ae ?_
  filter_upwards [hκ, hu, hc, hv] with _ h1 h2 h3 h4; rw [h1, h2, h3, h4]

/-- Pointwise monotonicity for a nonnegative weight `k` and a monotone nonlinearity `φ`. -/
theorem mul_monotone_sub_mul_sub_nonneg {φ : ℝ → ℝ} (hφ : Monotone φ) {k : ℝ} (hk : 0 ≤ k)
    (u v c : ℝ) : 0 ≤ k * (φ (u + c) - φ (v + c)) * (u - v) := by
  rw [mul_assoc]; refine mul_nonneg hk ?_
  rcases le_total u v with huv | hvu
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hφ (by linarith))) (sub_nonpos.mpr huv)
  · exact mul_nonneg (sub_nonneg.mpr (hφ (by linarith))) (sub_nonneg.mpr hvu)

theorem mul_sinh_sub_mul_sub_nonneg {k : ℝ} (hk : 0 ≤ k) (u v c : ℝ) :
    0 ≤ k * (Real.sinh (u + c) - Real.sinh (v + c)) * (u - v) :=
  mul_monotone_sub_mul_sub_nonneg Real.sinh_strictMono.monotone hk u v c

/-- Integral monotonicity for any monotone `φ : ℝ → ℝ` under explicit integrability guards. -/
theorem integral_monotone_sub_mul_sub_nonneg {φ : ℝ → ℝ} (hφ : Monotone φ) {κ u v c_s : E → ℝ}
    (hκ : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x)
    (hu : Integrable (fun x ↦ κ x * φ (u x + c_s x) * (u x - v x)) (mu.restrict Omega))
    (hv : Integrable (fun x ↦ κ x * φ (v x + c_s x) * (u x - v x)) (mu.restrict Omega)) :
    0 ≤ (∫ x in Omega, κ x * φ (u x + c_s x) * (u x - v x) ∂mu) -
      ∫ x in Omega, κ x * φ (v x + c_s x) * (u x - v x) ∂mu := by
  rw [← integral_sub hu hv]
  refine integral_nonneg_of_ae (hκ.mono fun x hkx ↦ ?_); dsimp only
  have hpt : κ x * φ (u x + c_s x) * (u x - v x) - κ x * φ (v x + c_s x) * (u x - v x) =
      κ x * (φ (u x + c_s x) - φ (v x + c_s x)) * (u x - v x) := by ring
  simpa only [Pi.zero_apply, hpt] using mul_monotone_sub_mul_sub_nonneg hφ hkx (u x) (v x) (c_s x)
theorem sinhReactionForm_sub_self_nonneg {κ u v c_s : E → ℝ}
    (hκ : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x)
    (hu : Integrable (fun x ↦ κ x * Real.sinh (u x + c_s x) * (u x - v x)) (mu.restrict Omega))
    (hv : Integrable (fun x ↦ κ x * Real.sinh (v x + c_s x) * (u x - v x)) (mu.restrict Omega)) :
    0 ≤ sinhReactionForm mu Omega κ u c_s (u - v) -
      sinhReactionForm mu Omega κ v c_s (u - v) := by
  rw [sinhReactionForm_def, sinhReactionForm_def]; simp only [Pi.sub_apply]
  exact integral_monotone_sub_mul_sub_nonneg Real.sinh_strictMono.monotone hκ hu hv
end ReactionForms
section SinhCalculus
private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ s : ℝ, HasDerivAt f (f' s) s) (hnn : ∀ s : ℝ, 0 ≤ s → 0 ≤ f' s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t :=
  hf0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hderiv s).deriv]; exact hnn s (le_of_lt (by simpa [interior_Ici] using hs)))
    self_mem_Ici ht ht
/-- Derivative of `t ↦ Real.sinh (u + t * w)` at any `s : ℝ`. -/
theorem hasDerivAt_sinh_add_mul (u w s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (u + t * w)) (Real.cosh (u + s * w) * w) s :=
  (by simpa using (hasDerivAt_const s u).fun_add ((hasDerivAt_id' s).mul_const w) :
    HasDerivAt (fun t : ℝ ↦ u + t * w) w s).sinh
/-- Sharp global Taylor remainder bound for `Real.sinh`:
`|Real.sinh t - t| ≤ (1 / 2) * Real.sinh |t| * t ^ 2` for all `t : ℝ`. -/
theorem abs_sinh_sub_self_le_half_sinh_mul_sq (t : ℝ) :
    |Real.sinh t - t| ≤ (1 / 2) * Real.sinh |t| * t ^ 2 := by
  have heq : |Real.sinh t - t| = Real.sinh |t| - |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr ht))]
    · rw [abs_of_nonpos ht,
        show Real.sinh t - t = -(Real.sinh (-t) - (-t)) by rw [Real.sinh_neg]; ring,
        abs_neg,
        abs_of_nonneg (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr (neg_nonneg.mpr ht)))]
  rw [heq, ← sq_abs t]
  set g' : ℝ → ℝ := fun s ↦ (1 / 2) * Real.cosh s * s ^ 2 + Real.sinh s * s - (Real.cosh s - 1)
  have hg'_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ g' s := fun s hs ↦ nonneg_of_hasDerivAt_nonneg (f := g')
    (f' := fun r ↦ 2 * r * Real.cosh r + (1 / 2) * r ^ 2 * Real.sinh r) (by simp [g'])
    (fun r ↦ (((((Real.hasDerivAt_cosh r).const_mul (1 / 2 : ℝ)).fun_mul
        (by simpa using hasDerivAt_pow 2 r)).fun_add
      ((Real.hasDerivAt_sinh r).fun_mul (hasDerivAt_id' r))).fun_sub
      ((Real.hasDerivAt_cosh r).fun_sub (hasDerivAt_const r (1 : ℝ)))).congr_deriv (by ring))
    (fun r hr ↦ by have := (Real.cosh_pos r).le; have := Real.sinh_nonneg_iff.mpr hr; positivity) hs
  exact sub_nonneg.mp (nonneg_of_hasDerivAt_nonneg
    (f := fun s ↦ (1 / 2) * Real.sinh s * s ^ 2 - (Real.sinh s - s)) (f' := g') (by simp)
    (fun r ↦ ((((Real.hasDerivAt_sinh r).const_mul (1 / 2 : ℝ)).fun_mul
        (by simpa using hasDerivAt_pow 2 r)).fun_sub
      ((Real.hasDerivAt_sinh r).fun_sub (hasDerivAt_id' r))).congr_deriv (by dsimp [g']; ring))
    hg'_nn (abs_nonneg t))
end SinhCalculus

/-! ### 5. Uniqueness of weak solutions for monotone semilinear elliptic problems -/
section WeakUniqueness
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- Abstract uniqueness of weak solutions to `a(u, v) + ∫_Ω κ φ(u + c_s) v = ℓ(v)` for a
subtractive form `a` strictly positive on nonzero elements of `w1p0Submodule`, a monotone `φ`,
and a nonnegative weight `κ`. -/
theorem eq_of_monotone_weak_eq {a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ} {φ : ℝ → ℝ}
    (hφ : Monotone φ) {κ c_s : E → ℝ} {ℓ : W1p mu Omega 2 → ℝ} {u₁ u₂ : W1p mu Omega 2}
    (hdiff : u₁ - u₂ ∈ w1p0Submodule mu Omega 2)
    (hsub_a : ∀ w₁ w₂ v, a (w₁ - w₂) v = a w₁ v - a w₂ v)
    (hpos : ∀ w ∈ w1p0Submodule mu Omega 2, w ≠ 0 → 0 < a w w)
    (hκ : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x)
    (hint₁ : Integrable (fun x ↦ κ x * φ (W1p.value u₁ x + c_s x) * W1p.value (u₁ - u₂) x)
      (mu.restrict Omega))
    (hint₂ : Integrable (fun x ↦ κ x * φ (W1p.value u₂ x + c_s x) * W1p.value (u₁ - u₂) x)
      (mu.restrict Omega))
    (hsol₁ : ∀ v ∈ w1p0Submodule mu Omega 2,
      a u₁ v + ∫ x in Omega, κ x * φ (W1p.value u₁ x + c_s x) * W1p.value v x ∂mu = ℓ v)
    (hsol₂ : ∀ v ∈ w1p0Submodule mu Omega 2,
      a u₂ v + ∫ x in Omega, κ x * φ (W1p.value u₂ x + c_s x) * W1p.value v x ∂mu = ℓ v) :
    u₁ = u₂ := by
  by_contra hne; set w := u₁ - u₂
  have hv_sub : (⇑(W1p.value w) : E → ℝ) =ᵐ[mu.restrict Omega]
      ⇑(W1p.value u₁) - ⇑(W1p.value u₂) := W1p.value_sub_ae u₁ u₂
  have hi (u : W1p mu Omega 2) :
      ∫ x in Omega, κ x * φ (W1p.value u x + c_s x) * W1p.value w x ∂mu =
      ∫ x in Omega, κ x * φ (W1p.value u x + c_s x) * (W1p.value u₁ x - W1p.value u₂ x) ∂mu :=
    integral_congr_ae (hv_sub.mono fun _ hx ↦ by simp only [hx, Pi.sub_apply])
  have hmono := integral_monotone_sub_mul_sub_nonneg (u := W1p.value u₁) (v := W1p.value u₂)
    (c_s := c_s) hφ hκ (hint₁.congr (hv_sub.mono fun _ hx ↦ by simp only [hx, Pi.sub_apply]))
    (hint₂.congr (hv_sub.mono fun _ hx ↦ by simp only [hx, Pi.sub_apply]))
  have ha_sub : a w w + ((∫ x in Omega, κ x * φ (W1p.value u₁ x + c_s x) * W1p.value w x ∂mu) -
      ∫ x in Omega, κ x * φ (W1p.value u₂ x + c_s x) * W1p.value w x ∂mu) = 0 := by
    rw [hsub_a]; linarith [hsol₁ w hdiff, hsol₂ w hdiff]
  linarith [hpos w hdiff (sub_ne_zero.mpr hne), hi u₁, hi u₂]
end WeakUniqueness

section EuclideanWeak
variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- Uniqueness of weak solutions to `energyFormH1 a b c u v + sinhReactionForm ... = ℓ v` on
`bilateralBoundSet g α β` under explicit coercivity `C > 0` on `w1p0Submodule`. -/
theorem eq_of_energyFormH1_add_sinhReactionForm_eq {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {C : ℝ} (hC : 0 < C)
    (hcoer : ∀ w ∈ w1p0Submodule mu Omega 2, C * ‖w‖ ^ 2 ≤ energyFormH1 a b c w w)
    {κ c_s : EuclideanSpace ℝ ι → ℝ} {ℓ : W1p mu Omega 2 → ℝ}
    (hκ : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x) {g u₁ u₂ : W1p mu Omega 2} {α β : ℝ}
    (hu₁ : u₁ ∈ bilateralBoundSet g α β) (hu₂ : u₂ ∈ bilateralBoundSet g α β)
    (hint₁ : Integrable (fun x ↦ κ x * Real.sinh (W1p.value u₁ x + c_s x) * W1p.value (u₁ - u₂) x)
      (mu.restrict Omega))
    (hint₂ : Integrable (fun x ↦ κ x * Real.sinh (W1p.value u₂ x + c_s x) * W1p.value (u₁ - u₂) x)
      (mu.restrict Omega))
    (hsol₁ : ∀ v ∈ w1p0Submodule mu Omega 2, energyFormH1 a b c u₁ v +
      sinhReactionForm mu Omega κ (W1p.value u₁) c_s (W1p.value v) = ℓ v)
    (hsol₂ : ∀ v ∈ w1p0Submodule mu Omega 2, energyFormH1 a b c u₂ v +
      sinhReactionForm mu Omega κ (W1p.value u₂) c_s (W1p.value v) = ℓ v) : u₁ = u₂ :=
  eq_of_monotone_weak_eq Real.sinh_strictMono.monotone
    (sub_mem_w1p0Submodule_of_mem_bilateralBoundSet hu₁ hu₂)
    (fun w₁ w₂ v ↦ energyFormH1_sub_left hcoeff w₁ v w₂)
    (fun w hw hw0 ↦ lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos (norm_pos_iff.mpr hw0)))
      (hcoer w hw)) hκ hint₁ hint₂
    (fun v hv ↦ by simpa only [sinhReactionForm_def] using hsol₁ v hv)
    (fun v hv ↦ by simpa only [sinhReactionForm_def] using hsol₂ v hv)

/-! ### 6. Additive weak elliptic splittings and Gâteaux Jacobian -/

/-- Additive weak splitting equivalence for `u = u₁ + u₂` in `W^{1,2}(Ω, μ)`. -/
theorem additiveSplit_weak_iff {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    {κ : EuclideanSpace ℝ ι → ℝ} {u₁ u₂ v : W1p mu Omega 2} {rhs : ℝ} :
    energyFormH1 a b c (u₁ + u₂) v +
        sinhReactionForm mu Omega κ (W1p.value (u₁ + u₂)) 0 (W1p.value v) = rhs ↔
      energyFormH1 a b c u₁ v +
        sinhReactionForm mu Omega κ (W1p.value u₁) (W1p.value u₂) (W1p.value v) =
        rhs - energyFormH1 a b c u₂ v := by
  have hreac : sinhReactionForm mu Omega κ (W1p.value (u₁ + u₂)) 0 (W1p.value v) =
      sinhReactionForm mu Omega κ (W1p.value u₁) (W1p.value u₂) (W1p.value v) :=
    (sinhReactionForm_def ..).trans ((integral_congr_ae ((W1p.value_add_ae u₁ u₂).mono fun _ hx ↦
      by rw [hx, Pi.add_apply, Pi.zero_apply, add_zero])).trans (sinhReactionForm_def ..).symm)
  rw [energyFormH1_add_left hcoeff u₁ v u₂, hreac]; constructor <;> intro h <;> linarith

/-- Coefficient-difference weak splitting equivalence: if `energyFormH1 a₀ 0 0 u₂ v = rhs`,
the weak equation for `u₁ + u₂` equals the shifted problem with load `-energyFormH1 (a - a₀)`. -/
theorem additiveSplit_coeffDiff_iff {a a₀ : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : MemLp (fun x ↦ energyIntegrand (a x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Omega))
    (ha₀ : MemLp (fun x ↦ energyIntegrand (a₀ x) ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x)
      ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤ (mu.restrict Omega))
    {κ : EuclideanSpace ℝ ι → ℝ} {u₁ u₂ v : W1p mu Omega 2} {rhs : ℝ}
    (haux : energyFormH1 a₀ 0 0 u₂ v = rhs) :
    energyFormH1 a 0 0 (u₁ + u₂) v +
        sinhReactionForm mu Omega κ (W1p.value (u₁ + u₂)) 0 (W1p.value v) = rhs ↔
      energyFormH1 a 0 0 u₁ v +
        sinhReactionForm mu Omega κ (W1p.value u₁) (W1p.value u₂) (W1p.value v) =
        -energyFormH1 (a - a₀) 0 0 u₂ v := by
  rw [additiveSplit_weak_iff ha, show energyFormH1 (a - a₀) 0 0 u₂ v =
    energyFormH1 a 0 0 u₂ v - energyFormH1 a₀ 0 0 u₂ v by
      simpa only [sub_self] using energyFormH1_sub ha ha₀ u₂ v, haux]
  constructor <;> intro h <;> linarith
end EuclideanWeak
section SplittingAndJacobian
/-- When `κ = 0` a.e. inside a subdomain `S`, adding a perturbation supported on `S` does not
change `sinhReactionForm`. -/
theorem sinhReactionForm_add_indicator_eq {E : Type*} [MeasurableSpace E]
    {mu : Measure E} {Omega S : Set E} {κ u w v : E → ℝ}
    (hκ : ∀ᵐ x ∂mu.restrict Omega, x ∈ S → κ x = 0) :
    sinhReactionForm mu Omega κ (fun x ↦ u x + S.indicator w x) 0 v =
      sinhReactionForm mu Omega κ u 0 v := by
  rw [sinhReactionForm_def, sinhReactionForm_def]
  refine integral_congr_ae (hκ.mono fun x hkx ↦ ?_); dsimp only
  by_cases hx : x ∈ S <;> [simp [hkx hx]; simp [Set.indicator_of_notMem hx]]
/-- Decoupling equivalence for an additive weak system on two test sets containing `0`. -/
theorem decoupled_weak_system_iff {H V : Type*} [Zero H] [Zero V]
    {W₀ : Set H} {V₀ : Set V} (hW₀ : (0 : H) ∈ W₀) (hV₀ : (0 : V) ∈ V₀)
    {f₁ f₂ : V → ℝ} {f₀ : H → ℝ} {g : V → ℝ}
    (hf₁ : f₁ 0 = 0) (hf₂ : f₂ 0 = 0) (hf₀ : f₀ 0 = 0) (hg : g 0 = 0) :
    (∀ w ∈ W₀, ∀ v ∈ V₀, f₁ v + f₂ v + f₀ w = g v) ↔
      (∀ w ∈ W₀, f₀ w = 0) ∧ (∀ v ∈ V₀, f₁ v + f₂ v = g v) := by
  refine ⟨fun h ↦ ⟨fun w hw ↦ ?_, fun v hv ↦ ?_⟩,
    fun ⟨hm, h3⟩ w hw v hv ↦ by rw [hm w hw, h3 v hv, add_zero]⟩
  · have := h w hw 0 hV₀; rw [hf₁, hf₂, hg] at this; linarith
  · have := h 0 hW₀ v hv; rw [hf₀] at this; linarith
section GateauxJacobian
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
/-- Weak semilinear `sinh` residual `⟨R(u), v⟩ = ℓ(v) - (a(u, v) + ∫_Ω κ sinh(u + c_s) v)`. -/
def sinhWeakResidual (a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ) (κ c_s : E → ℝ)
    (ℓ : W1p mu Omega 2 → ℝ) (u v : W1p mu Omega 2) : ℝ :=
  ℓ v - (a u v + sinhReactionForm mu Omega κ (W1p.value u) c_s (W1p.value v))
theorem sinhWeakResidual_def (a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ) (κ c_s : E → ℝ)
    (ℓ : W1p mu Omega 2 → ℝ) (u v : W1p mu Omega 2) : sinhWeakResidual a κ c_s ℓ u v =
      ℓ v - (a u v + sinhReactionForm mu Omega κ (W1p.value u) c_s (W1p.value v)) := by
  rw [sinhWeakResidual]
@[simp, grind =] theorem sinhWeakResidual_eq_zero_iff (a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ)
    (κ c_s : E → ℝ) (ℓ : W1p mu Omega 2 → ℝ) (u v : W1p mu Omega 2) :
    sinhWeakResidual a κ c_s ℓ u v = 0 ↔
      a u v + sinhReactionForm mu Omega κ (W1p.value u) c_s (W1p.value v) = ℓ v := by
  rw [sinhWeakResidual_def, sub_eq_zero, eq_comm]
/-- Linearized Gâteaux Jacobian `⟨DR(u) w, v⟩ = -a(w, v) - ∫_Ω κ cosh(u + c_s) w v`. -/
def sinhJacobianForm (a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ) (κ c_s : E → ℝ)
    (u w v : W1p mu Omega 2) : ℝ :=
  -a w v - ∫ x in Omega, κ x * Real.cosh (W1p.value u x + c_s x) * W1p.value w x * W1p.value v x ∂mu
theorem sinhJacobianForm_def (a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ) (κ c_s : E → ℝ)
    (u w v : W1p mu Omega 2) : sinhJacobianForm a κ c_s u w v = -a w v - ∫ x in Omega,
      κ x * Real.cosh (W1p.value u x + c_s x) * W1p.value w x * W1p.value v x ∂mu := by
  rw [sinhJacobianForm]
/-- Genuine Gâteaux derivative of `s ↦ sinhWeakResidual a κ c_s ℓ (u + s • w) v` at `s = 0` via
dominated convergence. -/
theorem hasDerivAt_sinhWeakResidual_zero {a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ}
    {κ c_s bound : E → ℝ} {ℓ : W1p mu Omega 2 → ℝ} {u w v : W1p mu Omega 2} {δ : ℝ} (hδ : 0 < δ)
    (haff : ∀ s : ℝ, a (u + s • w) v = a u v + s * a w v)
    (hκ_m : AEStronglyMeasurable κ (mu.restrict Omega))
    (hc_m : AEStronglyMeasurable c_s (mu.restrict Omega))
    (hint0 : Integrable (fun x ↦ κ x * Real.sinh (W1p.value u x + c_s x) * W1p.value v x)
      (mu.restrict Omega)) (hbound_int : Integrable bound (mu.restrict Omega))
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      ‖κ x * Real.cosh (W1p.value u x + s * W1p.value w x + c_s x) *
          W1p.value w x * W1p.value v x‖ ≤ bound x) :
    HasDerivAt (fun s : ℝ ↦ sinhWeakResidual a κ c_s ℓ (u + s • w) v)
      (sinhJacobianForm a κ c_s u w v) 0 := by
  set F : ℝ → E → ℝ := fun s x ↦
    κ x * Real.sinh (W1p.value u x + s * W1p.value w x + c_s x) * W1p.value v x
  set F' : ℝ → E → ℝ := fun s x ↦
    κ x * Real.cosh (W1p.value u x + s * W1p.value w x + c_s x) * W1p.value w x * W1p.value v x
  have hu_m := (Lp.memLp (W1p.value u)).aestronglyMeasurable
  have hw_m := (Lp.memLp (W1p.value w)).aestronglyMeasurable
  have hv_m := (Lp.memLp (W1p.value v)).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂mu.restrict Omega, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (F · x) (F' s x) s := Eventually.of_forall fun x s _ ↦ by
    have hd := hasDerivAt_sinh_add_mul (W1p.value u x + c_s x) (W1p.value w x) s
    rw [show (fun t : ℝ ↦ F t x) = fun t ↦
        (κ x * Real.sinh (W1p.value u x + c_s x + t * W1p.value w x)) * W1p.value v x from by
      funext t; simp only [F]; ring_nf]
    exact ((hd.const_mul (κ x)).mul_const (W1p.value v x)).congr_deriv (by dsimp [F']; ring_nf)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ)
    (Eventually.of_forall fun s ↦ (hκ_m.mul (Real.continuous_sinh.comp_aestronglyMeasurable
      ((hu_m.add (hw_m.const_mul s)).add hc_m))).mul hv_m)
    (hint0.congr (Eventually.of_forall fun _ ↦ by dsimp only [F]; simp))
    (((hκ_m.mul (Real.continuous_cosh.comp_aestronglyMeasurable
      ((hu_m.add (hw_m.const_mul 0)).add hc_m))).mul hw_m).mul hv_m)
    hbound hbound_int hdiff).2
  have hres_eq : (fun s : ℝ ↦ sinhWeakResidual a κ c_s ℓ (u + s • w) v) =
      fun s : ℝ ↦ ℓ v - (a u v + s * a w v + ∫ x in Omega, F s x ∂mu) := by
    funext s; rw [sinhWeakResidual_def, haff s, sinhReactionForm_def]; congr 2
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_add_ae u (s • w), W1p.value_smul_ae s w] with x hadd hsm
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
  rw [hres_eq, sinhJacobianForm_def, show ∫ x in Omega,
      κ x * Real.cosh (W1p.value u x + c_s x) * W1p.value w x * W1p.value v x ∂mu =
      ∫ x in Omega, F' 0 x ∂mu from integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [F'])]
  have hlin : HasDerivAt (fun s : ℝ ↦ a u v + s * a w v) (a w v) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (a u v)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (a w v))
  exact ((hasDerivAt_const (0 : ℝ) (ℓ v)).fun_sub (hlin.fun_add hderiv_int)).congr_deriv (by ring)

/-- Coercivity lower bound `-⟨DR(u) w, w⟩ ≥ a(w, w)` whenever `κ ≥ 0` a.e. -/
theorem neg_sinhJacobianForm_ge {a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ}
    {κ c_s : E → ℝ} (u w : W1p mu Omega 2) (hκ : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x) :
    a w w ≤ -sinhJacobianForm a κ c_s u w w := by
  rw [sinhJacobianForm_def]
  have hint : 0 ≤ ∫ x in Omega,
      κ x * Real.cosh (W1p.value u x + c_s x) * W1p.value w x * W1p.value w x ∂mu :=
    integral_nonneg_of_ae (hκ.mono fun x hkx ↦ by
      dsimp only; rw [show κ x * Real.cosh (W1p.value u x + c_s x) * W1p.value w x *
        W1p.value w x = κ x * Real.cosh (W1p.value u x + c_s x) * (W1p.value w x) ^ 2 by ring]
      exact mul_nonneg (mul_nonneg hkx (Real.cosh_pos _).le) (sq_nonneg _))
  linarith

/-- At `u = 0` and `c_s = 0`, `sinhJacobianForm` reduces to the linearized reaction bilinear
form `-a(w, v) - ∫_Ω κ w v`. -/
theorem sinhJacobianForm_zero_eq_linear (a : W1p mu Omega 2 → W1p mu Omega 2 → ℝ) (κ : E → ℝ)
    (w v : W1p mu Omega 2) : sinhJacobianForm a κ 0 0 w v =
      -a w v - ∫ x in Omega, κ x * W1p.value w x * W1p.value v x ∂mu := by
  rw [sinhJacobianForm_def]; congr 1; refine integral_congr_ae ?_
  have h0 : W1p.value (0 : W1p mu Omega 2) = 0 := map_zero _
  filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict (Omega : Set E))] with x hx
  rw [h0, hx, Pi.zero_apply, add_zero, Real.cosh_zero, mul_one]
end GateauxJacobian
end SplittingAndJacobian

/-! ### 7. Semilinear existence, Stampacchia `L^∞` bounds, and uniqueness -/

section SemilinearExistence

/-- If `u - g ∈ W^{1,p}_0(Ω, μ)` (`1 ≤ p < ∞`) and `g ≤ k` a.e. (`k ≥ 0`), then
`(u - k)⁺ ∈ W^{1,p}_0(Ω, μ)`. -/
theorem posPartAbove_mem_w1p0Submodule_of_sub_mem {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) {u g : W1p mu Omega p}
    (hug : u - g ∈ w1p0Submodule mu Omega p) (hg : ∀ᵐ x ∂mu.restrict Omega, W1p.value g x ≤ k) :
    W1p.posPartAbove hp hk u ∈ w1p0Submodule mu Omega p := by
  have hclosed : IsClosed {z : W1p mu Omega p |
      W1p.posPartAbove hp hk (z + g) ∈ w1p0Submodule mu Omega p} :=
    (w1p0Submodule mu Omega p).isClosed.preimage
      ((W1p.continuous_posPartAbove hp hk).comp (continuous_id.add continuous_const))
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_) hug
  · simpa only [mem_ofPred_eq, sub_add_cancel] using hmem
  · refine W1p.mem_w1p0Submodule_of_isCompact hp phi.hasCompactSupport phi.tsupport_subset ?_
    filter_upwards [W1p.value_posPartAbove_ae hp hk (W1p.ofTestFunctionₗ mu Omega p phi + g),
      W1p.value_add_ae (W1p.ofTestFunctionₗ mu Omega p phi) g,
      testFunctionLp_apply_ae (mu := mu) p phi, hg] with x hpos hadd hphi hgx hxK
    rw [hpos, hadd, Pi.add_apply, W1p.value_ofTestFunctionₗ, hphi,
      image_eq_zero_of_notMem_tsupport hxK, zero_add, max_eq_right (sub_nonpos.mpr hgx)]

/-- Zarantonello contraction theorem: a strongly monotone Lipschitz map `T : H → H` has a
unique zero. -/
theorem existsUnique_eq_zero_of_stronglyMonotone_lipschitz {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → H} {C L : ℝ}
    (hC : 0 < C) (hmono : ∀ x y : H, C * ‖x - y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ)
    (hlip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) : ∃! x : H, T x = 0 := by
  set D : ℝ := L ^ 2 + 2 * C ^ 2 + 1; have hD : 0 < D := by positivity
  set τ : ℝ := C / D; have hτ : 0 < τ := div_pos hC hD
  set q : ℝ := 1 - 2 * τ * C + τ ^ 2 * L ^ 2
  have h2τC : 2 * τ * C < 1 := by
    rw [show 2 * τ * C = 2 * C ^ 2 / D by simp [τ]; ring, div_lt_one hD]; linarith [sq_nonneg L]
  have hq_pos : 0 < q := by nlinarith [sq_nonneg (τ * L)]
  have hq_lt : q < 1 := by
    have hτL : τ * L ^ 2 < 2 * C := by
      rw [show τ * L ^ 2 = C * L ^ 2 / D by simp [τ]; ring, div_lt_iff₀ hD]
      nlinarith [sq_nonneg L, sq_nonneg C, hC]
    nlinarith [mul_lt_mul_of_pos_left hτL hτ]
  set Φ : H → H := fun x ↦ x - τ • T x
  have hcontr : ContractingWith (Real.toNNReal (Real.sqrt q)) Φ :=
    ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg q), NNReal.coe_one,
          ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq_pos.le hq_lt,
     LipschitzWith.of_dist_le' fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, show Φ x - Φ y = (x - y) - τ • (T x - T y) by
        simp only [Φ]; rw [sub_sub_sub_comm, ← smul_sub]]
      refine (Real.le_sqrt_of_sq_le ?_).trans_eq
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg q) (norm_nonneg _)))
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg hτ.le, mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
      nlinarith [hmono x y, hτ, sq_nonneg τ,
        (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hlip x y) 2 :
          ‖T x - T y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2)]⟩
  have hfix_iff : ∀ z : H, Function.IsFixedPt Φ z ↔ T z = 0 := fun z ↦ by
    simp [Function.IsFixedPt, Φ, sub_eq_self, hτ.ne']
  exact ⟨hcontr.fixedPoint Φ, (hfix_iff _).mp hcontr.fixedPoint_isFixedPt,
    fun y hy ↦ hcontr.fixedPoint_unique ((hfix_iff y).mpr hy)⟩

/-- Variational Zarantonello theorem for a strongly monotone Lipschitz map
`F : H → StrongDual ℝ H`. -/
theorem existsUnique_forall_apply_eq_zero_of_stronglyMonotone_lipschitz {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {F : H → StrongDual ℝ H}
    {C L : ℝ} (hC : 0 < C) (hmono : ∀ x y : H, C * ‖x - y‖ ^ 2 ≤ (F x - F y) (x - y))
    (hlip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) : ∃! x : H, ∀ v : H, F x v = 0 := by
  let T : H → H := fun x ↦ (InnerProductSpace.toDual ℝ H).symm (F x)
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_eq_zero_of_stronglyMonotone_lipschitz (T := T) hC
    (fun x y ↦ by simpa only [T, ← map_sub, InnerProductSpace.toDual_symm_apply] using hmono x y)
    (fun x y ↦ by simpa only [T, ← map_sub, LinearIsometryEquiv.norm_map] using hlip x y)
  have hiff : ∀ z : H, T z = 0 ↔ ∀ v : H, F z v = 0 := fun _ ↦ by
    simp [T, ContinuousLinearMap.ext_iff]
  exact ⟨x₀, (hiff x₀).mp hx₀, fun y hy ↦ huniq y ((hiff y).mpr hy)⟩

private lemma abs_sinh_le_exp_of_abs_le {t R : ℝ} (ht : |t| ≤ R) : |Real.sinh t| ≤ Real.exp R := by
  rcases abs_le.mp ht with ⟨h1, h2⟩; rw [Real.sinh_eq]
  exact abs_le.mpr ⟨by linarith [Real.exp_pos t, Real.exp_pos (-t), Real.exp_le_exp.mpr h2,
      Real.exp_le_exp.mpr (show -t ≤ R by linarith)],
    by linarith [Real.exp_pos t, Real.exp_pos (-t), Real.exp_le_exp.mpr h2,
      Real.exp_le_exp.mpr (show -t ≤ R by linarith)]⟩
private lemma abs_sinh_sub_le_exp_mul {s₁ s₂ R : ℝ} (hs₁ : |s₁| ≤ R) (hs₂ : |s₂| ≤ R) :
    |Real.sinh s₁ - Real.sinh s₂| ≤ Real.exp R * |s₁ - s₂| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.sinh) (s := Icc (-R) R) (fun x _ ↦ Real.differentiable_sinh x)
    (fun x hx ↦ by
      rw [Real.deriv_sinh, Real.norm_of_nonneg (Real.cosh_pos x).le, Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr hx.2, Real.exp_le_exp.mpr (show -x ≤ R by linarith [hx.1])])
    (convex_Icc (-R) R) (abs_le.mp hs₂) (abs_le.mp hs₁)
private lemma memLp_two_mul_sinh_add {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {κ f d : X → ℝ} {K R₁ R₂ : ℝ} (hκ_meas : AEStronglyMeasurable κ ν)
    (hκ_nonneg : ∀ᵐ x ∂ν, 0 ≤ κ x) (hκ_le : ∀ᵐ x ∂ν, κ x ≤ K) (hf_meas : AEStronglyMeasurable f ν)
    (hf_le : ∀ᵐ x ∂ν, |f x| ≤ R₁) (hd_meas : AEStronglyMeasurable d ν)
    (hd_le : ∀ᵐ x ∂ν, κ x ≠ 0 → |d x| ≤ R₂) : MemLp (fun x ↦ κ x * Real.sinh (f x + d x)) 2 ν := by
  have hm : AEStronglyMeasurable (fun x ↦ κ x * Real.sinh (f x + d x)) ν :=
    hκ_meas.mul (Real.continuous_sinh.comp_aestronglyMeasurable (hf_meas.add hd_meas))
  refine (memLp_top_of_bound hm (max K 0 * Real.exp (max R₁ 0 + max R₂ 0)) ?_).mono_exponent
    (le_top : (2 : ℝ≥0∞) ≤ ⊤)
  filter_upwards [hκ_nonneg, hκ_le, hf_le, hd_le] with x hκ0 hκK hfx hdx
  by_cases h0 : κ x = 0
  · rw [h0, zero_mul, norm_zero]; positivity
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ0]
    exact mul_le_mul (hκK.trans (le_max_left K 0))
      (abs_sinh_le_exp_of_abs_le ((abs_add_le _ _).trans
        (add_le_add (hfx.trans (le_max_left R₁ 0)) ((hdx h0).trans (le_max_left R₂ 0)))))
      (abs_nonneg _) (le_max_right K 0)

/-- On finite-measure `Ω`, `κ * sinh(u + c_s) * v` is integrable for `u ∈ bilateralBoundSet`. -/
theorem integrable_sinhReaction_of_mem_bilateralBoundSet {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} (hOmega : mu Omega ≠ ∞)
    {κ c_s : E → ℝ} {K M_c α β : ℝ} {g u : W1p mu Omega 2} (v : W1p mu Omega 2)
    (hκ_meas : AEStronglyMeasurable κ (mu.restrict Omega))
    (hκ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x) (hκ_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≤ K)
    (hc_s_meas : AEStronglyMeasurable c_s (mu.restrict Omega))
    (hc_s_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≠ 0 → |c_s x| ≤ M_c)
    (hu : u ∈ bilateralBoundSet g α β) :
    Integrable (fun x ↦ κ x * Real.sinh (W1p.value u x + c_s x) * W1p.value v x)
      (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hOmega
  exact (memLp_two_mul_sinh_add (R₁ := max |α| |β|) hκ_meas hκ_nonneg hκ_le
    (Lp.memLp (W1p.value u)).aestronglyMeasurable (hu.1.mono fun _ hux ↦ abs_le.mpr
      ⟨by linarith [neg_abs_le α, le_max_left |α| |β|, hux.1],
       by linarith [le_abs_self β, le_max_right |α| |β|, hux.2]⟩)
    hc_s_meas hc_s_le).integrable_mul (Lp.memLp (W1p.value v))

private lemma neg_sub_neg_eq {G : Type*} [AddCommGroup G] (a b : G) : -a - -b = -(a - b) := by abel
private lemma add_sub_eq_sub_add_sub_zero {G : Type*} [AddCommGroup G] (a b c : G) :
    a + b - c = (a - c) + (b - 0) := by abel
section EuclideanSemilinear
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
private def clampVal (M t : ℝ) : ℝ := max (-M) (min M t)
private lemma clampVal_continuous (M : ℝ) : Continuous (clampVal M) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma clampVal_monotone (M : ℝ) : Monotone (clampVal M) :=
  fun _ _ hst ↦ max_le_max_left (-M) (min_le_min_left M hst)
private lemma abs_clampVal_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampVal M t| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
private lemma abs_clampVal_sub_le (M s t : ℝ) : |clampVal M s - clampVal M t| ≤ |s - t| := by
  have hle : ∀ a b : ℝ, clampVal M a ≤ clampVal M b + |a - b| := fun a b ↦ by
    simp only [clampVal]
    refine max_le (by linarith [le_max_left (-M) (min M b), abs_nonneg (a - b)]) ?_
    rcases le_total M b with hMb | hbM
    · rw [min_eq_left hMb]
      exact (min_le_left M a).trans (by linarith [le_max_right (-M) M, abs_nonneg (a - b)])
    · rw [min_eq_right hbM]; exact (min_le_right M a).trans
        ((by linarith [le_abs_self (a - b)] : a ≤ b + |a - b|).trans
          (add_le_add_left (le_max_right _ _) _))
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (hle s t),
    abs_sub_comm s t ▸ sub_le_iff_le_add'.mpr (hle t s)⟩
private def clampedReac {X : Type*} (M : ℝ) (κ d u : X → ℝ) (x : X) : ℝ :=
  κ x * Real.sinh (clampVal M (u x) + d x)

section GeneralCoercive
variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {c κ d c_s : EuclideanSpace ℝ ι → ℝ} {C K M M_0 M_c α β : ℝ}

private lemma norm_toLp_clampedReac_sub_le (hM : 0 ≤ M)
    (hκ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x) (hκ_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≤ K)
    (hd_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≠ 0 → |d x| ≤ M) {w₁ w₂ : W1p0 mu Omega 2}
    (hw₁ : MemLp (clampedReac M κ d (W1p.value (w₁ : W1p mu Omega 2))) 2 (mu.restrict Omega))
    (hw₂ : MemLp (clampedReac M κ d (W1p.value (w₂ : W1p mu Omega 2))) 2 (mu.restrict Omega)) :
    ‖hw₁.toLp _ - hw₂.toLp _‖ ≤ max K 0 * Real.exp (2 * M) * ‖w₁ - w₂‖ := by
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := W1p.value ((w₁ - w₂ : W1p0 mu Omega 2) :
    W1p mu Omega 2)) ?_).trans (mul_le_mul_of_nonneg_left (W1p.norm_value_le _) (by positivity))
  filter_upwards [Lp.coeFn_sub (hw₁.toLp _) (hw₂.toLp _), hw₁.coeFn_toLp, hw₂.coeFn_toLp,
    W1p.value_sub_ae (w₁ : W1p mu Omega 2) (w₂ : W1p mu Omega 2), hκ_nonneg, hκ_le, hd_le]
    with x hsub h1 h2 hvsub hκ0 hκK hdx
  change ‖(hw₁.toLp _ - hw₂.toLp _) x‖ ≤
    max K 0 * Real.exp (2 * M) * ‖W1p.value ((w₁ : W1p mu Omega 2) - (w₂ : W1p mu Omega 2)) x‖
  rw [hsub, Pi.sub_apply, h1, h2, hvsub, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases h0 : κ x = 0
  · simp only [clampedReac, h0, zero_mul, sub_self, abs_zero]; positivity
  · dsimp only [clampedReac]; rw [← mul_sub, abs_mul, abs_of_nonneg hκ0]
    have hsinh := abs_sinh_sub_le_exp_mul (R := 2 * M)
      ((abs_add_le (clampVal M (W1p.value (w₁ : W1p mu Omega 2) x)) (d x)).trans
        (by linarith [abs_clampVal_le hM (W1p.value (w₁ : W1p mu Omega 2) x), hdx h0]))
      ((abs_add_le (clampVal M (W1p.value (w₂ : W1p mu Omega 2) x)) (d x)).trans
        (by linarith [abs_clampVal_le hM (W1p.value (w₂ : W1p mu Omega 2) x), hdx h0]))
    rw [add_sub_add_right_eq_sub] at hsinh
    exact (mul_le_mul (hκK.trans (le_max_left K 0)) hsinh (abs_nonneg _) (le_max_right K 0)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_clampVal_sub_le _ _ _)
        (Real.exp_nonneg _)) (le_max_right K 0)).trans_eq (by ring))
private lemma norm_toDual_symm_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ℓ₁ ℓ₂ : StrongDual ℝ H} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : H, |ℓ₁ v - ℓ₂ v| ≤ B * ‖v‖) :
    ‖(InnerProductSpace.toDual ℝ H).symm ℓ₁ - (InnerProductSpace.toDual ℝ H).symm ℓ₂‖ ≤ B := by
  set z : H := (InnerProductSpace.toDual ℝ H).symm ℓ₁ - (InnerProductSpace.toDual ℝ H).symm ℓ₂
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzp
  · rwa [← hz0]
  · refine le_of_mul_le_mul_right ?_ hzp
    have hz : ⟪z, z⟫_ℝ = ℓ₁ z - ℓ₂ z := by
      simp only [z, inner_sub_left, InnerProductSpace.toDual_symm_apply]
    rw [← sq, ← real_inner_self_eq_norm_sq, hz]; exact (le_abs_self _).trans (h z)
private lemma norm_rieszForcing_sub_le (f₁ f₂ : Lp ℝ 2 (mu.restrict Omega)) :
    ‖(InnerProductSpace.toDual ℝ (W1p0 mu Omega 2)).symm (dirichletForcing f₁) -
      (InnerProductSpace.toDual ℝ (W1p0 mu Omega 2)).symm (dirichletForcing f₂)‖ ≤ ‖f₁ - f₂‖ :=
  norm_toDual_symm_sub_le (norm_nonneg _) fun v ↦ by
    rw [dirichletForcing_apply, dirichletForcing_apply, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_value_le _) (norm_nonneg _))
variable (hOmega : mu Omega ≠ ∞)
  (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 (c x)) ⊤ (mu.restrict Omega))
  (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) (hC : 0 < C)
  (hcoer : ∀ w ∈ w1p0Submodule mu Omega 2, C * ‖w‖ ^ 2 ≤ energyFormH1 a 0 c w w)
include hcoeff hc_nonneg hC hcoer
private lemma ae_le_of_posPartAbove_test
    (hM : 0 ≤ M) {u : W1p mu Omega 2} (hu : u ∈ w1p0Submodule mu Omega 2)
    {r : EuclideanSpace ℝ ι → ℝ}
    (heq : energyFormH1 a 0 c u (W1p.posPartAbove (by norm_num) hM u) +
      ∫ x in Omega, r x * W1p.value (W1p.posPartAbove (by norm_num) hM u) x ∂mu = 0)
    (hr : ∀ᵐ x ∂mu.restrict Omega, M < W1p.value u x → 0 ≤ r x) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ M := by
  let v : W1p0 mu Omega 2 := ⟨W1p.posPartAbove (by norm_num) hM u,
    W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hM hu⟩
  have hint : 0 ≤ ∫ x in Omega, r x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
    refine integral_nonneg_of_ae (((W1p.value_posPartAbove_ae (by norm_num) hM u).and hr).mono
      fun x ⟨hv, hrx⟩ ↦ ?_)
    dsimp only [v] at hv ⊢; rw [hv]
    by_cases hx : M < W1p.value u x
    · exact mul_nonneg (hrx hx) (le_max_right _ _)
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hx)), mul_zero]; exact le_rfl
  have hen : energyFormH1 a 0 c (v : W1p mu Omega 2) (v : W1p mu Omega 2) ≤ 0 :=
    (energyFormH1_posPartAbove_self_le (b := 0) hcoeff hc_nonneg hM u).trans
      (by dsimp only [v] at hint; linarith)
  filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hM u,
    value_eq_zero_of_energyFormH1_self_nonpos hC (fun z ↦ hcoer z.val z.property) hen] with x hv hz
  linarith [le_max_left (W1p.value u x - M) 0, hv.symm.trans hz]
variable (hκ_meas : AEStronglyMeasurable κ (mu.restrict Omega))
  (hκ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x) (hκ_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≤ K)
include hOmega hκ_meas hκ_nonneg hκ_le
omit hc_nonneg in
private lemma exists_clampedReac_weak_eq_zero (hM : 0 ≤ M)
    (hd_meas : AEStronglyMeasurable d (mu.restrict Omega))
    (hd_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≠ 0 → |d x| ≤ M) :
    ∃ w : W1p0 mu Omega 2, ∀ v : W1p0 mu Omega 2,
      energyFormH1 a 0 c (w : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, clampedReac M κ d (W1p.value (w : W1p mu Omega 2)) x *
          W1p.value (v : W1p mu Omega 2) x ∂mu = 0 := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hOmega
  have hreac (u : W1p mu Omega 2) : MemLp (clampedReac M κ d (W1p.value u)) 2 (mu.restrict Omega) :=
    memLp_two_mul_sinh_add hκ_meas hκ_nonneg hκ_le
      ((clampVal_continuous M).comp_aestronglyMeasurable
        (Lp.memLp (W1p.value u)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ abs_clampVal_le hM _) hd_meas hd_le
  have hB : IsCoercive (energyFormH1L0 hcoeff) :=
    isCoercive_energyFormH1L0 hcoeff hC fun z ↦ hcoer z.val z.property
  let A : W1p0 mu Omega 2 →L[ℝ] W1p0 mu Omega 2 :=
    hB.continuousLinearEquivOfBilin.toContinuousLinearMap
  let R (w : W1p0 mu Omega 2) : W1p0 mu Omega 2 :=
    (InnerProductSpace.toDual ℝ (W1p0 mu Omega 2)).symm
      (dirichletForcing ((hreac (w : W1p mu Omega 2)).toLp _))
  let T (w : W1p0 mu Omega 2) : W1p0 mu Omega 2 := A w + R w
  have hT_inner (w v : W1p0 mu Omega 2) :
      ⟪T w, v⟫_ℝ = energyFormH1 a 0 c (w : W1p mu Omega 2) (v : W1p mu Omega 2) +
        ∫ x in Omega, clampedReac M κ d (W1p.value (w : W1p mu Omega 2)) x *
          W1p.value (v : W1p mu Omega 2) x ∂mu := by
    simp only [T, A, R, inner_add_left, ContinuousLinearEquiv.coe_coe,
      hB.continuousLinearEquivOfBilin_apply, energyFormH1L0_apply,
      InnerProductSpace.toDual_symm_apply, dirichletForcing_apply_eq_setIntegral]
    congr 1; exact integral_congr_ae
        ((hreac w.val).coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hT_mono (w₁ w₂ : W1p0 mu Omega 2) : C * ‖w₁ - w₂‖ ^ 2 ≤ ⟪T w₁ - T w₂, w₁ - w₂⟫_ℝ := by
    rw [inner_sub_left, hT_inner, hT_inner, add_sub_add_comm,
      ← energyFormH1_sub_left (b := 0) hcoeff]
    have h1 : C * ‖w₁ - w₂‖ ^ 2 ≤ energyFormH1 a 0 c
        ((w₁ : W1p mu Omega 2) - (w₂ : W1p mu Omega 2)) ((w₁ - w₂ : W1p0 mu Omega 2) :
          W1p mu Omega 2) := hcoer _ (w₁ - w₂).property
    have hi (w : W1p0 mu Omega 2) : Integrable (fun x ↦ clampedReac M κ d
        (W1p.value (w : W1p mu Omega 2)) x *
        W1p.value ((w₁ - w₂ : W1p0 mu Omega 2) : W1p mu Omega 2) x) (mu.restrict Omega) :=
      (hreac w.val).integrable_mul (Lp.memLp _)
    have h2 : 0 ≤ (∫ x in Omega, clampedReac M κ d (W1p.value (w₁ : W1p mu Omega 2)) x *
          W1p.value ((w₁ - w₂ : W1p0 mu Omega 2) : W1p mu Omega 2) x ∂mu) -
        ∫ x in Omega, clampedReac M κ d (W1p.value (w₂ : W1p mu Omega 2)) x *
          W1p.value ((w₁ - w₂ : W1p0 mu Omega 2) : W1p mu Omega 2) x ∂mu := by
      rw [← integral_sub (hi w₁) (hi w₂)]; refine integral_nonneg_of_ae ?_
      filter_upwards [hκ_nonneg, W1p.value_sub_ae (w₁ : W1p mu Omega 2) (w₂ : W1p mu Omega 2)]
        with x hκ0 hvsub
      change 0 ≤ clampedReac M κ d (W1p.value (w₁ : W1p mu Omega 2)) x *
          W1p.value ((w₁ : W1p mu Omega 2) - (w₂ : W1p mu Omega 2)) x -
        clampedReac M κ d (W1p.value (w₂ : W1p mu Omega 2)) x *
          W1p.value ((w₁ : W1p mu Omega 2) - (w₂ : W1p mu Omega 2)) x
      dsimp only [clampedReac]; rw [hvsub, Pi.sub_apply, ← sub_mul, ← mul_sub]
      simpa only [Function.comp_apply, add_zero] using mul_monotone_sub_mul_sub_nonneg
        (Real.sinh_strictMono.monotone.comp ((clampVal_monotone M).add_const (d x)))
        hκ0 (W1p.value (w₁ : W1p mu Omega 2) x) (W1p.value (w₂ : W1p mu Omega 2) x) 0
    linarith
  have hT_lip (w₁ w₂ : W1p0 mu Omega 2) :
      ‖T w₁ - T w₂‖ ≤ (‖A‖ + max K 0 * Real.exp (2 * M)) * ‖w₁ - w₂‖ := by
    have hR_le : ‖R w₁ - R w₂‖ ≤ max K 0 * Real.exp (2 * M) * ‖w₁ - w₂‖ :=
      (norm_rieszForcing_sub_le _ _).trans
        (norm_toLp_clampedReac_sub_le hM hκ_nonneg hκ_le hd_le (hreac w₁.val) (hreac w₂.val))
    rw [show T w₁ - T w₂ = A (w₁ - w₂) + (R w₁ - R w₂) by simp only [T, map_sub]; abel]
    exact ((norm_add_le _ _).trans (add_le_add (A.le_opNorm _) hR_le)).trans_eq (by ring)
  obtain ⟨w, hw0, -⟩ := existsUnique_eq_zero_of_stronglyMonotone_lipschitz hC hT_mono hT_lip
  exact ⟨w, fun v ↦ (hT_inner w v).symm.trans (by rw [hw0, inner_zero_left])⟩

/-- Homogeneous semilinear existence, Stampacchia `L^∞` bound `[-M, M]`, and uniqueness for a
drift-free coercive `H¹` energy form coupled to a shifted `sinh` reaction when `|d| ≤ M` a.e. -/
theorem existsUnique_mem_bilateralBoundSet_zero_energyFormH1_add_sinhReactionForm_eq (hM : 0 ≤ M)
    (hd_meas : AEStronglyMeasurable d (mu.restrict Omega))
    (hd_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≠ 0 → |d x| ≤ M) :
    ∃! w : W1p mu Omega 2, w ∈ bilateralBoundSet 0 (-M) M ∧
      ∀ v ∈ w1p0Submodule mu Omega 2,
        energyFormH1 a 0 c w v +
          sinhReactionForm mu Omega κ (W1p.value w) d (W1p.value v) = 0 := by
  obtain ⟨w, hw_sol⟩ := exists_clampedReac_weak_eq_zero hOmega hcoeff hC hcoer
    hκ_meas hκ_nonneg hκ_le hM hd_meas hd_le
  set w₀ : W1p mu Omega 2 := (w : W1p mu Omega 2)
  have hw_up : ∀ᵐ x ∂mu.restrict Omega, W1p.value w₀ x ≤ M :=
    ae_le_of_posPartAbove_test hcoeff hc_nonneg hC hcoer hM w.property
      (hw_sol ⟨_, W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hM w.property⟩)
      ((hκ_nonneg.and hd_le).mono fun x ⟨hκ0, hdx⟩ hx ↦ by
        by_cases h0 : κ x = 0
        · simp [clampedReac, h0]
        · rw [clampedReac, clampVal, min_eq_left hx.le, max_eq_right (by linarith)]
          exact mul_nonneg hκ0 (Real.sinh_nonneg_iff.mpr (by linarith [(abs_le.mp (hdx h0)).1])))
  have hw_lo : ∀ᵐ x ∂mu.restrict Omega, -M ≤ W1p.value w₀ x := by
    have hnm := (w1p0Submodule mu Omega 2).neg_mem w.property
    let v₂ : W1p0 mu Omega 2 := ⟨_, W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hM hnm⟩
    have hneg_le := ae_le_of_posPartAbove_test hcoeff hc_nonneg hC hcoer hM hnm
      (r := fun x ↦ -clampedReac M κ d (W1p.value w₀) x)
      (by simp only [energyFormH1_neg_left, neg_mul, integral_neg]; linarith [hw_sol v₂])
      (((W1p.value_neg_ae w₀).and (hκ_nonneg.and hd_le)).mono fun x ⟨hneg, hκ0, hdx⟩ hx ↦ by
        rw [hneg, Pi.neg_apply] at hx
        by_cases h0 : κ x = 0
        · simp [clampedReac, h0]
        · rw [clampedReac, clampVal, min_eq_right (by linarith), max_eq_left (by linarith),
            neg_nonneg]
          exact mul_nonpos_of_nonneg_of_nonpos hκ0
            (Real.sinh_nonpos_iff.mpr (by linarith [(abs_le.mp (hdx h0)).2])))
    exact (hneg_le.and (W1p.value_neg_ae w₀)).mono fun x ⟨hle, hneg⟩ ↦ by
      rw [hneg, Pi.neg_apply] at hle; linarith
  have hw_mem : w₀ ∈ bilateralBoundSet 0 (-M) M :=
    ⟨hw_lo.and hw_up, by dsimp only [w₀]; rw [sub_zero]; exact w.property⟩
  have hw_unclamped : ∀ v ∈ w1p0Submodule mu Omega 2,
      energyFormH1 a 0 c w₀ v + sinhReactionForm mu Omega κ (W1p.value w₀) d (W1p.value v) = 0 := by
    intro v hv; rw [sinhReactionForm_def, ← hw_sol ⟨v, hv⟩]
    congr 1; exact integral_congr_ae ((hw_lo.and hw_up).mono fun _ ⟨hlo, hup⟩ ↦ by
      dsimp only; rw [clampedReac, clampVal, min_eq_right hup, max_eq_right hlo])
  exact ⟨w₀, ⟨hw_mem, hw_unclamped⟩, fun w' ⟨hw'_mem, hw'_sol⟩ ↦
    eq_of_energyFormH1_add_sinhReactionForm_eq hcoeff hC hcoer hκ_nonneg hw'_mem hw_mem
      (integrable_sinhReaction_of_mem_bilateralBoundSet hOmega _ hκ_meas hκ_nonneg hκ_le
        hd_meas hd_le hw'_mem)
      (integrable_sinhReaction_of_mem_bilateralBoundSet hOmega _ hκ_meas hκ_nonneg hκ_le
        hd_meas hd_le hw_mem) hw'_sol hw_unclamped⟩

/-- Inhomogeneous semilinear existence, bilateral `L^∞` bound, and uniqueness in
`bilateralBoundSet g α β` for `α ≤ -(2 * M_0 + M_c)` and `2 * M_0 + M_c ≤ β`. -/
theorem existsUnique_mem_bilateralBoundSet_energyFormH1_add_sinhReactionForm_eq
    (hM_0 : 0 ≤ M_0) (hM_c : 0 ≤ M_c) (hc_s_meas : AEStronglyMeasurable c_s (mu.restrict Omega))
    (hc_s_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≠ 0 → |c_s x| ≤ M_c)
    {g u_0 : W1p mu Omega 2} {ℓ : W1p mu Omega 2 → ℝ} (hu_0_g : u_0 - g ∈ w1p0Submodule mu Omega 2)
    (hu_0_le : ∀ᵐ x ∂mu.restrict Omega, |W1p.value u_0 x| ≤ M_0)
    (hu_0_sol : ∀ v ∈ w1p0Submodule mu Omega 2, energyFormH1 a 0 c u_0 v = ℓ v)
    (hα : α ≤ -(2 * M_0 + M_c)) (hβ : 2 * M_0 + M_c ≤ β) :
    ∃! u_r : W1p mu Omega 2, u_r ∈ bilateralBoundSet g α β ∧
      ∀ v ∈ w1p0Submodule mu Omega 2,
        energyFormH1 a 0 c u_r v +
          sinhReactionForm mu Omega κ (W1p.value u_r) c_s (W1p.value v) = ℓ v := by
  set d₀ : EuclideanSpace ℝ ι → ℝ := fun x ↦ W1p.value u_0 x + c_s x
  have hd_meas : AEStronglyMeasurable d₀ (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u_0)).aestronglyMeasurable.add hc_s_meas
  have hd_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≠ 0 → |d₀ x| ≤ M_0 + M_c :=
    (hu_0_le.and hc_s_le).mono fun _ ⟨hu0, hcs⟩ h0 ↦
      (abs_add_le _ _).trans (add_le_add hu0 (hcs h0))
  obtain ⟨w, ⟨hw_mem, hw_sol⟩, -⟩ :=
    existsUnique_mem_bilateralBoundSet_zero_energyFormH1_add_sinhReactionForm_eq hOmega hcoeff
      hc_nonneg hC hcoer hκ_meas hκ_nonneg hκ_le (add_nonneg hM_0 hM_c) hd_meas hd_le
  set u_r : W1p mu Omega 2 := u_0 + w
  have hur_mem : u_r ∈ bilateralBoundSet g α β :=
    ⟨((W1p.value_add_ae u_0 w).and (hu_0_le.and hw_mem.1)).mono fun x ⟨hadd, hu0, hw_bd⟩ ↦ by
      dsimp only [u_r]; rw [hadd, Pi.add_apply]; rcases abs_le.mp hu0 with ⟨_, _⟩
      exact ⟨by linarith [hw_bd.1], by linarith [hw_bd.2]⟩,
     by dsimp only [u_r]; rw [add_sub_eq_sub_add_sub_zero]
        exact (w1p0Submodule mu Omega 2).add_mem hu_0_g hw_mem.2⟩
  have hur_sol : ∀ v ∈ w1p0Submodule mu Omega 2,
      energyFormH1 a 0 c u_r v +
        sinhReactionForm mu Omega κ (W1p.value u_r) c_s (W1p.value v) = ℓ v := fun v hv ↦ by
    have hreac : sinhReactionForm mu Omega κ (W1p.value u_r) c_s (W1p.value v) =
        sinhReactionForm mu Omega κ (W1p.value w) d₀ (W1p.value v) := by
      rw [sinhReactionForm_def, sinhReactionForm_def]
      exact integral_congr_ae ((W1p.value_add_ae u_0 w).mono fun x hadd ↦ by
        dsimp only [u_r, d₀]; rw [hadd, Pi.add_apply]; ring_nf)
    rw [hreac, show energyFormH1 a 0 c u_r v = energyFormH1 a 0 c u_0 v + energyFormH1 a 0 c w v
      from energyFormH1_add_left (b := 0) hcoeff u_0 v w, hu_0_sol v hv]
    linarith [hw_sol v hv]
  exact ⟨u_r, ⟨hur_mem, hur_sol⟩, fun u' ⟨hu'_mem, hu'_sol⟩ ↦
    eq_of_energyFormH1_add_sinhReactionForm_eq hcoeff hC hcoer hκ_nonneg hu'_mem hur_mem
      (integrable_sinhReaction_of_mem_bilateralBoundSet hOmega _ hκ_meas hκ_nonneg hκ_le
        hc_s_meas hc_s_le hu'_mem)
      (integrable_sinhReaction_of_mem_bilateralBoundSet hOmega _ hκ_meas hκ_nonneg hκ_le
        hc_s_meas hc_s_le hur_mem) hu'_sol hur_sol⟩
end GeneralCoercive

section DivergenceRHS
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {c κ c_s : EuclideanSpace ℝ ι → ℝ} {lam Lam gamma K M_c M_g M_F : ℝ} {g : W1p mu Omega 2}
  {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
  (ha : AEStronglyMeasurable a (mu.restrict Omega))
  (hc : AEStronglyMeasurable c (mu.restrict Omega))
  (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) (hc_le : ∀ᵐ x ∂mu.restrict Omega, c x ≤ gamma)
  (hκ_meas : AEStronglyMeasurable κ (mu.restrict Omega))
  (hκ_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ κ x) (hκ_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≤ K)
  (hc_s_meas : AEStronglyMeasurable c_s (mu.restrict Omega))
  (hc_s_le : ∀ᵐ x ∂mu.restrict Omega, κ x ≠ 0 → |c_s x| ≤ M_c)
  (hg_le : ∀ᵐ x ∂mu.restrict Omega, |W1p.value g x| ≤ M_g)
include h ha hc hc_nonneg hc_le hκ_meas hκ_nonneg hκ_le hc_s_meas hc_s_le hg_le

/-- Existence, Stampacchia bilateral `L^∞` bound, and uniqueness for weak solutions of a uniformly
elliptic semilinear equation with `sinh` reaction and divergence load `F ∈ L^q(Ω)`. -/
theorem exists_bilateral_existsUnique_weak_semilinear_divergence (hOmega : mu Omega ≠ ∞) {q : ℝ≥0}
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (hF : MemLp F q (mu.restrict Omega)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃α β : ℝ⦄, α ≤ -B → B ≤ β →
      ∃! u_r : W1p mu Omega 2, u_r ∈ bilateralBoundSet g α β ∧
        ∀ v ∈ w1p0Submodule mu Omega 2,
          energyFormH1 a 0 c u_r v +
            sinhReactionForm mu Omega κ (W1p.value u_r) c_s (W1p.value v) =
              -∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu := by
  set ν := mu.restrict (Omega : Set (EuclideanSpace ℝ ι))
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hOmega
  set c' : EuclideanSpace ℝ ι → ℝ := fun x ↦ max 0 (min (max gamma 0) (c x))
  have hc'_meas : AEStronglyMeasurable c' ν :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable hc
  have hc'_nonneg : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c' x := fun _ _ ↦ le_max_left 0 _
  have hc'_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c' x‖ ≤ max gamma 0 := fun _ _ ↦ by
    rw [Real.norm_of_nonneg (le_max_left 0 _)]; exact max_le (le_max_right _ 0) (min_le_left _ _)
  have hc'_ae : c' =ᵐ[ν] c := (hc_nonneg.and hc_le).mono fun x ⟨hc0, hcg⟩ ↦ by
    dsimp only [c']; rw [min_eq_right (hcg.trans (le_max_left _ _)), max_eq_right hc0]
  have henergy_eq (u v : W1p mu Omega 2) : energyFormH1 a 0 c' u v = energyFormH1 a 0 c u v :=
    (energyFormH1_def ..).trans ((integral_congr_ae (hc'_ae.mono fun _ hx ↦ by
      rw [hx])).trans (energyFormH1_def ..).symm)
  have hcoeff' : MemLp (fun x ↦ energyIntegrand (a x) 0 (c' x)) ⊤ ν :=
    memLp_energyIntegrand_of_bounds (b := (0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (beta := 0)
      h.upper_nonneg ha aestronglyMeasurable_const hc'_meas
      (fun _ hx eta xi ↦ h.upper_bound hx eta xi) (fun _ _ ↦ by simp) hc'_bound
  have hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 (c x)) ⊤ ν :=
    hcoeff'.ae_eq (hc'_ae.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨P, hPfin, hP⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ v : W1p0 mu Omega 2,
      eLpNorm (W1p.value (v : W1p mu Omega 2)) 2 ν ≤ P * ‖W1p.gradient (v : W1p mu Omega 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hOmega), fun v ↦
      W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := mu) (p := 2) (q := 2)
        hOmega (by norm_num) (δ := 0) (by simp) (by rw [hfin]; positivity) v.property⟩
  set C₀ : ℝ := lam / (2 * (P.toReal ^ 2 + 1))
  have hC₀ : 0 < C₀ := by have := h.pos; positivity
  have hlower' : ∀ w : W1p0 mu Omega 2,
      C₀ * ‖w‖ ^ 2 ≤ energyFormH1 a 0 c' (w : W1p mu Omega 2) (w : W1p mu Omega 2) := fun w ↦ by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP w)
    rw [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def] at hle
    refine le_trans ?_ (h.mul_norm_sq_le_energyFormH1_self_of_poincare (b := 0) (beta := 0) ha
      aestronglyMeasurable_const hc'_meas (fun _ _ ↦ by simp) hc'_bound hc'_nonneg hle)
    have hlam : lam ≠ 0 := h.pos.ne'
    dsimp only [C₀]
    rw [show (lam ^ 2 - 0 ^ 2 * P.toReal ^ 2) / (2 * lam * (P.toReal ^ 2 + 1)) =
      lam / (2 * (P.toReal ^ 2 + 1)) by field_simp; ring]
    rfl
  have hcoer_sub : ∀ w ∈ w1p0Submodule mu Omega 2, C₀ * ‖w‖ ^ 2 ≤ energyFormH1 a 0 c w w :=
    fun w hw ↦ (hlower' ⟨w, hw⟩).trans_eq (henergy_eq w w)
  have hF2 : MemLp F 2 ν := hF.mono_exponent
    (by exact_mod_cast (show (2 : ℝ≥0) ≤ q by exact_mod_cast hq.le))
  let ℓ_F : StrongDual ℝ (W1p0 mu Omega 2) :=
    -(innerSL ℝ (hF2.toLp F)).comp
      (W1p.gradient.comp (w1p0Submodule mu Omega 2).toSubmodule.subtypeL)
  have hℓ_F_apply (v : W1p0 mu Omega 2) :
      ℓ_F v = -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
    simp only [ℓ_F, neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Submodule.subtypeL_apply, L2.inner_def, neg_inj]
    exact integral_congr_ae (hF2.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  obtain ⟨u_0, ⟨hu_0_g, hu_0_eq⟩, -⟩ := existsUnique_sub_mem_w1p0Submodule_forall_energyFormH1_eq
    hcoeff' (isCoercive_energyFormH1L0 hcoeff' hC₀ hlower') g ℓ_F
  obtain ⟨C_st, hC_st, hstamp⟩ :=
    exists_ae_value_le_add_mul_div_mul_rpow_divergence (mu := mu) hq hqn
  set M_0 : ℝ := max M_g 0 + C_st * (eLpNorm F q ν).toReal / lam *
    mu.real Omega ^ ((Fintype.card ι : ℝ)⁻¹ - (q : ℝ)⁻¹)
  have hM_0 : 0 ≤ M_0 := by
    have := h.pos; have := measureReal_nonneg (μ := mu) (s := (Omega : Set _)); positivity
  have hu_0_up : ∀ᵐ x ∂ν, W1p.value u_0 x ≤ M_0 :=
    hstamp (le_max_right M_g 0) hOmega h ha hc'_meas hc'_bound hc'_nonneg hF
      (fun v _ ↦ ((hu_0_eq v).trans (hℓ_F_apply v)).le)
      (posPartAbove_mem_w1p0Submodule_of_sub_mem (by norm_num) (le_max_right M_g 0) hu_0_g
        (hg_le.mono fun _ hx ↦ (le_abs_self _).trans (hx.trans (le_max_left M_g 0))))
  have hu_0_lo : ∀ᵐ x ∂ν, W1p.value (-u_0) x ≤ M_0 := by
    have hbnd_neg := posPartAbove_mem_w1p0Submodule_of_sub_mem (g := -g) (by norm_num)
      (le_max_right M_g 0) (by rw [neg_sub_neg_eq]; exact (w1p0Submodule mu Omega 2).neg_mem hu_0_g)
      (((W1p.value_neg_ae g).and hg_le).mono fun x ⟨hn, hx⟩ ↦ by
        rw [hn, Pi.neg_apply]; linarith [(abs_le.mp hx).1, le_max_left M_g 0])
    simpa only [eLpNorm_neg] using hstamp (le_max_right M_g 0) hOmega h ha hc'_meas hc'_bound
      hc'_nonneg hF.neg (fun v _ ↦ by
        have h0v : energyFormH1 a 0 c' u_0 (v : W1p mu Omega 2) = ℓ_F v := hu_0_eq v
        rw [energyFormH1_neg_left, h0v, hℓ_F_apply v]
        simp only [Pi.neg_apply, inner_neg_left, integral_neg, neg_neg, le_rfl]) hbnd_neg
  have hu_0_abs : ∀ᵐ x ∂ν, |W1p.value u_0 x| ≤ M_0 :=
    (hu_0_up.and (hu_0_lo.and (W1p.value_neg_ae u_0))).mono fun x ⟨hup, hlo, hneg⟩ ↦ by
      rw [hneg, Pi.neg_apply] at hlo; exact abs_le.mpr ⟨by linarith, hup⟩
  refine ⟨2 * M_0 + max M_c 0, by positivity, fun α β hα hβ ↦ ?_⟩
  exact existsUnique_mem_bilateralBoundSet_energyFormH1_add_sinhReactionForm_eq hOmega hcoeff
    hc_nonneg hC₀ hcoer_sub hκ_meas hκ_nonneg hκ_le hM_0 (le_max_right M_c 0) hc_s_meas
    (hc_s_le.mono fun _ hx h0 ↦ (hx h0).trans (le_max_left M_c 0)) hu_0_g hu_0_abs
    (fun v hv ↦ (henergy_eq u_0 v).symm.trans ((hu_0_eq ⟨v, hv⟩).trans (hℓ_F_apply ⟨v, hv⟩)))
    hα hβ

/-- Specialization of `exists_bilateral_existsUnique_weak_semilinear_divergence` to essentially
bounded measurable `F` (`‖F x‖ ≤ M_F` a.e.). -/
theorem exists_bilateral_existsUnique_weak_semilinear_divergence_of_norm_le (hOmega : mu Omega ≠ ∞)
    (hF_meas : AEStronglyMeasurable F (mu.restrict Omega))
    (hF_le : ∀ᵐ x ∂mu.restrict Omega, ‖F x‖ ≤ M_F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃α β : ℝ⦄, α ≤ -B → B ≤ β →
      ∃! u_r : W1p mu Omega 2, u_r ∈ bilateralBoundSet g α β ∧
        ∀ v ∈ w1p0Submodule mu Omega 2,
          energyFormH1 a 0 c u_r v +
            sinhReactionForm mu Omega κ (W1p.value u_r) c_s (W1p.value v) =
              -∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hOmega
  let q : ℝ≥0 := Fintype.card ι + 3
  exact exists_bilateral_existsUnique_weak_semilinear_divergence h ha hc hc_nonneg hc_le hκ_meas
    hκ_nonneg hκ_le hc_s_meas hc_s_le hg_le hOmega (q := q)
    (by push_cast [q]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])
    (by push_cast [q]; linarith)
    ((memLp_top_of_bound hF_meas (max M_F 0)
      (hF_le.mono fun _ hx ↦ hx.trans (le_max_left M_F 0))).mono_exponent (le_top : (q : ℝ≥0∞) ≤ ⊤))

/-- Specialization of `exists_bilateral_existsUnique_weak_semilinear_divergence_of_norm_le` to
domains contained in a Euclidean ball `ball z R`. -/
theorem exists_bilateral_existsUnique_weak_semilinear_divergence_of_subset_ball
    {z : EuclideanSpace ℝ ι} {R : ℝ} (hball : (Omega : Set (EuclideanSpace ℝ ι)) ⊆ Metric.ball z R)
    (hF_meas : AEStronglyMeasurable F (mu.restrict Omega))
    (hF_le : ∀ᵐ x ∂mu.restrict Omega, ‖F x‖ ≤ M_F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃α β : ℝ⦄, α ≤ -B → B ≤ β →
      ∃! u_r : W1p mu Omega 2, u_r ∈ bilateralBoundSet g α β ∧
        ∀ v ∈ w1p0Submodule mu Omega 2,
          energyFormH1 a 0 c u_r v +
            sinhReactionForm mu Omega κ (W1p.value u_r) c_s (W1p.value v) =
              -∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu :=
  exists_bilateral_existsUnique_weak_semilinear_divergence_of_norm_le h ha hc hc_nonneg hc_le
    hκ_meas hκ_nonneg hκ_le hc_s_meas hc_s_le hg_le
    ((measure_mono hball).trans_lt measure_ball_lt_top).ne hF_meas hF_le
end DivergenceRHS
end EuclideanSemilinear

-- Non-vacuity check on `B(0, 1) ⊆ ℝ³`: with unit coefficients, `g = 1`, and `F(x) = x`,
-- the unique bilateral weak solution satisfies `u_r ≠ 0`.
example :
    let Omega : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    ∃ B : ℝ, 0 ≤ B ∧ ∃ u_r : W1p volume Omega 2,
      u_r ≠ 0 ∧ u_r ∈ bilateralBoundSet (W1p.const 1) (-B) B ∧
      ∀ v ∈ w1p0Submodule volume Omega 2,
        energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ 1) u_r v +
          sinhReactionForm volume Omega (fun _ ↦ 1) (W1p.value u_r) (fun _ ↦ 1) (W1p.value v) =
            -∫ x in Omega, ⟪x, W1p.gradient v x⟫_ℝ ∂volume := by
  intro Omega hfin_inst
  have hg_le : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))),
      |W1p.value (W1p.const 1 : W1p volume Omega 2) x| ≤ 1 := by
    rw [W1p.value_const]
    exact (Lp.coeFn_const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)).mono
      fun _ hx ↦ by rw [hx, Function.const_apply]; norm_num
  have hF_le : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))), ‖x‖ ≤ 1 :=
    (ae_restrict_mem Omega.isOpen.measurableSet).mono fun _ hx ↦ (mem_ball_zero_iff.mp hx).le
  obtain ⟨B, hB, hex⟩ := exists_bilateral_existsUnique_weak_semilinear_divergence_of_subset_ball
    (Omega := Omega) (gamma := 1) (K := 1) (M_c := 1) (M_g := 1) (M_F := 1)
    (c_s := fun _ ↦ 1) (F := fun x ↦ x) (uniformlyEllipticOn_const_one_one _)
    aestronglyMeasurable_const aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall fun _ ↦ le_rfl)
    aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ ↦ le_rfl) aestronglyMeasurable_const
    (Eventually.of_forall fun _ _ ↦ by norm_num) hg_le subset_rfl
    continuous_id'.aestronglyMeasurable hF_le
  obtain ⟨u_r, ⟨hur_mem, hur_sol⟩, -⟩ := hex (le_refl (-B)) (le_refl B)
  refine ⟨B, hB, u_r, fun h0 ↦ ?_, hur_mem, hur_sol⟩
  have hpoin := W1p.norm_value_le_mul_norm_gradient_of_subset_ball (n := 2) (c := 0) (R := 1)
    subset_rfl (by simpa [h0] using (w1p0Submodule volume Omega 2).neg_mem hur_mem.2 :
      (W1p.const 1 : W1p volume Omega 2) ∈ w1p0Submodule volume Omega 2)
  rw [W1p.gradient_const, norm_zero, mul_zero, W1p.value_const] at hpoin
  have hv0 : Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ) = 0 :=
    norm_eq_zero.mp (le_antisymm hpoin (norm_nonneg _))
  have : (ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))).NeBot :=
    ae_neBot.mpr fun hz ↦
      (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 3))) 0 one_pos).ne'
        (by simpa [Omega, Measure.restrict_apply_univ] using
          congrArg (fun m : Measure _ ↦ m univ) hz)
  have hc1 := Lp.coeFn_const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)
  rw [hv0] at hc1
  obtain ⟨_, hx⟩ := (hc1.symm.trans (Lp.coeFn_zero ℝ 2 _)).exists
  exact one_ne_zero hx
end SemilinearExistence
end PaperLib.Analysis.EllipticPDE
end
