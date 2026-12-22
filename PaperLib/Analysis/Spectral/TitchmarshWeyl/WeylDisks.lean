/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Spectral.TitchmarshWeyl.Fundamental

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Weyl Disks, Titchmarsh–Weyl $m$-Functions, and Weyl's Limit-Point / Limit-Circle Alternative

Develops the geometric Weyl-disk theory on $\mathbb{C} \setminus \mathbb{R}$, the canonical
Titchmarsh–Weyl $m$-functions $m_\pm(x_0, \lambda)$ and $L^2$ Weyl solutions
$\psi_\pm(x; x_0, \lambda)$, and Weyl's limit-point / limit-circle alternative for the 1D
Schrödinger operator $L = -\partial_x^2 + V(x)$ with $V \in L^1_{\mathrm{loc}}(\mathbb{R})$.

## Main declarations

* `TitchmarshWeyl.memLp_two_Ici_iff_bddAbove_integral`,
  `TitchmarshWeyl.tendsto_integral_norm_sq_Ici`, `TitchmarshWeyl.integral_norm_sq_Ici_eq_sSup`,
  `TitchmarshWeyl.memLp_two_Iic_iff_reflect`: half-line $L^2([x_0, \infty))$ bounded-integral
  characterization and reflection duality between $L^2((-\infty, x_0])$ and $L^2([x_0, \infty))$.
* `TitchmarshWeyl.dirichletM`, `TitchmarshWeyl.dirichletM_def`,
  `TitchmarshWeyl.integral_norm_sq_phiSol_pos`,
  `TitchmarshWeyl.integral_norm_sq_thetaSol_add_mul_phiSol_pos`,
  `TitchmarshWeyl.phiSol_ne_zero_of_im_ne_zero`, `TitchmarshWeyl.differentiableOn_dirichletM`,
  `TitchmarshWeyl.im_dirichletM`, `TitchmarshWeyl.im_dirichletM_of_lt`,
  `TitchmarshWeyl.conj_dirichletM`, `TitchmarshWeyl.dirichletM_reflect`: finite-interval Dirichlet
  $m$-function $m_D(x_0, b, \lambda) = -\theta(b) / \phi(b)$, strict positivity of fundamental
  square integrals, non-vanishing denominator off $\mathbb{R}$, holomorphy, Herglotz imaginary-part
  identities, Schwarz symmetry, and reflection duality.
* `TitchmarshWeyl.weylCenter`, `TitchmarshWeyl.weylRadius`, `TitchmarshWeyl.weylDisk`,
  `TitchmarshWeyl.weylDisk_eq_closedBall`, `TitchmarshWeyl.dirichletM_mem_weylSphere`,
  `TitchmarshWeyl.dirichletM_mem_weylDisk`, `TitchmarshWeyl.weylDisk_anti`,
  `TitchmarshWeyl.conj_mem_weylDisk_iff`, `TitchmarshWeyl.nonempty_iInter_weylDisk`: nested compact
  Weyl disks $D_b(x_0, \lambda) = \overline{B}(c_b(x_0, \lambda), r_b(x_0, \lambda))$ and Cantor
  intersection nonemptiness.
* `TitchmarshWeyl.weylMPlus`, `TitchmarshWeyl.weylMMinus`, `TitchmarshWeyl.weylSolPlus`,
  `TitchmarshWeyl.weylSolPlusDeriv`, `TitchmarshWeyl.weylSolMinus`,
  `TitchmarshWeyl.weylSolMinusDeriv`, `TitchmarshWeyl.memLp_weylSolPlus`,
  `TitchmarshWeyl.im_weylMPlus_pos`, `TitchmarshWeyl.memLp_weylSolMinus`,
  `TitchmarshWeyl.im_weylMMinus_neg`, `TitchmarshWeyl.exists_weylSol_right`,
  `TitchmarshWeyl.exists_weylSol_left`: canonical right/left Weyl $m$-functions and $L^2$ Weyl
  solutions.
* `TitchmarshWeyl.IsLimitPointPos`, `TitchmarshWeyl.IsLimitPointNeg`,
  `TitchmarshWeyl.isLimitPointNeg_iff_reflect`,
  `TitchmarshWeyl.memLp_of_memLp_thetaSol_phiSol`,
  `TitchmarshWeyl.isLimitPointPos_of_exists_not_memLp`,
  `TitchmarshWeyl.eqOn_weylSolPlus_of_memLp`, `TitchmarshWeyl.eq_weylMPlus_of_memLp`,
  `TitchmarshWeyl.eq_weylMMinus_of_memLp`, `TitchmarshWeyl.not_memLp_phiSol_of_isLimitPointPos`,
  `TitchmarshWeyl.tendsto_weylRadius_zero`, `TitchmarshWeyl.tendsto_dirichletM_weylMPlus`,
  `TitchmarshWeyl.conj_weylMPlus`, `TitchmarshWeyl.conj_weylMMinus`: Weyl's alternative, invariance
  in $(x_0, \lambda)$, uniqueness of the $L^2$ Weyl solution, radius collapse $r_b \to 0$,
  convergence $m_D(x_0, b, \lambda) \to m_+(x_0, \lambda)$, and Schwarz symmetry.
* `TitchmarshWeyl.isLimitPointPos_zero`, `TitchmarshWeyl.weylMPlus_zero_neg_sq`,
  `TitchmarshWeyl.exists_not_isLimitPointPos`: free-particle limit-point witness and rapid negative
  potential $V(x) = 1 - e^{4x}$ limit-circle witness.

## References

* Matthias Ehrhardt, Chunxiong Zheng, *Absorbing Boundary Conditions for Variable Potential
  Schr\"odinger Equations via Titchmarsh-Weyl Theory*, arXiv:2408.00671 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace TitchmarshWeyl

/-! ### 1. Half-Line $L^2$ Characterization and Spatial Reflection -/

section HalfLineL2

/-- For a function `u : ℝ → ℂ` continuous on `Ici x₀`, membership in `L²(Ici x₀)` is equivalent to
uniform boundedness of the finite-interval square integrals `∫ t in x₀..b, ‖u t‖ ^ 2` for
`b ≥ x₀`. -/
theorem memLp_two_Ici_iff_bddAbove_integral {u : ℝ → ℂ} {x₀ : ℝ} (hu : ContinuousOn u (Ici x₀)) :
    MemLp u 2 (volume.restrict (Ici x₀)) ↔
      BddAbove { r : ℝ | ∃ b ≥ x₀, r = ∫ t in x₀..b, ‖u t‖ ^ 2 } := by
  have hm : AEStronglyMeasurable u (volume.restrict (Ici x₀)) :=
    hu.aestronglyMeasurable measurableSet_Ici
  rw [memLp_two_iff_integrable_sq_norm hm]
  change IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ici x₀) volume ↔ _
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  constructor
  · intro hint
    refine ⟨∫ t in Ioi x₀, ‖u t‖ ^ 2, fun _ ⟨b, hb, hr⟩ ↦ ?_⟩
    rw [hr, intervalIntegral.integral_of_le hb]
    exact setIntegral_mono_set hint (Eventually.of_forall fun t ↦ sq_nonneg ‖u t‖)
      Ioc_subset_Ioi_self.eventuallySubset
  · rintro ⟨C, hC⟩
    have hfi : ∀ b : ℝ, IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioc x₀ b) volume := fun b ↦
      (le_or_gt x₀ b).elim
        (fun _ ↦ (((continuous_norm.pow 2).comp_continuousOn
          (hu.mono Icc_subset_Ici_self)).integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self)
        fun hb ↦ Ioc_eq_empty hb.not_gt ▸ integrableOn_empty
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C x₀ hfi tendsto_id ?_
    filter_upwards [Ici_mem_atTop x₀] with b hb
    rw [intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (sq_nonneg ‖u t‖)]
    exact hC ⟨b, hb, rfl⟩

/-- When `u` is continuous on `Ici x₀` and belongs to `L²(Ici x₀)`, the finite-interval square
integrals `∫ t in x₀..b, ‖u t‖ ^ 2` converge monotonically to `∫ t in Ici x₀, ‖u t‖ ^ 2` as
`b → +∞`. -/
theorem tendsto_integral_norm_sq_Ici {u : ℝ → ℂ} {x₀ : ℝ} (hu : ContinuousOn u (Ici x₀))
    (hLp : MemLp u 2 (volume.restrict (Ici x₀))) :
    Tendsto (fun b ↦ ∫ t in x₀..b, ‖u t‖ ^ 2) atTop (𝓝 (∫ t in Ici x₀, ‖u t‖ ^ 2)) := by
  have hint : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioi x₀) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp
      ((memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable measurableSet_Ici)).mp hLp)
  rw [integral_Ici_eq_integral_Ioi]
  exact intervalIntegral_tendsto_integral_Ioi x₀ hint tendsto_id

/-- When `u` is continuous on `Ici x₀` and lies in `L²(Ici x₀)`, its half-line square integral
equals the supremum of `∫ t in x₀..b, ‖u t‖ ^ 2` over `b ≥ x₀`. -/
theorem integral_norm_sq_Ici_eq_sSup {u : ℝ → ℂ} {x₀ : ℝ} (hu : ContinuousOn u (Ici x₀))
    (hLp : MemLp u 2 (volume.restrict (Ici x₀))) :
    ∫ t in Ici x₀, ‖u t‖ ^ 2 = sSup { r : ℝ | ∃ b ≥ x₀, r = ∫ t in x₀..b, ‖u t‖ ^ 2 } := by
  let S : Set ℝ := { r : ℝ | ∃ b ≥ x₀, r = ∫ t in x₀..b, ‖u t‖ ^ 2 }
  have hbdd : BddAbove S := (memLp_two_Ici_iff_bddAbove_integral hu).mp hLp
  have hint : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ici x₀) volume :=
    (memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable measurableSet_Ici)).mp hLp
  refine le_antisymm (le_of_tendsto (tendsto_integral_norm_sq_Ici hu hLp) ?_)
    (csSup_le ⟨0, x₀, le_rfl, by simp⟩ fun _ ⟨b, hb, hr⟩ ↦ hr ▸ ?_)
  · filter_upwards [Ici_mem_atTop x₀] with b hb using le_csSup hbdd ⟨b, hb, rfl⟩
  · rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_mono_set hint (Eventually.of_forall fun t ↦ sq_nonneg ‖u t‖)
      (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self).eventuallySubset

/-- Spatial reflection around `x₀` maps `L²(Iic x₀)` bijectively onto `L²(Ici x₀)`. -/
theorem memLp_two_Iic_iff_reflect {u : ℝ → ℂ} (x₀ : ℝ) :
    MemLp u 2 (volume.restrict (Iic x₀)) ↔
      MemLp (fun y ↦ u (2 * x₀ - y)) 2 (volume.restrict (Ici x₀)) := by
  have hpre : (fun y ↦ 2 * x₀ - y) ⁻¹' Iic x₀ = Ici x₀ := by
    ext y; simp only [mem_preimage, mem_Iic, mem_Ici]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmp : MeasurePreserving (fun y ↦ 2 * x₀ - y)
      (volume.restrict (Ici x₀)) (volume.restrict (Iic x₀)) :=
    hpre ▸ (Measure.measurePreserving_sub_left (volume : Measure ℝ)
      (2 * x₀)).restrict_preimage (s := Iic x₀) measurableSet_Iic
  rw [← hmp.map_eq, (measurableEmbedding_subLeft (2 * x₀)).memLp_map_measure_iff]; rfl

private lemma locallyIntegrable_reflect_center {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (x₀ : ℝ) : LocallyIntegrable (fun y ↦ V (2 * x₀ - y)) volume := fun x ↦ by
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  have hpre : (fun y ↦ 2 * x₀ - y) ⁻¹' Icc (2 * x₀ - (x + 1)) (2 * x₀ - (x - 1)) =
      Icc (x - 1) (x + 1) := by
    ext y; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * x₀)).restrict_preimage
    (s := Icc (2 * x₀ - (x + 1)) (2 * x₀ - (x - 1))) measurableSet_Icc
  rw [hpre] at hmp
  exact hmp.integrable_comp_of_integrable (hV.integrableOn_isCompact isCompact_Icc)

private lemma intervalIntegral_norm_sq_pos_of_ne_zero {u : ℝ → ℂ} (hu : Continuous u)
    {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Ioo a b) (hne : u t₀ ≠ 0) :
    0 < ∫ t in a..b, ‖u t‖ ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ ‖u t‖ ^ 2
  have hf_cont : Continuous f := (continuous_norm.pow 2).comp hu
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t ↦ sq_nonneg ‖u t‖) (hf_cont.intervalIntegrable a b)]
  refine ⟨hab, ((hf_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume
    ⟨t₀, mem_support.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)), ht₀⟩).trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))⟩

end HalfLineL2

/-! ### 2. Finite-Interval Dirichlet $m$-Function `dirichletM` -/

section DirichletM

/-- The finite-interval **Dirichlet $m$-function** `dirichletM V x₀ b lam = -θ(b) / φ(b)`, selected
so that `θ(x) + dirichletM V x₀ b lam * φ(x)` vanishes at the endpoint `x = b`. -/
noncomputable def dirichletM (V : ℝ → ℝ) (x₀ b : ℝ) (lam : ℂ) : ℂ :=
  -thetaSol V x₀ lam b / phiSol V x₀ lam b

/-- Definitional formula for `TitchmarshWeyl.dirichletM`. -/
theorem dirichletM_def (V : ℝ → ℝ) (x₀ b : ℝ) (lam : ℂ) :
    dirichletM V x₀ b lam = -thetaSol V x₀ lam b / phiSol V x₀ lam b := by rfl

variable {V : ℝ → ℝ}

/-- Strict positivity of `∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2` for `x₀ < b` and any `lam : ℂ`. -/
theorem integral_norm_sq_phiSol_pos (hV : LocallyIntegrable V volume) (lam : ℂ) {x₀ b : ℝ}
    (hb : x₀ < b) : 0 < ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2 := by
  have hsol := isSchrodingerSolOn_phiSol hV x₀ lam
  by_contra! hle
  have heq_zero : ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2 = 0 :=
    le_antisymm hle (intervalIntegral.integral_nonneg hb.le fun _ _ ↦ sq_nonneg _)
  have hvanish : ∀ t ∈ Ioo x₀ b, phiSol V x₀ lam t = 0 := by
    intro t ht
    by_contra hne
    exact (intervalIntegral_norm_sq_pos_of_ne_zero hsol.continuous hb ht hne).ne' heq_zero
  have hd_within : HasDerivWithinAt (phiSol V x₀ lam) 0 (Ioi x₀) x₀ := by
    have hev : phiSol V x₀ lam =ᶠ[𝓝[>] x₀] fun _ ↦ (0 : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT hb] with t ht using hvanish t ht
    exact (hasDerivWithinAt_const x₀ (Ioi x₀) (0 : ℂ)).congr_of_eventuallyEq hev (by simp)
  have hd_one : HasDerivWithinAt (phiSol V x₀ lam) 1 (Ioi x₀) x₀ := by
    simpa using (hasDerivAt_phiSol hV x₀ lam x₀).hasDerivWithinAt (s := Ioi x₀)
  have h10 : (1 : ℂ) = 0 :=
    (hd_one.derivWithin (uniqueDiffWithinAt_Ioi x₀)).symm.trans
      (hd_within.derivWithin (uniqueDiffWithinAt_Ioi x₀))
  exact one_ne_zero h10

/-- Strict positivity of `∫ t in x₀..b, ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2` for
`x₀ < b`, any `lam : ℂ`, and any `m : ℂ`. -/
theorem integral_norm_sq_thetaSol_add_mul_phiSol_pos (hV : LocallyIntegrable V volume)
    (lam m : ℂ) {x₀ b : ℝ} (hb : x₀ < b) :
    0 < ∫ t in x₀..b, ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2 := by
  let ψ : ℝ → ℂ := fun t ↦ thetaSol V x₀ lam t + m * phiSol V x₀ lam t
  have hψ_cont : Continuous ψ :=
    (isSchrodingerSolOn_thetaSol hV x₀ lam).continuous.add
      (continuous_const.mul (isSchrodingerSolOn_phiSol hV x₀ lam).continuous)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hψ_cont.continuousAt (x := x₀)).eventually_ne (y := 0) (by simp [ψ]))
  let δ : ℝ := min (ε / 2) ((b - x₀) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  refine intervalIntegral_norm_sq_pos_of_ne_zero hψ_cont hb (t₀ := x₀ + δ)
    ⟨by linarith, by linarith [min_le_right (ε / 2) ((b - x₀) / 2)]⟩ (hball ?_)
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
  exact (min_le_left _ _).trans_lt (by linarith)

/-- Off the real spectral axis (`lam.im ≠ 0`), `phiSol V x₀ lam b` never vanishes at any `b ≠ x₀`.
-/
theorem phiSol_ne_zero_of_im_ne_zero (hV : LocallyIntegrable V volume) {lam : ℂ}
    (hlam : lam.im ≠ 0) {x₀ b : ℝ} (hb : b ≠ x₀) :
    phiSol V x₀ lam b ≠ 0 := by
  intro hzero
  have hgreen := im_conj_mul_deriv_sub_uIcc (isSchrodingerSolOn_phiSol hV x₀ lam)
    (subset_univ (uIcc x₀ b))
  simp only [hzero, phiSol_self, map_zero, zero_mul, sub_zero, Complex.zero_im] at hgreen
  have hint_zero : ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2 = 0 := by
    have hmul : lam.im * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hlam
  rcases hb.lt_or_gt with hlt | hgt
  · have hpos : 0 < ∫ t in b..x₀, ‖phiSol V x₀ lam t‖ ^ 2 := by
      have href : ∀ t, ‖phiSol V x₀ lam t‖ ^ 2 =
          ‖phiSol (fun z ↦ V (2 * x₀ - z)) x₀ lam (2 * x₀ - t)‖ ^ 2 := fun t ↦ by
        rw [(phiSol_reflect hV x₀ lam (2 * x₀ - t)).1,
          show 2 * x₀ - (2 * x₀ - t) = t by ring, norm_neg]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun y ↦ ‖phiSol (fun z ↦ V (2 * x₀ - z)) x₀ lam y‖ ^ 2) (2 * x₀) (a := b) (b := x₀)
      simp only [← href, show 2 * x₀ - x₀ = x₀ by ring] at hcomp
      rw [hcomp]
      exact integral_norm_sq_phiSol_pos (locallyIntegrable_reflect_center hV x₀) lam (by linarith)
    rw [intervalIntegral.integral_symm, neg_eq_zero] at hint_zero
    exact hpos.ne' hint_zero
  · exact (integral_norm_sq_phiSol_pos hV lam hgt).ne' hint_zero

/-- At the endpoint `x = b` (`b ≠ x₀`, `lam.im ≠ 0`), the Dirichlet combination
`θ(b) + dirichletM V x₀ b lam * φ(b)` vanishes identically. -/
theorem thetaSol_add_dirichletM_mul_phiSol_self (hV : LocallyIntegrable V volume) {lam : ℂ}
    (hlam : lam.im ≠ 0) {x₀ b : ℝ} (hb : b ≠ x₀) :
    thetaSol V x₀ lam b + dirichletM V x₀ b lam * phiSol V x₀ lam b = 0 := by
  have hne := phiSol_ne_zero_of_im_ne_zero hV hlam hb
  rw [dirichletM_def]; field_simp [hne]; ring

/-- For `b ≠ x₀`, `dirichletM V x₀ b` is holomorphic on `{lam : ℂ | lam.im ≠ 0}`. -/
theorem differentiableOn_dirichletM (hV : LocallyIntegrable V volume) {x₀ b : ℝ} (hb : b ≠ x₀) :
    DifferentiableOn ℂ (dirichletM V x₀ b) {lam : ℂ | lam.im ≠ 0} := by
  intro lam hlam
  exact (((differentiable_thetaSol hV x₀ b lam).neg.div (differentiable_phiSol hV x₀ b lam)
    (phiSol_ne_zero_of_im_ne_zero hV hlam hb))).differentiableWithinAt

/-- **Green's identity for `(dirichletM V x₀ b lam).im`** when `x₀ < b` and `lam.im ≠ 0`. -/
theorem im_dirichletM (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b : ℝ} (hb : x₀ < b) :
    (dirichletM V x₀ b lam).im = lam.im * ∫ t in x₀..b,
      ‖thetaSol V x₀ lam t + dirichletM V x₀ b lam * phiSol V x₀ lam t‖ ^ 2 := by
  set m := dirichletM V x₀ b lam
  let ψ : ℝ → ℂ := fun t ↦ thetaSol V x₀ lam t + m * phiSol V x₀ lam t
  let ψ' : ℝ → ℂ := fun t ↦ thetaDeriv V x₀ lam t + m * phiDeriv V x₀ lam t
  have hsol : IsSchrodingerSolOn V lam ψ ψ' Set.univ :=
    (isSchrodingerSolOn_thetaSol hV x₀ lam).add
      ((isSchrodingerSolOn_phiSol hV x₀ lam).const_mul m)
  have hgreen := im_conj_mul_deriv_sub hsol hb.le (subset_univ (Icc x₀ b))
  have hψb : ψ b = 0 := thetaSol_add_dirichletM_mul_phiSol_self hV hlam hb.ne'
  have hψ0 : ψ x₀ = 1 := by simp [ψ]
  have hψ'0 : ψ' x₀ = m := by simp [ψ']
  simp only [hψb, hψ0, hψ'0, map_zero, map_one, zero_mul, one_mul, Complex.zero_im] at hgreen
  linarith

/-- **Green's identity for `(dirichletM V x₀ b lam).im`** when `b < x₀` and `lam.im ≠ 0`. -/
theorem im_dirichletM_of_lt (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b : ℝ} (hb : b < x₀) :
    (dirichletM V x₀ b lam).im = -lam.im * ∫ t in b..x₀,
      ‖thetaSol V x₀ lam t + dirichletM V x₀ b lam * phiSol V x₀ lam t‖ ^ 2 := by
  set m := dirichletM V x₀ b lam
  let ψ : ℝ → ℂ := fun t ↦ thetaSol V x₀ lam t + m * phiSol V x₀ lam t
  let ψ' : ℝ → ℂ := fun t ↦ thetaDeriv V x₀ lam t + m * phiDeriv V x₀ lam t
  have hsol : IsSchrodingerSolOn V lam ψ ψ' Set.univ :=
    (isSchrodingerSolOn_thetaSol hV x₀ lam).add
      ((isSchrodingerSolOn_phiSol hV x₀ lam).const_mul m)
  have hgreen := im_conj_mul_deriv_sub hsol hb.le (subset_univ (Icc b x₀))
  have hψb : ψ b = 0 := thetaSol_add_dirichletM_mul_phiSol_self hV hlam hb.ne
  have hψ0 : ψ x₀ = 1 := by simp [ψ]
  have hψ'0 : ψ' x₀ = m := by simp [ψ']
  simp only [hψb, hψ0, hψ'0, map_zero, map_one, zero_mul, one_mul, Complex.zero_im] at hgreen
  linarith

/-- Strict Herglotz positivity `0 < (dirichletM V x₀ b lam).im` for `x₀ < b` and `0 < lam.im`. -/
theorem im_dirichletM_pos (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : 0 < lam.im)
    {x₀ b : ℝ} (hb : x₀ < b) : 0 < (dirichletM V x₀ b lam).im := by
  rw [im_dirichletM hV hlam.ne' hb]
  exact mul_pos hlam (integral_norm_sq_thetaSol_add_mul_phiSol_pos hV lam _ hb)

/-- **Schwarz conjugation symmetry** of `dirichletM`. -/
theorem conj_dirichletM (hV : LocallyIntegrable V volume) (x₀ b : ℝ) (lam : ℂ) :
    starRingEnd ℂ (dirichletM V x₀ b lam) = dirichletM V x₀ b (starRingEnd ℂ lam) := by
  simp only [dirichletM_def, map_div₀, map_neg, conj_thetaSol hV, conj_phiSol hV]

/-- **Spatial reflection symmetry** of `dirichletM` around `x₀`. -/
theorem dirichletM_reflect (hV : LocallyIntegrable V volume) (x₀ a : ℝ) (lam : ℂ) :
    dirichletM (fun z ↦ V (2 * x₀ - z)) x₀ (2 * x₀ - a) lam = -dirichletM V x₀ a lam := by
  rw [dirichletM_def, dirichletM_def, (thetaSol_reflect hV x₀ lam (2 * x₀ - a)).1,
    (phiSol_reflect hV x₀ lam (2 * x₀ - a)).1]
  simp only [show 2 * x₀ - (2 * x₀ - a) = a by ring, div_neg]

/-- Strict anti-Herglotz negativity `(dirichletM V x₀ b lam).im < 0` for `b < x₀` and `0 < lam.im`.
-/
theorem im_dirichletM_neg_of_lt (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : 0 < lam.im)
    {x₀ b : ℝ} (hb : b < x₀) : (dirichletM V x₀ b lam).im < 0 := by
  have hpos := im_dirichletM_pos (locallyIntegrable_reflect_center hV x₀) hlam
    (b := 2 * x₀ - b) (by linarith)
  rw [dirichletM_reflect hV x₀ b lam, Complex.neg_im] at hpos
  linarith

end DirichletM

/-! ### 3. Weyl Disks, Metric Closed-Ball Identity, and Cantor Compactness -/

section WeylDisks

/-- The **Weyl circle center** `c_b(x₀, lam)` for endpoint `b` and spectral parameter `lam`. -/
noncomputable def weylCenter (V : ℝ → ℝ) (x₀ b : ℝ) (lam : ℂ) : ℂ :=
  -(∫ t in x₀..b, starRingEnd ℂ (phiSol V x₀ lam t) * thetaSol V x₀ lam t) /
      (∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2) +
    Complex.I / (2 * lam.im * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2)

/-- Definitional formula for `TitchmarshWeyl.weylCenter`. -/
theorem weylCenter_def (V : ℝ → ℝ) (x₀ b : ℝ) (lam : ℂ) :
    weylCenter V x₀ b lam =
      -(∫ t in x₀..b, starRingEnd ℂ (phiSol V x₀ lam t) * thetaSol V x₀ lam t) /
          (∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2) +
        Complex.I / (2 * lam.im * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2) := by rfl

/-- The **Weyl circle radius** `r_b(x₀, lam) = (2 * |lam.im| * ∫_{x₀}^b ‖φ(t)‖² dt)⁻¹`. -/
noncomputable def weylRadius (V : ℝ → ℝ) (x₀ b : ℝ) (lam : ℂ) : ℝ :=
  (2 * |lam.im| * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2)⁻¹

/-- Definitional formula for `TitchmarshWeyl.weylRadius`. -/
theorem weylRadius_def (V : ℝ → ℝ) (x₀ b : ℝ) (lam : ℂ) :
    weylRadius V x₀ b lam = (2 * |lam.im| * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2)⁻¹ := by rfl

/-- The **Weyl disk** `weylDisk V x₀ b lam` at endpoint `b`, defined by the quadratic Green
inequality `lam.im ^ 2 * ∫_{x₀}^b ‖θ + m φ‖² ≤ lam.im * m.im`. -/
def weylDisk (V : ℝ → ℝ) (x₀ b : ℝ) (lam : ℂ) : Set ℂ :=
  { m : ℂ | lam.im ^ 2 *
      (∫ t in x₀..b, ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2) ≤ lam.im * m.im }

/-- Definitional formula for `TitchmarshWeyl.weylDisk`. -/
theorem weylDisk_def (V : ℝ → ℝ) (x₀ b : ℝ) (lam : ℂ) :
    weylDisk V x₀ b lam =
      { m : ℂ | lam.im ^ 2 *
          (∫ t in x₀..b, ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2) ≤ lam.im * m.im } := by
  rfl

@[simp, grind =]
theorem mem_weylDisk_iff {V : ℝ → ℝ} {x₀ b : ℝ} {lam m : ℂ} :
    m ∈ weylDisk V x₀ b lam ↔
      lam.im ^ 2 * (∫ t in x₀..b, ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2) ≤
        lam.im * m.im := Iff.rfl

variable {V : ℝ → ℝ}

/-- Strict positivity of `weylRadius V x₀ b lam` for `x₀ < b` and `lam.im ≠ 0`. -/
theorem weylRadius_pos (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b : ℝ} (hb : x₀ < b) : 0 < weylRadius V x₀ b lam := by
  rw [weylRadius_def]
  have h1 := abs_pos.mpr hlam; have h2 := integral_norm_sq_phiSol_pos hV lam hb; positivity

/-- Antotonicity of `weylRadius V x₀ · lam` for `x₀ < b₁ ≤ b₂` and `lam.im ≠ 0`. -/
theorem weylRadius_anti (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b₁ b₂ : ℝ} (hb₁ : x₀ < b₁) (hb : b₁ ≤ b₂) :
    weylRadius V x₀ b₂ lam ≤ weylRadius V x₀ b₁ lam := by
  rw [weylRadius_def, weylRadius_def]
  have hpos₁ : 0 < 2 * |lam.im| * ∫ t in x₀..b₁, ‖phiSol V x₀ lam t‖ ^ 2 := by
    have h1 := abs_pos.mpr hlam; have h2 := integral_norm_sq_phiSol_pos hV lam hb₁; positivity
  refine inv_anti₀ hpos₁ (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact intervalIntegral.integral_mono_interval le_rfl hb₁.le hb
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (((continuous_norm.pow 2).comp
      (isSchrodingerSolOn_phiSol hV x₀ lam).continuous).intervalIntegrable x₀ b₂)

private lemma weyl_quadratic_identity (hV : LocallyIntegrable V volume) {lam : ℂ}
    (hlam : lam.im ≠ 0) {x₀ b : ℝ} (hb : x₀ < b) (m : ℂ) :
    lam.im ^ 2 * (∫ t in x₀..b, ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2) -
        lam.im * m.im =
      (lam.im ^ 2 * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2) *
        (‖m - weylCenter V x₀ b lam‖ ^ 2 - weylRadius V x₀ b lam ^ 2) := by
  let θ := thetaSol V x₀ lam
  let θ' := thetaDeriv V x₀ lam
  let φ := phiSol V x₀ lam
  let φ' := phiDeriv V x₀ lam
  have hθ_sol : IsSchrodingerSolOn V lam θ θ' Set.univ := isSchrodingerSolOn_thetaSol hV x₀ lam
  have hφ_sol : IsSchrodingerSolOn V lam φ φ' Set.univ := isSchrodingerSolOn_phiSol hV x₀ lam
  let A : ℝ := ∫ t in x₀..b, ‖φ t‖ ^ 2
  let B : ℂ := ∫ t in x₀..b, starRingEnd ℂ (φ t) * θ t
  let C : ℝ := ∫ t in x₀..b, ‖θ t‖ ^ 2
  have hA_pos : 0 < A := integral_norm_sq_phiSol_pos hV lam hb
  have hsub_lam : starRingEnd ℂ lam - lam = -2 * Complex.I * (lam.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hW_φθ := scalarWronskian_sub_eq_integral_of_le hφ_sol.conj hθ_sol hb.le (subset_univ _)
  have hW_φφ := scalarWronskian_sub_eq_integral_of_le hφ_sol.conj hφ_sol hb.le (subset_univ _)
  have hW_θθ := scalarWronskian_sub_eq_integral_of_le hθ_sol.conj hθ_sol hb.le (subset_univ _)
  have hi_A : IntervalIntegrable (fun t ↦ ‖φ t‖ ^ 2) volume x₀ b :=
    ((continuous_norm.pow 2).comp hφ_sol.continuous).intervalIntegrable x₀ b
  have hi_C : IntervalIntegrable (fun t ↦ ‖θ t‖ ^ 2) volume x₀ b :=
    ((continuous_norm.pow 2).comp hθ_sol.continuous).intervalIntegrable x₀ b
  have hφφ_int : (∫ t in x₀..b, starRingEnd ℂ (φ t) * φ t) = (A : ℂ) := by
    have hprod : (fun t ↦ starRingEnd ℂ (φ t) * φ t) = fun t ↦ Complex.ofRealCLM (‖φ t‖ ^ 2) :=
      funext fun t ↦ by rw [Complex.conj_mul', Complex.ofRealCLM_apply]; push_cast; rfl
    exact (congrArg (∫ t in x₀..b, · t) hprod).trans
      (Complex.ofRealCLM.intervalIntegral_comp_comm hi_A)
  have hθθ_int : (∫ t in x₀..b, starRingEnd ℂ (θ t) * θ t) = (C : ℂ) := by
    have hprod : (fun t ↦ starRingEnd ℂ (θ t) * θ t) = fun t ↦ Complex.ofRealCLM (‖θ t‖ ^ 2) :=
      funext fun t ↦ by rw [Complex.conj_mul', Complex.ofRealCLM_apply]; push_cast; rfl
    exact (congrArg (∫ t in x₀..b, · t) hprod).trans
      (Complex.ofRealCLM.intervalIntegral_comp_comm hi_C)
  rw [hsub_lam] at hW_φθ hW_φφ hW_θθ; rw [hφφ_int] at hW_φφ; rw [hθθ_int] at hW_θθ
  have hinit : θ x₀ = 1 ∧ θ' x₀ = 0 ∧ φ x₀ = 0 ∧ φ' x₀ = 1 :=
    ⟨thetaSol_self _ _ _, thetaDeriv_self _ _ _, phiSol_self _ _ _, phiDeriv_self _ _ _⟩
  simp only [TauCeti.scalarWronskian_apply, hinit.1, hinit.2.1, hinit.2.2.1, hinit.2.2.2,
    map_zero, map_one, mul_zero, mul_one, sub_zero, zero_sub] at hW_φθ hW_φφ hW_θθ
  set W₁ : ℂ := starRingEnd ℂ (φ b) * θ' b - starRingEnd ℂ (φ' b) * θ b
  set W₂ : ℂ := starRingEnd ℂ (φ b) * φ' b - starRingEnd ℂ (φ' b) * φ b
  set W₃ : ℂ := starRingEnd ℂ (θ b) * θ' b - starRingEnd ℂ (θ' b) * θ b
  have hdet_b : θ b * φ' b - θ' b * φ b = 1 :=
    thetaSol_mul_phiDeriv_sub_thetaDeriv_mul_phiSol hV x₀ lam b
  have hdet_conj : starRingEnd ℂ (θ b) * starRingEnd ℂ (φ' b) -
      starRingEnd ℂ (θ' b) * starRingEnd ℂ (φ b) = 1 := by
    simpa only [map_sub, map_mul, map_one] using congrArg (starRingEnd ℂ) hdet_b
  have hW_alg : W₂ * W₃ + W₁ * starRingEnd ℂ W₁ = 1 := by
    have hid_ring : W₂ * W₃ + W₁ * starRingEnd ℂ W₁ = (θ b * φ' b - θ' b * φ b) *
        (starRingEnd ℂ (θ b) * starRingEnd ℂ (φ' b) -
          starRingEnd ℂ (θ' b) * starRingEnd ℂ (φ b)) := by
      dsimp only [W₁, W₂, W₃]
      simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    rw [hid_ring, hdet_b, hdet_conj, mul_one]
  have hAC_id : lam.im ^ 2 * (A * C - ‖B‖ ^ 2) = -lam.im * B.im := by
    have hre := congrArg Complex.re hW_alg
    rw [show W₁ = -1 - 2 * Complex.I * (lam.im : ℂ) * B by linear_combination hW_φθ,
      show W₂ = -2 * Complex.I * (lam.im : ℂ) * (A : ℂ) by linear_combination hW_φφ,
      show W₃ = -2 * Complex.I * (lam.im : ℂ) * (C : ℂ) by linear_combination hW_θθ] at hre
    have hre_calc :
        ((-2 * Complex.I * (lam.im : ℂ) * (A : ℂ)) * (-2 * Complex.I * (lam.im : ℂ) * (C : ℂ)) +
          (-1 - 2 * Complex.I * (lam.im : ℂ) * B) *
            starRingEnd ℂ (-1 - 2 * Complex.I * (lam.im : ℂ) * B)).re =
        1 - 4 * lam.im ^ 2 * A * C + 4 * lam.im ^ 2 * (B.re ^ 2 + B.im ^ 2) -
          4 * lam.im * B.im := by simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre_calc, Complex.one_re] at hre
    have hB_norm : B.re ^ 2 + B.im ^ 2 = ‖B‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith
  have hexpand_pt : ∀ t : ℝ, ‖θ t + m * φ t‖ ^ 2 =
      ‖θ t‖ ^ 2 + 2 * (m * (φ t * starRingEnd ℂ (θ t))).re + ‖m‖ ^ 2 * ‖φ t‖ ^ 2 := fun t ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hi_B_conj : IntervalIntegrable (fun t ↦ φ t * starRingEnd ℂ (θ t)) volume x₀ b :=
    (hφ_sol.continuous.mul (Complex.continuous_conj.comp hθ_sol.continuous)).intervalIntegrable x₀ b
  have hi_mB_re : IntervalIntegrable (fun t ↦ (m * (φ t * starRingEnd ℂ (θ t))).re) volume x₀ b :=
    (Complex.continuous_re.comp (continuous_const.mul
      (hφ_sol.continuous.mul (Complex.continuous_conj.comp hθ_sol.continuous)))).intervalIntegrable
      x₀ b
  have hB_conj_int : (∫ t in x₀..b, φ t * starRingEnd ℂ (θ t)) = starRingEnd ℂ B := by
    have hfun : (fun t ↦ φ t * starRingEnd ℂ (θ t)) =
        fun t ↦ Complex.conjCLE.toContinuousLinearMap (starRingEnd ℂ (φ t) * θ t) :=
      funext fun t ↦ by simp [Complex.conjCLE]
    have hi_B : IntervalIntegrable (fun t ↦ starRingEnd ℂ (φ t) * θ t) volume x₀ b :=
      ((Complex.continuous_conj.comp hφ_sol.continuous).mul
        hθ_sol.continuous).intervalIntegrable x₀ b
    exact (congrArg (∫ t in x₀..b, · t) hfun).trans
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi_B)
  have hmB_int : (∫ t in x₀..b, (m * (φ t * starRingEnd ℂ (θ t))).re) =
      (m * starRingEnd ℂ B).re :=
    (Complex.reCLM.intervalIntegral_comp_comm (hi_B_conj.const_mul m)).trans
      (by rw [intervalIntegral.integral_const_mul, hB_conj_int]; rfl)
  have hint_quad : (∫ t in x₀..b, ‖θ t + m * φ t‖ ^ 2) =
      C + 2 * (m * starRingEnd ℂ B).re + ‖m‖ ^ 2 * A := by
    simp_rw [hexpand_pt]
    rw [intervalIntegral.integral_add (hi_C.add (hi_mB_re.const_mul 2)) (hi_A.const_mul (‖m‖ ^ 2)),
      intervalIntegral.integral_add hi_C (hi_mB_re.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmB_int]
  change lam.im ^ 2 * (∫ t in x₀..b, ‖θ t + m * φ t‖ ^ 2) - lam.im * m.im =
    (lam.im ^ 2 * A) * (‖m - weylCenter V x₀ b lam‖ ^ 2 - weylRadius V x₀ b lam ^ 2)
  rw [hint_quad, weylCenter_def, weylRadius_def]
  change lam.im ^ 2 * (C + 2 * (m * starRingEnd ℂ B).re + ‖m‖ ^ 2 * A) - lam.im * m.im =
    (lam.im ^ 2 * A) * (‖m - (-B / (A : ℂ) + Complex.I / (2 * (lam.im : ℂ) * (A : ℂ)))‖ ^ 2 -
      (2 * |lam.im| * A)⁻¹ ^ 2)
  have hA_ne : A ≠ 0 := hA_pos.ne'
  set c := -B / (A : ℂ) + Complex.I / (2 * (lam.im : ℂ) * (A : ℂ))
  have hc_parts : -B / (A : ℂ) =
        Complex.ofReal (-B.re / A) + Complex.ofReal (-B.im / A) * Complex.I ∧
      Complex.I / (2 * (lam.im : ℂ) * (A : ℂ)) =
        Complex.ofReal (1 / (2 * lam.im * A)) * Complex.I := by
    refine ⟨by apply Complex.ext <;> simp [div_eq_mul_inv], ?_⟩
    rw [show (2 : ℂ) * (lam.im : ℂ) * (A : ℂ) = ((2 * lam.im * A : ℝ) : ℂ) by push_cast; rfl,
      div_eq_mul_inv, ← Complex.ofReal_inv]
    apply Complex.ext <;> simp [div_eq_mul_inv]
  have hc_re : c.re = -B.re / A := by dsimp only [c]; rw [hc_parts.1, hc_parts.2]; simp
  have hc_im : c.im = (1 - 2 * lam.im * B.im) / (2 * lam.im * A) := by
    dsimp only [c]; rw [hc_parts.1, hc_parts.2]; simp; field_simp [hA_ne, hlam]; ring
  have hnorm_mc : ‖m - c‖ ^ 2 = (m.re - c.re) ^ 2 + (m.im - c.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  have hnorm_m : ‖m‖ ^ 2 = m.re ^ 2 + m.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnorm_B : ‖B‖ ^ 2 = B.re ^ 2 + B.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm_mc, hc_re, hc_im, hnorm_m,
    show (m * starRingEnd ℂ B).re = m.re * B.re + m.im * B.im by simp [Complex.mul_re],
    inv_pow, mul_pow, mul_pow, sq_abs]
  field_simp [hA_ne, hlam]
  linear_combination 4 * hAC_id + 4 * lam.im ^ 2 * hnorm_B

/-- **Exact metric closed-ball characterization of the Weyl disk**: for `x₀ < b` and `lam.im ≠ 0`,
`weylDisk V x₀ b lam = Metric.closedBall (weylCenter V x₀ b lam) (weylRadius V x₀ b lam)`. -/
theorem weylDisk_eq_closedBall (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b : ℝ} (hb : x₀ < b) :
    weylDisk V x₀ b lam = Metric.closedBall (weylCenter V x₀ b lam) (weylRadius V x₀ b lam) := by
  ext m
  rw [mem_weylDisk_iff, Metric.mem_closedBall, dist_eq_norm]
  have hpos : 0 < lam.im ^ 2 * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hlam) (integral_norm_sq_phiSol_pos hV lam hb)
  have hid := weyl_quadratic_identity hV hlam hb m
  have hr_nn : 0 ≤ weylRadius V x₀ b lam := (weylRadius_pos hV hlam hb).le
  constructor
  · intro hle
    have hprod_le : (lam.im ^ 2 * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2) *
        (‖m - weylCenter V x₀ b lam‖ ^ 2 - weylRadius V x₀ b lam ^ 2) ≤ 0 := by linarith
    have hsq_le : ‖m - weylCenter V x₀ b lam‖ ^ 2 ≤ weylRadius V x₀ b lam ^ 2 := by
      nlinarith [mul_nonpos_iff.mp hprod_le]
    nlinarith [norm_nonneg (m - weylCenter V x₀ b lam)]
  · intro hle
    have hsq_le : ‖m - weylCenter V x₀ b lam‖ ^ 2 ≤ weylRadius V x₀ b lam ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hprod_le : (lam.im ^ 2 * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2) *
        (‖m - weylCenter V x₀ b lam‖ ^ 2 - weylRadius V x₀ b lam ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hsq_le)
    linarith

/-- The finite-interval Dirichlet $m$-function lies on the **Weyl circle** `Metric.sphere` of
center `weylCenter V x₀ b lam` and radius `weylRadius V x₀ b lam` (`x₀ < b`, `lam.im ≠ 0`). -/
theorem dirichletM_mem_weylSphere (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b : ℝ} (hb : x₀ < b) :
    dirichletM V x₀ b lam ∈ Metric.sphere (weylCenter V x₀ b lam) (weylRadius V x₀ b lam) := by
  rw [Metric.mem_sphere, dist_eq_norm]
  have hid := weyl_quadratic_identity hV hlam hb (dirichletM V x₀ b lam)
  have him := im_dirichletM hV hlam hb
  have hlhs : lam.im ^ 2 * (∫ t in x₀..b,
      ‖thetaSol V x₀ lam t + dirichletM V x₀ b lam * phiSol V x₀ lam t‖ ^ 2) -
      lam.im * (dirichletM V x₀ b lam).im = 0 := by
    rw [him]; ring
  rw [hlhs] at hid
  have hpos : 0 < lam.im ^ 2 * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero hlam) (integral_norm_sq_phiSol_pos hV lam hb)
  have hsq_eq : ‖dirichletM V x₀ b lam - weylCenter V x₀ b lam‖ ^ 2 =
      weylRadius V x₀ b lam ^ 2 := by
    have h0 := (mul_eq_zero.mp hid.symm).resolve_left hpos.ne'
    linarith
  have hr_nn : 0 ≤ weylRadius V x₀ b lam := (weylRadius_pos hV hlam hb).le
  nlinarith [norm_nonneg (dirichletM V x₀ b lam - weylCenter V x₀ b lam)]

/-- The Dirichlet $m$-function belongs to `weylDisk V x₀ b lam` for `x₀ < b` and `lam.im ≠ 0`. -/
theorem dirichletM_mem_weylDisk (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b : ℝ} (hb : x₀ < b) :
    dirichletM V x₀ b lam ∈ weylDisk V x₀ b lam := by
  rw [weylDisk_eq_closedBall hV hlam hb]
  exact Metric.sphere_subset_closedBall (dirichletM_mem_weylSphere hV hlam hb)

/-- **Nestedness of Weyl disks**: if `x₀ < b₁ ≤ b₂` (or `x₀ ≤ b₁ ≤ b₂`), then
`weylDisk V x₀ b₂ lam ⊆ weylDisk V x₀ b₁ lam`. -/
theorem weylDisk_anti (hV : LocallyIntegrable V volume) {x₀ b₁ b₂ : ℝ} (hb₁ : x₀ ≤ b₁)
    (hb : b₁ ≤ b₂) (lam : ℂ) :
    weylDisk V x₀ b₂ lam ⊆ weylDisk V x₀ b₁ lam := by
  intro m hm
  rw [mem_weylDisk_iff] at hm ⊢
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam.im)) hm
  have hcont : Continuous (fun t ↦ ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2) :=
    (continuous_norm.pow 2).comp ((isSchrodingerSolOn_thetaSol hV x₀ lam).continuous.add
      (continuous_const.mul (isSchrodingerSolOn_phiSol hV x₀ lam).continuous))
  exact intervalIntegral.integral_mono_interval le_rfl hb₁ hb
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (hcont.intervalIntegrable x₀ b₂)

/-- **Schwarz conjugation symmetry** of `weylDisk`: `conj m ∈ weylDisk V x₀ b (conj lam)` iff
`m ∈ weylDisk V x₀ b lam`. -/
theorem conj_mem_weylDisk_iff (hV : LocallyIntegrable V volume) (x₀ b : ℝ) (lam m : ℂ) :
    starRingEnd ℂ m ∈ weylDisk V x₀ b (starRingEnd ℂ lam) ↔ m ∈ weylDisk V x₀ b lam := by
  simp only [mem_weylDisk_iff, Complex.conj_im, neg_sq, neg_mul_neg]
  have hcongr : (fun t ↦ ‖thetaSol V x₀ (starRingEnd ℂ lam) t +
      starRingEnd ℂ m * phiSol V x₀ (starRingEnd ℂ lam) t‖ ^ 2) =
      fun t ↦ ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2 := funext fun t ↦ by
    rw [← conj_thetaSol hV, ← conj_phiSol hV, ← map_mul, ← map_add, Complex.norm_conj]
  rw [hcongr]

/-- **Cantor compactness of the Weyl-disk family**: for `hV : LocallyIntegrable V volume` and
`lam.im ≠ 0`, the intersection `⋂ b ∈ Ioi x₀, weylDisk V x₀ b lam` is nonempty. -/
theorem nonempty_iInter_weylDisk (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    (x₀ : ℝ) : (⋂ b ∈ Ioi x₀, weylDisk V x₀ b lam).Nonempty := by
  let K : ℕ → Set ℂ := fun n ↦ weylDisk V x₀ (x₀ + (n : ℝ) + 1) lam
  have hpos_n : ∀ n : ℕ, x₀ < x₀ + (n : ℝ) + 1 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨m, hm⟩ : (⋂ n : ℕ, K n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n ↦ weylDisk_anti hV (hpos_n n).le (by push_cast; linarith) lam)
      (fun n ↦ ⟨dirichletM V x₀ (x₀ + (n : ℝ) + 1) lam,
        dirichletM_mem_weylDisk hV hlam (hpos_n n)⟩)
      (by dsimp [K]; rw [weylDisk_eq_closedBall hV hlam (hpos_n 0)]; exact isCompact_closedBall _ _)
      (fun n ↦ by
        dsimp [K]; rw [weylDisk_eq_closedBall hV hlam (hpos_n n)]; exact Metric.isClosed_closedBall)
  refine ⟨m, mem_iInter₂.mpr fun b hb ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (b - x₀)
  exact weylDisk_anti hV hb.out.le (by linarith : b ≤ x₀ + (n : ℝ) + 1) lam (mem_iInter.mp hm n)

end WeylDisks

/-! ### 4. Canonical Weyl $m$-Functions and $L^2$ Weyl Solutions $\psi_\pm$ -/

section WeylSolutions

/-- The canonical right **Titchmarsh–Weyl $m$-function** `weylMPlus V x₀ lam` on `[x₀, +∞)`:
selects a point in `⋂ b ∈ Ioi x₀, weylDisk V x₀ b lam` when nonempty (in particular for every
`lam` with `lam.im ≠ 0` when `V ∈ L¹_loc`), and `0` otherwise. -/
noncomputable def weylMPlus (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) : ℂ :=
  @dite _ ((⋂ b ∈ Ioi x₀, weylDisk V x₀ b lam).Nonempty) (Classical.propDecidable _)
    (fun h ↦ h.some) (fun _ ↦ 0)

/-- Definitional formula for `TitchmarshWeyl.weylMPlus`. -/
theorem weylMPlus_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) :
    weylMPlus V x₀ lam =
      @dite _ ((⋂ b ∈ Ioi x₀, weylDisk V x₀ b lam).Nonempty) (Classical.propDecidable _)
        (fun h ↦ h.some) (fun _ ↦ 0) := by rfl

/-- The canonical left **Titchmarsh–Weyl $m$-function** `weylMMinus V x₀ lam` on `(-∞, x₀]`,
defined by reflection duality `-weylMPlus (fun y ↦ V (2 * x₀ - y)) x₀ lam`. -/
noncomputable def weylMMinus (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) : ℂ :=
  -weylMPlus (fun y ↦ V (2 * x₀ - y)) x₀ lam

/-- Definitional formula for `TitchmarshWeyl.weylMMinus`. -/
theorem weylMMinus_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) :
    weylMMinus V x₀ lam = -weylMPlus (fun y ↦ V (2 * x₀ - y)) x₀ lam := by rfl

/-- Reflection duality `weylMMinus (fun y ↦ V (2 * x₀ - y)) x₀ lam = -weylMPlus V x₀ lam`. -/
theorem weylMMinus_reflect (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) :
    weylMMinus (fun y ↦ V (2 * x₀ - y)) x₀ lam = -weylMPlus V x₀ lam := by
  have hV_eq : (fun z ↦ V (2 * x₀ - (2 * x₀ - z))) = V := funext fun z ↦ by ring_nf
  simp only [weylMMinus_def, hV_eq]

/-- The canonical right **Weyl solution** `ψ_+(x; x₀, lam) = θ(x) + m_+(x₀, lam) φ(x)`. -/
noncomputable def weylSolPlus (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  thetaSol V x₀ lam x + weylMPlus V x₀ lam * phiSol V x₀ lam x

/-- Spatial derivative `ψ_+'(x; x₀, lam) = θ'(x) + m_+(x₀, lam) φ'(x)` of `weylSolPlus`. -/
noncomputable def weylSolPlusDeriv (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  thetaDeriv V x₀ lam x + weylMPlus V x₀ lam * phiDeriv V x₀ lam x

/-- The canonical left **Weyl solution** `ψ_-(x; x₀, lam) = θ(x) + m_-(x₀, lam) φ(x)`. -/
noncomputable def weylSolMinus (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  thetaSol V x₀ lam x + weylMMinus V x₀ lam * phiSol V x₀ lam x

/-- Spatial derivative `ψ_-'(x; x₀, lam) = θ'(x) + m_-(x₀, lam) φ'(x)` of `weylSolMinus`. -/
noncomputable def weylSolMinusDeriv (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  thetaDeriv V x₀ lam x + weylMMinus V x₀ lam * phiDeriv V x₀ lam x

/-- Definitional formula for `TitchmarshWeyl.weylSolPlus`. -/
theorem weylSolPlus_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    weylSolPlus V x₀ lam x = thetaSol V x₀ lam x + weylMPlus V x₀ lam * phiSol V x₀ lam x := by rfl

/-- Definitional formula for `TitchmarshWeyl.weylSolPlusDeriv`. -/
theorem weylSolPlusDeriv_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    weylSolPlusDeriv V x₀ lam x =
      thetaDeriv V x₀ lam x + weylMPlus V x₀ lam * phiDeriv V x₀ lam x := by rfl

/-- Definitional formula for `TitchmarshWeyl.weylSolMinus`. -/
theorem weylSolMinus_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    weylSolMinus V x₀ lam x =
      thetaSol V x₀ lam x + weylMMinus V x₀ lam * phiSol V x₀ lam x := by rfl

/-- Definitional formula for `TitchmarshWeyl.weylSolMinusDeriv`. -/
theorem weylSolMinusDeriv_def (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) (x : ℝ) :
    weylSolMinusDeriv V x₀ lam x =
      thetaDeriv V x₀ lam x + weylMMinus V x₀ lam * phiDeriv V x₀ lam x := by rfl

@[simp, grind =]
theorem weylSolPlus_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) :
    weylSolPlus V x₀ lam x₀ = 1 := by simp [weylSolPlus]

@[simp, grind =]
theorem weylSolPlusDeriv_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) :
    weylSolPlusDeriv V x₀ lam x₀ = weylMPlus V x₀ lam := by simp [weylSolPlusDeriv]

@[simp, grind =]
theorem weylSolMinus_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) :
    weylSolMinus V x₀ lam x₀ = 1 := by simp [weylSolMinus]

@[simp, grind =]
theorem weylSolMinusDeriv_self (V : ℝ → ℝ) (x₀ : ℝ) (lam : ℂ) :
    weylSolMinusDeriv V x₀ lam x₀ = weylMMinus V x₀ lam := by simp [weylSolMinusDeriv]

variable {V : ℝ → ℝ}

/-- Membership of `weylMPlus V x₀ lam` in every Weyl disk `weylDisk V x₀ b lam` (`x₀ < b`,
`lam.im ≠ 0`). -/
theorem weylMPlus_mem_weylDisk (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b : ℝ} (hb : x₀ < b) :
    weylMPlus V x₀ lam ∈ weylDisk V x₀ b lam := by
  classical
  have hne := nonempty_iInter_weylDisk hV hlam x₀
  have hmem : weylMPlus V x₀ lam ∈ ⋂ c ∈ Ioi x₀, weylDisk V x₀ c lam := by
    rw [weylMPlus_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact hne.some_mem
  exact mem_iInter₂.mp hmem b hb

/-- Global Carathéodory solution property of `(weylSolPlus, weylSolPlusDeriv)` on `Set.univ`. -/
theorem isSchrodingerSolOn_weylSolPlus (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) :
    IsSchrodingerSolOn V lam (weylSolPlus V x₀ lam) (weylSolPlusDeriv V x₀ lam) Set.univ :=
  (isSchrodingerSolOn_thetaSol hV x₀ lam).add
    ((isSchrodingerSolOn_phiSol hV x₀ lam).const_mul (weylMPlus V x₀ lam))

/-- Global Carathéodory solution property of `(weylSolMinus, weylSolMinusDeriv)` on `Set.univ`. -/
theorem isSchrodingerSolOn_weylSolMinus (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ) :
    IsSchrodingerSolOn V lam (weylSolMinus V x₀ lam) (weylSolMinusDeriv V x₀ lam) Set.univ :=
  (isSchrodingerSolOn_thetaSol hV x₀ lam).add
    ((isSchrodingerSolOn_phiSol hV x₀ lam).const_mul (weylMMinus V x₀ lam))

/-- Any `m` lying in `⋂ b ∈ Ioi x₀, weylDisk V x₀ b lam` (`lam.im ≠ 0`) generates a right-half-line
`L²(Ici x₀)` solution `θ + m φ` with half-line norm bound `(lam.im * m.im) / lam.im ^ 2`. -/
theorem memLp_thetaSol_add_mul_phiSol_of_mem_iInter_weylDisk (hV : LocallyIntegrable V volume)
    {lam m : ℂ} (hlam : lam.im ≠ 0) {x₀ : ℝ} (hm : ∀ b > x₀, m ∈ weylDisk V x₀ b lam) :
    MemLp (fun x ↦ thetaSol V x₀ lam x + m * phiSol V x₀ lam x) 2 (volume.restrict (Ici x₀)) ∧
      (∫ t in Ici x₀, ‖thetaSol V x₀ lam t + m * phiSol V x₀ lam t‖ ^ 2) ≤
        m.im / lam.im := by
  let ψ : ℝ → ℂ := fun x ↦ thetaSol V x₀ lam x + m * phiSol V x₀ lam x
  have hψ_cont : Continuous ψ :=
    (isSchrodingerSolOn_thetaSol hV x₀ lam).continuous.add
      (continuous_const.mul (isSchrodingerSolOn_phiSol hV x₀ lam).continuous)
  have hsq_pos : 0 < lam.im ^ 2 := sq_pos_of_ne_zero hlam
  have hbnd : ∀ b ≥ x₀, (∫ t in x₀..b, ‖ψ t‖ ^ 2) ≤ m.im / lam.im := fun b hb ↦ by
    rcases hb.eq_or_lt with rfl | hlt
    · simp only [intervalIntegral.integral_same]
      have h1 := mem_weylDisk_iff.mp (hm (x₀ + 1) (by linarith))
      have hnn : 0 ≤ lam.im * m.im :=
        le_trans (mul_nonneg hsq_pos.le
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)) h1
      have hdiv : 0 ≤ (lam.im * m.im) / lam.im ^ 2 := div_nonneg hnn hsq_pos.le
      simpa [sq, mul_div_mul_left _ _ hlam] using hdiv
    · have h1 := mem_weylDisk_iff.mp (hm b hlt)
      have hdiv := (le_div_iff₀' hsq_pos).mpr h1
      simpa [ψ, sq, mul_div_mul_left _ _ hlam] using hdiv
  have hLp : MemLp ψ 2 (volume.restrict (Ici x₀)) :=
    (memLp_two_Ici_iff_bddAbove_integral hψ_cont.continuousOn).mpr
      ⟨m.im / lam.im, fun _ ⟨b, hb, hr⟩ ↦ hr ▸ hbnd b hb⟩
  refine ⟨hLp, ?_⟩
  rw [integral_norm_sq_Ici_eq_sSup hψ_cont.continuousOn hLp]
  exact csSup_le ⟨0, x₀, le_rfl, by simp⟩ fun _ ⟨b, hb, hr⟩ ↦ hr ▸ hbnd b hb

/-- **Right half-line $L^2$ integrability of `weylSolPlus`** for any `lam` with `lam.im ≠ 0`. -/
theorem memLp_weylSolPlus (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    (x₀ : ℝ) : MemLp (weylSolPlus V x₀ lam) 2 (volume.restrict (Ici x₀)) :=
  (memLp_thetaSol_add_mul_phiSol_of_mem_iInter_weylDisk hV hlam
    fun _ hb ↦ weylMPlus_mem_weylDisk hV hlam hb).1

/-- **Herglotz property of `weylMPlus`**: for `0 < lam.im`, `0 < (weylMPlus V x₀ lam).im`. -/
theorem im_weylMPlus_pos (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : 0 < lam.im)
    (x₀ : ℝ) : 0 < (weylMPlus V x₀ lam).im := by
  have hm := mem_weylDisk_iff.mp (weylMPlus_mem_weylDisk hV hlam.ne' (b := x₀ + 1) (by linarith))
  have hb : x₀ < x₀ + 1 := by linarith
  have hmul : 0 < lam.im * (weylMPlus V x₀ lam).im := (mul_pos (sq_pos_of_ne_zero hlam.ne')
    (integral_norm_sq_thetaSol_add_mul_phiSol_pos hV lam (weylMPlus V x₀ lam) hb)).trans_le hm
  nlinarith

/-- Spatial reflection relates `weylSolMinus V x₀ lam (2 * x₀ - y)` directly to
`weylSolPlus (fun z ↦ V (2 * x₀ - z)) x₀ lam y`. -/
theorem weylSolMinus_reflect_eq_weylSolPlus (hV : LocallyIntegrable V volume) (x₀ : ℝ) (lam : ℂ)
    (y : ℝ) :
    weylSolMinus V x₀ lam (2 * x₀ - y) = weylSolPlus (fun z ↦ V (2 * x₀ - z)) x₀ lam y := by
  rw [weylSolMinus_def, weylSolPlus_def, weylMMinus_def,
    (thetaSol_reflect hV x₀ lam y).1, (phiSol_reflect hV x₀ lam y).1]; ring

/-- **Left half-line $L^2$ integrability of `weylSolMinus`** for any `lam` with `lam.im ≠ 0`. -/
theorem memLp_weylSolMinus (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : lam.im ≠ 0)
    (x₀ : ℝ) : MemLp (weylSolMinus V x₀ lam) 2 (volume.restrict (Iic x₀)) := by
  rw [memLp_two_Iic_iff_reflect x₀, funext (weylSolMinus_reflect_eq_weylSolPlus hV x₀ lam)]
  exact memLp_weylSolPlus (locallyIntegrable_reflect_center hV x₀) hlam x₀

/-- **Anti-Herglotz property of `weylMMinus`**: for `0 < lam.im`, `(weylMMinus V x₀ lam).im < 0`. -/
theorem im_weylMMinus_neg (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : 0 < lam.im)
    (x₀ : ℝ) : (weylMMinus V x₀ lam).im < 0 := by
  rw [weylMMinus_def, Complex.neg_im, neg_lt_zero]
  exact im_weylMPlus_pos (locallyIntegrable_reflect_center hV x₀) hlam x₀

/-- **Existence of a right Weyl solution** (`\eqref{psicond1}`–`\eqref{psicond2}` on `[x₀, +∞)`). -/
theorem exists_weylSol_right (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : 0 < lam.im)
    (x₀ : ℝ) :
    ∃ ψ ψ' : ℝ → ℂ, IsSchrodingerSolOn V lam ψ ψ' (Ici x₀) ∧ ψ x₀ = 1 ∧
      MemLp ψ 2 (volume.restrict (Ici x₀)) :=
  ⟨weylSolPlus V x₀ lam, weylSolPlusDeriv V x₀ lam,
    (isSchrodingerSolOn_weylSolPlus hV x₀ lam).mono (subset_univ _),
    weylSolPlus_self V x₀ lam, memLp_weylSolPlus hV hlam.ne' x₀⟩

/-- **Existence of a left Weyl solution** (`\eqref{psicond1}`–`\eqref{psicond2}` on `(-∞, x₀]`). -/
theorem exists_weylSol_left (hV : LocallyIntegrable V volume) {lam : ℂ} (hlam : 0 < lam.im)
    (x₀ : ℝ) :
    ∃ ψ ψ' : ℝ → ℂ, IsSchrodingerSolOn V lam ψ ψ' (Iic x₀) ∧ ψ x₀ = 1 ∧
      MemLp ψ 2 (volume.restrict (Iic x₀)) :=
  ⟨weylSolMinus V x₀ lam, weylSolMinusDeriv V x₀ lam,
    (isSchrodingerSolOn_weylSolMinus hV x₀ lam).mono (subset_univ _),
    weylSolMinus_self V x₀ lam, memLp_weylSolMinus hV hlam.ne' x₀⟩

end WeylSolutions

/-! ### 5. Limit-Point Predicates, Weyl's Alternative, and Uniqueness Consequences -/

section LimitPoint

/-- A potential `V : ℝ → ℝ` is in the **limit-point case at `+∞`** (`IsLimitPointPos V`) if there
exists a threshold `x₁ : ℝ` such that for every `x₀ ≥ x₁` and every `lam ∈ ℂ` with `0 < lam.im`,
any two Carathéodory solutions `u₁, u₂` on `Ici x₀` satisfying `u₁ x₀ = 1`, `u₂ x₀ = 1`, and
`u₁, u₂ ∈ L²(Ici x₀)` agree identically on `Ici x₀`. -/
def IsLimitPointPos (V : ℝ → ℝ) : Prop :=
  ∃ x₁ : ℝ, ∀ x₀ : ℝ, x₁ ≤ x₀ → ∀ {lam : ℂ}, 0 < lam.im →
    ∀ {u₁ u₂ u₁' u₂' : ℝ → ℂ},
      IsSchrodingerSolOn V lam u₁ u₁' (Ici x₀) →
      IsSchrodingerSolOn V lam u₂ u₂' (Ici x₀) →
      u₁ x₀ = 1 → u₂ x₀ = 1 →
      MemLp u₁ 2 (volume.restrict (Ici x₀)) →
      MemLp u₂ 2 (volume.restrict (Ici x₀)) →
      EqOn u₁ u₂ (Ici x₀)

/-- Definitional formula for `TitchmarshWeyl.IsLimitPointPos`. -/
theorem isLimitPointPos_def (V : ℝ → ℝ) :
    IsLimitPointPos V =
      (∃ x₁ : ℝ, ∀ x₀ : ℝ, x₁ ≤ x₀ → ∀ {lam : ℂ}, 0 < lam.im →
        ∀ {u₁ u₂ u₁' u₂' : ℝ → ℂ},
          IsSchrodingerSolOn V lam u₁ u₁' (Ici x₀) →
          IsSchrodingerSolOn V lam u₂ u₂' (Ici x₀) →
          u₁ x₀ = 1 → u₂ x₀ = 1 →
          MemLp u₁ 2 (volume.restrict (Ici x₀)) →
          MemLp u₂ 2 (volume.restrict (Ici x₀)) →
          EqOn u₁ u₂ (Ici x₀)) := by rfl

/-- A potential `V : ℝ → ℝ` is in the **limit-point case at `-∞`** (`IsLimitPointNeg V`) if its
origin reflection `y ↦ V (-y)` is in the limit-point case at `+∞`. -/
def IsLimitPointNeg (V : ℝ → ℝ) : Prop :=
  IsLimitPointPos (fun y ↦ V (-y))

/-- Definitional formula for `TitchmarshWeyl.IsLimitPointNeg`. -/
theorem isLimitPointNeg_def (V : ℝ → ℝ) :
    IsLimitPointNeg V = IsLimitPointPos (fun y ↦ V (-y)) := by rfl

private lemma memLp_Ici_shift_add {u : ℝ → ℂ} (x₀ c : ℝ) :
    MemLp (fun y ↦ u (y + c)) 2 (volume.restrict (Ici x₀)) ↔
      MemLp u 2 (volume.restrict (Ici (x₀ + c))) := by
  have hmp : MeasurePreserving (fun y ↦ y + c)
      (volume.restrict (Ici x₀)) (volume.restrict (Ici (x₀ + c))) := by
    have hadd : (fun y : ℝ ↦ y + c) = (fun z ↦ c - z) ∘ (fun y ↦ 0 - y) :=
      funext fun y ↦ by dsimp; ring
    have hp₁ : (fun y : ℝ ↦ 0 - y) ⁻¹' Iic (-x₀) = Ici x₀ := by
      ext y; simp only [mem_preimage, mem_Iic, mem_Ici]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hp₂ : (fun z : ℝ ↦ c - z) ⁻¹' Ici (x₀ + c) = Iic (-x₀) := by
      ext z; simp only [mem_preimage, mem_Ici, mem_Iic]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hm₁ := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 0).restrict_preimage
      (s := Iic (-x₀)) measurableSet_Iic
    have hm₂ := (Measure.measurePreserving_sub_left (volume : Measure ℝ) c).restrict_preimage
      (s := Ici (x₀ + c)) measurableSet_Ici
    rw [hp₁] at hm₁; rw [hp₂] at hm₂
    simpa only [hadd] using hm₂.comp hm₁
  rw [← hmp.map_eq, (measurableEmbedding_addRight c).memLp_map_measure_iff]
  rfl

private lemma isSchrodingerSolOn_shift_add {V : ℝ → ℝ} {lam : ℂ} {u u' : ℝ → ℂ} {x₀ : ℝ}
    (c : ℝ) (hu : IsSchrodingerSolOn V lam u u' (Ici (x₀ + c))) :
    IsSchrodingerSolOn (fun y ↦ V (y + c)) lam
      (fun y ↦ u (y + c)) (fun y ↦ u' (y + c)) (Ici x₀) := by
  rw [isSchrodingerSolOn_iff]
  let s : ℝ → ℝ := fun y ↦ y + c
  have hmaps : MapsTo s (Ici x₀) (Ici (x₀ + c)) := fun y hy ↦ add_le_add_left hy c
  refine ⟨hu.continuousOn_deriv.comp (continuous_id.add continuous_const).continuousOn hmaps,
    fun y hy ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have hs_d : HasDerivWithinAt s 1 (Ici x₀) y :=
      ((hasDerivWithinAt_id y (Ici x₀)).add_const c).congr_deriv (by ring)
    exact ((hu.hasDerivWithinAt (hmaps hy)).scomp y hs_d hmaps).congr_deriv (by simp [s])
  · have hab_c : a + c ≤ b + c := add_le_add_left hab c
    have hi := (hu.intervalIntegrable_of_le (hmaps ha) (hmaps hb) hab_c).comp_add_right c
    refine ⟨by simpa only [s, add_sub_cancel_right] using hi, ?_⟩
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ ((V t : ℂ) - lam) * u t) c,
      ← hu.deriv_sub_eq_integral_of_le (hmaps ha) (hmaps hb) hab_c]

/-- Translation invariance of `IsLimitPointPos`. -/
theorem isLimitPointPos_shift_iff (V : ℝ → ℝ) (c : ℝ) :
    IsLimitPointPos (fun y ↦ V (y + c)) ↔ IsLimitPointPos V := by
  have hdir : ∀ (W : ℝ → ℝ) (d : ℝ), IsLimitPointPos W → IsLimitPointPos (fun y ↦ W (y + d)) := by
    intro W d ⟨x₁, hx₁⟩
    refine ⟨x₁ - d, fun x₀ hx₀ {lam} hlam {u₁ u₂ u₁' u₂'} hu₁ hu₂ h10 h20 hLp₁ hLp₂ ↦ ?_⟩
    have hsol₁ : IsSchrodingerSolOn W lam (fun z ↦ u₁ (z - d)) (fun z ↦ u₁' (z - d))
        (Ici (x₀ + d)) := by
      simpa [sub_eq_add_neg, add_assoc] using isSchrodingerSolOn_shift_add (-d)
        (V := fun y ↦ W (y + d)) (x₀ := x₀ + d) (by simpa using hu₁)
    have hsol₂ : IsSchrodingerSolOn W lam (fun z ↦ u₂ (z - d)) (fun z ↦ u₂' (z - d))
        (Ici (x₀ + d)) := by
      simpa [sub_eq_add_neg, add_assoc] using isSchrodingerSolOn_shift_add (-d)
        (V := fun y ↦ W (y + d)) (x₀ := x₀ + d) (by simpa using hu₂)
    have hLp₁' := (memLp_Ici_shift_add (u := fun z ↦ u₁ (z - d)) x₀ d).mp (by simpa using hLp₁)
    have hLp₂' := (memLp_Ici_shift_add (u := fun z ↦ u₂ (z - d)) x₀ d).mp (by simpa using hLp₂)
    have heq := hx₁ (x₀ + d) (by linarith) hlam hsol₁ hsol₂
      (by simp [h10]) (by simp [h20]) hLp₁' hLp₂'
    exact fun y hy ↦ by simpa using heq (show x₀ + d ≤ y + d by linarith [hy.out])
  exact ⟨fun h ↦ by simpa [add_assoc] using hdir (fun y ↦ V (y + c)) (-c) h, hdir V c⟩

/-- Center-invariance of reflection for `IsLimitPointNeg`: for any center `x₀ : ℝ`,
`IsLimitPointNeg V ↔ IsLimitPointPos (fun y ↦ V (2 * x₀ - y))`. -/
theorem isLimitPointNeg_iff_reflect (V : ℝ → ℝ) (x₀ : ℝ) :
    IsLimitPointNeg V ↔ IsLimitPointPos (fun y ↦ V (2 * x₀ - y)) := by
  rw [isLimitPointNeg_def, show (fun y ↦ V (2 * x₀ - y)) = fun y ↦ V (-(y + -2 * x₀)) from
    funext fun _ ↦ by ring_nf, isLimitPointPos_shift_iff (fun z ↦ V (-z)) (-2 * x₀)]

private lemma memLp_Ici_iff_of_continuous {u : ℝ → ℂ} (hu : Continuous u) (x₀ x₁ : ℝ) :
    MemLp u 2 (volume.restrict (Ici x₀)) ↔ MemLp u 2 (volume.restrict (Ici x₁)) := by
  have hle : ∀ {a b : ℝ}, a ≤ b →
      (MemLp u 2 (volume.restrict (Ici a)) ↔ MemLp u 2 (volume.restrict (Ici b))) := by
    intro a b hab
    rw [memLp_two_iff_integrable_sq_norm (hu.continuousOn.aestronglyMeasurable measurableSet_Ici),
      memLp_two_iff_integrable_sq_norm (hu.continuousOn.aestronglyMeasurable measurableSet_Ici)]
    change IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ici a) volume ↔
      IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ici b) volume
    constructor
    · intro h; exact h.mono_set (Ici_subset_Ici.mpr hab)
    · intro h
      have hcpct : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc a b) volume :=
        ((continuous_norm.pow 2).comp hu).continuousOn.integrableOn_compact isCompact_Icc
      have hunion : Ici a = Icc a b ∪ Ici b := (Icc_union_Ici_eq_Ici hab).symm
      rw [hunion, integrableOn_union]
      exact ⟨hcpct, h⟩
  rcases le_total x₀ x₁ with h | h
  · exact hle h
  · exact (hle h).symm

private lemma norm_intervalIntegral_mul_sq_le {w u : ℝ → ℂ} (hw : Continuous w)
    (hu : Continuous u) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ s in a..b, w s * u s‖ ^ 2 ≤
      (∫ s in a..b, ‖w s‖ ^ 2) * ∫ s in a..b, ‖u s‖ ^ 2 := by
  set W : ℝ := ∫ s in a..b, ‖w s‖ ^ 2; set U : ℝ := ∫ s in a..b, ‖u s‖ ^ 2
  set J : ℝ := ∫ s in a..b, ‖w s‖ * ‖u s‖
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
  have hi_w : IntervalIntegrable (fun s ↦ ‖w s‖ ^ 2) volume a b :=
    ((continuous_norm.pow 2).comp hw).intervalIntegrable a b
  have hi_u : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume a b :=
    ((continuous_norm.pow 2).comp hu).intervalIntegrable a b
  have hi_wu : IntervalIntegrable (fun s ↦ ‖w s‖ * ‖u s‖) volume a b :=
    ((continuous_norm.comp hw).mul (continuous_norm.comp hu)).intervalIntegrable a b
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * W - 2 * t * J + U := fun t ↦ by
    have hnn : 0 ≤ ∫ s in a..b, (t * ‖w s‖ - ‖u s‖) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hfun : (fun s ↦ (t * ‖w s‖ - ‖u s‖) ^ 2) =
        fun s ↦ t ^ 2 * ‖w s‖ ^ 2 - 2 * t * (‖w s‖ * ‖u s‖) + ‖u s‖ ^ 2 := funext fun _ ↦ by ring
    rwa [hfun, intervalIntegral.integral_add
      ((hi_w.const_mul (t ^ 2)).sub (hi_wu.const_mul (2 * t))) hi_u,
      intervalIntegral.integral_sub (hi_w.const_mul (t ^ 2)) (hi_wu.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
  have hnorm : ‖∫ s in a..b, w s * u s‖ ≤ J :=
    (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq
      (intervalIntegral.integral_congr fun _ _ ↦ norm_mul _ _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  rcases eq_or_ne W 0 with hW0 | hW0
  · rw [hW0, zero_mul]
    have hJ0 : J ≤ 0 := by
      by_contra! hJ_pos
      have hq := hquad ((U + 1) / (2 * J))
      rw [hW0, mul_zero, zero_sub,
        show 2 * ((U + 1) / (2 * J)) * J = U + 1 by field_simp [hJ_pos.ne']] at hq
      linarith
    rw [le_antisymm hJ0 hJ_nn]; norm_num
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hq := mul_nonneg hW_pos.le (hquad (J / W))
    have hid : W * ((J / W) ^ 2 * W - 2 * (J / W) * J + U) = W * U - J ^ 2 := by
      field_simp [hW_pos.ne']; ring
    linarith

/-- **Weyl's alternative**: if at a single reference point and spectral parameter `(x₀, lam₀)` both
fundamental solutions `thetaSol V x₀ lam₀` and `phiSol V x₀ lam₀` belong to `L²(Ici x₀)`, then for
every `lam ∈ ℂ` and every global Carathéodory solution `(u, u')` on `Set.univ`, `u` belongs to
`L²(Ici x₀)`. -/
theorem memLp_of_memLp_thetaSol_phiSol {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    {x₀ : ℝ} {lam₀ : ℂ}
    (hθ₀ : MemLp (thetaSol V x₀ lam₀) 2 (volume.restrict (Ici x₀)))
    (hφ₀ : MemLp (phiSol V x₀ lam₀) 2 (volume.restrict (Ici x₀)))
    {lam : ℂ} {u u' : ℝ → ℂ} (hu : IsSchrodingerSolOn V lam u u' Set.univ) :
    MemLp u 2 (volume.restrict (Ici x₀)) := by
  let θ₀ := thetaSol V x₀ lam₀; let θ₀' := thetaDeriv V x₀ lam₀
  let φ₀ := phiSol V x₀ lam₀; let φ₀' := phiDeriv V x₀ lam₀
  have hθ₀_sol := isSchrodingerSolOn_thetaSol hV x₀ lam₀
  have hφ₀_sol := isSchrodingerSolOn_phiSol hV x₀ lam₀
  let g : ℝ → ℝ := fun t ↦ ‖θ₀ t‖ ^ 2 + ‖φ₀ t‖ ^ 2
  have hg_cont : Continuous g := ((continuous_norm.pow 2).comp hθ₀_sol.continuous).add
    ((continuous_norm.pow 2).comp hφ₀_sol.continuous)
  have hg_int : IntegrableOn g (Ici x₀) volume :=
    ((memLp_two_iff_integrable_sq_norm
      (hθ₀_sol.continuous.continuousOn.aestronglyMeasurable measurableSet_Ici)).mp hθ₀).add
      ((memLp_two_iff_integrable_sq_norm
        (hφ₀_sol.continuous.continuousOn.aestronglyMeasurable measurableSet_Ici)).mp hφ₀)
  have hlim_tail : Tendsto (fun n : ℕ ↦ ∫ t in Ici (x₀ + (n : ℝ)), g t) atTop (𝓝 0) :=
    tendsto_integral_Ici_zero (f := g) (μ := volume)
      (tendsto_atTop_add_const_left _ x₀ tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := (hlim_tail.eventually (gt_mem_nhds
    (by positivity : 0 < (4 * (‖lam - lam₀‖ + 1))⁻¹))).exists
  set x₁ : ℝ := x₀ + (N : ℝ)
  have hx₁_ge : x₀ ≤ x₁ := by dsimp [x₁]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hg_int_x₁ : IntegrableOn g (Ici x₁) volume := hg_int.mono_set (Ici_subset_Ici.mpr hx₁_ge)
  set M : ℝ := ∫ t in Ici x₁, g t
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ici fun t _ ↦ by dsimp [g]; positivity
  have hsmall : 4 * ‖lam - lam₀‖ ^ 2 * M ^ 2 ≤ 1 / 2 := by
    have hpos : 0 < ‖lam - lam₀‖ + 1 := by positivity
    have hm := mul_lt_mul_of_pos_left (hN : M < (4 * (‖lam - lam₀‖ + 1))⁻¹) hpos
    have hinv : (‖lam - lam₀‖ + 1) * (4 * (‖lam - lam₀‖ + 1))⁻¹ = 1 / 4 := by
      field_simp [hpos.ne']
    have h2 : ‖lam - lam₀‖ * M ≤ 1 / 4 := by nlinarith [norm_nonneg (lam - lam₀)]
    have h3 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hM_nn) h2 2
    linarith [show 4 * ‖lam - lam₀‖ ^ 2 * M ^ 2 = 4 * (‖lam - lam₀‖ * M) ^ 2 by ring]
  let c₁ : ℂ := TauCeti.scalarWronskian u u' φ₀ φ₀' x₁
  let c₂ : ℂ := -TauCeti.scalarWronskian u u' θ₀ θ₀' x₁
  have hvoc : ∀ x ≥ x₁, u x = c₁ * θ₀ x + c₂ * φ₀ x +
      (lam - lam₀) * ((∫ s in x₁..x, φ₀ s * u s) * θ₀ x - (∫ s in x₁..x, θ₀ s * u s) * φ₀ x) := by
    intro x hx
    have hW₁ := scalarWronskian_sub_eq_integral_of_le hu hφ₀_sol hx (subset_univ _)
    have hW₂ := scalarWronskian_sub_eq_integral_of_le hu hθ₀_sol hx (subset_univ _)
    have hdet : θ₀ x * φ₀' x - θ₀' x * φ₀ x = 1 :=
      thetaSol_mul_phiDeriv_sub_thetaDeriv_mul_phiSol hV x₀ lam₀ x
    rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _] at hW₁ hW₂
    have hW₁' : (u x * φ₀' x - u' x * φ₀ x) - (u x₁ * φ₀' x₁ - u' x₁ * φ₀ x₁) =
        (lam - lam₀) * ∫ s in x₁..x, φ₀ s * u s := by
      simpa only [TauCeti.scalarWronskian_apply] using hW₁
    have hW₂' : (u x * θ₀' x - u' x * θ₀ x) - (u x₁ * θ₀' x₁ - u' x₁ * θ₀ x₁) =
        (lam - lam₀) * ∫ s in x₁..x, θ₀ s * u s := by
      simpa only [TauCeti.scalarWronskian_apply] using hW₂
    rw [show c₁ = u x₁ * φ₀' x₁ - u' x₁ * φ₀ x₁ from TauCeti.scalarWronskian_apply _ _ _ _ _,
      show c₂ = -(u x₁ * θ₀' x₁ - u' x₁ * θ₀ x₁) from
        congrArg Neg.neg (TauCeti.scalarWronskian_apply _ _ _ _ _)]
    linear_combination -u x * hdet + θ₀ x * hW₁' - φ₀ x * hW₂'
  suffices hLp_x₁ : MemLp u 2 (volume.restrict (Ici x₁)) from
    (memLp_Ici_iff_of_continuous hu.continuous x₀ x₁).mpr hLp_x₁
  rw [memLp_two_Ici_iff_bddAbove_integral hu.continuous.continuousOn]
  refine ⟨4 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) * M, fun _ ⟨b, hb, hr⟩ ↦ hr ▸ ?_⟩
  have hg_le : (∫ x in x₁..b, g x) ≤ M := by
    rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_mono_set hg_int_x₁ (Eventually.of_forall fun t ↦ by dsimp [g]; positivity)
      (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self).eventuallySubset
  set I_b : ℝ := ∫ s in x₁..b, ‖u s‖ ^ 2
  have hI_b_nn : 0 ≤ I_b := intervalIntegral.integral_nonneg hb fun _ _ ↦ sq_nonneg _
  have hpt_bound : ∀ x ∈ Icc x₁ b,
      ‖u x‖ ^ 2 ≤ (2 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) + 4 * ‖lam - lam₀‖ ^ 2 * M * I_b) * g x := by
    intro x hx
    have hpair : ∀ (a₁ a₂ : ℂ), ‖a₁ * θ₀ x + a₂ * φ₀ x‖ ^ 2 ≤ (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) * g x := by
      intro a₁ a₂
      have h1 := (norm_add_le (a₁ * θ₀ x) (a₂ * φ₀ x)).trans_eq (by rw [norm_mul, norm_mul])
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      dsimp only [g]; nlinarith [sq_nonneg (‖a₁‖ * ‖φ₀ x‖ - ‖a₂‖ * ‖θ₀ x‖)]
    have hcs_int : ∀ (w : ℝ → ℂ), Continuous w → (∀ s, ‖w s‖ ^ 2 ≤ g s) →
        ‖∫ s in x₁..x, w s * u s‖ ^ 2 ≤ M * I_b := fun w hw hwg ↦ by
      have hW_le : (∫ s in x₁..x, ‖w s‖ ^ 2) ≤ M :=
        ((intervalIntegral.integral_mono_on hx.1
          (((continuous_norm.pow 2).comp hw).intervalIntegrable x₁ x)
          (hg_cont.intervalIntegrable x₁ x) fun s _ ↦ hwg s).trans
          (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
            (Eventually.of_forall fun _ ↦ by dsimp [g]; positivity)
            (hg_cont.intervalIntegrable x₁ b))).trans hg_le
      have hU_le : (∫ s in x₁..x, ‖u s‖ ^ 2) ≤ I_b :=
        intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (((continuous_norm.pow 2).comp hu.continuous).intervalIntegrable x₁ b)
      exact (norm_intervalIntegral_mul_sq_le hw hu.continuous hx.1).trans
        (mul_le_mul hW_le hU_le (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _) hM_nn)
    have hcs_φ := hcs_int φ₀ hφ₀_sol.continuous fun s ↦ by dsimp [g]; linarith [sq_nonneg ‖θ₀ s‖]
    have hcs_θ := hcs_int θ₀ hθ₀_sol.continuous fun s ↦ by dsimp [g]; linarith [sq_nonneg ‖φ₀ s‖]
    set p₁ : ℂ := ∫ s in x₁..x, φ₀ s * u s; set p₂ : ℂ := ∫ s in x₁..x, θ₀ s * u s
    have hp_bound : ‖p₁ * θ₀ x - p₂ * φ₀ x‖ ^ 2 ≤ 2 * M * I_b * g x := by
      have hp := hpair p₁ (-p₂)
      rw [neg_mul, ← sub_eq_add_neg, norm_neg] at hp
      exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) (by dsimp [g]; positivity))
    have hpert : ‖(lam - lam₀) * (p₁ * θ₀ x - p₂ * φ₀ x)‖ ^ 2 ≤
        2 * ‖lam - lam₀‖ ^ 2 * M * I_b * g x := by
      rw [norm_mul, mul_pow]
      exact (mul_le_mul_of_nonneg_left hp_bound (sq_nonneg _)).trans_eq (by ring)
    rw [hvoc x hx.1]
    have htri := pow_le_pow_left₀ (norm_nonneg _)
      (norm_add_le (c₁ * θ₀ x + c₂ * φ₀ x) ((lam - lam₀) * (p₁ * θ₀ x - p₂ * φ₀ x))) 2
    nlinarith [hpair c₁ c₂,
      sq_nonneg (‖c₁ * θ₀ x + c₂ * φ₀ x‖ - ‖(lam - lam₀) * (p₁ * θ₀ x - p₂ * φ₀ x)‖)]
  have hi_u_b : IntervalIntegrable (fun s ↦ ‖u s‖ ^ 2) volume x₁ b :=
    ((continuous_norm.pow 2).comp hu.continuous).intervalIntegrable x₁ b
  have hi_g_b : IntervalIntegrable g volume x₁ b := hg_cont.intervalIntegrable x₁ b
  have hint_u := intervalIntegral.integral_mono_on hb hi_u_b (hi_g_b.const_mul _)
    fun x hx ↦ hpt_bound x hx
  rw [intervalIntegral.integral_const_mul] at hint_u
  have hI_le : I_b ≤ (2 * (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2) + 4 * ‖lam - lam₀‖ ^ 2 * M * I_b) * M :=
    hint_u.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))
  linarith [mul_le_mul_of_nonneg_right hsmall hI_b_nn]

private lemma memLp_theta_add_mul_phi_of_sol {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    {lam : ℂ} {x₀ : ℝ} {u u' : ℝ → ℂ} (hu : IsSchrodingerSolOn V lam u u' (Ici x₀))
    (hu0 : u x₀ = 1) (hLp : MemLp u 2 (volume.restrict (Ici x₀))) :
    MemLp (fun x ↦ thetaSol V x₀ lam x + u' x₀ * phiSol V x₀ lam x) 2
      (volume.restrict (Ici x₀)) := by
  refine hLp.ae_eq (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ici) fun x hx ↦ ?_)
  rw [(eq_linear_comb_theta_phi hV hu (uIcc_of_le hx.out ▸ Icc_subset_Ici_self)).1, hu0, one_mul]

/-- **Criterion for `IsLimitPointPos V` from a single non-$L^2$ witness**: if `V` is locally
integrable and at some `(x₀, lam₀)` not both `thetaSol V x₀ lam₀` and `phiSol V x₀ lam₀` belong to
`L²(Ici x₀)`, then `IsLimitPointPos V` holds. -/
theorem isLimitPointPos_of_exists_not_memLp {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hwit : ∃ x₀ : ℝ, ∃ lam₀ : ℂ,
      ¬ (MemLp (thetaSol V x₀ lam₀) 2 (volume.restrict (Ici x₀)) ∧
         MemLp (phiSol V x₀ lam₀) 2 (volume.restrict (Ici x₀)))) :
    IsLimitPointPos V := by
  obtain ⟨x_w, lam_w, hnot⟩ := hwit
  refine ⟨0, fun x₀ _ {lam} _ {u₁ u₂ u₁' u₂'} hu₁ hu₂ h10 h20 hLp₁ hLp₂ ↦ ?_⟩
  by_contra hne_on
  have hderiv_ne : u₁' x₀ ≠ u₂' x₀ := fun hderiv_eq ↦
    hne_on ((eqOn_of_isSchrodingerSolOn hV ordConnected_Ici hu₁ hu₂ self_mem_Ici
      (h10.trans h20.symm) hderiv_eq).1)
  have hψ₁_Lp := memLp_theta_add_mul_phi_of_sol hV hu₁ h10 hLp₁
  have hψ₂_Lp := memLp_theta_add_mul_phi_of_sol hV hu₂ h20 hLp₂
  have hφ_Lp : MemLp (phiSol V x₀ lam) 2 (volume.restrict (Ici x₀)) := by
    have hsub := (hψ₁_Lp.sub hψ₂_Lp).const_smul (u₁' x₀ - u₂' x₀)⁻¹
    have hcongr : (u₁' x₀ - u₂' x₀)⁻¹ •
        ((fun x ↦ thetaSol V x₀ lam x + u₁' x₀ * phiSol V x₀ lam x) -
          fun x ↦ thetaSol V x₀ lam x + u₂' x₀ * phiSol V x₀ lam x) = phiSol V x₀ lam :=
      funext fun x ↦ by
        dsimp
        rw [show thetaSol V x₀ lam x + u₁' x₀ * phiSol V x₀ lam x -
            (thetaSol V x₀ lam x + u₂' x₀ * phiSol V x₀ lam x) =
          (u₁' x₀ - u₂' x₀) * phiSol V x₀ lam x by ring,
          inv_mul_cancel_left₀ (sub_ne_zero.mpr hderiv_ne)]
    rwa [hcongr] at hsub
  have hθ_Lp : MemLp (thetaSol V x₀ lam) 2 (volume.restrict (Ici x₀)) := by
    have hsub := hψ₁_Lp.sub (hφ_Lp.const_smul (u₁' x₀))
    have hcongr : (fun x ↦ thetaSol V x₀ lam x + u₁' x₀ * phiSol V x₀ lam x) -
        u₁' x₀ • phiSol V x₀ lam = thetaSol V x₀ lam := funext fun x ↦ by dsimp; ring
    rwa [hcongr] at hsub
  exact hnot ⟨(memLp_Ici_iff_of_continuous
      (isSchrodingerSolOn_thetaSol hV x_w lam_w).continuous x₀ x_w).mp
        (memLp_of_memLp_thetaSol_phiSol hV hθ_Lp hφ_Lp (isSchrodingerSolOn_thetaSol hV x_w lam_w)),
    (memLp_Ici_iff_of_continuous
      (isSchrodingerSolOn_phiSol hV x_w lam_w).continuous x₀ x_w).mp
        (memLp_of_memLp_thetaSol_phiSol hV hθ_Lp hφ_Lp (isSchrodingerSolOn_phiSol hV x_w lam_w))⟩

/-- Under `IsLimitPointPos V`, for EVERY reference point `x₀ : ℝ` and every `lam` with
`lam.im ≠ 0`, `phiSol V x₀ lam` does NOT belong to `L²(Ici x₀)`. -/
theorem not_memLp_phiSol_of_isLimitPointPos {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ : ℝ) :
    ¬ MemLp (phiSol V x₀ lam) 2 (volume.restrict (Ici x₀)) := by
  intro hφ_Lp
  have hθ_Lp : MemLp (thetaSol V x₀ lam) 2 (volume.restrict (Ici x₀)) := by
    have hsub := (memLp_weylSolPlus hV hlam x₀).sub (hφ_Lp.const_smul (weylMPlus V x₀ lam))
    have hcongr : weylSolPlus V x₀ lam - weylMPlus V x₀ lam • phiSol V x₀ lam =
        thetaSol V x₀ lam := funext fun x ↦ by
      rw [Pi.sub_apply, weylSolPlus_def, Pi.smul_apply, smul_eq_mul]; ring
    rwa [hcongr] at hsub
  obtain ⟨x₁, hx₁⟩ := hlp
  let y₀ : ℝ := max x₁ x₀
  have hI_im : 0 < Complex.I.im := by simp
  have hθ_I := (memLp_Ici_iff_of_continuous
    (isSchrodingerSolOn_thetaSol hV y₀ Complex.I).continuous x₀ y₀).mp
    (memLp_of_memLp_thetaSol_phiSol hV hθ_Lp hφ_Lp (isSchrodingerSolOn_thetaSol hV y₀ Complex.I))
  have hφ_I := (memLp_Ici_iff_of_continuous
    (isSchrodingerSolOn_phiSol hV y₀ Complex.I).continuous x₀ y₀).mp
    (memLp_of_memLp_thetaSol_phiSol hV hθ_Lp hφ_Lp (isSchrodingerSolOn_phiSol hV y₀ Complex.I))
  have heq := hx₁ y₀ (le_max_left _ _) hI_im
    ((isSchrodingerSolOn_thetaSol hV y₀ Complex.I).mono (subset_univ _))
    (((isSchrodingerSolOn_thetaSol hV y₀ Complex.I).add
      (isSchrodingerSolOn_phiSol hV y₀ Complex.I)).mono (subset_univ _))
    (thetaSol_self V y₀ Complex.I) (by simp) hθ_I (hθ_I.add hφ_I)
  have hx_eq : thetaSol V y₀ Complex.I (y₀ + 1) =
      thetaSol V y₀ Complex.I (y₀ + 1) + phiSol V y₀ Complex.I (y₀ + 1) :=
    heq (by rw [mem_Ici]; linarith)
  exact phiSol_ne_zero_of_im_ne_zero hV hI_im.ne' (b := y₀ + 1) (by linarith)
    (by linear_combination -hx_eq)

/-- Under `IsLimitPointPos V`, for ANY reference point `x₀ : ℝ`, any `lam` with `lam.im ≠ 0`, and
any Carathéodory solution `(u, u')` on `Ici x₀` with `u x₀ = 1` and `u ∈ L²(Ici x₀)`, `u` agrees
with `weylSolPlus V x₀ lam` on `Ici x₀` and `u' x₀ = weylMPlus V x₀ lam`. -/
theorem eqOn_weylSolPlus_of_memLp {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) {x₀ : ℝ}
    {u u' : ℝ → ℂ} (hu : IsSchrodingerSolOn V lam u u' (Ici x₀))
    (hu0 : u x₀ = 1) (hLp : MemLp u 2 (volume.restrict (Ici x₀))) :
    EqOn u (weylSolPlus V x₀ lam) (Ici x₀) ∧ u' x₀ = weylMPlus V x₀ lam := by
  have hm_eq : u' x₀ = weylMPlus V x₀ lam := by
    by_contra hne
    have hψ_u_Lp := memLp_theta_add_mul_phi_of_sol hV hu hu0 hLp
    have hsub := (hψ_u_Lp.sub (memLp_weylSolPlus hV hlam x₀)).const_smul
      (u' x₀ - weylMPlus V x₀ lam)⁻¹
    have hcongr : (u' x₀ - weylMPlus V x₀ lam)⁻¹ •
        ((fun x ↦ thetaSol V x₀ lam x + u' x₀ * phiSol V x₀ lam x) - weylSolPlus V x₀ lam) =
        phiSol V x₀ lam := funext fun x ↦ by
      dsimp
      rw [weylSolPlus_def,
        show thetaSol V x₀ lam x + u' x₀ * phiSol V x₀ lam x -
          (thetaSol V x₀ lam x + weylMPlus V x₀ lam * phiSol V x₀ lam x) =
          (u' x₀ - weylMPlus V x₀ lam) * phiSol V x₀ lam x by ring,
        inv_mul_cancel_left₀ (sub_ne_zero.mpr hne)]
    rw [hcongr] at hsub
    exact not_memLp_phiSol_of_isLimitPointPos hV hlp hlam x₀ hsub
  exact ⟨(eqOn_of_isSchrodingerSolOn hV ordConnected_Ici hu
    ((isSchrodingerSolOn_weylSolPlus hV x₀ lam).mono (subset_univ _)) self_mem_Ici
    (hu0.trans (weylSolPlus_self V x₀ lam).symm)
    (hm_eq.trans (weylSolPlusDeriv_self V x₀ lam).symm)).1, hm_eq⟩

/-- **Logarithmic-derivative characterization of `weylMPlus`** under `IsLimitPointPos V`: for any
`x₀ : ℝ`, `lam.im ≠ 0`, and right-half-line `L²(Ici x₀)` solution `(u, u')` with `u x₀ ≠ 0`,
`u' x₀ / u x₀ = weylMPlus V x₀ lam`. -/
theorem eq_weylMPlus_of_memLp {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) {x₀ : ℝ}
    {u u' : ℝ → ℂ} (hu : IsSchrodingerSolOn V lam u u' (Ici x₀))
    (hu0 : u x₀ ≠ 0) (hLp : MemLp u 2 (volume.restrict (Ici x₀))) :
    u' x₀ / u x₀ = weylMPlus V x₀ lam := by
  have h := (eqOn_weylSolPlus_of_memLp hV hlp hlam (hu.const_mul (u x₀)⁻¹)
    (inv_mul_cancel₀ hu0) (hLp.const_smul (u x₀)⁻¹)).2
  simpa [div_eq_inv_mul] using h

/-- **Logarithmic-derivative characterization of `weylMMinus`** under `IsLimitPointNeg V`: for any
`x₀ : ℝ`, `lam.im ≠ 0`, and left-half-line `L²(Iic x₀)` solution `(u, u')` with `u x₀ ≠ 0`,
`u' x₀ / u x₀ = weylMMinus V x₀ lam`. -/
theorem eq_weylMMinus_of_memLp {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointNeg V) {lam : ℂ} (hlam : lam.im ≠ 0) {x₀ : ℝ}
    {u u' : ℝ → ℂ} (hu : IsSchrodingerSolOn V lam u u' (Iic x₀))
    (hu0 : u x₀ ≠ 0) (hLp : MemLp u 2 (volume.restrict (Iic x₀))) :
    u' x₀ / u x₀ = weylMMinus V x₀ lam := by
  have hlp_ref : IsLimitPointPos (fun y ↦ V (2 * x₀ - y)) :=
    (isLimitPointNeg_iff_reflect V x₀).mp hlp
  have hpre : (fun y ↦ 2 * x₀ - y) ⁻¹' Iic x₀ = Ici x₀ := by
    ext y; simp only [mem_preimage, mem_Iic, mem_Ici]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hu_ref : IsSchrodingerSolOn (fun y ↦ V (2 * x₀ - y)) lam
      (fun y ↦ u (2 * x₀ - y)) (fun y ↦ -u' (2 * x₀ - y)) (Ici x₀) := by
    simpa only [hpre] using hu.reflect x₀
  have hLp_ref : MemLp (fun y ↦ u (2 * x₀ - y)) 2 (volume.restrict (Ici x₀)) :=
    (memLp_two_Iic_iff_reflect x₀).mp hLp
  have heq := eq_weylMPlus_of_memLp (locallyIntegrable_reflect_center hV x₀) hlp_ref hlam hu_ref
    (by simpa [show 2 * x₀ - x₀ = x₀ by ring] using hu0) hLp_ref
  simp only [show 2 * x₀ - x₀ = x₀ by ring, neg_div] at heq
  rw [weylMMinus_def]
  linear_combination -heq

/-- Under `IsLimitPointPos V`, the Weyl radius `weylRadius V x₀ b lam` converges to `0` as
`b → +∞` for every `x₀ : ℝ` and `lam.im ≠ 0`. -/
theorem tendsto_weylRadius_zero {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ : ℝ) :
    Tendsto (fun b ↦ weylRadius V x₀ b lam) atTop (𝓝 0) := by
  have hnot_Lp := not_memLp_phiSol_of_isLimitPointPos hV hlp hlam x₀
  have hφ_cont := (isSchrodingerSolOn_phiSol hV x₀ lam).continuous
  have hnot_bdd : ¬ BddAbove { r : ℝ | ∃ b ≥ x₀, r = ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2 } :=
    mt (memLp_two_Ici_iff_bddAbove_integral hφ_cont.continuousOn).mpr hnot_Lp
  have hdiv : Tendsto (fun b ↦ ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ by
      by_contra! hlt
      refine hnot_bdd ⟨M, fun _ ⟨b, hb, hr⟩ ↦ hr ▸ ?_⟩
      obtain ⟨b', hb', hlt'⟩ := hlt b
      exact (intervalIntegral.integral_mono_interval le_rfl hb hb'
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (((continuous_norm.pow 2).comp hφ_cont).intervalIntegrable x₀ b')).trans hlt'.le
  have hmul : Tendsto (fun b ↦ 2 * |lam.im| * ∫ t in x₀..b, ‖phiSol V x₀ lam t‖ ^ 2)
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by have h := abs_pos.mpr hlam; positivity) hdiv
  simpa only [weylRadius_def, Function.comp_def] using tendsto_inv_atTop_zero.comp hmul

/-- Under `IsLimitPointPos V`, the finite-interval Dirichlet $m$-function `dirichletM V x₀ b lam`
converges to `weylMPlus V x₀ lam` as `b → +∞` for every `x₀ : ℝ` and `lam.im ≠ 0`. -/
theorem tendsto_dirichletM_weylMPlus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ : ℝ) :
    Tendsto (fun b ↦ dirichletM V x₀ b lam) atTop (𝓝 (weylMPlus V x₀ lam)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Ioi_mem_atTop x₀,
    (tendsto_weylRadius_zero hV hlp hlam x₀).eventually (gt_mem_nhds (half_pos hε))] with b hb hrb
  have hm_disk := weylMPlus_mem_weylDisk hV hlam hb
  have hd_disk := dirichletM_mem_weylDisk hV hlam hb
  rw [weylDisk_eq_closedBall hV hlam hb, Metric.mem_closedBall] at hm_disk hd_disk
  have htri := dist_triangle (dirichletM V x₀ b lam) (weylCenter V x₀ b lam) (weylMPlus V x₀ lam)
  rw [dist_comm (weylCenter V x₀ b lam)] at htri
  linarith

/-- **Schwarz conjugation symmetry of `weylMPlus`** under `IsLimitPointPos V` (`lam.im ≠ 0`). -/
theorem conj_weylMPlus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointPos V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ : ℝ) :
    starRingEnd ℂ (weylMPlus V x₀ lam) = weylMPlus V x₀ (starRingEnd ℂ lam) := by
  have h1 : Tendsto (fun b ↦ dirichletM V x₀ b (starRingEnd ℂ lam)) atTop
      (𝓝 (starRingEnd ℂ (weylMPlus V x₀ lam))) := by
    simpa only [Function.comp_def, conj_dirichletM hV] using
      Complex.continuous_conj.continuousAt.tendsto.comp
        (tendsto_dirichletM_weylMPlus hV hlp hlam x₀)
  exact tendsto_nhds_unique h1 (tendsto_dirichletM_weylMPlus hV hlp (by simp [hlam]) x₀)

/-- **Schwarz conjugation symmetry of `weylMMinus`** under `IsLimitPointNeg V` (`lam.im ≠ 0`). -/
theorem conj_weylMMinus {V : ℝ → ℝ} (hV : LocallyIntegrable V volume)
    (hlp : IsLimitPointNeg V) {lam : ℂ} (hlam : lam.im ≠ 0) (x₀ : ℝ) :
    starRingEnd ℂ (weylMMinus V x₀ lam) = weylMMinus V x₀ (starRingEnd ℂ lam) := by
  rw [weylMMinus_def, weylMMinus_def, map_neg,
    conj_weylMPlus (locallyIntegrable_reflect_center hV x₀)
      ((isLimitPointNeg_iff_reflect V x₀).mp hlp) hlam x₀]

end LimitPoint

/-! ### 6. Free-Particle Limit-Point Witness and Limit-Circle Counterexample -/

section Benchmarks

/-- **Free-particle limit-point theorem**: the zero potential `V = 0` is in the limit-point case at
`+∞`. -/
theorem isLimitPointPos_zero : IsLimitPointPos (0 : ℝ → ℝ) := by
  have h0_loc : LocallyIntegrable (0 : ℝ → ℝ) volume := locallyIntegrable_const 0
  refine isLimitPointPos_of_exists_not_memLp h0_loc ⟨0, 0, ?_⟩
  rintro ⟨hθ, _⟩
  have hθ_cont := (isSchrodingerSolOn_thetaSol h0_loc 0 0).continuous
  obtain ⟨C, hC⟩ := (memLp_two_Ici_iff_bddAbove_integral hθ_cont.continuousOn).mp hθ
  have hbad := hC ⟨max 0 (C + 1), le_max_left _ _, rfl⟩
  have hcongr : (∫ t in (0 : ℝ)..max 0 (C + 1), ‖thetaSol (0 : ℝ → ℝ) 0 0 t‖ ^ 2) =
      max 0 (C + 1) := by simp [thetaSol_zero_zero]
  linarith [le_max_right (0 : ℝ) (C + 1)]

/-- **Closed-form evaluation of `weylMPlus` for the free particle** (`V = 0`): for `κ : ℂ` with
`0 < κ.re` and `κ.im ≠ 0`, `weylMPlus 0 x₀ (-κ ^ 2) = -κ`. -/
theorem weylMPlus_zero_neg_sq (x₀ : ℝ) {κ : ℂ} (hre : 0 < κ.re) (him : κ.im ≠ 0) :
    weylMPlus 0 x₀ (-κ ^ 2) = -κ := by
  have h0_loc : LocallyIntegrable (0 : ℝ → ℝ) volume := locallyIntegrable_const 0
  have hlam_im : (-κ ^ 2 : ℂ).im ≠ 0 := by
    rw [show (-κ ^ 2 : ℂ).im = -2 * κ.re * κ.im by simp [sq, Complex.mul_im]; ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hre.ne') him
  let u : ℝ → ℂ := fun x ↦ Complex.exp (-κ * ((x : ℂ) - x₀))
  let u' : ℝ → ℂ := fun x ↦ -κ * Complex.exp (-κ * ((x : ℂ) - x₀))
  have heq_sol := thetaSol_sub_mul_phiSol_zero_neg_sq x₀ κ
  have hu_sol : IsSchrodingerSolOn (0 : ℝ → ℝ) (-κ ^ 2) u u' (Ici x₀) := by
    have hglob := (isSchrodingerSolOn_thetaSol h0_loc x₀ (-κ ^ 2)).add
      ((isSchrodingerSolOn_phiSol h0_loc x₀ (-κ ^ 2)).const_mul (-κ))
    rw [show (fun x ↦ thetaSol 0 x₀ (-κ ^ 2) x + -κ * phiSol 0 x₀ (-κ ^ 2) x) = u from
        funext fun x ↦ by linear_combination (heq_sol x).1,
      show (fun x ↦ thetaDeriv 0 x₀ (-κ ^ 2) x + -κ * phiDeriv 0 x₀ (-κ ^ 2) x) = u' from
        funext fun x ↦ by linear_combination (heq_sol x).2] at hglob
    exact hglob.mono (subset_univ _)
  have hu_Lp : MemLp u 2 (volume.restrict (Ici x₀)) := by
    have hu_cont : Continuous u := by dsimp [u]; fun_prop
    rw [memLp_two_iff_integrable_sq_norm
      (hu_cont.continuousOn.aestronglyMeasurable measurableSet_Ici)]
    change IntegrableOn (fun x : ℝ ↦ ‖u x‖ ^ 2) (Ici x₀) volume
    have hnorm_eq : ∀ x : ℝ, ‖u x‖ ^ 2 = Real.exp (2 * κ.re * x₀) * Real.exp (-(2 * κ.re) * x) :=
      fun x ↦ by
        dsimp [u]; rw [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; simp [Complex.mul_re]; ring
    simp_rw [hnorm_eq]
    rw [integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)]
    exact (exp_neg_integrableOn_Ioi x₀ (by positivity : 0 < 2 * κ.re)).const_mul _
  simpa [u'] using ((eqOn_weylSolPlus_of_memLp h0_loc isLimitPointPos_zero hlam_im
    hu_sol (by simp [u]) hu_Lp).2).symm

/-- **Limit-circle counterexample witness**: the rapidly decaying negative potential
`V(x) = 1 - Real.exp (4 * x)` is smooth on `ℝ`, yet fails `IsLimitPointPos V` because at `lam = 0`
the two linearly independent solutions `e^{-x} cos(e^{2x}/2)` and `e^{-x} sin(e^{2x}/2)` both
belong to `L²(Ici 0)`. -/
theorem exists_not_isLimitPointPos :
    ∃ V : ℝ → ℝ, Continuous V ∧ ¬ IsLimitPointPos V := by
  let V : ℝ → ℝ := fun x ↦ 1 - Real.exp (4 * x)
  have hV_cont : Continuous V := continuous_const.sub (Real.continuous_exp.comp (by fun_prop))
  have hV_loc : LocallyIntegrable V volume := hV_cont.locallyIntegrable
  refine ⟨V, hV_cont, fun hlp ↦ ?_⟩
  let α : ℝ → ℂ := fun x ↦ Complex.ofReal (Real.exp (2 * x) / 2)
  let e_neg : ℝ → ℂ := fun x ↦ Complex.ofReal (Real.exp (-x))
  let e_pos : ℝ → ℂ := fun x ↦ Complex.ofReal (Real.exp x)
  let u₁ : ℝ → ℂ := fun x ↦ e_neg x * Complex.cos (α x)
  let u₁' : ℝ → ℂ := fun x ↦ -u₁ x - e_pos x * Complex.sin (α x)
  let u₂ : ℝ → ℂ := fun x ↦ e_neg x * Complex.sin (α x)
  let u₂' : ℝ → ℂ := fun x ↦ -u₂ x + e_pos x * Complex.cos (α x)
  have hα_d : ∀ x : ℝ, HasDerivAt α (Complex.ofReal (Real.exp (2 * x))) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t) / 2) (Real.exp (2 * x)) x :=
      ((h1.exp).div_const 2).congr_deriv (by ring)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
  have he_neg_d : ∀ x : ℝ, HasDerivAt e_neg (-e_neg x) x := fun x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv (by simp [e_neg])
  have he_pos_d : ∀ x : ℝ, HasDerivAt e_pos (e_pos x) x := fun x ↦
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_exp x)
  have hexp_prod1 : ∀ x : ℝ, e_neg x * Complex.ofReal (Real.exp (2 * x)) = e_pos x := fun x ↦ by
    dsimp [e_neg, e_pos]; rw [← Complex.ofReal_mul, ← Real.exp_add]
    exact congrArg Complex.ofReal (congrArg Real.exp (by ring))
  have hexp_prod2 : ∀ x : ℝ, e_pos x * Complex.ofReal (Real.exp (2 * x)) =
      Complex.ofReal (Real.exp (4 * x)) * e_neg x := fun x ↦ by
    dsimp [e_neg, e_pos]; rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add,
      ← Real.exp_add]
    exact congrArg Complex.ofReal (congrArg Real.exp (by ring))
  have hu₁_d : ∀ x : ℝ, HasDerivAt u₁ (u₁' x) x := fun x ↦
    (((he_neg_d x).mul ((Complex.hasDerivAt_cos (α x)).scomp x (hα_d x)))).congr_deriv (by
      change -e_neg x * Complex.cos (α x) +
        e_neg x * (Complex.ofReal (Real.exp (2 * x)) * -Complex.sin (α x)) = u₁' x
      dsimp [u₁, u₁']; linear_combination -hexp_prod1 x * Complex.sin (α x))
  have hu₁'_d : ∀ x : ℝ, HasDerivAt u₁' (((V x : ℂ) - 0) * u₁ x) x := fun x ↦
    (((hu₁_d x).neg.sub
      ((he_pos_d x).mul ((Complex.hasDerivAt_sin (α x)).scomp x (hα_d x))))).congr_deriv (by
      change -u₁' x - (e_pos x * Complex.sin (α x) +
        e_pos x * (Complex.ofReal (Real.exp (2 * x)) * Complex.cos (α x))) = ((V x : ℂ) - 0) * u₁ x
      dsimp [u₁, u₁', V]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_zero]
      linear_combination -hexp_prod2 x * Complex.cos (α x))
  have hu₂_d : ∀ x : ℝ, HasDerivAt u₂ (u₂' x) x := fun x ↦
    (((he_neg_d x).mul ((Complex.hasDerivAt_sin (α x)).scomp x (hα_d x)))).congr_deriv (by
      change -e_neg x * Complex.sin (α x) +
        e_neg x * (Complex.ofReal (Real.exp (2 * x)) * Complex.cos (α x)) = u₂' x
      dsimp [u₂, u₂']; linear_combination hexp_prod1 x * Complex.cos (α x))
  have hu₂'_d : ∀ x : ℝ, HasDerivAt u₂' (((V x : ℂ) - 0) * u₂ x) x := fun x ↦
    (((hu₂_d x).neg.add
      ((he_pos_d x).mul ((Complex.hasDerivAt_cos (α x)).scomp x (hα_d x))))).congr_deriv (by
      change -u₂' x + (e_pos x * Complex.cos (α x) +
        e_pos x * (Complex.ofReal (Real.exp (2 * x)) * -Complex.sin (α x))) = ((V x : ℂ) - 0) * u₂ x
      dsimp [u₂, u₂', V]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_zero]
      linear_combination -hexp_prod2 x * Complex.sin (α x))
  have hu₁_sol := IsSchrodingerSolOn.of_hasDerivAt hV_cont hu₁_d hu₁'_d
  have hu₂_sol := IsSchrodingerSolOn.of_hasDerivAt hV_cont hu₂_d hu₂'_d
  have he_Lp : IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * x)) (Ici (0 : ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (by simpa using exp_neg_integrableOn_Ioi (0 : ℝ) two_pos)
  have hmemLp_of_le_exp : ∀ {w : ℝ → ℂ}, Continuous w → (∀ x : ℝ, ‖w x‖ ≤ Real.exp (-x)) →
      MemLp w 2 (volume.restrict (Ici 0)) := fun hw hle ↦ by
    rw [memLp_two_iff_integrable_sq_norm (hw.continuousOn.aestronglyMeasurable measurableSet_Ici)]
    refine he_Lp.mono'
      (((continuous_norm.pow 2).comp hw).continuousOn.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hle x) 2).trans_eq
      (by rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by ring))
  have hu₁_Lp : MemLp u₁ 2 (volume.restrict (Ici 0)) :=
    hmemLp_of_le_exp hu₁_sol.continuous fun x ↦ by
      dsimp [u₁, e_neg, α]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (Real.exp_nonneg _)).trans_eq (mul_one _)
  have hu₂_Lp : MemLp u₂ 2 (volume.restrict (Ici 0)) :=
    hmemLp_of_le_exp hu₂_sol.continuous fun x ↦ by
      dsimp [u₂, e_neg, α]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (Real.exp_nonneg _)).trans_eq (mul_one _)
  have hW0 : u₁ 0 * u₂' 0 - u₁' 0 * u₂ 0 = 1 := by
    dsimp [u₁, u₁', u₂, u₂', α, e_neg, e_pos]
    rw [mul_zero, Real.exp_zero, neg_zero, Real.exp_zero, Complex.ofReal_one]
    push_cast; linear_combination Complex.cos_sq_add_sin_sq (1 / 2 : ℂ)
  have hφ_eq : (fun x ↦ -u₂ 0 * u₁ x + u₁ 0 * u₂ x) = phiSol V 0 0 := funext fun x ↦ by
    have hlin := (eq_linear_comb_theta_phi hV_loc
      ((hu₁_sol.const_mul (-u₂ 0)).add (hu₂_sol.const_mul (u₁ 0))) (subset_univ (uIcc 0 x))).1
    change -u₂ 0 * u₁ x + u₁ 0 * u₂ x = _ at hlin ⊢
    rw [hlin, show -u₂ 0 * u₁ 0 + u₁ 0 * u₂ 0 = 0 by ring,
      show -u₂ 0 * u₁' 0 + u₁ 0 * u₂' 0 = 1 by linear_combination hW0, zero_mul, one_mul, zero_add]
  have hθ_eq : (fun x ↦ u₂' 0 * u₁ x - u₁' 0 * u₂ x) = thetaSol V 0 0 := funext fun x ↦ by
    have hlin := (eq_linear_comb_theta_phi hV_loc
      ((hu₁_sol.const_mul (u₂' 0)).sub (hu₂_sol.const_mul (u₁' 0))) (subset_univ (uIcc 0 x))).1
    change u₂' 0 * u₁ x - u₁' 0 * u₂ x = _ at hlin ⊢
    rw [hlin, show u₂' 0 * u₁ 0 - u₁' 0 * u₂ 0 = 1 by linear_combination hW0,
      show u₂' 0 * u₁' 0 - u₁' 0 * u₂' 0 = 0 by ring, one_mul, zero_mul, add_zero]
  have hφ0_Lp : MemLp (phiSol V 0 0) 2 (volume.restrict (Ici 0)) := by
    rw [← hφ_eq]; exact (hu₁_Lp.const_smul (-u₂ 0)).add (hu₂_Lp.const_smul (u₁ 0))
  have hθ0_Lp : MemLp (thetaSol V 0 0) 2 (volume.restrict (Ici 0)) := by
    rw [← hθ_eq]; exact (hu₁_Lp.const_smul (u₂' 0)).sub (hu₂_Lp.const_smul (u₁' 0))
  exact not_memLp_phiSol_of_isLimitPointPos hV_loc hlp (by simp : Complex.I.im ≠ 0) 0
    (memLp_of_memLp_thetaSol_phiSol hV_loc hθ0_Lp hφ0_Lp
      (isSchrodingerSolOn_phiSol hV_loc 0 Complex.I))

end Benchmarks

end TitchmarshWeyl
