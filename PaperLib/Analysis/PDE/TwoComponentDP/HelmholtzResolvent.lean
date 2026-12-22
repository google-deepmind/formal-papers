/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.SobolevAlgebra
public import PaperLib.Analysis.PorousMedium.HelmholtzKernel

public import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Component Degasperis–Procesi System: Helmholtz Resolvent Kernel and Uniform Bounds

Physical-space Green's kernel representation for `(1 - ∂_x²)⁻¹` and `-∂_x (1 - ∂_x²)⁻¹`,
uniform `L^∞` contraction bounds on `H^k(ℝ)`, continuity and `L^∞` / `W^{1,∞}` estimates for the
nonlocal Degasperis–Procesi nonlinearities `F` and `E`, and sign-definiteness estimates at a root,
proved under standard Lean axioms.

## Main declarations

* `PDE.TwoComponentDP.negDerivGreenKernel`, `PDE.TwoComponentDP.negDerivGreenConv`:
  physical-space derivative Helmholtz kernel `-∂_x G(x)` and convolution `-∂_x G * g`.
* `PDE.TwoComponentDP.wkpEval1D_helmholtzResolvent1D_eq_expGreenConv`,
  `PDE.TwoComponentDP.wkpEval1D_neg_helmholtzDerivResolvent1D_eq_negDerivGreenConv`:
  Green's kernel representations of `(1 - ∂_x²)⁻¹` and `-∂_x (1 - ∂_x²)⁻¹`.
* `PDE.TwoComponentDP.lInftyNormHk_helmholtzResolvent1D_le`,
  `PDE.TwoComponentDP.lInftyNormHk_helmholtzDerivResolvent1D_le`: uniform `L^∞` contractions.
* `PDE.TwoComponentDP.continuous_dpNonlinF`, `PDE.TwoComponentDP.continuous_dpNonlinE`,
  `PDE.TwoComponentDP.lInftyNormHk_dpNonlinF_le`,
  `PDE.TwoComponentDP.lInftyNormHk_deriv_dpNonlinF_le`,
  `PDE.TwoComponentDP.lInftyNormHk_dpNonlinE_le`,
  `PDE.TwoComponentDP.lInftyNormHk_deriv_dpNonlinE_le`: continuity and `L^∞` / `W^{1,∞}`
  estimates for `F` and `E`.
* `PDE.TwoComponentDP.nonneg_wkpEval1D_helmholtzResolvent1DMap_wkpSqH2`,
  `PDE.TwoComponentDP.wkpEval1D_wkpDeriv1D_dpNonlinF_at_zero_le`: positivity and root-point
  upper bound used in blowup and a priori estimates.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PDE.TwoComponentDP

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

/-! ### 1. 1D Helmholtz Green's Kernel and Convolution Representations -/

/-- Explicit evaluation `PorousMedium.expGreenKernel 1 x = 2⁻¹ * Real.exp (-|x|)`. -/
theorem expGreenKernel_one_apply (x : ℝ) :
    PorousMedium.expGreenKernel 1 x = 2⁻¹ * Real.exp (-|x|) := by
  rw [PorousMedium.expGreenKernel_of_pos zero_lt_one, Real.sqrt_one, mul_one, div_one]

/-- Physical-space kernel `-∂_x G(x) = 2⁻¹ * Real.sign x * Real.exp (-|x|)` of the negative
derivative Helmholtz resolvent `-∂_x (1 - ∂_x²)⁻¹`. -/
def negDerivGreenKernel (x : ℝ) : ℝ :=
  2⁻¹ * Real.sign x * Real.exp (-|x|)

/-- Defining formula for `negDerivGreenKernel`. -/
theorem negDerivGreenKernel_def (x : ℝ) :
    negDerivGreenKernel x = 2⁻¹ * Real.sign x * Real.exp (-|x|) := by
  simp only [negDerivGreenKernel]

/-- Vanishing of `negDerivGreenKernel` at the origin (`Real.sign 0 = 0`). -/
@[simp]
theorem negDerivGreenKernel_zero : negDerivGreenKernel 0 = 0 := by
  simp [negDerivGreenKernel_def]

/-- Oddness of `negDerivGreenKernel`: `(-∂_x G)(-x) = -(-∂_x G)(x)`. -/
@[simp]
theorem negDerivGreenKernel_neg (x : ℝ) : negDerivGreenKernel (-x) = -negDerivGreenKernel x := by
  simp only [negDerivGreenKernel_def, Real.sign_neg, abs_neg]; ring

/-- Pointwise domination `|negDerivGreenKernel x| ≤ PorousMedium.expGreenKernel 1 x`. -/
theorem abs_negDerivGreenKernel_le (x : ℝ) :
    |negDerivGreenKernel x| ≤ PorousMedium.expGreenKernel 1 x := by
  rw [negDerivGreenKernel_def, expGreenKernel_one_apply, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), abs_of_pos (Real.exp_pos _)]
  have hs : |Real.sign x| ≤ 1 := by
    rcases Real.sign_apply_eq x with h | h | h <;> simp [h]
  nlinarith [Real.exp_pos (-|x|)]

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r
    rcases lt_trichotomy r 0 with hn | rfl | hp
    · simp [Real.sign_of_neg hn, hn]
    · simp
    · simp [Real.sign_of_pos hp, hp, not_lt.mpr hp.le]
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma measurable_negDerivGreenKernel : Measurable negDerivGreenKernel := by
  rw [funext negDerivGreenKernel_def]
  exact (measurable_const.mul measurable_real_sign).mul
    (Real.continuous_exp.measurable.comp continuous_abs.neg.measurable)

/-- Physical-space convolution `(negDerivGreenConv g)(x) = ∫ y, (-∂_x G)(x - y) g(y)` representing
`-∂_x (1 - ∂_x²)⁻¹ g`. -/
def negDerivGreenConv (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, negDerivGreenKernel (x - y) * g y

/-- Defining formula for `negDerivGreenConv`. -/
theorem negDerivGreenConv_def (g : ℝ → ℝ) (x : ℝ) :
    negDerivGreenConv g x = ∫ y : ℝ, negDerivGreenKernel (x - y) * g y := by
  simp only [negDerivGreenConv]

/-- Convolution with the zero function vanishes identically: `negDerivGreenConv 0 x = 0`. -/
@[simp]
theorem negDerivGreenConv_zero (x : ℝ) : negDerivGreenConv 0 x = 0 := by
  simp [negDerivGreenConv_def]

private lemma integrable_expGreenKernel_one_sub_mul_of_bdd {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ PorousMedium.expGreenKernel 1 (x - y) * g y) volume := by
  have hmul : Integrable (fun y : ℝ ↦ g y * PorousMedium.expGreenKernel 1 (x - y)) volume :=
    ((PorousMedium.integrable_expGreenKernel 1).comp_sub_left x).bdd_mul hg_meas
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bdd y)
  exact hmul.congr (.of_forall fun y ↦ mul_comm _ _)

private lemma integrable_negDerivGreenKernel_sub_mul_of_bdd {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M) (x : ℝ) :
    Integrable (fun y : ℝ ↦ negDerivGreenKernel (x - y) * g y) volume := by
  refine (((PorousMedium.integrable_expGreenKernel 1).comp_sub_left x).mul_const M).mono'
    ((measurable_negDerivGreenKernel.comp (measurable_const.sub measurable_id)
      ).aestronglyMeasurable.mul hg_meas) (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_negDerivGreenKernel_le (x - y)) (hg_bdd y) (abs_nonneg _)
    (PorousMedium.expGreenKernel_nonneg 1 (x - y))

/-- Uniform `L^∞` contraction bound for `PorousMedium.expGreenConv 1` on bounded measurable
functions (without requiring `g ∈ L¹(ℝ)`). -/
theorem abs_expGreenConv_one_le_of_bdd {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M) (x : ℝ) :
    |PorousMedium.expGreenConv 1 g x| ≤ M := by
  rw [PorousMedium.expGreenConv_def]
  calc |∫ y : ℝ, PorousMedium.expGreenKernel 1 (x - y) * g y|
      ≤ ∫ y : ℝ, ‖PorousMedium.expGreenKernel 1 (x - y) * g y‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y : ℝ ↦ PorousMedium.expGreenKernel 1 (x - y) * g y)
    _ ≤ ∫ y : ℝ, PorousMedium.expGreenKernel 1 (x - y) * M := by
        refine integral_mono (integrable_expGreenKernel_one_sub_mul_of_bdd hg_meas hg_bdd x).norm
          (((PorousMedium.integrable_expGreenKernel 1).comp_sub_left x).mul_const M) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (PorousMedium.expGreenKernel_nonneg 1 _)]
        exact mul_le_mul_of_nonneg_left (hg_bdd y) (PorousMedium.expGreenKernel_nonneg 1 _)
    _ = M := by
        rw [MeasureTheory.integral_mul_const, PorousMedium.integral_expGreenKernel_sub zero_lt_one,
          one_mul]

/-- Uniform `L^∞` contraction bound for `negDerivGreenConv` on bounded measurable functions. -/
theorem abs_negDerivGreenConv_le_of_bdd {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    {M : ℝ} (hg_bdd : ∀ y, |g y| ≤ M) (x : ℝ) :
    |negDerivGreenConv g x| ≤ M := by
  rw [negDerivGreenConv_def]
  calc |∫ y : ℝ, negDerivGreenKernel (x - y) * g y|
      ≤ ∫ y : ℝ, ‖negDerivGreenKernel (x - y) * g y‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y : ℝ ↦ negDerivGreenKernel (x - y) * g y)
    _ ≤ ∫ y : ℝ, PorousMedium.expGreenKernel 1 (x - y) * M := by
        refine integral_mono (integrable_negDerivGreenKernel_sub_mul_of_bdd hg_meas hg_bdd x).norm
          (((PorousMedium.integrable_expGreenKernel 1).comp_sub_left x).mul_const M) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_negDerivGreenKernel_le (x - y)) (hg_bdd y) (abs_nonneg _)
          (PorousMedium.expGreenKernel_nonneg 1 _)
    _ = M := by
        rw [MeasureTheory.integral_mul_const, PorousMedium.integral_expGreenKernel_sub zero_lt_one,
          one_mul]

private lemma helmholtzResolvent1D_one_iic_ioi_eq (g : RealHk 1) (x : ℝ) :
    let u := TauCeti.helmholtzResolvent1D 1 zero_lt_one 1 g
    let U := fun y ↦ TauCeti.wkpEval1D 3 (by omega) u y
    let U' := fun y ↦ TauCeti.wkpEval1D 2 (by omega) (TauCeti.wkpDeriv1D 2 u) y
    let G₀ := fun y ↦ TauCeti.wkpEval1D 1 le_rfl g y
    (∫ y in Iic x, PorousMedium.expGreenKernel 1 (x - y) * G₀ y) = 2⁻¹ * (U x - U' x) ∧
      (∫ y in Ioi x, PorousMedium.expGreenKernel 1 (x - y) * G₀ y) = 2⁻¹ * (U x + U' x) := by
  intro u U U' G₀
  let U'' : ℝ → ℝ :=
    fun y ↦ TauCeti.wkpEval1D 1 le_rfl (TauCeti.wkpDeriv1D 1 (TauCeti.wkpDeriv1D 2 u)) y
  have hpde : ∀ y : ℝ, U y - U'' y = G₀ y := fun y ↦ by
    have hop := congrArg (fun w ↦ TauCeti.wkpEval1D 1 le_rfl w y)
      (TauCeti.helmholtzOp1D_helmholtzResolvent1D 1 zero_lt_one 1 g)
    rw [TauCeti.helmholtzOp1D_apply, one_smul, map_sub, _root_.sub_apply,
      TauCeti.wkpEval1D_lowerOrder, TauCeti.wkpEval1D_lowerOrder] at hop
    exact hop
  have hdU : ∀ y : ℝ, HasDerivAt U (U' y) y := TauCeti.hasDerivAt_wkpEval1D 2 (by omega) u
  have hdU' : ∀ y : ℝ, HasDerivAt U' (U'' y) y :=
    TauCeti.hasDerivAt_wkpEval1D 1 le_rfl (TauCeti.wkpDeriv1D 2 u)
  have hint_all : Integrable (fun y ↦ PorousMedium.expGreenKernel 1 (x - y) * G₀ y) volume :=
    integrable_expGreenKernel_one_sub_mul_of_bdd
      (TauCeti.wkpEval1D 1 le_rfl g).continuous.aestronglyMeasurable
      (abs_wkpEval1D_le_lInftyNormHk le_rfl g) x
  have hbnd : ∀ y : ℝ, |U y| ≤ ‖u‖ ∧ |U' y| ≤ ‖u‖ := fun y ↦
    ⟨(abs_wkpEval1D_le_lInftyNormHk (by omega) u y).trans (lInftyNormHk_le_norm (by omega) u),
      (abs_wkpEval1D_le_lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 u) y).trans
        ((lInftyNormHk_le_norm (by omega) _).trans (TauCeti.norm_wkpDeriv1D_le 2 u))⟩
  constructor
  · let FL : ℝ → ℝ := fun y ↦ 2⁻¹ * (Real.exp (y - x) * (U y - U' y))
    have hdFL : ∀ y : ℝ, HasDerivAt FL (2⁻¹ * Real.exp (y - x) * G₀ y) y := fun y ↦ by
      have he : HasDerivAt (fun r ↦ Real.exp (r - x)) (Real.exp (y - x)) y := by
        simpa using ((hasDerivAt_id y).sub_const x).exp
      exact ((he.mul ((hdU y).sub (hdU' y))).const_mul 2⁻¹).congr_deriv
        (by simp only [Pi.sub_apply, ← hpde y]; ring)
    have hlimL : Tendsto FL atBot (𝓝 0) := by
      refine squeeze_zero_norm (a := fun y ↦ 2⁻¹ * (Real.exp (y - x) * (2 * ‖u‖))) (fun y ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹),
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [(hbnd y).1, (hbnd y).2]))
            (Real.exp_nonneg _)) (by positivity)
      · have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (y - x)) atBot (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)
        simpa using (hexp0.mul_const (2 * ‖u‖)).const_mul 2⁻¹
    have hftcL : ∀ a ≤ x,
        ∫ y in a..x, PorousMedium.expGreenKernel 1 (x - y) * G₀ y = FL x - FL a := fun a ha ↦ by
      have hcongr : ∫ y in a..x, PorousMedium.expGreenKernel 1 (x - y) * G₀ y =
          ∫ y in a..x, 2⁻¹ * Real.exp (y - x) * G₀ y := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le ha] at hy
        rw [expGreenKernel_one_apply, abs_of_nonneg (sub_nonneg.mpr hy.2),
          show -(x - y) = y - x by ring]
      rw [hcongr]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hdFL y)
        (((Continuous.mul (by fun_prop) (TauCeti.wkpEval1D 1 le_rfl g).continuous
          )).intervalIntegrable a x)
    have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Iic x
      hint_all.integrableOn tendsto_id
    have htend2 : Tendsto (fun a ↦ FL x - FL a) atBot (𝓝 (FL x - 0)) :=
      (tendsto_const_nhds (x := FL x)).sub hlimL
    have hFLx : FL x - 0 = 2⁻¹ * (U x - U' x) := by simp [FL]
    rw [hFLx] at htend2
    exact tendsto_nhds_unique htend1
      (htend2.congr' ((eventually_le_atBot x).mono fun a ha ↦ (hftcL a ha).symm))
  · let FR : ℝ → ℝ := fun y ↦ -(2⁻¹ * (Real.exp (x - y) * (U y + U' y)))
    have hdFR : ∀ y : ℝ, HasDerivAt FR (2⁻¹ * Real.exp (x - y) * G₀ y) y := fun y ↦ by
      have he : HasDerivAt (fun r ↦ Real.exp (x - r)) (-Real.exp (x - y)) y := by
        simpa using ((hasDerivAt_id y).const_sub x).exp
      exact (((he.mul ((hdU y).add (hdU' y))).const_mul 2⁻¹).neg).congr_deriv
        (by simp only [Pi.add_apply, ← hpde y]; ring)
    have hlimR : Tendsto FR atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun y ↦ 2⁻¹ * (Real.exp (x - y) * (2 * ‖u‖))) (fun y ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (by linarith [(hbnd y).1, (hbnd y).2]))
            (Real.exp_nonneg _)) (by positivity)
      · have hexp0 : Tendsto (fun y : ℝ ↦ Real.exp (x - y)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot)
        simpa using (hexp0.mul_const (2 * ‖u‖)).const_mul 2⁻¹
    have hftcR : ∀ b ≥ x,
        ∫ y in x..b, PorousMedium.expGreenKernel 1 (x - y) * G₀ y = FR b - FR x := fun b hb ↦ by
      have hcongr : ∫ y in x..b, PorousMedium.expGreenKernel 1 (x - y) * G₀ y =
          ∫ y in x..b, 2⁻¹ * Real.exp (x - y) * G₀ y := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hb] at hy
        rw [expGreenKernel_one_apply, abs_of_nonpos (sub_nonpos.mpr hy.1), neg_neg]
      rw [hcongr]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hdFR y)
        (((Continuous.mul (by fun_prop) (TauCeti.wkpEval1D 1 le_rfl g).continuous
          )).intervalIntegrable x b)
    have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi x
      hint_all.integrableOn tendsto_id
    have htend2 : Tendsto (fun b ↦ FR b - FR x) atTop (𝓝 (0 - FR x)) :=
      hlimR.sub (tendsto_const_nhds (x := FR x))
    have hFRx : 0 - FR x = 2⁻¹ * (U x + U' x) := by simp [FR]
    rw [hFRx] at htend2
    exact tendsto_nhds_unique htend1
      (htend2.congr' ((eventually_ge_atTop x).mono fun b hb ↦ (hftcR b hb).symm))

/-- Physical-space Green's kernel representation of `(1 - ∂_x²)⁻¹`: for `1 ≤ k` and `g ∈ H^k(ℝ)`,
`((1 - ∂_x²)⁻¹ g)(x) = (G * g)(x) = PorousMedium.expGreenConv 1 g x`. -/
theorem wkpEval1D_helmholtzResolvent1D_eq_expGreenConv :
    ∀ {k : ℕ} (hk : 1 ≤ k) (g : RealHk k) (x : ℝ),
      TauCeti.wkpEval1D (k + 2) (by omega) (TauCeti.helmholtzResolvent1D 1 zero_lt_one k g) x =
        PorousMedium.expGreenConv 1 (TauCeti.wkpEval1D k hk g) x
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, g, x => by
      obtain ⟨hL, hR⟩ := helmholtzResolvent1D_one_iic_ioi_eq g x
      have hint : Integrable
          (fun y ↦ PorousMedium.expGreenKernel 1 (x - y) * TauCeti.wkpEval1D 1 le_rfl g y)
          volume :=
        integrable_expGreenKernel_one_sub_mul_of_bdd
          (TauCeti.wkpEval1D 1 le_rfl g).continuous.aestronglyMeasurable
          (abs_wkpEval1D_le_lInftyNormHk le_rfl g) x
      rw [PorousMedium.expGreenConv_def, ← setIntegral_univ, ← Iic_union_Ioi (a := x),
        setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
          hint.integrableOn, hL, hR]
      ring
  | k + 2, _, g, x => by
      rw [← TauCeti.wkpEval1D_lowerOrder (k + 3) (by omega),
        TauCeti.lowerOrder_helmholtzResolvent1D,
        wkpEval1D_helmholtzResolvent1D_eq_expGreenConv (k := k + 1) (by omega),
        TauCeti.wkpEval1D_lowerOrder]

/-- Physical-space Green's kernel representation for `helmholtzResolvent1DMap 1 zero_lt_one`. -/
theorem wkpEval1D_helmholtzResolvent1DMap_eq_expGreenConv {k : ℕ} (hk : 1 ≤ k) (g : RealHk k)
    (x : ℝ) :
    TauCeti.wkpEval1D k hk (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g) x =
      PorousMedium.expGreenConv 1 (TauCeti.wkpEval1D k hk g) x := by
  rw [TauCeti.helmholtzResolvent1DMap_apply, TauCeti.wkpEval1D_lowerOrder,
    TauCeti.wkpEval1D_lowerOrder, wkpEval1D_helmholtzResolvent1D_eq_expGreenConv hk]

/-- Physical-space Green's kernel representation of `-∂_x (1 - ∂_x²)⁻¹`: for `1 ≤ k` and
`g ∈ H^k(ℝ)`, `(-∂_x (1 - ∂_x²)⁻¹ g)(x) = negDerivGreenConv g x`. -/
theorem wkpEval1D_neg_helmholtzDerivResolvent1D_eq_negDerivGreenConv :
    ∀ {k : ℕ} (hk : 1 ≤ k) (g : RealHk k) (x : ℝ),
      TauCeti.wkpEval1D (k + 1) (by omega)
          (-(TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g)) x =
        negDerivGreenConv (TauCeti.wkpEval1D k hk g) x
  | 0, hk, _, _ => absurd hk (by omega)
  | 1, _, g, x => by
      obtain ⟨hL, hR⟩ := helmholtzResolvent1D_one_iic_ioi_eq g x
      set G₀ := TauCeti.wkpEval1D 1 le_rfl g
      have hint : Integrable (fun y ↦ negDerivGreenKernel (x - y) * G₀ y) volume :=
        integrable_negDerivGreenKernel_sub_mul_of_bdd G₀.continuous.aestronglyMeasurable
          (abs_wkpEval1D_le_lInftyNormHk le_rfl g) x
      have hsplit : negDerivGreenConv G₀ x =
          (∫ y in Iic x, negDerivGreenKernel (x - y) * G₀ y) +
            ∫ y in Ioi x, negDerivGreenKernel (x - y) * G₀ y := by
        rw [negDerivGreenConv_def, ← setIntegral_univ, ← Iic_union_Ioi (a := x),
          setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
            hint.integrableOn]
      have hL_eq : (∫ y in Iic x, negDerivGreenKernel (x - y) * G₀ y) =
          ∫ y in Iic x, PorousMedium.expGreenKernel 1 (x - y) * G₀ y := by
        rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
        refine setIntegral_congr_fun measurableSet_Iio fun y hy ↦ ?_
        have hpos : 0 < x - y := sub_pos.mpr hy
        rw [negDerivGreenKernel_def, expGreenKernel_one_apply, Real.sign_of_pos hpos, mul_one]
      have hR_eq : (∫ y in Ioi x, negDerivGreenKernel (x - y) * G₀ y) =
          -(∫ y in Ioi x, PorousMedium.expGreenKernel 1 (x - y) * G₀ y) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have hneg : x - y < 0 := sub_neg.mpr hy
        rw [negDerivGreenKernel_def, expGreenKernel_one_apply, Real.sign_of_neg hneg]
        ring
      rw [hsplit, hL_eq, hR_eq, hL, hR, map_neg, _root_.neg_apply,
        TauCeti.helmholtzDerivResolvent1D_apply]
      ring
  | k + 2, _, g, x => by
      rw [map_neg, _root_.neg_apply, ← TauCeti.wkpEval1D_lowerOrder (k + 2) (by omega),
        TauCeti.lowerOrder_helmholtzDerivResolvent1D]
      have ih := wkpEval1D_neg_helmholtzDerivResolvent1D_eq_negDerivGreenConv (k := k + 1)
        (by omega) (TauCeti.Wkp.lowerOrder (k + 1) g) x
      rw [map_neg, _root_.neg_apply, TauCeti.wkpEval1D_lowerOrder] at ih
      exact ih

/-- Physical-space Green's kernel representation of `∂_x (1 - ∂_x²)⁻¹`. -/
theorem wkpEval1D_helmholtzDerivResolvent1D_eq_neg_negDerivGreenConv {k : ℕ} (hk : 1 ≤ k)
    (g : RealHk k) (x : ℝ) :
    TauCeti.wkpEval1D (k + 1) (by omega)
        (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g) x =
      -negDerivGreenConv (TauCeti.wkpEval1D k hk g) x := by
  have h := wkpEval1D_neg_helmholtzDerivResolvent1D_eq_negDerivGreenConv hk g x
  rw [map_neg, _root_.neg_apply] at h
  linarith

/-! ### 2. Uniform `L^∞` Contractions and Nonlinearity Estimates -/

/-- Uniform `L^∞` contraction `‖(1 - ∂_x²)⁻¹ g‖_{L^∞} ≤ ‖g‖_{L^∞}` for `g ∈ H^k(ℝ)` (`1 ≤ k`). -/
theorem lInftyNormHk_helmholtzResolvent1D_le {k : ℕ} (hk : 1 ≤ k) (g : RealHk k) :
    lInftyNormHk (by omega) (TauCeti.helmholtzResolvent1D 1 zero_lt_one k g) ≤
      lInftyNormHk hk g := by
  rw [lInftyNormHk_le_iff (by omega) (lInftyNormHk_nonneg hk g)]
  intro x
  rw [wkpEval1D_helmholtzResolvent1D_eq_expGreenConv hk]
  exact abs_expGreenConv_one_le_of_bdd (TauCeti.wkpEval1D k hk g).continuous.aestronglyMeasurable
    (abs_wkpEval1D_le_lInftyNormHk hk g) x

/-- Uniform `L^∞` contraction for `TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k`. -/
theorem lInftyNormHk_helmholtzResolvent1DMap_le {k : ℕ} (hk : 1 ≤ k) (g : RealHk k) :
    lInftyNormHk hk (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one k g) ≤ lInftyNormHk hk g := by
  rw [TauCeti.helmholtzResolvent1DMap_apply, lInftyNormHk_lowerOrder, lInftyNormHk_lowerOrder]
  exact lInftyNormHk_helmholtzResolvent1D_le hk g

/-- Uniform `L^∞` contraction `‖∂_x (1 - ∂_x²)⁻¹ g‖_{L^∞} ≤ ‖g‖_{L^∞}` for
`g ∈ H^k(ℝ)` (`1 ≤ k`). -/
theorem lInftyNormHk_helmholtzDerivResolvent1D_le {k : ℕ} (hk : 1 ≤ k) (g : RealHk k) :
    lInftyNormHk (by omega) (TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one k g) ≤
      lInftyNormHk hk g := by
  rw [lInftyNormHk_le_iff (by omega) (lInftyNormHk_nonneg hk g)]
  intro x
  rw [wkpEval1D_helmholtzDerivResolvent1D_eq_neg_negDerivGreenConv hk, abs_neg]
  exact abs_negDerivGreenConv_le_of_bdd (TauCeti.wkpEval1D k hk g).continuous.aestronglyMeasurable
    (abs_wkpEval1D_le_lInftyNormHk hk g) x

/-- Continuity of the nonlocal velocity self-interaction `dpNonlinF` on `H³(ℝ)`. -/
theorem continuous_dpNonlinF : Continuous dpNonlinF := by
  have hc : Continuous fun u : RealHk 3 ↦
      -(3 / 2 : ℝ) • TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2
        (wkpSqH2 (TauCeti.Wkp.lowerOrderL 2 u)) :=
    (continuous_const (y := -(3 / 2 : ℝ))).smul
      ((TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).continuous.comp
        (continuous_wkpSqH2.comp (TauCeti.Wkp.lowerOrderL 2).continuous))
  exact hc.congr fun u ↦ by rw [dpNonlinF_def, TauCeti.Wkp.lowerOrderL_apply]

/-- Continuity of the nonlocal density coupling `dpNonlinE` on `H²(ℝ)`. -/
theorem continuous_dpNonlinE : Continuous dpNonlinE :=
  ((continuous_const (y := -(1 / 2 : ℝ))).smul
    ((TauCeti.helmholtzDerivResolvent1D 1 zero_lt_one 2).continuous.comp continuous_wkpSqH2)).congr
    fun ρ ↦ (dpNonlinE_def ρ).symm

/-- Uniform `L^∞` estimate `‖F(u)‖_{L^∞} ≤ (3 / 2) ‖u‖_{L^∞}²` for `u ∈ H³(ℝ)`. -/
theorem lInftyNormHk_dpNonlinF_le (u : RealHk 3) :
    lInftyNormHk (by omega) (dpNonlinF u) ≤ (3 / 2 : ℝ) * (lInftyNormHk (by omega) u) ^ 2 := by
  rw [dpNonlinF_def, lInftyNormHk_smul, abs_neg, abs_of_pos (by norm_num)]
  have h := lInftyNormHk_helmholtzDerivResolvent1D_le (by omega)
    (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u))
  rw [lInftyNormHk_wkpSqH2, lInftyNormHk_lowerOrder] at h; linarith

/-- Uniform `L^∞` estimate `‖∂_x F(u)‖_{L^∞} ≤ 3 ‖u‖_{L^∞}²` for `u ∈ H³(ℝ)`. -/
theorem lInftyNormHk_deriv_dpNonlinF_le (u : RealHk 3) :
    lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinF u)) ≤
      3 * (lInftyNormHk (by omega) u) ^ 2 := by
  rw [dpNonlinF_def, map_smul, neg_smul, ← smul_neg,
    neg_wkpDeriv1D_helmholtzDerivResolvent1D 2 (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)),
    lInftyNormHk_smul, abs_of_pos (by norm_num)]
  have ha := lInftyNormHk_sub_le (by omega) (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u))
    (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)))
  have hb := lInftyNormHk_helmholtzResolvent1DMap_le (by omega)
    (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u))
  rw [lInftyNormHk_wkpSqH2, lInftyNormHk_lowerOrder] at ha hb; linarith

/-- Uniform `L^∞` estimate `‖E(ρ)‖_{L^∞} ≤ (1 / 2) ‖ρ‖_{L^∞}²` for `ρ ∈ H²(ℝ)`. -/
theorem lInftyNormHk_dpNonlinE_le (ρ : RealHk 2) :
    lInftyNormHk (by omega) (dpNonlinE ρ) ≤ (1 / 2 : ℝ) * (lInftyNormHk (by omega) ρ) ^ 2 := by
  rw [dpNonlinE_def, lInftyNormHk_smul, abs_neg, abs_of_pos (by norm_num)]
  have h := lInftyNormHk_helmholtzDerivResolvent1D_le (by omega) (wkpSqH2 ρ)
  rw [lInftyNormHk_wkpSqH2] at h; linarith

/-- Uniform `L^∞` estimate `‖∂_x E(ρ)‖_{L^∞} ≤ ‖ρ‖_{L^∞}²` for `ρ ∈ H²(ℝ)`. -/
theorem lInftyNormHk_deriv_dpNonlinE_le (ρ : RealHk 2) :
    lInftyNormHk (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinE ρ)) ≤
      (lInftyNormHk (by omega) ρ) ^ 2 := by
  rw [dpNonlinE_def, map_smul, neg_smul, ← smul_neg,
    neg_wkpDeriv1D_helmholtzDerivResolvent1D 2 (wkpSqH2 ρ), lInftyNormHk_smul,
    abs_of_pos (by norm_num)]
  have ha := lInftyNormHk_sub_le (by omega) (wkpSqH2 ρ)
    (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 ρ))
  have hb := lInftyNormHk_helmholtzResolvent1DMap_le (by omega) (wkpSqH2 ρ)
  rw [lInftyNormHk_wkpSqH2] at ha hb; linarith

/-! ### 3. Positivity of `(1 - ∂_x²)⁻¹ (v²)` and Sign at a Root -/

/-- Pointwise nonnegativity of `(1 - ∂_x²)⁻¹ (v²)` for `v ∈ H²(ℝ)`. -/
theorem nonneg_wkpEval1D_helmholtzResolvent1DMap_wkpSqH2 (v : RealHk 2) (x : ℝ) :
    0 ≤ TauCeti.wkpEval1D 2 (by omega)
      (TauCeti.helmholtzResolvent1DMap 1 zero_lt_one 2 (wkpSqH2 v)) x := by
  rw [wkpEval1D_helmholtzResolvent1DMap_eq_expGreenConv (by omega), PorousMedium.expGreenConv_def]
  refine MeasureTheory.integral_nonneg fun y ↦ ?_
  rw [wkpEval1D_wkpSqH2]
  exact mul_nonneg (PorousMedium.expGreenKernel_nonneg 1 (x - y)) (sq_nonneg _)

/-- Nonpositivity of `∂_x F(u)` at `x = 0` when `u(0) = 0`. -/
theorem wkpEval1D_wkpDeriv1D_dpNonlinF_at_zero_le (u : RealHk 3)
    (hu0 : TauCeti.wkpEval1D 3 (by omega) u 0 = 0) :
    TauCeti.wkpEval1D 2 (by omega) (TauCeti.wkpDeriv1D 2 (dpNonlinF u)) 0 ≤ 0 := by
  rw [dpNonlinF_def, map_smul, neg_smul, ← smul_neg,
    neg_wkpDeriv1D_helmholtzDerivResolvent1D 2 (wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u)),
    map_smul, _root_.smul_apply, map_sub, _root_.sub_apply, wkpEval1D_wkpSqH2,
    TauCeti.wkpEval1D_lowerOrder, hu0, sq, zero_mul, zero_sub, smul_eq_mul]
  have hnn := nonneg_wkpEval1D_helmholtzResolvent1DMap_wkpSqH2 (TauCeti.Wkp.lowerOrder 2 u) 0
  linarith

end PDE.TwoComponentDP
