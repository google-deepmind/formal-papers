module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.ClassicalSolutions

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Explicit Eigenmode and Finite-Time Blow-Up Witnesses

Unconditional witnesses (proved under standard Lean axioms, without megatheorems) for
one-dimensional semilinear parabolic--ODE coupled systems on $(0, l)$ ($l > 0$):
$$\partial_t x = a^2 \partial_{zz} x + f_1(t, x, y), \qquad
  \dot{y} = c^2 y + f_2(t, x, y), \qquad x(0, t) = x(l, t) = 0.$$

## Main declarations

* `SemilinearParabolicODE.prop_spo_linear_eigenmode_witness`: explicit first Dirichlet sine
  eigenmode $\phi_1(z) = \sin(\pi z / l) \in H^2(0, l) \cap H_0^1(0, l)$ attaining equality in
  both Friedrichs--Wirtinger bounds, global classical solution
  $(e^{-a^2 (\pi / l)^2 t}\phi_1, e^{c^2 t} y_0)$ for zero forcing, and exponential
  $H_0^1$-energy dissipation.
* `SemilinearParabolicODE.prop_spo_blowup_sharpness_witness`: finite-time Riccati ODE blow-up
  witness $y(t) = y_0 / (1 - y_0 t)$ on $[0, 1 / y_0)$ for $(f_1, f_2) = (0, r^2)$, demonstrating
  impossibility of continuation beyond $1 / y_0$ and sharpness of the linear-growth /
  a priori boundedness hypothesis.

## References

* Sergey Dashkovskiy, Vitalii Slynko, *Dwell-time stability conditions for infinite dimensional
  impulsive systems*, arXiv:2106.11224 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace SemilinearParabolicODE

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff Real Topology

/-! ### 1. Positive Witness: First Dirichlet Sine Eigenmode and Exponential Dissipation -/

/-- **Positive witness: global linear sine eigenmode and exponential dissipation**.
For `l > 0`, `a ≠ 0`, `c ∈ ℝ`, and `y₀ ∈ ℝ`, the first Dirichlet sine eigenmode
`φ₁(z) = sin (π z / l)` lies in `H²(0, l) ∩ H₀¹(0, l)`, attains exact norms
`‖φ₁‖_{L²}² = l / 2`, `‖φ₁‖_{H₀¹}² = π² / (2l)`, and `‖φ₁''‖_{L²}² = π⁴ / (2l³)`,
yields a global classical solution `(e^{-a²(π/l)²t} φ₁, e^{c² t} y₀)` on `[0, ∞)` for zero forcing
`(0, 0)`, and exhibits exponential `H₀¹`-dissipation. -/
theorem prop_spo_linear_eigenmode_witness {l a : ℝ} (hl : 0 < l) (ha : a ≠ 0) (c y₀ : ℝ) :
    ∃ (φ₁ : DirichletH10Space l) (w₁ : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2),
      (∀ z : Icc 0 l, dirichletH10RepL hl φ₁ z = Real.sin (Real.pi * z.val / l)) ∧
      ((φ₁.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w₁) ∧
      (W1p.gradient (Wkp.derivW1pL 0 l 2 w₁) =
        (-(Real.pi / l) ^ 2) • dirichletH10ToL2L l φ₁) ∧
      ‖dirichletH10ToL2L l φ₁‖ ^ 2 = l / 2 ∧
      ‖φ₁‖ ^ 2 = Real.pi ^ 2 / (2 * l) ∧
      ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w₁)‖ ^ 2 = Real.pi ^ 4 / (2 * l ^ 3) ∧
      let lam : ℝ := a ^ 2 * (Real.pi / l) ^ 2
      let x : ℝ → DirichletH10Space l := fun t ↦ Real.exp (-lam * t) • φ₁
      let y : ℝ → ℝ := fun t ↦ Real.exp (c ^ 2 * t) * y₀
      IsClassicalCoupledParabolicODESol l a c 0 ⊤ (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) φ₁ y₀ x y ∧
      IsLocHolderLocLipCoupledOn l Set.univ
        (fun _ (_ : DirichletH10Space l) (_ : ℝ) ↦ (0 : DirichletH10Space l))
        (fun _ _ _ ↦ (0 : ℝ)) ∧
      IsBoundedOnBoundedCoupledOn l Set.univ
        (fun _ (_ : DirichletH10Space l) (_ : ℝ) ↦ (0 : DirichletH10Space l))
        (fun _ _ _ ↦ (0 : ℝ)) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖x t‖ ^ 2 = (Real.pi ^ 2 / (2 * l)) * Real.exp (-2 * lam * t) ∧
        HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (-2 * a ^ 2 * (Real.pi / l) ^ 2 * ‖x t‖ ^ 2) t) ∧
      Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
  let Ω : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩
  let φfun : ℝ → ℝ := fun z ↦ Real.sin (Real.pi * z / l)
  let dφfun : ℝ → ℝ := fun z ↦ (Real.pi / l) * Real.cos (Real.pi * z / l)
  let ddφfun : ℝ → ℝ := fun z ↦ -((Real.pi / l) ^ 2) * Real.sin (Real.pi * z / l)
  have hφ_cd : ContDiff ℝ 2 φfun :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const l)
  have hφ_deriv : deriv φfun = dφfun := by
    ext z
    have harg : HasDerivAt (fun r : ℝ ↦ Real.pi * r / l) (Real.pi / l) z := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id' z).const_mul Real.pi).div_const l
    have hcomp := (Real.hasDerivAt_sin (Real.pi * z / l)).comp z harg
    rw [show φfun = Real.sin ∘ fun r : ℝ ↦ Real.pi * r / l from rfl, hcomp.deriv]
    dsimp only [dφfun]
    ring
  have hφ_dderiv : iteratedDeriv 2 φfun = ddφfun := by
    ext z
    rw [iteratedDeriv_succ, iteratedDeriv_one, hφ_deriv]
    have harg : HasDerivAt (fun r : ℝ ↦ Real.pi * r / l) (Real.pi / l) z := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id' z).const_mul Real.pi).div_const l
    have hcos := (Real.hasDerivAt_cos (Real.pi * z / l)).comp z harg
    have hmul := hcos.const_mul (Real.pi / l)
    rw [show dφfun = (fun y ↦ (Real.pi / l) * (Real.cos ∘ fun r : ℝ ↦ Real.pi * r / l) y) from rfl,
      hmul.deriv]
    dsimp only [ddφfun]
    ring
  have hφ_mem : φfun 0 = 0 ∧ φfun l = 0 := by
    refine ⟨by simp [φfun], ?_⟩
    simp only [φfun, mul_div_cancel_right₀ _ hl.ne', Real.sin_pi]
  obtain ⟨φ₁, hφ₁_val, hφ₁_grad, hφ₁_rep⟩ :=
    ofContDiffOnDirichletH10 hl (hφ_cd.of_le one_le_two).contDiffOn hφ_mem.1 hφ_mem.2
  have h0_lp : MemLp φfun 2 (volume.restrict (Ioo 0 l)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      hφ_cd.continuous.continuousOn isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have h1_lp : MemLp (deriv φfun) 2 (volume.restrict (Ioo 0 l)) := by
    rw [hφ_deriv]
    exact ContinuousOn.memLp_restrict_of_subset_isCompact
      ((Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const l)).const_mul (Real.pi / l)).continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have h2_lp : MemLp (iteratedDeriv 2 φfun) 2 (volume.restrict (Ioo 0 l)) := by
    rw [hφ_dderiv]
    exact ContinuousOn.memLp_restrict_of_subset_isCompact
      ((Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const l)).const_mul
          (-((Real.pi / l) ^ 2))).continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨w₁, hw₁_val, hw₁_grad, hw₁_dgrad⟩ :=
    Wkp.exists_two_of_contDiffOn (a := 0) (b := l) (p := 2) hφ_cd.contDiffOn h0_lp h1_lp h2_lp
  have hlo_eq : (φ₁.toW1p0 : W1p volume Ω 2) = Wkp.lowerOrder 1 w₁ := by
    apply W1p.ext
    · apply Lp.ext
      have hval1 : (W1p.value (φ₁.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo 0 l)] φfun := hφ₁_val
      have hval2 : (W1p.value (Wkp.lowerOrder 1 w₁) : ℝ → ℝ)
          =ᵐ[volume.restrict (Ioo 0 l)] φfun := by
        simpa only [Wkp.value_lowerOrder_one w₁] using hw₁_val
      exact hval1.trans hval2.symm
    · apply Lp.ext
      exact hφ₁_grad.trans hw₁_grad.symm
  have hdgrad_eq :
      W1p.gradient (Wkp.derivW1pL 0 l 2 w₁) = (-(Real.pi / l) ^ 2) • dirichletH10ToL2L l φ₁ := by
    apply Lp.ext
    have h1 : (W1p.gradient (Wkp.derivW1pL 0 l 2 w₁) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
        ddφfun := by
      refine (Wkp.gradient_derivW1pL_ae w₁).trans ?_
      filter_upwards [hw₁_dgrad] with z hz
      rw [hz, hφ_dderiv]
    have h2 : ((-(Real.pi / l) ^ 2 • dirichletH10ToL2L l φ₁ :
        Lp ℝ 2 (volume.restrict (Ioo 0 l))) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo 0 l)] ddφfun := by
      filter_upwards [Lp.coeFn_smul (-(Real.pi / l) ^ 2) (dirichletH10ToL2L l φ₁),
        hφ₁_val] with z hsm hval
      rw [hsm, Pi.smul_apply, smul_eq_mul, dirichletH10ToL2L_apply, hval]
    exact h1.trans h2.symm
  have hint_sin_sq : ∫ z in (0 : ℝ)..l, φfun z ^ 2 = l / 2 := by
    let F : ℝ → ℝ := fun z ↦ z / 2 - (l / (4 * Real.pi)) * Real.sin (2 * Real.pi * z / l)
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) l, HasDerivAt F (φfun z ^ 2) z := by
      intro z _
      have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r / l) (2 * Real.pi / l) z := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id' z).const_mul (2 * Real.pi)).div_const l
      have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * z / l)).comp z harg).const_mul
        (l / (4 * Real.pi))
      have hsub := ((hasDerivAt_id' z).div_const 2).fun_sub hsin
      have hval : 1 / 2 - l / (4 * Real.pi) * (Real.cos (2 * Real.pi * z / l) * (2 * Real.pi / l)) =
          φfun z ^ 2 := by
        have hcos2 : Real.cos (2 * Real.pi * z / l) = 1 - 2 * Real.sin (Real.pi * z / l) ^ 2 := by
          rw [show 2 * Real.pi * z / l = 2 * (Real.pi * z / l) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (Real.pi * z / l)]
        rw [hcos2]
        dsimp only [φfun]
        field_simp [hl.ne', Real.pi_ne_zero]
        ring
      rw [← hval]
      exact hsub
    have hcont : Continuous (fun z ↦ φfun z ^ 2) :=
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const l)).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 l)]
    have hFl : F l = l / 2 := by
      dsimp only [F]
      rw [show 2 * Real.pi * l / l = 2 * Real.pi by field_simp [hl.ne'], Real.sin_two_pi]
      ring
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      simp
    rw [hFl, hF0, sub_zero]
  have hint_cos_sq : ∫ z in (0 : ℝ)..l, dφfun z ^ 2 = Real.pi ^ 2 / (2 * l) := by
    let G : ℝ → ℝ :=
      fun z ↦ (Real.pi / l) ^ 2 * (z / 2 + (l / (4 * Real.pi)) * Real.sin (2 * Real.pi * z / l))
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) l, HasDerivAt G (dφfun z ^ 2) z := by
      intro z _
      have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r / l) (2 * Real.pi / l) z := by
        simpa only [id_eq, mul_one] using ((hasDerivAt_id' z).const_mul (2 * Real.pi)).div_const l
      have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * z / l)).comp z harg).const_mul
        (l / (4 * Real.pi))
      have hadd := (((hasDerivAt_id' z).div_const 2).fun_add hsin).const_mul ((Real.pi / l) ^ 2)
      have hval : (Real.pi / l) ^ 2 *
          (1 / 2 + l / (4 * Real.pi) * (Real.cos (2 * Real.pi * z / l) * (2 * Real.pi / l))) =
          dφfun z ^ 2 := by
        have hcos2 : Real.cos (2 * Real.pi * z / l) = 2 * Real.cos (Real.pi * z / l) ^ 2 - 1 := by
          rw [show 2 * Real.pi * z / l = 2 * (Real.pi * z / l) by ring, Real.cos_two_mul]
        rw [hcos2]
        dsimp only [dφfun]
        field_simp [hl.ne', Real.pi_ne_zero]
        ring
      rw [← hval]
      exact hadd
    have hcont : Continuous (fun z ↦ dφfun z ^ 2) :=
      ((Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const l)).const_mul (Real.pi / l)).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 l)]
    have hGl : G l = Real.pi ^ 2 / (2 * l) := by
      dsimp only [G]
      rw [show 2 * Real.pi * l / l = 2 * Real.pi by field_simp [hl.ne'], Real.sin_two_pi]
      field_simp [hl.ne']
      ring
    have hG0 : G 0 = 0 := by
      dsimp only [G]
      simp
    rw [hGl, hG0, sub_zero]
  have hnorm_L2 : ‖dirichletH10ToL2L l φ₁‖ ^ 2 = l / 2 := by
    rw [dirichletH10ToL2L_apply, ← W1p.integral_value_sq_eq_norm_value_sq]
    change ∫ z in Ioo 0 l, W1p.value (φ₁.toW1p0 : W1p volume Ω 2) z ^ 2 = l / 2
    have hae : (fun z ↦ W1p.value (φ₁.toW1p0 : W1p volume Ω 2) z ^ 2)
        =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦ φfun z ^ 2 :=
      hφ₁_val.mono fun z hz ↦ congrArg (· ^ 2) hz
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hl.le]
    exact hint_sin_sq
  have hnorm_H10 : ‖φ₁‖ ^ 2 = Real.pi ^ 2 / (2 * l) := by
    rw [norm_dirichletH10Space_sq_eq_integral hl.le φ₁,
      intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
    have hae : (fun z ↦ W1p.gradient (φ₁.toW1p0 : W1p volume Ω 2) z ^ 2)
        =ᵐ[volume.restrict (Ioo 0 l)] fun z ↦ dφfun z ^ 2 :=
      (hφ₁_grad.trans (ae_of_all _ fun z ↦ congrFun hφ_deriv z)).mono fun z hz ↦
        congrArg (· ^ 2) hz
    rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hl.le]
    exact hint_cos_sq
  have hnorm_wdd : ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w₁)‖ ^ 2 = Real.pi ^ 4 / (2 * l ^ 3) := by
    rw [hdgrad_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_L2]
    field_simp [hl.ne']
  refine ⟨φ₁, w₁, hφ₁_rep, hlo_eq, hdgrad_eq, hnorm_L2, hnorm_H10, hnorm_wdd, ?_⟩
  dsimp only
  set lam : ℝ := a ^ 2 * (Real.pi / l) ^ 2
  set x : ℝ → DirichletH10Space l := fun t ↦ Real.exp (-lam * t) • φ₁
  set y : ℝ → ℝ := fun t ↦ Real.exp (c ^ 2 * t) * y₀
  have hlam_pos : 0 < lam := by positivity
  have hx_cd : ContDiff ℝ 1 x :=
    ((contDiff_const.mul contDiff_id).exp).smul contDiff_const
  have hy_cd : ContDiff ℝ 1 y :=
    ((contDiff_const.mul contDiff_id).exp).mul contDiff_const
  have hx_deriv : ∀ t : ℝ, deriv x t = (-lam * Real.exp (-lam * t)) • φ₁ := fun t ↦ by
    have hscalar : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-lam)
      simpa only [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-lam * t)).comp t harg
    exact (hscalar.smul_const φ₁).deriv
  have hy_deriv : ∀ t : ℝ, deriv y t = c ^ 2 * y t := fun t ↦ by
    have hscalar :
        HasDerivAt (fun s : ℝ ↦ Real.exp (c ^ 2 * s)) (c ^ 2 * Real.exp (c ^ 2 * t)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ c ^ 2 * s) (c ^ 2) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (c ^ 2)
      simpa only [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (c ^ 2 * t)).comp t harg
    rw [(hscalar.mul_const y₀).deriv]
    dsimp only [y]
    ring
  have hsol :
      IsClassicalCoupledParabolicODESol l a c 0 ⊤ (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) φ₁ y₀ x y := by
    rw [isClassicalCoupledParabolicODESol_iff]
    refine ⟨WithTop.coe_lt_top 0, by simp [x], by simp [y],
      hx_cd.continuous.continuousOn, hx_cd.contDiffOn,
      hy_cd.continuous.continuousOn, hy_cd.contDiffOn, fun t _ _ ↦ ?_⟩
    refine ⟨Real.exp (-lam * t) • w₁, ?_, ?_, ?_⟩
    · rw [← Wkp.lowerOrderL_apply, map_smul, Wkp.lowerOrderL_apply, ← hlo_eq]
      rfl
    · rw [hx_deriv t, map_smul, map_zero, map_smul, map_smul, hdgrad_eq, add_zero, smul_smul,
        smul_smul]
      congr 1
      dsimp only [lam]
      ring
    · rw [hy_deriv t, add_zero]
  have hreg : IsLocHolderLocLipCoupledOn l Set.univ
      (fun _ (_ : DirichletH10Space l) (_ : ℝ) ↦ (0 : DirichletH10Space l))
      (fun _ _ _ ↦ (0 : ℝ)) := by
    rw [isLocHolderLocLipCoupledOn_iff]
    intro _ _ _ _
    refine ⟨1, zero_lt_one, 0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp
  have hbdd : IsBoundedOnBoundedCoupledOn l Set.univ
      (fun _ (_ : DirichletH10Space l) (_ : ℝ) ↦ (0 : DirichletH10Space l))
      (fun _ _ _ ↦ (0 : ℝ)) := by
    rw [isBoundedOnBoundedCoupledOn_iff]
    intro _ _ _ _
    refine ⟨0, le_rfl, ?_⟩
    intro _ _ _ _ _ _
    simp
  have hdiss : ∀ t : ℝ, 0 ≤ t →
      ‖x t‖ ^ 2 = (Real.pi ^ 2 / (2 * l)) * Real.exp (-2 * lam * t) ∧
      HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (-2 * a ^ 2 * (Real.pi / l) ^ 2 * ‖x t‖ ^ 2) t := by
    intro t _
    have hnx : ∀ s : ℝ, ‖x s‖ ^ 2 = (Real.pi ^ 2 / (2 * l)) * Real.exp (-2 * lam * s) := by
      intro s
      dsimp only [x]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hnorm_H10,
        ← Real.exp_natCast_mul]
      rw [mul_comm (Real.exp _)]
      congr 2
      ring
    refine ⟨hnx t, ?_⟩
    have hfun : (fun s ↦ ‖x s‖ ^ 2) = fun s ↦ (Real.pi ^ 2 / (2 * l)) * Real.exp (-2 * lam * s) :=
      funext hnx
    rw [hfun, hnx t]
    have harg : HasDerivAt (fun s : ℝ ↦ -2 * lam * s) (-2 * lam) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 * lam)
    have hd := ((Real.hasDerivAt_exp (-2 * lam * t)).comp t harg).const_mul
      (Real.pi ^ 2 / (2 * l))
    have hval : (Real.pi ^ 2 / (2 * l)) * (Real.exp (-2 * lam * t) * (-2 * lam)) =
        -2 * a ^ 2 * (Real.pi / l) ^ 2 * ((Real.pi ^ 2 / (2 * l)) * Real.exp (-2 * lam * t)) := by
      dsimp only [lam]; ring
    rw [← hval]
    exact hd
  have htend : Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
    have hnorm : (fun t ↦ ‖x t‖) = fun t ↦ Real.exp (-lam * t) * ‖φ₁‖ := by
      ext t
      dsimp only [x]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm]
    have hexp : Tendsto (fun t ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam_pos))
    simpa only [zero_mul] using hexp.mul_const ‖φ₁‖
  exact ⟨hsol, hreg, hbdd, hdiss, htend⟩

/-! ### 2. Sharpness Witness: Finite-Time Riccati ODE Blow-Up Without Linear Growth -/

/-- **Sharpness witness: finite-time ODE blow-up without linear growth**.
For `l, a : ℝ`, `c = 0`, `y₀ > 0`, and forcing `(f₁, f₂) = (0, r²)`:
(a) `(f₁, f₂)` is locally Hölder--Lipschitz and bounded on bounded sets on `ℝ`;
(b) `x ≡ 0`, `y(t) = y₀ / (1 - y₀ t)` is a classical solution on `[0, 1 / y₀)` blowing up as
    `t → (1 / y₀)⁻`;
(c) for every `T > 1 / y₀` (including `T = ⊤`), no classical solution exists on `[0, T)` from
    initial datum `(0, y₀)`. -/
theorem prop_spo_blowup_sharpness_witness {l a y₀ : ℝ} (hy₀ : 0 < y₀) :
    let f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l := fun _ _ _ ↦ 0
    let f₂ : ℝ → DirichletH10Space l → ℝ → ℝ := fun _ _ r ↦ r ^ 2
    let TStar : ℝ := 1 / y₀
    let x : ℝ → DirichletH10Space l := fun _ ↦ 0
    let y : ℝ → ℝ := fun t ↦ y₀ / (1 - y₀ * t)
    IsLocHolderLocLipCoupledOn l Set.univ f₁ f₂ ∧
    IsBoundedOnBoundedCoupledOn l Set.univ f₁ f₂ ∧
    IsClassicalCoupledParabolicODESol l a 0 0 (TStar : WithTop ℝ) f₁ f₂ 0 y₀ x y ∧
    Tendsto (fun t ↦ |y t|) (𝓝[<] TStar) atTop ∧
    Tendsto (fun t ↦ (‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)|) / (1 + ‖x t‖ + |y t|))
      (𝓝[<] TStar) atTop ∧
    ∀ T : WithTop ℝ, (TStar : WithTop ℝ) < T →
      ∀ (x' : ℝ → DirichletH10Space l) (y' : ℝ → ℝ),
        ¬ IsClassicalCoupledParabolicODESol l a 0 0 T f₁ f₂ 0 y₀ x' y' := by
  dsimp only
  set f₁ : ℝ → DirichletH10Space l → ℝ → DirichletH10Space l := fun _ _ _ ↦ 0
  set f₂ : ℝ → DirichletH10Space l → ℝ → ℝ := fun _ _ r ↦ r ^ 2
  set TStar : ℝ := 1 / y₀
  set x : ℝ → DirichletH10Space l := fun _ ↦ 0
  set y : ℝ → ℝ := fun t ↦ y₀ / (1 - y₀ * t)
  have hTStar_pos : 0 < TStar := one_div_pos.mpr hy₀
  have hreg : IsLocHolderLocLipCoupledOn l Set.univ f₁ f₂ := by
    rw [isLocHolderLocLipCoupledOn_iff]
    intro tStar _ xStar yStar
    refine ⟨1, zero_lt_one, 2 * (|yStar| + 1), by positivity, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    intro t₁ _ t₂ _ x₁ x₂ y₁ y₂ _ _ hy₁ _ _ hy₂
    have h1 : |y₁| ≤ |yStar| + 1 := by
      have := abs_sub_abs_le_abs_sub y₁ yStar; linarith
    have h2 : |y₂| ≤ |yStar| + 1 := by
      have := abs_sub_abs_le_abs_sub y₂ yStar; linarith
    have hsum : |y₁ + y₂| ≤ 2 * (|yStar| + 1) := by
      calc |y₁ + y₂| ≤ |y₁| + |y₂| := abs_add_le y₁ y₂
        _ ≤ 2 * (|yStar| + 1) := by linarith
    have hdiff : |y₁ ^ 2 - y₂ ^ 2| ≤ 2 * (|yStar| + 1) * |y₁ - y₂| := by
      rw [show y₁ ^ 2 - y₂ ^ 2 = (y₁ + y₂) * (y₁ - y₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    have hrhs : 2 * (|yStar| + 1) * |y₁ - y₂| ≤
        2 * (|yStar| + 1) * (|t₁ - t₂| ^ (1 : ℝ) + ‖x₁ - x₂‖ + |y₁ - y₂|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_one]
      linarith [abs_nonneg (t₁ - t₂), norm_nonneg (x₁ - x₂)]
    simpa only [f₁, f₂, sub_self, norm_zero, zero_add] using hdiff.trans hrhs
  have hbdd : IsBoundedOnBoundedCoupledOn l Set.univ f₁ f₂ := by
    rw [isBoundedOnBoundedCoupledOn_iff]
    intro T₁ T₂ R hR
    refine ⟨R ^ 2, sq_nonneg R, fun t _ _ _ r hr ↦ ?_⟩
    simp only [f₁, f₂, norm_zero, zero_add, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hden_pos : ∀ t : ℝ, t < TStar → 0 < 1 - y₀ * t := fun t ht ↦ by
    have hmul : y₀ * t < 1 := by
      calc y₀ * t < y₀ * (1 / y₀) := mul_lt_mul_of_pos_left ht hy₀
        _ = 1 := mul_one_div_cancel hy₀.ne'
    linarith
  have hy_hasDeriv : ∀ t : ℝ, t < TStar → HasDerivAt y (y t ^ 2) t := fun t ht ↦ by
    have hden : 1 - y₀ * t ≠ 0 := (hden_pos t ht).ne'
    have harg : HasDerivAt (fun s : ℝ ↦ 1 - y₀ * s) (-y₀) t := by
      simpa only [id_eq, zero_sub, mul_one] using
        (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul y₀)
    have hdiv := (hasDerivAt_const t y₀).div harg hden
    convert hdiv using 1
    dsimp only [y]
    field_simp [hden]
    ring
  have hsol : IsClassicalCoupledParabolicODESol l a 0 0 (TStar : WithTop ℝ) f₁ f₂ 0 y₀ x y := by
    have hy_cont : ContinuousOn y {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (TStar : WithTop ℝ)} := by
      intro t ⟨_, ht⟩
      have ht' : t < TStar := WithTop.coe_lt_coe.mp ht
      exact (hy_hasDeriv t ht').continuousAt.continuousWithinAt
    have hy_cd : ContDiffOn ℝ 1 y {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < (TStar : WithTop ℝ)} := by
      intro t ⟨_, ht⟩
      have ht' : t < TStar := WithTop.coe_lt_coe.mp ht
      have hden_cd : ContDiffAt ℝ 1 (fun s : ℝ ↦ 1 - y₀ * s) t :=
        (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
      exact (contDiffAt_const.div hden_cd (hden_pos t ht').ne').contDiffWithinAt
    rw [isClassicalCoupledParabolicODESol_iff]
    refine ⟨WithTop.coe_lt_coe.mpr hTStar_pos, rfl, by simp [y], continuousOn_const,
      contDiffOn_const, hy_cont, hy_cd, fun t _ ht ↦ ?_⟩
    have ht' : t < TStar := WithTop.coe_lt_coe.mp ht
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [← Wkp.lowerOrderL_apply, map_zero]
      rfl
    · simp only [f₁]
      rw [show deriv x t = 0 from deriv_const t _, map_zero, map_zero, map_zero, smul_zero,
        zero_add]
    · rw [show (0 : ℝ) ^ 2 * y t + f₂ t (x t) (y t) = y t ^ 2 by simp [f₂]]
      exact (hy_hasDeriv t ht').deriv
  have htend_y : Tendsto (fun t ↦ |y t|) (𝓝[<] TStar) atTop := by
    have hden_tend : Tendsto (fun t : ℝ ↦ 1 - y₀ * t) (𝓝[<] TStar) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : 1 - y₀ * TStar = 0 := by
          dsimp only [TStar]; rw [mul_one_div_cancel hy₀.ne', sub_self]
        rw [← h0]
        exact ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.tendsto
          ).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hden_pos t ht
    have hinv : Tendsto (fun t : ℝ ↦ y₀ / (1 - y₀ * t)) (𝓝[<] TStar) atTop := by
      simpa only [Function.comp_def, div_eq_mul_inv] using
        Tendsto.const_mul_atTop hy₀ (tendsto_inv_nhdsGT_zero.comp hden_tend)
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (abs_of_pos (div_pos hy₀ (hden_pos t ht))).symm
  have htend_ratio :
      Tendsto (fun t ↦ (‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)|) / (1 + ‖x t‖ + |y t|))
        (𝓝[<] TStar) atTop := by
    have hge : ∀ t : ℝ, |y t| - 1 ≤
        (‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)|) / (1 + ‖x t‖ + |y t|) := by
      intro t
      have hnum : (‖f₁ t (x t) (y t)‖ + |f₂ t (x t) (y t)|) / (1 + ‖x t‖ + |y t|) =
          |y t| ^ 2 / (1 + |y t|) := by
        simp [f₁, f₂, x]
      rw [hnum, le_div_iff₀ (by positivity [abs_nonneg (y t)])]
      nlinarith [sq_nonneg (|y t|)]
    exact tendsto_atTop_mono hge (htend_y.atTop_add tendsto_const_nhds)
  have hno_ext : ∀ T : WithTop ℝ, (TStar : WithTop ℝ) < T →
      ∀ (x' : ℝ → DirichletH10Space l) (y' : ℝ → ℝ),
        ¬ IsClassicalCoupledParabolicODESol l a 0 0 T f₁ f₂ 0 y₀ x' y' := by
    intro T hT x' y' hsol'
    have hode : ∀ t ∈ Ico 0 TStar, 0 < t → deriv y' t = y' t ^ 2 := fun t ht ht0 ↦ by
      have htT : (t : WithTop ℝ) < T := (WithTop.coe_lt_coe.mpr ht.2).trans hT
      obtain ⟨_, _, _, hdy⟩ := hsol'.evolution_at ht0 htT
      simpa [f₂] using hdy
    have hmvt : ∀ b : ℝ, 0 < b → b < TStar → (∀ s ∈ Icc 0 b, 0 < y' s) →
        1 / y' b = 1 / y₀ - b := by
      intro b hb0 hbT hpos_b
      let g : ℝ → ℝ := fun r ↦ 1 / y' r - (1 / y₀ - r)
      have hcont_b : ContinuousOn y' (Icc 0 b) :=
        hsol'.continuousOn_y.mono fun s hs ↦
          ⟨hs.1, (WithTop.coe_lt_coe.mpr (hs.2.trans_lt hbT)).trans hT⟩
      have hcont_g : ContinuousOn g (Icc 0 b) :=
        (continuousOn_const.div hcont_b fun s hs ↦ (hpos_b s hs).ne').sub
          (continuousOn_const.sub continuousOn_id)
      have hderiv_g : ∀ r ∈ Ioo 0 b, HasDerivAt g 0 r := by
        intro r ⟨hr0, hrb⟩
        have hrT : (r : WithTop ℝ) < T := (WithTop.coe_lt_coe.mpr (hrb.trans hbT)).trans hT
        have hy'_d : HasDerivAt y' (y' r ^ 2) r := by
          have hd := hsol'.hasDerivAt_y hr0 hrT
          rwa [hode r ⟨hr0.le, hrb.trans hbT⟩ hr0] at hd
        have hy'_ne : y' r ≠ 0 := (hpos_b r ⟨hr0.le, hrb.le⟩).ne'
        have hinv : HasDerivAt (fun s ↦ 1 / y' s) (-1) r := by
          have hd := (hasDerivAt_const r (1 : ℝ)).div hy'_d hy'_ne
          convert hd using 1
          field_simp [hy'_ne]
          ring
        have hlin : HasDerivAt (fun s ↦ 1 / y₀ - s) (-1) r := by
          simpa only [id_eq, zero_sub] using
            (hasDerivAt_const r (1 / y₀)).fun_sub (hasDerivAt_id' r)
        simpa only [g, sub_self] using hinv.fun_sub hlin
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hb0 hcont_g hderiv_g
      have hgb0 : g b = g 0 := by
        have hzero : (g b - g 0) / (b - 0) = 0 := hc.symm
        rw [div_eq_zero_iff] at hzero
        rcases hzero with hsub | hden
        · exact sub_eq_zero.mp hsub
        · exfalso; linarith
      have hg0 : g 0 = 0 := by simp [g, hsol'.init_y]
      rw [hg0] at hgb0
      exact sub_eq_zero.mp hgb0
    have hpos : ∀ t ∈ Ico 0 TStar, 0 < y' t := by
      by_contra hnot
      push Not at hnot
      obtain ⟨t_bad, ht_bad, hy_bad⟩ := hnot
      let S : Set ℝ := {t ∈ Ico 0 TStar | y' t ≤ 0}
      have hSne : S.Nonempty := ⟨t_bad, ht_bad, hy_bad⟩
      have hSbdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
      set t₁ : ℝ := sInf S
      have ht₁_nn : 0 ≤ t₁ := le_csInf hSne fun _ h ↦ h.1.1
      have ht₁_le : t₁ ≤ t_bad := csInf_le hSbdd ⟨ht_bad, hy_bad⟩
      have ht₁_lt : t₁ < TStar := ht₁_le.trans_lt ht_bad.2
      have ht₁_mem : y' t₁ ≤ 0 := by
        obtain ⟨u, _, hu_tend, huS⟩ := exists_seq_tendsto_sInf hSne hSbdd
        have hu_mem : ∀ n, u n ∈ Icc 0 TStar := fun n ↦ Ico_subset_Icc_self (huS n).1
        have hcont_Icc : ContinuousOn y' (Icc 0 TStar) :=
          hsol'.continuousOn_y.mono fun s hs ↦
            ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt hT⟩
        have hlim : Tendsto (fun n ↦ y' (u n)) atTop (𝓝 (y' t₁)) :=
          (hcont_Icc.continuousWithinAt ⟨ht₁_nn, ht₁_lt.le⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
              (Eventually.of_forall hu_mem))
        exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ (huS n).2)
      have ht₁_pos : 0 < t₁ := by
        rcases eq_or_lt_of_le ht₁_nn with h0 | hpos_t₁
        · rw [← h0, hsol'.init_y] at ht₁_mem
          linarith
        · exact hpos_t₁
      have hpos_lt : ∀ s ∈ Ico 0 t₁, 0 < y' s := fun s ⟨hs0, hst₁⟩ ↦ by
        by_contra hle
        exact absurd (csInf_le hSbdd ⟨⟨hs0, hst₁.trans ht₁_lt⟩, not_lt.mp hle⟩)
          (not_le.mpr hst₁)
      have hge_y0 : ∀ b ∈ Ioo 0 t₁, y₀ ≤ y' b := fun b ⟨hb0, hbt₁⟩ ↦ by
        have heq := hmvt b hb0 (hbt₁.trans ht₁_lt) fun s hs ↦ hpos_lt s ⟨hs.1, hs.2.trans_lt hbt₁⟩
        have hden_pos' : 0 < 1 / y₀ - b := by
          have : b < 1 / y₀ := hbt₁.trans ht₁_lt
          linarith
        have hden_le : 1 / y₀ - b ≤ 1 / y₀ := by linarith
        have hy'b_eq : y' b = 1 / (1 / y₀ - b) := by
          rw [← heq, one_div_one_div]
        rw [hy'b_eq]
        exact (one_div_one_div y₀).symm.trans_le (one_div_le_one_div_of_le hden_pos' hden_le)
      have hcont_t₁ : ContinuousOn y' (Icc 0 t₁) :=
        hsol'.continuousOn_y.mono fun s hs ↦
          ⟨hs.1, (WithTop.coe_lt_coe.mpr (hs.2.trans_lt ht₁_lt)).trans hT⟩
      have hlim_t₁ : Tendsto y' (𝓝[<] t₁) (𝓝 (y' t₁)) :=
        (hcont_t₁.continuousWithinAt ⟨ht₁_pos.le, le_rfl⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) Ioo_subset_Icc_self))
      have hge_t₁ : y₀ ≤ y' t₁ := by
        refine ge_of_tendsto hlim_t₁ ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with b hb
        exact hge_y0 b hb
      linarith
    have heq_on : ∀ t ∈ Ioo 0 TStar, y' t = y t := fun t ⟨ht0, htT⟩ ↦ by
      have heq := hmvt t ht0 htT fun s hs ↦ hpos s ⟨hs.1, hs.2.trans_lt htT⟩
      have hden : 1 - y₀ * t ≠ 0 := (hden_pos t htT).ne'
      have hy't_eq : y' t = 1 / (1 / y₀ - t) := by
        rw [← heq, one_div_one_div]
      rw [hy't_eq]
      dsimp only [y]
      field_simp [hy₀.ne', hden]
    have hcont_TStar : ContinuousWithinAt y' (Icc 0 TStar) TStar :=
      (hsol'.continuousOn_y.mono fun s (hs : s ∈ Icc 0 TStar) ↦
        ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt hT⟩).continuousWithinAt
        ⟨hTStar_pos.le, le_rfl⟩
    have hlim_abs : Tendsto (fun t ↦ |y' t|) (𝓝[<] TStar) (𝓝 |y' TStar|) :=
      (hcont_TStar.abs.tendsto).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hTStar_pos) Ioo_subset_Icc_self))
    have htend_abs : Tendsto (fun t ↦ |y' t|) (𝓝[<] TStar) atTop := by
      refine htend_y.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hTStar_pos] with t ht
      exact (congrArg abs (heq_on t ht)).symm
    have : (𝓝[<] TStar).NeBot := inferInstance
    obtain ⟨t, ht1, ht2⟩ :=
      ((hlim_abs.eventually (Iio_mem_nhds (lt_add_one |y' TStar|))).and
        (htend_abs.eventually_ge_atTop (|y' TStar| + 2))).exists
    linarith
  exact ⟨hreg, hbdd, hsol, htend_y, htend_ratio, hno_ext⟩

end SemilinearParabolicODE

end
