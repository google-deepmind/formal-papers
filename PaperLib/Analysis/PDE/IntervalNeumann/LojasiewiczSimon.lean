/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.Analysis.AnalyticOMinimality.PuiseuxTerms
import PaperLib.Analysis.AnalyticOMinimality.SemialgebraicLojasiewicz.GradientInequality
import PaperLib.Analysis.PDE.IntervalNeumann.LyapunovSchmidt
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Neumann Łojasiewicz–Simon Gradient Inequality

Establishes the one-dimensional Neumann Łojasiewicz–Simon gradient inequality
(`PaperLib.PDE.exists_neumann_lojasiewicz_simon`) on `[0, L]` (`0 < L`) under standard Lean axioms,
by combining the finite-dimensional real-analytic Łojasiewicz gradient inequality with the
Lyapunov–Schmidt reduction in `PaperLib.Analysis.PDE.IntervalNeumann.LyapunovSchmidt`.

## Main results

* `PaperLib.PDE.exists_neumann_lojasiewicz_simon`: 1D Neumann Łojasiewicz–Simon gradient
  inequality.
* `PaperLib.PDE.not_neumann_lojasiewicz_simon_cubic_exponent_lt`: exponent sharpness theorem
  showing no exponent `θ < 3 / 4` holds for the degenerate cubic nonlinearity `f(u) = -u³`.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped Real InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PaperLib.PDE

/-! ### Section 1: Finite-Dimensional Real-Analytic Łojasiewicz Gradient Helper -/

private lemma isDefinable_openBox (D : Real.OMinimalStructure) {n : ℕ} (a b : Fin n → ℝ) :
    D.IsDefinable (Set.pi Set.univ fun i : Fin n ↦ Ioo (a i) (b i)) := by
  rw [show (Set.pi Set.univ fun i : Fin n ↦ Ioo (a i) (b i)) =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)),
        ({x : Fin n → ℝ | a i < x i} ∩ {x : Fin n → ℝ | x i < b i}) by
    ext x; simp [Set.mem_pi, Set.mem_Ioo]]
  refine Finset.induction_on (Finset.univ : Finset (Fin n))
    (by simpa using Real.OMinimalStructure.IsDefinable.univ D n) fun i s _ ih ↦ ?_
  rw [Finset.set_biInter_insert]
  exact Real.OMinimalStructure.IsDefinable.inter (Real.OMinimalStructure.IsDefinable.inter
    (Real.OMinimalStructure.IsDefinable.const_lt_coord D (a i) i)
    (Real.OMinimalStructure.IsDefinable.coord_lt_const D i (b i))) ih

private lemma analyticAt_exists_lojasiewicz_gradient_euc {n : ℕ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {a₀ : EuclideanSpace ℝ (Fin n)}
    (hV : AnalyticAt ℝ V a₀) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Ico (1 / 2 : ℝ) 1,
      ∀ a ∈ Metric.ball a₀ r, |V a - V a₀| ^ θ ≤ C * ‖gradient V a‖ := by
  let toEuc : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  let fromEuc : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearMap
  let Vc : (Fin n → ℝ) → ℝ := fun y ↦ V (toEuc y)
  have hVc_an : AnalyticAt ℝ Vc a₀.ofLp :=
    hV.comp_of_eq (toEuc.analyticAt a₀.ofLp) (by simp [toEuc])
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.1 hVc_an.eventually_analyticAt
  let lo : Fin n → ℝ := fun i ↦ a₀.ofLp i - ρ / 2
  let hi : Fin n → ℝ := fun i ↦ a₀.ofLp i + ρ / 2
  have hbox_sub : Real.compactBox lo hi ⊆ Metric.ball a₀.ofLp ρ := fun y hy ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff hρ_pos]; intro i
    have hyi : y i ∈ Icc (lo i) (hi i) := by simpa [Real.compactBox_def] using hy i (Set.mem_univ i)
    dsimp [lo, hi] at hyi
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hyi.1, hyi.2]
  let D : Real.OMinimalStructure :=
    FirstOrder.Language.toOMinimalStructureOfRealExpansion Real.isOMinimal_anPower_bot
  have hExp : D.IsExpansion Real.restrictedAnalyticFamily :=
    Real.OMinimalStructure.IsExpansion.mono
      (FirstOrder.Language.isExpansion_toOMinimalStructureOfRealExpansion
        Real.isOMinimal_anPower_bot) fun _ _ hf ↦ Real.mem_anPowerFamily_iff.2 (Or.inl hf)
  have hDefBox : D.IsDefinableFun (Real.compactBox lo hi) Vc :=
    Real.OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd hExp
      (fun i ↦ by dsimp [lo, hi]; linarith) Metric.isOpen_ball hbox_sub (fun y hy ↦ hρ_sub hy)
  let openBox : Set (Fin n → ℝ) := Set.pi Set.univ fun i : Fin n ↦ Ioo (lo i) (hi i)
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' openBox
  have hUo : IsOpen U := by
    rw [show U = fromEuc ⁻¹' openBox by
      ext x; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩]
    exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage fromEuc.continuous
  have ha₀U : a₀ ∈ U := ⟨a₀.ofLp, fun i _ ↦ by dsimp [lo, hi]; constructor <;> linarith, rfl⟩
  have hpreU : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U = openBox := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
    rintro ⟨z, hz, hzy⟩
    have hyz : z = y := congrArg WithLp.ofLp hzy
    exact hyz ▸ hz
  have hDefOpen : D.IsDefinableFun
      ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' U)
      (fun y ↦ V (WithLp.toLp 2 y)) :=
    hpreU ▸ hDefBox.mono (isDefinable_openBox D lo hi)
      fun y hy i _ ↦ Ioo_subset_Icc_self (hy i trivial)
  have hVd : ∀ x ∈ U, DifferentiableAt ℝ V x := by
    rintro x ⟨y, hy, rfl⟩
    have hcomp : DifferentiableAt ℝ (Vc ∘ fromEuc) (WithLp.toLp 2 y) :=
      ((hρ_sub (hbox_sub fun i _ ↦ Ioo_subset_Icc_self (hy i trivial))).differentiableAt).comp
        (WithLp.toLp 2 y) fromEuc.differentiableAt
    rwa [show Vc ∘ fromEuc = V by ext z; rfl] at hcomp
  obtain ⟨θ, hθ_Ico, -, hLoj⟩ :=
    EuclideanSpace.hasLocalLojasiewiczGradientAt_of_isDefinableFun
      Real.isPolynomiallyBounded_anPower_bot hUo hVd hDefOpen ha₀U
  rw [EuclideanSpace.hasLocalLojasiewiczGradientAt_iff] at hLoj
  obtain ⟨-, c, hc_pos, r, hr_pos, hbound⟩ := hLoj
  exact ⟨r, hr_pos, c, hc_pos, θ, hθ_Ico, fun a ha ↦ hbound a ha⟩


/-! ### Section 2: 1D Neumann Łojasiewicz–Simon Gradient Inequality and Witnesses -/

/-- **1D Neumann Łojasiewicz–Simon Gradient Inequality.**
Let `0 < L`, `0 < d₁`, and let `f` be real-analytic on a set `U` containing `(m - δ, M + δ)` with
real-analytic antiderivative `F` (`F' = f`) on `(m - δ, M + δ)`. Near any classical `C²([0, L])`
equilibrium `w` satisfying `m ≤ w(x) ≤ M`, `d₁ w'' + f(w) = 0` on `(0, L)`, and homogeneous
Neumann boundary conditions `w'(0⁺) = w'(L⁻) = 0`, there exist `σ > 0`, `C_LS > 0`, and
`θ ∈ [1/2, 1)` such that every `C²([0, L])` function `v` with homogeneous Neumann boundary
conditions within `σ` of `w` in `C¹([0, L])` satisfies
`|E(v) - E(w)| ^ θ ≤ C_LS * ‖d₁ v'' + f(v)‖_{L²(0, L)}`,
where `E(u) = ∫₀^L (d₁ / 2 * (u')² - F(u))`. -/
theorem exists_neumann_lojasiewicz_simon
    {L d₁ m M δ : ℝ} {U : Set ℝ} {f F w : ℝ → ℝ}
    (hL : 0 < L) (hd₁ : 0 < d₁) (hmM : m ≤ M) (hδ : 0 < δ)
    (hU_sub : Set.Icc m M ⊆ U)
    (hIoo_sub : Set.Ioo (m - δ) (M + δ) ⊆ U)
    (hf_anal : AnalyticOnNhd ℝ f U)
    (hF_anal : AnalyticOnNhd ℝ F (Set.Ioo (m - δ) (M + δ)))
    (hF_deriv : ∀ s ∈ Set.Ioo (m - δ) (M + δ), HasDerivAt F (f s) s)
    (hw_reg : ContDiffOn ℝ 2 w (Set.Icc 0 L))
    (hw_bds : ∀ x ∈ Set.Icc 0 L, m ≤ w x ∧ w x ≤ M)
    (hw_ode : ∀ x ∈ Set.Ioo 0 L, d₁ * deriv (deriv w) x + f (w x) = 0)
    (hw_bc : HasDerivWithinAt w 0 (Set.Ici 0) 0 ∧ HasDerivWithinAt w 0 (Set.Iic L) L) :
    ∃ σ > (0 : ℝ), ∃ C_LS > (0 : ℝ), ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      ∀ v : ℝ → ℝ,
        ContDiffOn ℝ 2 v (Set.Icc 0 L) →
        HasDerivWithinAt v 0 (Set.Ici 0) 0 →
        HasDerivWithinAt v 0 (Set.Iic L) L →
        (∀ x ∈ Set.Icc 0 L, |v x - w x| < σ) →
        (∀ x ∈ Set.Icc 0 L,
          |derivWithin v (Set.Icc 0 L) x - derivWithin w (Set.Icc 0 L) x| < σ) →
        |(∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin v (Set.Icc 0 L) x ^ 2 - F (v x))) -
         (∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin w (Set.Icc 0 L) x ^ 2 - F (w x)))| ^ θ ≤
          C_LS * Real.sqrt (∫ x in (0 : ℝ)..L, (d₁ * deriv (deriv v) x + f (v x)) ^ 2) := by
  obtain ⟨N, a₀, E_red, Ce, Cg, hCe_nn, hCg_nn, hE_red_an, hE_red_a₀, hred⟩ :=
    exists_neumann_lyapunov_schmidt_reduction hL hd₁ hmM hδ hU_sub hIoo_sub hf_anal hF_anal
      hF_deriv hw_reg hw_bds hw_ode hw_bc
  obtain ⟨r_Loj, hr_Loj_pos, C₁, hC₁_pos, θ, hθ_Ico, hLoj⟩ :=
    analyticAt_exists_lojasiewicz_gradient_euc hE_red_an
  obtain ⟨σ_red, hσ_red_pos, hred_ball⟩ := hred r_Loj hr_Loj_pos
  have hIcc_sub_Ioo : Icc (m - δ / 2) (M + δ / 2) ⊆ Ioo (m - δ) (M + δ) :=
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨sF, -, hsF_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨m, by constructor <;> linarith⟩ : (Icc (m - δ / 2) (M + δ / 2)).Nonempty)
    ((hF_anal.continuousOn.mono hIcc_sub_Ioo).abs)
  have hw1_cont : ContinuousOn (derivWithin w (Icc 0 L)) (Icc 0 L) :=
    (hw_reg.derivWithin (uniqueDiffOn_Icc hL) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
  obtain ⟨xw, -, hxw_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.2 hL.le⟩ : (Icc 0 L).Nonempty) hw1_cont.abs
  let M_w' : ℝ := |derivWithin w (Icc 0 L) xw|
  let M_F : ℝ := |F sF|
  let σ : ℝ := min (δ / 2) σ_red
  have hσ_pos : 0 < σ := lt_min (half_pos hδ) hσ_red_pos
  let M_E : ℝ := 2 * L * (d₁ / 2 * (M_w' + σ) ^ 2 + M_F)
  let C_LS : ℝ := max (Ce ^ θ + C₁ * Cg) (M_E ^ θ) + 1
  have hC_LS_pos : 0 < C_LS :=
    lt_of_le_of_lt (Real.rpow_nonneg (by positivity) θ)
      ((le_max_right _ _).trans_lt (lt_add_one _))
  refine ⟨σ, hσ_pos, C_LS, hC_LS_pos, θ, hθ_Ico,
    fun v hv_reg hv_bc0 hv_bcL hv_c0 hv_c1 ↦ ?_⟩
  have hv_mem : ∀ x ∈ Icc 0 L, v x ∈ Icc (m - δ / 2) (M + δ / 2) := fun x hx ↦ by
    have h1 := abs_lt.1 ((hv_c0 x hx).trans_le (min_le_left _ _))
    exact ⟨by linarith [(hw_bds x hx).1], by linarith [(hw_bds x hx).2]⟩
  obtain ⟨a, ha_ball, hE_lift, hgrad_lift⟩ := hred_ball v hv_reg hv_bc0 hv_bcL
    fun x hx ↦ (hv_c0 x hx).trans_le (min_le_right _ _)
  set R_v := Real.sqrt (∫ x in (0 : ℝ)..L, (d₁ * deriv (deriv v) x + f (v x)) ^ 2)
  set ΔE := |(∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin v (Icc 0 L) x ^ 2 - F (v x))) -
    (∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin w (Icc 0 L) x ^ 2 - F (w x)))|
  have hθ0 : 0 ≤ θ := by linarith [hθ_Ico.1]
  by_cases hRv_le : R_v ≤ 1
  · have htri : ΔE ≤ Ce * R_v ^ 2 + |E_red a - E_red a₀| := by
      have h1 : |(∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin v (Icc 0 L) x ^ 2 - F (v x))) -
          E_red a| ≤ Ce * R_v ^ 2 := by
        rw [Real.sq_sqrt (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)]
        exact hE_lift
      have h2 : ΔE ≤ |(∫ x in (0 : ℝ)..L, (d₁ / 2 * derivWithin v (Icc 0 L) x ^ 2 - F (v x))) -
          E_red a| + |E_red a - E_red a₀| := by
        dsimp [ΔE]; rw [← hE_red_a₀]; exact abs_sub_le _ _ _
      linarith
    have hpow_le : (Ce * R_v ^ 2) ^ θ ≤ Ce ^ θ * R_v := by
      rw [Real.mul_rpow hCe_nn (sq_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hCe_nn θ)
      by_cases h0 : R_v = 0
      · rw [h0, zero_pow two_ne_zero, Real.zero_rpow (by linarith [hθ_Ico.1])]
      · rw [← Real.rpow_natCast R_v 2, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        exact (Real.rpow_le_rpow_of_exponent_ge
          (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)) hRv_le
          (by push_cast; linarith [hθ_Ico.1])).trans_eq (Real.rpow_one R_v)
    have hLoj_a : |E_red a - E_red a₀| ^ θ ≤ C₁ * Cg * R_v :=
      (hLoj a ha_ball).trans ((mul_le_mul_of_nonneg_left hgrad_lift hC₁_pos.le).trans_eq (by ring))
    calc ΔE ^ θ
        ≤ (Ce * R_v ^ 2 + |E_red a - E_red a₀|) ^ θ := Real.rpow_le_rpow (abs_nonneg _) htri hθ0
      _ ≤ (Ce * R_v ^ 2) ^ θ + |E_red a - E_red a₀| ^ θ :=
          Real.rpow_add_le_add_rpow (by positivity) (abs_nonneg _) hθ0 hθ_Ico.2.le
      _ ≤ Ce ^ θ * R_v + C₁ * Cg * R_v := add_le_add hpow_le hLoj_a
      _ = (Ce ^ θ + C₁ * Cg) * R_v := by ring
      _ ≤ C_LS * R_v := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (by dsimp [C_LS]; linarith)) (Real.sqrt_nonneg _)
  · push Not at hRv_le
    have hv1_cont : ContinuousOn (derivWithin v (Icc 0 L)) (Icc 0 L) :=
      (hv_reg.derivWithin (uniqueDiffOn_Icc hL)
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    have hE_bound : ∀ u u₁ : ℝ → ℝ, ContinuousOn u (Icc 0 L) → ContinuousOn u₁ (Icc 0 L) →
        (∀ x ∈ Icc 0 L, u x ∈ Icc (m - δ / 2) (M + δ / 2)) →
        (∀ x ∈ Icc 0 L, |u₁ x| ≤ M_w' + σ) →
        |∫ x in (0 : ℝ)..L, (d₁ / 2 * u₁ x ^ 2 - F (u x))| ≤
          L * (d₁ / 2 * (M_w' + σ) ^ 2 + M_F) := fun u u₁ hu hu₁ hum hu1m ↦ by
      calc |∫ x in (0 : ℝ)..L, (d₁ / 2 * u₁ x ^ 2 - F (u x))|
          ≤ ∫ x in (0 : ℝ)..L, |d₁ / 2 * u₁ x ^ 2 - F (u x)| :=
            intervalIntegral.abs_integral_le_integral_abs hL.le
        _ ≤ ∫ _ in (0 : ℝ)..L, (d₁ / 2 * (M_w' + σ) ^ 2 + M_F) :=
            intervalIntegral.integral_mono_on hL.le
              (((continuousOn_const.fun_mul (hu₁.pow 2)).fun_sub
                ((hF_anal.continuousOn.mono hIcc_sub_Ioo).comp hu
                  hum)).abs.intervalIntegrable_of_Icc hL.le)
              intervalIntegrable_const fun x hx ↦ by
                have h1 := pow_le_pow_left₀ (abs_nonneg _) (hu1m x hx) 2; rw [sq_abs] at h1
                have h2 := abs_sub (d₁ / 2 * u₁ x ^ 2) (F (u x))
                rw [abs_of_nonneg (show 0 ≤ d₁ / 2 * u₁ x ^ 2 by positivity)] at h2
                exact h2.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
                  (hsF_max (hum x hx)))
        _ = L * (d₁ / 2 * (M_w' + σ) ^ 2 + M_F) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hΔE_le : ΔE ≤ M_E := by
      have hv_bd := hE_bound v (derivWithin v (Icc 0 L)) hv_reg.continuousOn hv1_cont hv_mem
        fun x hx ↦ by
          have := hv_c1 x hx; have : |derivWithin w (Icc 0 L) x| ≤ M_w' := hxw_max hx
          have := abs_sub_abs_le_abs_sub (derivWithin v (Icc 0 L) x) (derivWithin w (Icc 0 L) x)
          linarith
      have hw_bd := hE_bound w (derivWithin w (Icc 0 L)) hw_reg.continuousOn hw1_cont
        (fun x hx ↦ ⟨by linarith [(hw_bds x hx).1], by linarith [(hw_bds x hx).2]⟩)
        (fun x hx ↦ by have : |derivWithin w (Icc 0 L) x| ≤ M_w' := hxw_max hx; linarith)
      exact (abs_sub _ _).trans (by dsimp [M_E]; linarith)
    calc ΔE ^ θ ≤ M_E ^ θ := Real.rpow_le_rpow (abs_nonneg _) hΔE_le hθ0
      _ ≤ C_LS := (le_max_right _ _).trans (by dsimp [C_LS]; linarith)
      _ ≤ C_LS * R_v := le_mul_of_one_le_right hC_LS_pos.le hRv_le.le

private lemma neumann_ls_zero_poly_witness (k : ℕ) :
    ∃ σ > (0 : ℝ), ∃ C_LS > (0 : ℝ), ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      ∀ v : ℝ → ℝ,
        ContDiffOn ℝ 2 v (Set.Icc (0 : ℝ) 1) →
        HasDerivWithinAt v 0 (Set.Ici (0 : ℝ)) 0 →
        HasDerivWithinAt v 0 (Set.Iic (1 : ℝ)) 1 →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |v x| < σ) →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin v (Set.Icc (0 : ℝ) 1) x| < σ) →
        |∫ x in (0 : ℝ)..1, ((1 : ℝ) / 2 * derivWithin v (Set.Icc (0 : ℝ) 1) x ^ 2 +
          v x ^ (k + 2) / (k + 2 : ℝ))| ^ θ ≤
          C_LS * Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv v) x - v x ^ (k + 1)) ^ 2) := by
  have hkpos : (k + 2 : ℝ) ≠ 0 := by positivity
  have hF_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ -s ^ (k + 2) / (k + 2 : ℝ)) (Ioo (-1 - 1) (1 + 1)) :=
    ((analyticOnNhd_id.pow (k + 2)).neg).div analyticOnNhd_const fun _ _ ↦ hkpos
  obtain ⟨σ, hσ, C_LS, hC, θ, hθ, hbound⟩ := exists_neumann_lojasiewicz_simon
    (L := 1) (d₁ := 1) (m := -1) (M := 1) (δ := 1) (U := Set.univ)
    (f := fun s : ℝ ↦ -s ^ (k + 1)) (F := fun s : ℝ ↦ -s ^ (k + 2) / (k + 2 : ℝ))
    (w := fun _ ↦ 0) zero_lt_one zero_lt_one (by norm_num) zero_lt_one
    (Set.subset_univ _) (Set.subset_univ _) (analyticOnNhd_id.pow (k + 1)).neg hF_an
    (fun s _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ -x ^ (k + 2) * (k + 2 : ℝ)⁻¹) (-s ^ (k + 1)) s :=
        (HasDerivAt.mul_const ((hasDerivAt_pow (k + 2) s).fun_neg) (k + 2 : ℝ)⁻¹).congr_deriv
          (by rw [show k + 2 - 1 = k + 1 by omega]; push_cast; field_simp [hkpos])
      simpa only [← div_eq_mul_inv] using hd)
    contDiffOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ by simp)
    ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩
  refine ⟨σ, hσ, C_LS, hC, θ, hθ, fun v hv h0 h1 hc0 hc1 ↦ ?_⟩
  have hzero : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) x = 0 :=
    fun x hx ↦ (hasDerivWithinAt_const x (Icc 0 1) (0 : ℝ)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have h := hbound v hv h0 h1 (fun x hx ↦ by simpa using hc0 x hx)
    (fun x hx ↦ by simpa [hzero x hx] using hc1 x hx)
  have hEw : ∫ x in (0 : ℝ)..1, ((1 : ℝ) / 2 *
      derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) x ^ 2 - -(0 : ℝ) ^ (k + 2) / (k + 2 : ℝ)) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; simp [hzero x hx]).trans (by simp)
  rw [hEw, sub_zero] at h
  have hL_eq : (fun x ↦ (1 : ℝ) / 2 * derivWithin v (Icc 0 1) x ^ 2 -
      -v x ^ (k + 2) / (k + 2 : ℝ)) =
      fun x ↦ (1 : ℝ) / 2 * derivWithin v (Icc 0 1) x ^ 2 + v x ^ (k + 2) / (k + 2 : ℝ) := by
    ext x; ring
  have hR_eq : (fun x ↦ ((1 : ℝ) * deriv (deriv v) x + -v x ^ (k + 1)) ^ 2) =
      fun x ↦ (deriv (deriv v) x - v x ^ (k + 1)) ^ 2 := by ext x; ring
  rwa [hL_eq, hR_eq] at h

/-- **Linear base witness**: on `[0, 1]` with `d₁ = 1`, `f(u) = -u`, `F(u) = -u² / 2`, and
`w = 0`, `PaperLib.PDE.exists_neumann_lojasiewicz_simon` holds with some `θ ∈ [1/2, 1)`. -/
private theorem exists_neumann_lojasiewicz_simon_linear_witness :
    ∃ σ > (0 : ℝ), ∃ C_LS > (0 : ℝ), ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      ∀ v : ℝ → ℝ,
        ContDiffOn ℝ 2 v (Set.Icc (0 : ℝ) 1) →
        HasDerivWithinAt v 0 (Set.Ici (0 : ℝ)) 0 →
        HasDerivWithinAt v 0 (Set.Iic (1 : ℝ)) 1 →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |v x| < σ) →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin v (Set.Icc (0 : ℝ) 1) x| < σ) →
        |∫ x in (0 : ℝ)..1, ((1 : ℝ) / 2 * derivWithin v (Set.Icc (0 : ℝ) 1) x ^ 2 +
          v x ^ 2 / 2)| ^ θ ≤
          C_LS * Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv v) x - v x) ^ 2) := by
  simpa using neumann_ls_zero_poly_witness 0

/-- **Degenerate cubic witness**: on `[0, 1]` with `d₁ = 1`, `f(u) = -u³`, `F(u) = -u⁴ / 4`, and
the degenerate equilibrium `w = 0`, `PaperLib.PDE.exists_neumann_lojasiewicz_simon` holds. -/
private theorem exists_neumann_lojasiewicz_simon_cubic_witness :
    ∃ σ > (0 : ℝ), ∃ C_LS > (0 : ℝ), ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1,
      ∀ v : ℝ → ℝ,
        ContDiffOn ℝ 2 v (Set.Icc (0 : ℝ) 1) →
        HasDerivWithinAt v 0 (Set.Ici (0 : ℝ)) 0 →
        HasDerivWithinAt v 0 (Set.Iic (1 : ℝ)) 1 →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |v x| < σ) →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin v (Set.Icc (0 : ℝ) 1) x| < σ) →
        |∫ x in (0 : ℝ)..1, ((1 : ℝ) / 2 * derivWithin v (Set.Icc (0 : ℝ) 1) x ^ 2 +
          v x ^ 4 / 4)| ^ θ ≤
          C_LS * Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv v) x - v x ^ 3) ^ 2) := by
  simpa [show (2 + 2 : ℝ) = 4 by norm_num] using neumann_ls_zero_poly_witness 2

/-- **Exponent sharpness witness**: for `f(u) = -u³`, `F(u) = -u⁴ / 4` around `w = 0` on `[0, 1]`,
no exponent `θ < 3 / 4` (in particular `θ = 1 / 2`) satisfies the 1D Neumann Łojasiewicz–Simon
inequality on any neighborhood of `0`, as witnessed by constant perturbations `v(x) = ε`. -/
theorem not_neumann_lojasiewicz_simon_cubic_exponent_lt {θ : ℝ} (hθ : θ < 3 / 4) :
    ¬ ∃ σ > (0 : ℝ), ∃ C_LS > (0 : ℝ),
      ∀ v : ℝ → ℝ,
        ContDiffOn ℝ 2 v (Set.Icc (0 : ℝ) 1) →
        HasDerivWithinAt v 0 (Set.Ici (0 : ℝ)) 0 →
        HasDerivWithinAt v 0 (Set.Iic (1 : ℝ)) 1 →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |v x| < σ) →
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin v (Set.Icc (0 : ℝ) 1) x| < σ) →
        |∫ x in (0 : ℝ)..1, ((1 : ℝ) / 2 * derivWithin v (Set.Icc (0 : ℝ) 1) x ^ 2 +
          v x ^ 4 / 4)| ^ θ ≤
          C_LS * Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv v) x - v x ^ 3) ^ 2) := by
  rintro ⟨σ, hσ, C_LS, hC, hbound⟩
  have hexp : 0 < 3 - 4 * θ := by linarith
  let ε : ℝ := min (σ / 2) (min (1 / 2) (((4 : ℝ) ^ (-θ) / (2 * C_LS)) ^ (1 / (3 - 4 * θ))))
  have hε_pos : 0 < ε := lt_min (half_pos hσ) (lt_min (by norm_num) (by positivity))
  have hderiv_c : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (fun _ : ℝ ↦ ε) (Icc 0 1) x = 0 :=
    fun x hx ↦ (hasDerivWithinAt_const x (Icc 0 1) ε).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  have h := hbound (fun _ ↦ ε) contDiffOn_const (hasDerivWithinAt_const _ _ _)
    (hasDerivWithinAt_const _ _ _)
    (fun _ _ ↦ by rw [abs_of_pos hε_pos]; exact (min_le_left _ _).trans_lt (half_lt_self hσ))
    (fun x hx ↦ by simpa [hderiv_c x hx] using hσ)
  have hlhs : ∫ x in (0 : ℝ)..1, ((1 : ℝ) / 2 * derivWithin (fun _ : ℝ ↦ ε) (Icc 0 1) x ^ 2 +
      ε ^ 4 / 4) = ε ^ 4 / 4 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ ε ^ 4 / 4) fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; simp [hderiv_c x hx]).trans (by simp)
  have hrhs : Real.sqrt (∫ x in (0 : ℝ)..1, (deriv (deriv (fun _ : ℝ ↦ ε)) x - ε ^ 3) ^ 2) =
      ε ^ 3 := by
    rw [show ∫ x in (0 : ℝ)..1, (deriv (deriv (fun _ : ℝ ↦ ε)) x - ε ^ 3) ^ 2 = (ε ^ 3) ^ 2 by
      simp [deriv_const], Real.sqrt_sq (by positivity)]
  rw [hlhs, hrhs, abs_of_pos (by positivity)] at h
  have hpow : (ε ^ 4 / 4) ^ θ = (4 : ℝ) ^ (-θ) * ε ^ (4 * θ) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ε 4,
      ← Real.rpow_mul hε_pos.le, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring_nf
  have hle_ratio : (4 : ℝ) ^ (-θ) ≤ C_LS * ε ^ (3 - 4 * θ) :=
    le_of_mul_le_mul_right
      ((hpow ▸ h).trans_eq (by rw [mul_assoc, ← Real.rpow_add hε_pos, sub_add_cancel]; norm_cast))
      (Real.rpow_pos_of_pos hε_pos _)
  have hε_le : ε ^ (3 - 4 * θ) ≤ (4 : ℝ) ^ (-θ) / (2 * C_LS) :=
    (Real.rpow_le_rpow hε_pos.le ((min_le_right _ _).trans (min_le_right _ _)) hexp.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp.ne', Real.rpow_one])
  have hcontr : (4 : ℝ) ^ (-θ) ≤ (4 : ℝ) ^ (-θ) / 2 :=
    hle_ratio.trans ((mul_le_mul_of_nonneg_left hε_le hC.le).trans_eq (by field_simp [hC.ne']))
  linarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 4 by norm_num) (-θ)]

end PaperLib.PDE

end
