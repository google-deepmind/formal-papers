module

public import PaperLib.Analysis.PDE.KimuraDrift.Trajectory

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniqueness of Measure-Valued Kimura Weak Solutions

Proves almost-everywhere uniqueness on $[0, \infty)$ for measure-valued solutions satisfying
`IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀` via polynomial $C^2([0, 1])$ test-function
approximation, separated-variable eigenmode ODE uniqueness on $(0, \infty)$, and spectral measure
determinacy.

## Main declarations

* `KimuraDrift.ae_eq_kimuraWeakTrajectory_of_isKimuraWeakSolution`: any `f'` satisfying
  `IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f'` agrees with
  `kimuraWeakTrajectory η β f₀` almost everywhere on $[0, \infty)$.

## References

* Chenghua Duan, Chun Liu, Xingye Yue, *The Cumulative Distribution Function Based Method for
  Random Drift Model*, arXiv:2310.17117 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace KimuraDrift

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.PDE
open scoped ENNReal NNReal ContDiff Interval
/-! ### Uniqueness of measure-valued weak solutions via separated-variable eigenmode duality -/

private def unitIntervalCutoff : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private lemma unitIntervalCutoff_eventuallyEq_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (unitIntervalCutoff : ℝ → ℝ) =ᶠ[𝓝 x] 1 := by
  refine unitIntervalCutoff.eventuallyEq_one_of_mem_ball ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  change -(1 : ℝ) < x - 1 / 2 ∧ x - 1 / 2 < 1
  constructor <;> linarith [hx.1, hx.2]

private lemma hasDerivAt_primitive_and_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∀ x : ℝ, HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (g x) x) ∧
    ContDiff ℝ ∞ (fun y ↦ ∫ t in (0 : ℝ)..y, g t) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (hg.continuous.intervalIntegrable 0 x)
      (hg.continuous.stronglyMeasurableAtFilter _ _)
      hg.continuous.continuousAt
  refine ⟨hd, contDiff_infty.2 fun k ↦ ?_⟩
  have hsucc : ContDiff ℝ ((k : ℕ) + 1 : ℕ) (fun y ↦ ∫ t in (0 : ℝ)..y, g t) := by
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [show deriv (fun y ↦ ∫ t in (0 : ℝ)..y, g t) = g from funext fun x ↦ (hd x).deriv]
    exact hg.of_le (by simp)
  exact hsucc.of_le (by norm_cast; exact Nat.le_succ k)

private lemma weak_eq_separated_eigenmode (η β : ℝ) {f₀ : Measure ℝ} {g : ℝ → Measure ℝ}
    (hg : IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ g)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) 1)) {lam : ℝ}
    (heig : ∀ x ∈ Icc (0 : ℝ) 1, kimuraBackwardOpWithin η β ψ x = -lam * ψ x)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hγc : HasCompactSupport γ) :
    -∫ t in Ici (0 : ℝ), deriv γ t * (∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t)) =
      (∫ t in Ici (0 : ℝ), γ t * (-lam * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t))) +
        γ 0 * ∫ x in Icc (0 : ℝ) 1, ψ x ∂f₀ := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let ψ₁ := derivWithin ψ (Icc (0 : ℝ) 1)
  let ψ₂ := derivWithin ψ₁ (Icc (0 : ℝ) 1)
  have hψ₁_cd : ContDiffOn ℝ ∞ ψ₁ (Icc (0 : ℝ) 1) := hψ.derivWithin huniq (m := ∞) (by simp)
  have hψ₂_cont : ContinuousOn ψ₂ (Icc (0 : ℝ) 1) :=
    (hψ₁_cd.derivWithin huniq (m := 1) (by simp)).continuousOn
  have hex_poly : ∀ n : ℕ, ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ HasCompactSupport Q ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |Q x - ψ x| ≤ ((n : ℝ) + 1)⁻¹ ∧
        |kimuraBackwardOp (kimuraSelectionDrift η β) Q x - kimuraBackwardOpWithin η β ψ x| ≤
          (1 + (|η| + |β|)) * ((n : ℝ) + 1)⁻¹ := by
    intro n
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 ψ₂ hψ₂_cont ε hε
    have hP_cd : ContDiff ℝ ∞ (fun x : ℝ ↦ P.eval x) := by
      clear hP
      induction P using Polynomial.induction_on' with
      | add p q hp hq => simpa using hp.add hq
      | monomial m a => simpa using contDiff_const.mul (contDiff_id.pow m)
    obtain ⟨hdP₁, hP₁_cd⟩ := hasDerivAt_primitive_and_contDiff hP_cd
    let q₁ : ℝ → ℝ := fun x ↦ ψ₁ 0 + ∫ u in (0 : ℝ)..x, P.eval u
    have hq₁_cd : ContDiff ℝ ∞ q₁ := contDiff_const.add hP₁_cd
    have hdq₁ : ∀ x : ℝ, HasDerivAt q₁ (P.eval x) x := fun x ↦
      ((hasDerivAt_const x (ψ₁ 0)).fun_add (hdP₁ x)).congr_deriv (zero_add _)
    obtain ⟨hdQ₀, hQ₀_cd⟩ := hasDerivAt_primitive_and_contDiff hq₁_cd
    let q₀ : ℝ → ℝ := fun x ↦ ψ 0 + ∫ u in (0 : ℝ)..x, q₁ u
    have hq₀_cd : ContDiff ℝ ∞ q₀ := contDiff_const.add hQ₀_cd
    have hdq₀ : ∀ x : ℝ, HasDerivAt q₀ (q₁ x) x := fun x ↦
      ((hasDerivAt_const x (ψ 0)).fun_add (hdQ₀ x)).congr_deriv (zero_add _)
    let Q : ℝ → ℝ := fun x ↦ unitIntervalCutoff x * q₀ x
    refine ⟨Q, unitIntervalCutoff.contDiff.mul hq₀_cd,
      unitIntervalCutoff.hasCompactSupport.mul_right, fun x hx ↦ ?_⟩
    have hq₁_err : ∀ y ∈ Icc (0 : ℝ) 1, |q₁ y - ψ₁ y| ≤ ε := fun y hy ↦ by
      have hftc_ψ₁ : ∫ u in (0 : ℝ)..y, ψ₂ u = ψ₁ y - ψ₁ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
          (hψ₁_cd.continuousOn.mono (Icc_subset_Icc_right hy.2))
          (fun u hu ↦ by
            have hd := ((hψ₁_cd.differentiableOn (by decide) u
              ⟨hu.1.le, hu.2.le.trans hy.2⟩).differentiableAt
              (Icc_mem_nhds hu.1 (hu.2.trans_le hy.2))).hasDerivAt
            rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le hy.2))] at hd)
          ((hψ₂_cont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
      have hdiff : q₁ y - ψ₁ y = ∫ u in (0 : ℝ)..y, (P.eval u - ψ₂ u) := by
        dsimp only [q₁]
        have hsub_i := intervalIntegral.integral_sub
          (hP_cd.continuous.intervalIntegrable (μ := volume) 0 y)
          ((hψ₂_cont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc
            (μ := volume) hy.1)
        linarith [hftc_ψ₁, hsub_i]
      rw [hdiff]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := y)
        (f := fun u ↦ P.eval u - ψ₂ u) (C := ε) fun u hu ↦ by
          rw [uIoc_of_le hy.1] at hu
          rw [Real.norm_eq_abs]; exact (hP u ⟨hu.1.le, hu.2.trans hy.2⟩).le
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy.1] at hnorm
      calc _ ≤ ε * y := hnorm
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hy.2 hε.le
        _ = ε := mul_one _
    have hq₀_err : |q₀ x - ψ x| ≤ ε := by
      have hftc_ψ : ∫ u in (0 : ℝ)..x, ψ₁ u = ψ x - ψ 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          (hψ.continuousOn.mono (Icc_subset_Icc_right hx.2))
          (fun u hu ↦ by
            have hd := ((hψ.differentiableOn (by decide) u
              ⟨hu.1.le, hu.2.le.trans hx.2⟩).differentiableAt
              (Icc_mem_nhds hu.1 (hu.2.trans_le hx.2))).hasDerivAt
            rwa [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 (hu.2.trans_le hx.2))] at hd)
          ((hψ₁_cd.continuousOn.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
      have hdiff : q₀ x - ψ x = ∫ u in (0 : ℝ)..x, (q₁ u - ψ₁ u) := by
        dsimp only [q₀]
        have hsub_i := intervalIntegral.integral_sub
          (hq₁_cd.continuous.intervalIntegrable (μ := volume) 0 x)
          ((hψ₁_cd.continuousOn.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
            (μ := volume) hx.1)
        linarith [hftc_ψ, hsub_i]
      rw [hdiff]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
        (f := fun u ↦ q₁ u - ψ₁ u) (C := ε) fun u hu ↦ by
          rw [uIoc_of_le hx.1] at hu
          rw [Real.norm_eq_abs]; exact hq₁_err u ⟨hu.1.le, hu.2.trans hx.2⟩
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx.1] at hnorm
      calc _ ≤ ε * x := hnorm
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hx.2 hε.le
        _ = ε := mul_one _
    have hQ_nhds : Q =ᶠ[𝓝 x] q₀ := by
      filter_upwards [unitIntervalCutoff_eventuallyEq_one hx] with y hy
      have hy1 : unitIntervalCutoff y = 1 := hy
      simp [Q, hy1]
    have hQx : Q x = q₀ x := hQ_nhds.eq_of_nhds
    have hd1Q : deriv Q x = q₁ x := by rw [hQ_nhds.deriv_eq, (hdq₀ x).deriv]
    have hd2Q : deriv (deriv Q) x = P.eval x := by
      have hev1 : deriv Q =ᶠ[𝓝 x] q₁ :=
        (hQ_nhds.eventuallyEq_nhds.mono fun y hy ↦ hy.deriv_eq.trans (hdq₀ y).deriv)
      rw [hev1.deriv_eq, (hdq₁ x).deriv]
    refine ⟨by rwa [hQx], ?_⟩
    rw [kimuraBackwardOp_apply, kimuraBackwardOpWithin_def, hd1Q, hd2Q]
    have ha_le : |kimuraDiffCoeff x| ≤ 1 := by
      rw [kimuraDiffCoeff_apply, abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2))]
      nlinarith [hx.1, hx.2]
    have hM_le : |kimuraSelectionDrift η β x| ≤ |η| + |β| := by
      rw [kimuraSelectionDrift_eq_mul, abs_mul]
      calc |kimuraDiffCoeff x| * |η * x + β|
          ≤ 1 * (|η * x| + |β|) := mul_le_mul ha_le (abs_add_le _ _) (abs_nonneg _) zero_le_one
        _ ≤ |η| + |β| := by
            rw [one_mul, abs_mul, abs_of_nonneg hx.1]
            linarith [mul_le_of_le_one_right (abs_nonneg η) hx.2]
    have hsub_eq : (kimuraDiffCoeff x * P.eval x + kimuraSelectionDrift η β x * q₁ x) -
        (kimuraDiffCoeff x * ψ₂ x + kimuraSelectionDrift η β x * ψ₁ x) =
        kimuraDiffCoeff x * (P.eval x - ψ₂ x) +
          kimuraSelectionDrift η β x * (q₁ x - ψ₁ x) := by ring
    rw [hsub_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ha_le (hP x hx).le (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul hM_le (hq₁_err x hx) (abs_nonneg _) (by positivity)
    linarith
  choose Q hQ_cd hQ_supp hQ_err using hex_poly
  have hf₀_fin := hg.isFiniteMeasure_init
  have hweak_n : ∀ n : ℕ,
      -∫ t in Ici (0 : ℝ), deriv γ t * (∫ x in Icc (0 : ℝ) 1, Q n x ∂(g t)) =
        (∫ t in Ici (0 : ℝ),
          γ t * (∫ x in Icc (0 : ℝ) 1,
            kimuraBackwardOp (kimuraSelectionDrift η β) (Q n) x ∂(g t))) +
          γ 0 * ∫ x in Icc (0 : ℝ) 1, Q n x ∂f₀ := by
    intro n
    let φn : ℝ × ℝ → ℝ := fun p ↦ γ p.1 * Q n p.2
    have hφn_cd : ContDiff ℝ ∞ φn := (hγ.comp contDiff_fst).mul ((hQ_cd n).comp contDiff_snd)
    have hφn_supp : HasCompactSupport φn := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hγc.isCompact.prod (hQ_supp n).isCompact) fun p hp ↦ ?_
      rw [Function.mem_support] at hp
      exact ⟨subset_tsupport γ fun h0 ↦ hp (by simp [φn, h0]),
        subset_tsupport (Q n) fun h0 ↦ hp (by simp [φn, h0])⟩
    have hw := hg.weak_eq hφn_cd hφn_supp
    have hdt : ∫ t in Ici (0 : ℝ), ∫ x, deriv (fun s ↦ φn (s, x)) t ∂(g t) =
        ∫ t in Ici (0 : ℝ), deriv γ t * (∫ x in Icc (0 : ℝ) 1, Q n x ∂(g t)) := by
      refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
      have hd_eq : ∀ x, deriv (fun s ↦ φn (s, x)) t = deriv γ t * Q n x := fun x ↦
        (((hγ.differentiable (by decide) t).hasDerivAt).mul_const (Q n x)).deriv
      simp_rw [hd_eq, integral_const_mul]
      conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero (hg.2.1 t ht).2]
    have hK : ∫ t in Ici (0 : ℝ),
          ∫ x, kimuraBackwardOp (kimuraSelectionDrift η β) (fun y ↦ φn (t, y)) x ∂(g t) =
        ∫ t in Ici (0 : ℝ), γ t * (∫ x in Icc (0 : ℝ) 1,
          kimuraBackwardOp (kimuraSelectionDrift η β) (Q n) x ∂(g t)) := by
      refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
      have hK_eq : ∀ x, kimuraBackwardOp (kimuraSelectionDrift η β) (fun y ↦ φn (t, y)) x =
          γ t * kimuraBackwardOp (kimuraSelectionDrift η β) (Q n) x := fun x ↦ by
        have hd1 : deriv (fun y ↦ γ t * Q n y) = fun y ↦ γ t * deriv (Q n) y :=
          funext fun y ↦ (((hQ_cd n).differentiable (by decide) y).hasDerivAt.const_mul (γ t)).deriv
        have hd2 : deriv (deriv (fun y ↦ γ t * Q n y)) x = γ t * deriv (deriv (Q n)) x := by
          rw [hd1]
          have hQ1 : ContDiff ℝ ∞ (deriv (Q n)) := (hQ_cd n).deriv'
          exact ((hQ1.differentiable (by decide) x).hasDerivAt.const_mul (γ t)).deriv
        dsimp only [φn]
        rw [kimuraBackwardOp_apply, kimuraBackwardOp_apply, hd2, hd1]; ring
      simp_rw [hK_eq, integral_const_mul]
      conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero (hg.2.1 t ht).2]
    have hinit : ∫ x, φn (0, x) ∂f₀ = γ 0 * ∫ x in Icc (0 : ℝ) 1, Q n x ∂f₀ := by
      dsimp only [φn]; rw [integral_const_mul]
      conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero hg.1.2]
    rw [hdt, hK, hinit] at hw
    exact hw
  obtain ⟨Bg, hBg⟩ := hg.exists_bound
  set Bm := max Bg 0 + 1
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
    hψ.continuousOn.norm
  set Mψ := ‖ψ xm‖ + (1 + (|η| + |β|)) + 1
  have hγ_int : Integrable γ (volume.restrict (Ici 0)) :=
    (hγ.continuous.integrable_of_hasCompactSupport hγc).integrableOn
  have hdγ_int : Integrable (deriv γ) (volume.restrict (Ici 0)) :=
    ((hγ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hγc.deriv).integrableOn
  have htend_inv : ∀ c : ℝ, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * c) atTop (𝓝 0) := fun c ↦ by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul_const c
  have htend_init : Tendsto (fun n ↦ γ 0 * ∫ x in Icc (0 : ℝ) 1, Q n x ∂f₀) atTop
      (𝓝 (γ 0 * ∫ x in Icc (0 : ℝ) 1, ψ x ∂f₀)) := by
    refine Tendsto.const_mul _ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (htend_inv (f₀ (Icc (0 : ℝ) 1)).toReal)
    rw [← integral_sub ((hQ_cd n).continuous.continuousOn.integrableOn_Icc (μ := f₀))
      (hψ.continuousOn.integrableOn_Icc (μ := f₀))]
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := f₀) (s := Icc (0 : ℝ) 1)
      (f := fun x ↦ Q n x - ψ x) (C := ((n : ℝ) + 1)⁻¹) (hs := measure_lt_top f₀ _)
      fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hQ_err n x hx).1
    rwa [measureReal_def] at h1
  have htend_L : Tendsto
      (fun n ↦ -∫ t in Ici (0 : ℝ), deriv γ t * (∫ x in Icc (0 : ℝ) 1, Q n x ∂(g t))) atTop
      (𝓝 (-∫ t in Ici (0 : ℝ), deriv γ t * (∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t)))) := by
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (bound := fun t ↦ |deriv γ t| * (Bm * Mψ))
      (fun n ↦ hdγ_int.aestronglyMeasurable.mul
        ((hg.aestronglyMeasurable_integral (hQ_cd n).continuous).congr
          ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
            dsimp only
            conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero (hg.2.1 t ht).2])))
      (hdγ_int.norm.mul_const (Bm * Mψ) |>.congr (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs]))
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici, hBg] with t ht hbt
      have hfin_t := (hg.2.1 t ht).1
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := g t) (s := Icc (0 : ℝ) 1)
        (f := Q n) (C := Mψ) (hs := measure_lt_top _ _) fun x hx ↦ by
          rw [Real.norm_eq_abs]
          have htri := abs_add_le (Q n x - ψ x) (ψ x); rw [sub_add_cancel] at htri
          have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have hle2 : |ψ x| ≤ ‖ψ xm‖ := by simpa [Real.norm_eq_abs] using hxm hx
          have herr := (hQ_err n x hx).1
          dsimp only [Mψ]; linarith [abs_nonneg η, abs_nonneg β]
      rw [Real.norm_eq_abs, measureReal_def] at h1
      have hm_le : (g t (Icc (0 : ℝ) 1)).toReal ≤ Bm := by
        have hle := ENNReal.toReal_mono (measure_ne_top (g t) _)
          (measure_mono (subset_univ (Icc (0 : ℝ) 1)))
        dsimp [Bm]; linarith [le_max_left Bg 0]
      exact h1.trans (by nlinarith [ (show 0 ≤ Mψ by positivity) ])
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      refine Tendsto.const_mul _ ?_
      have hfin_t := (hg.2.1 t ht).1
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (htend_inv (g t (Icc (0 : ℝ) 1)).toReal)
      rw [← integral_sub ((hQ_cd n).continuous.continuousOn.integrableOn_Icc (μ := g t))
        (hψ.continuousOn.integrableOn_Icc (μ := g t))]
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := g t) (s := Icc (0 : ℝ) 1)
        (f := fun x ↦ Q n x - ψ x) (C := ((n : ℝ) + 1)⁻¹) (hs := measure_lt_top _ _)
        fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hQ_err n x hx).1
      rwa [measureReal_def] at h1
  have hK_cd : ∀ n : ℕ, Continuous (kimuraBackwardOp (kimuraSelectionDrift η β) (Q n)) :=
    fun n ↦ by
      have hQ1 : ContDiff ℝ ∞ (deriv (Q n)) := (hQ_cd n).deriv'
      have hQ2 : ContDiff ℝ ∞ (deriv (deriv (Q n))) := hQ1.deriv'
      have hcd : ContDiff ℝ ∞ (kimuraBackwardOp (kimuraSelectionDrift η β) (Q n)) := by
        rw [kimuraBackwardOp_def]
        exact (contDiff_kimuraDiffCoeff.mul hQ2).add
          ((contDiff_kimuraSelectionDrift η β).mul hQ1)
      exact hcd.continuous
  have htend_R : Tendsto
      (fun n ↦ ∫ t in Ici (0 : ℝ),
        γ t * (∫ x in Icc (0 : ℝ) 1,
          kimuraBackwardOp (kimuraSelectionDrift η β) (Q n) x ∂(g t))) atTop
      (𝓝 (∫ t in Ici (0 : ℝ), γ t * (-lam * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t)))) := by
    set MK := |lam| * ‖ψ xm‖ + (1 + (|η| + |β|)) + 1
    refine tendsto_integral_of_dominated_convergence
      (bound := fun t ↦ |γ t| * (Bm * MK))
      (fun n ↦ hγ_int.aestronglyMeasurable.mul <|
        (hg.aestronglyMeasurable_integral (hK_cd n)).congr
          ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
            dsimp only
            conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero (hg.2.1 t ht).2]))
      (hγ_int.norm.mul_const (Bm * MK) |>.congr (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs]))
      (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici, hBg] with t ht hbt
      have hfin_t := (hg.2.1 t ht).1
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := g t) (s := Icc (0 : ℝ) 1)
        (f := kimuraBackwardOp (kimuraSelectionDrift η β) (Q n)) (C := MK)
        (hs := measure_lt_top _ _) fun x hx ↦ by
          rw [Real.norm_eq_abs]
          have htri := abs_add_le
            (kimuraBackwardOp (kimuraSelectionDrift η β) (Q n) x -
              kimuraBackwardOpWithin η β ψ x)
            (kimuraBackwardOpWithin η β ψ x)
          rw [sub_add_cancel] at htri
          have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have herr := (hQ_err n x hx).2
          have heig_b : |kimuraBackwardOpWithin η β ψ x| ≤ |lam| * ‖ψ xm‖ := by
            rw [heig x hx, abs_mul, abs_neg]
            exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hxm hx)
              (abs_nonneg _)
          have herr1 : (1 + (|η| + |β|)) * ((n : ℝ) + 1)⁻¹ ≤ 1 + (|η| + |β|) :=
            mul_le_of_le_one_right (by positivity) hle1
          dsimp only [MK]; linarith
      rw [Real.norm_eq_abs, measureReal_def] at h1
      have hm_le : (g t (Icc (0 : ℝ) 1)).toReal ≤ Bm := by
        have hle := ENNReal.toReal_mono (measure_ne_top (g t) _)
          (measure_mono (subset_univ (Icc (0 : ℝ) 1)))
        dsimp [Bm]; linarith [le_max_left Bg 0]
      exact h1.trans (by nlinarith [ (show 0 ≤ MK by positivity) ])
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      refine Tendsto.const_mul _ ?_
      have hfin_t := (hg.2.1 t ht).1
      have heig_int : -lam * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t) =
          ∫ x in Icc (0 : ℝ) 1, kimuraBackwardOpWithin η β ψ x ∂(g t) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦ (heig x hx).symm
      rw [heig_int, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦
          (1 + (|η| + |β|)) * ((n : ℝ) + 1)⁻¹ * (g t (Icc (0 : ℝ) 1)).toReal)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((htend_inv ((1 + (|η| + |β|)) * (g t (Icc (0 : ℝ) 1)).toReal)).congr
          fun _ ↦ by ring)
      have hKψ_cont : ContinuousOn (kimuraBackwardOpWithin η β ψ) (Icc (0 : ℝ) 1) :=
        ((continuousOn_const (c := -lam)).mul hψ.continuousOn).congr fun x hx ↦ heig x hx
      rw [← integral_sub ((hK_cd n).continuousOn.integrableOn_Icc (μ := g t))
        (hKψ_cont.integrableOn_Icc (μ := g t))]
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := g t) (s := Icc (0 : ℝ) 1)
        (f := fun x ↦ kimuraBackwardOp (kimuraSelectionDrift η β) (Q n) x -
          kimuraBackwardOpWithin η β ψ x)
        (C := (1 + (|η| + |β|)) * ((n : ℝ) + 1)⁻¹) (hs := measure_lt_top _ _)
        fun x hx ↦ by rw [Real.norm_eq_abs]; exact (hQ_err n x hx).2
      rwa [measureReal_def] at h1
  exact tendsto_nhds_unique htend_L ((htend_R.add htend_init).congr fun n ↦ (hweak_n n).symm)

private lemma ae_eigenmode_integral_eq (η β : ℝ) {f₀ : Measure ℝ} {f₁ f₂ : ℝ → Measure ℝ}
    (hf₁ : IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f₁)
    (hf₂ : IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f₂)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Icc (0 : ℝ) 1)) {lam : ℝ}
    (heig : ∀ x ∈ Icc (0 : ℝ) 1, kimuraBackwardOpWithin η β ψ x = -lam * ψ x) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₁ t) = ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₂ t) := by
  let d : ℝ → ℝ := fun t ↦
    (∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₁ t)) - ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₂ t)
  let ψ_ext : ℝ → ℝ := fun x ↦ ψ (projIcc (0 : ℝ) 1 zero_le_one x)
  have hψ_ext_cont : Continuous ψ_ext :=
    hψ.continuousOn.comp_continuous
      (continuous_subtypeVal.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
      fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one x).property
  have hd_meas : AEStronglyMeasurable d (volume.restrict (Ici 0)) := by
    have hm1 : AEStronglyMeasurable (fun t ↦ ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₁ t))
        (volume.restrict (Ici 0)) :=
      (hf₁.aestronglyMeasurable_integral hψ_ext_cont).congr
        ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
          dsimp only
          conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero (hf₁.2.1 t ht).2]
          exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦
            congrArg ψ (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)))
    have hm2 : AEStronglyMeasurable (fun t ↦ ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₂ t))
        (volume.restrict (Ici 0)) :=
      (hf₂.aestronglyMeasurable_integral hψ_ext_cont).congr
        ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
          dsimp only
          conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero (hf₂.2.1 t ht).2]
          exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦
            congrArg ψ (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)))
    exact hm1.sub hm2
  obtain ⟨B₁, hB₁⟩ := hf₁.exists_bound
  obtain ⟨B₂, hB₂⟩ := hf₂.exists_bound
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩
    hψ.continuousOn.norm
  set Bd := (max B₁ 0 + max B₂ 0 + 1) * (‖ψ xm‖ + 1)
  have hd_bdd : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |d t| ≤ Bd := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, hB₁, hB₂] with t ht hb1 hb2
    have hfin1 := (hf₁.2.1 t ht).1
    have hfin2 := (hf₂.2.1 t ht).1
    have hi1 := norm_setIntegral_le_of_norm_le_const (μ := f₁ t) (s := Icc (0 : ℝ) 1)
      (f := ψ) (C := ‖ψ xm‖) (hs := measure_lt_top _ _) fun x hx ↦ hxm hx
    have hi2 := norm_setIntegral_le_of_norm_le_const (μ := f₂ t) (s := Icc (0 : ℝ) 1)
      (f := ψ) (C := ‖ψ xm‖) (hs := measure_lt_top _ _) fun x hx ↦ hxm hx
    rw [Real.norm_eq_abs, measureReal_def] at hi1 hi2
    have hm1 : (f₁ t (Icc (0 : ℝ) 1)).toReal ≤ max B₁ 0 :=
      (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (subset_univ (Icc (0 : ℝ) 1)))).trans (hb1.trans (le_max_left _ _))
    have hm2 : (f₂ t (Icc (0 : ℝ) 1)).toReal ≤ max B₂ 0 :=
      (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (subset_univ (Icc (0 : ℝ) 1)))).trans (hb2.trans (le_max_left _ _))
    have htri := abs_sub (∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₁ t))
      (∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₂ t))
    dsimp only [d, Bd]
    nlinarith [norm_nonneg (ψ xm), le_max_right B₁ 0, le_max_right B₂ 0]
  have hode_γ : ∀ γ : ℝ → ℝ, ContDiff ℝ ∞ γ → HasCompactSupport γ →
      ∫ t in Ici (0 : ℝ), (deriv γ t - lam * γ t) * d t = 0 := by
    intro γ hγ hγc
    have hw1 := weak_eq_separated_eigenmode η β hf₁ hψ heig hγ hγc
    have hw2 := weak_eq_separated_eigenmode η β hf₂ hψ heig hγ hγc
    have hint_γ : Integrable γ (volume.restrict (Ici 0)) :=
      (hγ.continuous.integrable_of_hasCompactSupport hγc).integrableOn
    have hint_dγ : Integrable (deriv γ) (volume.restrict (Ici 0)) :=
      ((hγ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hγc.deriv).integrableOn
    have hint_f : ∀ {g : ℝ → Measure ℝ}, IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ g →
        ∀ {φt : ℝ → ℝ}, Integrable φt (volume.restrict (Ici 0)) →
          Integrable (fun t ↦ φt t * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t))
            (volume.restrict (Ici 0)) := by
      intro g hg_sol φt hφt
      obtain ⟨Bg, hBg⟩ := hg_sol.exists_bound
      have hm : AEStronglyMeasurable (fun t ↦ ∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t))
          (volume.restrict (Ici 0)) :=
        (hg_sol.aestronglyMeasurable_integral hψ_ext_cont).congr
          ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ by
            dsimp only
            conv_lhs => rw [← restrict_Icc_eq_self_of_compl_zero (hg_sol.2.1 t ht).2]
            exact setIntegral_congr_fun measurableSet_Icc fun x hx ↦
              congrArg ψ (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)))
      refine (hφt.norm.mul_const ((max Bg 0 + 1) * (‖ψ xm‖ + 1))).mono'
        (hφt.aestronglyMeasurable.mul hm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici, hBg] with t ht hbt
      have hfin_t := (hg_sol.2.1 t ht).1
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hi := norm_setIntegral_le_of_norm_le_const (μ := g t) (s := Icc (0 : ℝ) 1)
        (f := ψ) (C := ‖ψ xm‖) (hs := measure_lt_top _ _) fun x hx ↦ hxm hx
      rw [Real.norm_eq_abs, measureReal_def] at hi
      have hle := (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (subset_univ (Icc (0 : ℝ) 1)))).trans (hbt.trans (le_max_left Bg 0))
      nlinarith [norm_nonneg (ψ xm), le_max_right Bg 0]
    have hL_sub := integral_sub (hint_f hf₁ hint_dγ) (hint_f hf₂ hint_dγ)
    have hR_sub := integral_sub (hint_f hf₁ (hint_γ.const_mul (-lam)))
      (hint_f hf₂ (hint_γ.const_mul (-lam)))
    have hcongr : ∫ t in Ici (0 : ℝ), (deriv γ t - lam * γ t) * d t =
        ((∫ t in Ici (0 : ℝ), deriv γ t * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₁ t)) -
          ∫ t in Ici (0 : ℝ), deriv γ t * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₂ t)) +
        ((∫ t in Ici (0 : ℝ), (-lam * γ t) * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₁ t)) -
          ∫ t in Ici (0 : ℝ), (-lam * γ t) * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(f₂ t)) := by
      have hadd := integral_add ((hint_f hf₁ hint_dγ).sub (hint_f hf₂ hint_dγ))
        ((hint_f hf₁ (hint_γ.const_mul (-lam))).sub (hint_f hf₂ (hint_γ.const_mul (-lam))))
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hL_sub hR_sub
      rw [← hL_sub, ← hR_sub, ← hadd]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [d]; ring)
    have hmul_eq : ∀ g : ℝ → Measure ℝ,
        (∫ t in Ici (0 : ℝ), γ t * (-lam * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t))) =
          ∫ t in Ici (0 : ℝ), (-lam * γ t) * ∫ x in Icc (0 : ℝ) 1, ψ x ∂(g t) :=
      fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hmul_eq] at hw1 hw2
    linarith [hcongr, hw1, hw2]
  let w : ℝ → ℝ := fun t ↦ if 0 ≤ t then Real.exp (lam * t) * d t else 0
  have hw_loc : LocallyIntegrableOn w (Ioi (0 : ℝ)) volume := by
    intro t ht
    refine ⟨Metric.closedBall t 1, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds t zero_lt_one),
      ?_⟩
    have hexp_c : ContinuousOn (fun s ↦ Real.exp (lam * s) * Bd) (Metric.closedBall t 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        continuousOn_const
    have hw_m : AEStronglyMeasurable w (volume.restrict (Metric.closedBall t 1)) := by
      have h1 : AEStronglyMeasurable (fun s ↦ Real.exp (lam * s) * d s)
          (volume.restrict (Ici (0 : ℝ))) :=
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).aestronglyMeasurable).mul hd_meas
      have hind := (aestronglyMeasurable_indicator_iff measurableSet_Ici).2 h1
      have heq : (Ici (0 : ℝ)).indicator (fun s ↦ Real.exp (lam * s) * d s) = w :=
        funext fun s ↦ by by_cases hs : 0 ≤ s <;> simp [w, hs]
      rw [← heq]; exact hind.mono_measure Measure.restrict_le_self
    refine (hexp_c.integrableOn_compact (isCompact_closedBall t 1)).mono' hw_m ?_
    have hae_bd : ∀ᵐ s ∂volume, s ∈ Ici (0 : ℝ) → |d s| ≤ Bd :=
      (ae_restrict_iff' measurableSet_Ici).1 hd_bdd
    filter_upwards [ae_restrict_of_ae hae_bd] with s hs
    by_cases hs0 : 0 ≤ s
    · simp only [w, hs0, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hs hs0) (Real.exp_pos _).le
    · simp only [w, hs0, ↓reduceIte, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (by dsimp [Bd]; positivity)
  have hw_ae : ∀ᵐ t ∂volume, t ∈ Ioi (0 : ℝ) → w t = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_loc fun βt hβt hβtc hβts ↦ ?_
    obtain ⟨R₀, hR₀⟩ := hβtc.isCompact.isBounded.subset_ball (0 : ℝ)
    set R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hβ_zero : ∀ s ≥ R, βt s = 0 := fun s hs ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
      have hb := hR₀ hm; rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
      have h1 : R₀ ≤ R := le_max_left _ _
      linarith [le_abs_self s]
    obtain ⟨hdF, hF_cd⟩ := hasDerivAt_primitive_and_contDiff hβt
    let ζ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
    let α : ℝ → ℝ := fun s ↦ ζ s * ((∫ u in (0 : ℝ)..s, βt u) - ∫ u in (0 : ℝ)..R, βt u)
    let γ : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * α s
    have hα_cd : ContDiff ℝ ∞ α := ζ.contDiff.mul (hF_cd.sub contDiff_const)
    have hγ_cd : ContDiff ℝ ∞ γ :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hα_cd
    have hγ_supp : HasCompactSupport γ :=
      (ζ.hasCompactSupport.mul_right).mul_left
    have hdα : ∀ s ≥ 0, HasDerivAt α (βt s) s := fun s hs0 ↦ by
      by_cases hlt : s < R + 1
      · have hζ1 : (ζ : ℝ → ℝ) =ᶠ[𝓝 s] 1 := by
          refine ζ.eventuallyEq_one_of_mem_ball ?_
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
          exact hlt
        exact (((hdF s).sub_const (∫ u in (0 : ℝ)..R, βt u)).congr_of_eventuallyEq
          (hζ1.mono fun u hu ↦ by have hu1 : ζ u = 1 := hu; simp [α, hu1]))
      · have hsR : R < s := by linarith
        have hα0 : α =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hsR] with u hu
          have hsub : (∫ v in (0 : ℝ)..u, βt v) - ∫ v in (0 : ℝ)..R, βt v =
              ∫ v in R..u, βt v := by
            linarith [intervalIntegral.integral_add_adjacent_intervals
              (hβt.continuous.intervalIntegrable (μ := volume) 0 R)
              (hβt.continuous.intervalIntegrable (μ := volume) R u)]
          have hzero : ∫ v in R..u, βt v = 0 := by
            rw [intervalIntegral.integral_of_le hu.le]
            exact setIntegral_eq_zero_of_forall_eq_zero fun v hv ↦
              hβ_zero v (hR_pos.le.trans_lt hv.1 |>.le |> fun _ ↦ hv.1.le)
          dsimp only [α]; rw [hsub, hzero, mul_zero]
        rw [hβ_zero s hsR.le]
        exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hα0
    have hdγ : ∀ s ≥ 0, deriv γ s - lam * γ s = Real.exp (lam * s) * βt s := fun s hs0 ↦ by
      have hexp_d : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * s) * lam) s :=
        ((hasDerivAt_id s).const_mul lam |>.congr_deriv (mul_one lam)).exp
      have hd := (hexp_d.fun_mul (hdα s hs0)).deriv
      dsimp only [γ] at hd ⊢
      rw [hd]; ring
    have h0 := hode_γ γ hγ_cd hγ_supp
    have hcongr : ∫ t, βt t • w t = ∫ t in Ici (0 : ℝ), (deriv γ t - lam * γ t) * d t := by
      rw [← integral_indicator measurableSet_Ici]
      congr 1; ext t
      by_cases ht0 : 0 ≤ t
      · simp only [mem_Ici, ht0, indicator_of_mem, w, ↓reduceIte, smul_eq_mul, hdγ t ht0]; ring
      · have hβ0 : βt t = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ ht0 (hβts hm).le
        simp [mem_Ici, ht0, indicator_of_notMem, hβ0]
    rw [hcongr, h0]
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hw_ae] with t ht ht_pos
  have hwt := ht ht_pos
  simp only [w, ht_pos.le, ↓reduceIte] at hwt
  have hdt : d t = 0 := (mul_eq_zero.1 hwt).resolve_left (Real.exp_pos _).ne'
  dsimp only [d] at hdt; linarith

/-- Almost-everywhere uniqueness on $[0, \infty)$: any `f'` satisfying
`IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f'` agrees with
`kimuraWeakTrajectory η β f₀` a.e. on $[0, \infty)$. -/
theorem ae_eq_kimuraWeakTrajectory_of_isKimuraWeakSolution (η β : ℝ) {f₀ : Measure ℝ}
    [IsFiniteMeasure f₀] (hf₀_supp : f₀ (Icc (0 : ℝ) 1)ᶜ = 0)
    {f' : ℝ → Measure ℝ} (hf' : IsKimuraWeakSolution (kimuraSelectionDrift η β) f₀ f') :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), f' t = kimuraWeakTrajectory η β f₀ t := by
  have hf := isKimuraWeakSolution_kimuraWeakTrajectory η β hf₀_supp
  have hae_1 := ae_eigenmode_integral_eq η β hf' hf (contDiffOn_const (c := (1 : ℝ)))
    (lam := 0) (fun x _ ↦ by simp [kimuraBackwardOpWithin_const])
  have hae_θ := ae_eigenmode_integral_eq η β hf' hf
    (contDiff_kimuraFixationProb η β).contDiffOn (lam := 0)
    (fun x hx ↦ by simp [kimuraBackwardOpWithin_kimuraFixationProb η β hx])
  have hae_η : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ j : ℕ,
      ∫ x in Icc (0 : ℝ) 1, eigenEta η β j x ∂(f' t) =
        ∫ x in Icc (0 : ℝ) 1, eigenEta η β j x ∂(kimuraWeakTrajectory η β f₀ t) :=
    ae_all_iff.2 fun j ↦ ae_eigenmode_integral_eq η β hf' hf (contDiffOn_eigenEta η β j)
      (fun _ hx ↦ kimuraBackwardOpWithin_eigenEta η β j hx)
  filter_upwards [ae_restrict_mem measurableSet_Ici, hae_1, hae_θ, hae_η] with t ht h1 hθ hη
  set μ₁ := f' t
  set μ₂ := kimuraWeakTrajectory η β f₀ t
  have hfin1 : IsFiniteMeasure μ₁ := (hf'.2.1 t ht).1
  have hsupp1 : μ₁ (Icc (0 : ℝ) 1)ᶜ = 0 := (hf'.2.1 t ht).2
  have hfin2 : IsFiniteMeasure μ₂ := isFiniteMeasure_kimuraWeakTrajectory η β f₀ ht
  have hsupp2 : μ₂ (Icc (0 : ℝ) 1)ᶜ = 0 := kimuraWeakTrajectory_compl_Icc η β hf₀_supp ht
  have hsc_eq : ∀ {h : ℝ → ℝ}, IsSmoothCompactIoo h →
      ∫ x in Icc (0 : ℝ) 1, h x ∂μ₁ = ∫ x in Icc (0 : ℝ) 1, h x ∂μ₂ := by
    intro h hh
    obtain ⟨Cη, _, hη_b⟩ := exists_iteratedDerivWithin_eigenEta_bound η β 0
    have htsum_int : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        ∫ x in Icc (0 : ℝ) 1, h x ∂μ =
          ∑' j, kimuraBackwardCoeff η β h j * ∫ x in Icc (0 : ℝ) 1, eigenEta η β j x ∂μ := by
      intro μ _
      have hcongr : ∫ x in Icc (0 : ℝ) 1, h x ∂μ =
          ∫ x in Icc (0 : ℝ) 1,
            (∑' j, kimuraBackwardCoeff η β h j * eigenEta η β j x) ∂μ :=
        setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
          have h0 := kimuraBackwardSemigroup_zero_of_compact η β hh hx
          simpa [kimuraBackwardSemigroup_def] using h0.symm
      rw [hcongr, integral_tsum]
      · congr 1; ext j; exact integral_const_mul _ _
      · exact fun j ↦ ((contDiffOn_eigenEta η β j).continuousOn.aestronglyMeasurable
          measurableSet_Icc).const_mul _
      · have hsum_maj := (summable_abs_kimuraBackwardCoeff_mul_pow η β hh 2).mul_left
          (Cη * (μ (Icc (0 : ℝ) 1)).toReal)
        let B0 : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal
          (Cη * (|kimuraBackwardCoeff η β h j| * (1 + kimuraEigenval η β j) ^ 2))
        let B : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal
          (Cη * (μ (Icc (0 : ℝ) 1)).toReal *
            (|kimuraBackwardCoeff η β h j| * (1 + kimuraEigenval η β j) ^ 2))
        refine ne_of_lt ((tsum_le_tsum (g := B) fun j : ℕ ↦ ?_).trans_lt ?_)
        · calc ∫⁻ x in Icc (0 : ℝ) 1, ‖kimuraBackwardCoeff η β h j * eigenEta η β j x‖ₑ ∂μ
              ≤ ∫⁻ _ in Icc (0 : ℝ) 1, B0 j ∂μ := by
                refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
                rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
                have hb := hη_b j x hx; simp only [iteratedDerivWithin_zero, zero_add] at hb
                exact ENNReal.ofReal_le_ofReal
                  ((mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (by ring))
            _ = B j := by
                rw [setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
                  ← ENNReal.ofReal_mul (by positivity)]
                exact congrArg ENNReal.ofReal (by ring)
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_maj]
          exact ENNReal.ofReal_lt_top
    rw [htsum_int μ₁, htsum_int μ₂]
    congr 1; ext j; rw [hη j]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  rw [← restrict_Icc_eq_self_of_compl_zero hsupp1, ← restrict_Icc_eq_self_of_compl_zero hsupp2]
  have hθ_cont : ContinuousOn (kimuraFixationProb η β) (Icc (0 : ℝ) 1) :=
    (contDiff_kimuraFixationProb η β).continuous.continuousOn
  let g₀ : ℝ → ℝ := fun x ↦ g x - (g 0 + (g 1 - g 0) * kimuraFixationProb η β x)
  have hg₀_cont : ContinuousOn g₀ (Icc (0 : ℝ) 1) :=
    g.continuous.continuousOn.sub (continuousOn_const.add (continuousOn_const.mul hθ_cont))
  have hsplit_m : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      ∫ x in Icc (0 : ℝ) 1, g x ∂μ =
        (∫ x in Icc (0 : ℝ) 1, g₀ x ∂μ) +
        (g 0 * (∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) ∂μ) +
          (g 1 - g 0) * ∫ x in Icc (0 : ℝ) 1, kimuraFixationProb η β x ∂μ) := by
    intro μ _
    have hint_θ := hθ_cont.integrableOn_Icc (μ := μ)
    have hadd : IntegrableOn (fun x ↦ g 0 + (g 1 - g 0) * kimuraFixationProb η β x)
        (Icc (0 : ℝ) 1) μ :=
      (integrableOn_const (C := g 0) (by simp)).add (hint_θ.const_mul (g 1 - g 0))
    have heq : ∫ x in Icc (0 : ℝ) 1, g x ∂μ =
        (∫ x in Icc (0 : ℝ) 1, g₀ x ∂μ) +
        ∫ x in Icc (0 : ℝ) 1, (g 0 + (g 1 - g 0) * kimuraFixationProb η β x) ∂μ := by
      calc ∫ x in Icc (0 : ℝ) 1, g x ∂μ
          = ∫ x in Icc (0 : ℝ) 1, (g₀ x + (g 0 + (g 1 - g 0) * kimuraFixationProb η β x)) ∂μ :=
            setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by dsimp only [g₀]; ring
        _ = _ := integral_add (hg₀_cont.integrableOn_Icc (μ := μ)) hadd
    rw [heq, integral_add (integrableOn_const (C := g 0) (by simp))
        (hint_θ.const_mul (g 1 - g 0)),
      integral_const_mul]
    have hc1 : ∫ _x in Icc (0 : ℝ) 1, g 0 ∂μ = g 0 * ∫ _x in Icc (0 : ℝ) 1, (1 : ℝ) ∂μ := by
      simp [smul_eq_mul, mul_comm]
    rw [hc1]
  rw [hsplit_m μ₁, hsplit_m μ₂, h1, hθ]
  suffices hg0_eq : ∫ x in Icc (0 : ℝ) 1, g₀ x ∂μ₁ = ∫ x in Icc (0 : ℝ) 1, g₀ x ∂μ₂ by
    rw [hg0_eq]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  set M₀ := (μ₁ (Icc (0 : ℝ) 1)).toReal + (μ₂ (Icc (0 : ℝ) 1)).toReal + 1
  have hM₀ : 0 < M₀ := by positivity
  obtain ⟨h, hh_sc, hh_near⟩ := exists_smoothCompactIoo_near hg₀_cont
    (by simp [g₀, kimuraFixationProb_zero])
    (by simp [g₀, kimuraFixationProb_one]) (ε := ε / (2 * M₀)) (by positivity)
  have herr : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      (μ (Icc (0 : ℝ) 1)).toReal ≤ M₀ →
      |(∫ x in Icc (0 : ℝ) 1, g₀ x ∂μ) - (∫ x in Icc (0 : ℝ) 1, h x ∂μ)| ≤ ε / 2 := by
    intro μ _ hμ_le
    rw [← integral_sub (hg₀_cont.integrableOn_Icc (μ := μ))
      (hh_sc.1.continuous.continuousOn.integrableOn_Icc (μ := μ))]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := Icc (0 : ℝ) 1)
      (f := fun x ↦ g₀ x - h x) (C := ε / (2 * M₀)) (hs := measure_lt_top μ _) fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact hh_near x hx
    rw [Real.norm_eq_abs, measureReal_def] at hb
    calc _ ≤ ε / (2 * M₀) * (μ (Icc (0 : ℝ) 1)).toReal := hb
      _ ≤ ε / (2 * M₀) * M₀ := by gcongr
      _ = ε / 2 := by field_simp [hM₀.ne']
  rw [Real.dist_eq]
  have he1 := herr μ₁ (by dsimp [M₀]; linarith [ENNReal.toReal_nonneg (a := μ₂ (Icc (0 : ℝ) 1))])
  have he2 := herr μ₂ (by dsimp [M₀]; linarith [ENNReal.toReal_nonneg (a := μ₁ (Icc (0 : ℝ) 1))])
  rw [hsc_eq hh_sc] at he1; rw [abs_sub_comm] at he2
  have htri := abs_sub_le (∫ x in Icc (0 : ℝ) 1, g₀ x ∂μ₁)
    (∫ x in Icc (0 : ℝ) 1, h x ∂μ₂) (∫ x in Icc (0 : ℝ) 1, g₀ x ∂μ₂)
  linarith [he1, he2, htri]

end KimuraDrift
