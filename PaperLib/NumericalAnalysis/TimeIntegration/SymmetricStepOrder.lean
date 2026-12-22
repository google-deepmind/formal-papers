module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Calculus.Taylor

import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric One-Step Integrators: Order Two and Local Convergence

Signed-step Taylor remainder bounds on closed intervals, `C^3` regularity and derivative jets for
autonomous ODE trajectories of `C^2` vector fields, Hairer–Lubich–Wanner's theorem that locally
time-symmetric consistent one-step methods automatically attain second order
(Hairer–Lubich–Wanner, *Geometric Numerical Integration*, Theorem II.3.2), local closed-ball
discrete Grönwall global convergence, and canonical linear-ODE examples on normed spaces.

## Main declarations

- **Signed-step Taylor remainders & `C^3` ODE trajectories**:
  `NumericalAnalysis.norm_sub_taylorSum_Icc_le`,
  `NumericalAnalysis.norm_sub_taylor_one_le`, `NumericalAnalysis.norm_sub_taylor_two_le`,
  `NumericalAnalysis.odeSecondCoeff`, `NumericalAnalysis.odeSecondCoeff_def`,
  `NumericalAnalysis.odeSecondCoeff_apply`, `NumericalAnalysis.contDiffOn_odeSecondCoeff`,
  `NumericalAnalysis.contDiffOn_odeSolution_two`,
  `NumericalAnalysis.contDiffOn_odeSolution_three`,
  `NumericalAnalysis.iteratedDerivWithin_one_odeSolution`,
  `NumericalAnalysis.iteratedDerivWithin_two_odeSolution`,
  `NumericalAnalysis.iteratedDerivWithin_three_odeSolution`,
  `NumericalAnalysis.norm_ode_sub_le`, `NumericalAnalysis.norm_ode_sub_taylor_one_le`,
  `NumericalAnalysis.norm_ode_sub_taylor_two_le`.
- **Hairer–Lubich–Wanner symmetric order-2 theorem**:
  `NumericalAnalysis.symmetric_secondOrder_error_coeff_eq_zero`,
  `NumericalAnalysis.symmetric_secondOrder_coeff_eq_half_odeSecondCoeff`,
  `NumericalAnalysis.norm_sub_ode_le_cubic_of_symmetric`.
- **Local closed-ball discrete Grönwall global convergence**:
  `NumericalAnalysis.gronwallEnvelope_mono_right`,
  `NumericalAnalysis.norm_iterate_closedBall_sub_le`,
  `NumericalAnalysis.norm_iterate_three_quarter_closedBall_sub_le`.
- **Canonical linear-ODE examples**:
  `NumericalAnalysis.implicitMidpointLinearStep`,
  `NumericalAnalysis.implicitMidpointLinearStep_def`,
  `NumericalAnalysis.implicitMidpointLinearStep_apply`,
  `NumericalAnalysis.implicitMidpointLinearStep_local_symm`,
  `NumericalAnalysis.norm_implicitMidpointLinearStep_sub_exp_le`,
  `NumericalAnalysis.exists_implicitMidpointLinearStep_witness`,
  `NumericalAnalysis.norm_implicitMidpointScalar_sub_exp_le`,
  `NumericalAnalysis.not_isTimeSymmetric_forwardEulerLinear`.

## References

* Yexin Li, Ping Jiang, Haochen Li, *A novel directly energy-preserving method for charged
  particle dynamics*, arXiv:2403.17322 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace NumericalAnalysis

/-! ### Signed-Step Taylor Remainders on Closed Intervals and `C^3` ODE Trajectories -/

section ClosedIntervalTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sharp signed-step Taylor remainder bound on a closed interval `[a, b]` for any
`t₀, x ∈ [a, b]` and `y : ℝ → E` of class `C^(n + 1)` on `[a, b]`, without `[CompleteSpace E]`. -/
theorem norm_sub_taylorSum_Icc_le {y : ℝ → E} {a b M : ℝ} {n : ℕ}
    (hy : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) y (Icc a b))
    {t₀ x : ℝ} (ht₀ : t₀ ∈ Icc a b) (hx : x ∈ Icc a b)
    (hM : ∀ t ∈ Icc a b, ‖iteratedDerivWithin (n + 1) y (Icc a b) t‖ ≤ M) :
    ‖y x - ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (x - t₀) ^ k) • iteratedDerivWithin k y (Icc a b) t₀‖ ≤
      M / ((n + 1).factorial : ℝ) * |x - t₀| ^ (n + 1) := by
  rcases eq_or_ne t₀ x with rfl | htx
  · have hsum : (∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (t₀ - t₀) ^ k) • iteratedDerivWithin k y (Icc a b) t₀) = y t₀ := by
      rw [Finset.sum_range_succ', sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
        mul_one, one_smul, iteratedDerivWithin_zero]
      simp
    rw [hsum]
    simp
  have hab_lt : a < b := by
    rcases lt_or_gt_of_ne htx with hlt | hgt
    · exact lt_of_le_of_lt ht₀.1 (lt_of_lt_of_le hlt hx.2)
    · exact lt_of_le_of_lt hx.1 (lt_of_lt_of_le hgt ht₀.2)
  set d : ℝ := |x - t₀|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm htx))
  set σ : ℝ := if t₀ < x then 1 else -1
  have hσ_abs : |σ| = 1 := by by_cases h : t₀ < x <;> simp [σ, h]
  have hσd : σ * d = x - t₀ := by
    by_cases h : t₀ < x
    · simp [σ, d, h, abs_of_pos (sub_pos.mpr h)]
    · simp only [σ, d, h, ↓reduceIte, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]; ring
  have hmap_Icc : ∀ s ∈ Icc 0 d, t₀ + σ * s ∈ Icc a b := fun s hs ↦ by
    by_cases h : t₀ < x
    · have hsd : s ≤ x - t₀ := by simpa [d, abs_of_pos (sub_pos.mpr h)] using hs.2
      simp only [σ, h, ↓reduceIte, one_mul]
      exact ⟨ht₀.1.trans (by linarith [hs.1]), by linarith [hx.2]⟩
    · have hlt : x < t₀ := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm htx)
      have hsd : s ≤ t₀ - x := by simpa [d, abs_of_neg (sub_neg.mpr hlt)] using hs.2
      simp only [σ, h, ↓reduceIte]
      exact ⟨by linarith [hx.1], (by linarith [hs.1] : t₀ + -1 * s ≤ t₀).trans ht₀.2⟩
  have hmap_Ioo : ∀ s ∈ Ioo 0 d, t₀ + σ * s ∈ Ioo a b := fun s hs ↦ by
    by_cases h : t₀ < x
    · have hsd : s < x - t₀ := by simpa [d, abs_of_pos (sub_pos.mpr h)] using hs.2
      simp only [σ, h, ↓reduceIte, one_mul]
      exact ⟨lt_of_le_of_lt ht₀.1 (by linarith [hs.1]), lt_of_lt_of_le (by linarith) hx.2⟩
    · have hlt : x < t₀ := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm htx)
      have hsd : s < t₀ - x := by simpa [d, abs_of_neg (sub_neg.mpr hlt)] using hs.2
      simp only [σ, h, ↓reduceIte]
      exact ⟨lt_of_le_of_lt hx.1 (by linarith), lt_of_lt_of_le (by linarith [hs.1]) ht₀.2⟩
  let z : ℝ → E := fun s ↦ y (t₀ + σ * s)
  let J : ℕ → ℝ → E := fun j s ↦ (σ ^ j) • iteratedDerivWithin j y (Icc a b) (t₀ + σ * s)
  have hJ0 : EqOn (J 0) z (Icc 0 d) := fun s _ ↦ by simp [J, z, iteratedDerivWithin_zero]
  have hJc : ∀ j ≤ n + 1, ContinuousOn (J j) (Icc 0 d) := fun j hj ↦
    ((hy.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab_lt)).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      hmap_Icc).const_smul (σ ^ j)
  have hJd : ∀ j < n + 1, ∀ s ∈ Ioo 0 d, HasDerivAt (J j) (J (j + 1) s) s := fun j hj s hs ↦ by
    have houter := hy.hasDerivAt_iteratedDerivWithin (by exact_mod_cast hj)
      (Icc_mem_nhds (hmap_Ioo s hs).1 (hmap_Ioo s hs).2)
    have hinner : HasDerivAt (fun r : ℝ ↦ t₀ + σ * r) σ s := by
      simpa using ((hasDerivAt_id s).const_mul σ).const_add t₀
    refine ((houter.scomp s hinner).const_smul (σ ^ j)).congr_deriv ?_
    dsimp only [J]; rw [smul_smul, pow_succ]
  have hz : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) z (Icc 0 d) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet hJ0 hJc hJd
  have hz_jet : ∀ j ≤ n + 1,
      EqOn (iteratedDerivWithin j z (Icc 0 d)) (J j) (Icc 0 d) := fun j hj ↦
    TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hd_pos hJ0 hJc hJd hj
  let G : ℝ → E := fun s ↦
    taylorWithinEval z n (Icc 0 d) s d - taylorWithinEval z n (Icc 0 d) 0 d
  let B : ℝ → ℝ := fun s ↦
    (M / ((n + 1).factorial : ℝ)) * (d ^ (n + 1) - (d - s) ^ (n + 1))
  let B' : ℝ → ℝ := fun s ↦ (M / (n.factorial : ℝ)) * (d - s) ^ n
  have hz_diff : DifferentiableOn ℝ (iteratedDerivWithin n z (Icc 0 d)) (Icc 0 d) :=
    hz.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self n)
      (uniqueDiffOn_Icc hd_pos)
  have hG_deriv : ∀ s ∈ Ico 0 d,
      HasDerivWithinAt G
        (((n.factorial : ℝ)⁻¹ * (d - s) ^ n) • iteratedDerivWithin (n + 1) z (Icc 0 d) s)
        (Ici s) s := fun s hs ↦
    ((hasDerivWithinAt_taylorWithinEval_at_Icc d hd_pos (Ico_subset_Icc_self hs) hz.of_succ
      hz_diff).sub_const (taylorWithinEval z n (Icc 0 d) 0 d)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ d - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub d
    have hpow : HasDerivAt (fun r : ℝ ↦ (d - r) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (d - s) ^ n * (-1)) s := by
      simpa [Nat.add_sub_cancel] using hsub.fun_pow (n + 1)
    refine ((hpow.const_sub (d ^ (n + 1))).const_mul (M / ((n + 1).factorial : ℝ))).congr_deriv ?_
    dsimp only [B']
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hfac]
  have hbound : ∀ s ∈ Ico 0 d,
      ‖((n.factorial : ℝ)⁻¹ * (d - s) ^ n) • iteratedDerivWithin (n + 1) z (Icc 0 d) s‖ ≤
        B' s := fun s hs ↦ by
    have hds : 0 ≤ d - s := sub_nonneg.mpr hs.2.le
    have hsIcc : s ∈ Icc 0 d := Ico_subset_Icc_self hs
    rw [hz_jet (n + 1) le_rfl hsIcc, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hds n)), abs_pow, hσ_abs, one_pow,
      one_mul]
    have hcoeff : 0 ≤ (n.factorial : ℝ)⁻¹ * (d - s) ^ n :=
      mul_nonneg (by positivity) (pow_nonneg hds n)
    refine (mul_le_mul_of_nonneg_left (hM _ (hmap_Icc s hsIcc)) hcoeff).trans_eq ?_
    dsimp only [B']; ring
  have hres : ‖G d‖ ≤ B d := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    ((continuousOn_taylorWithinEval (uniqueDiffOn_Icc hd_pos) hz.of_succ).sub continuousOn_const)
    hG_deriv (by simp [B]) hB_deriv hbound ⟨hd_pos.le, le_rfl⟩
  have hGd : G d = y x - ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * (x - t₀) ^ k) • iteratedDerivWithin k y (Icc a b) t₀ := by
    have htay : taylorWithinEval z n (Icc 0 d) 0 d = ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ)⁻¹ * (x - t₀) ^ k) • iteratedDerivWithin k y (Icc a b) t₀ := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hz_jet k (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (Nat.le_succ n))
        ⟨le_rfl, hd_pos.le⟩]
      dsimp only [J]
      rw [mul_zero, add_zero, sub_zero, smul_smul, ← hσd, mul_pow]; ring_nf
    dsimp only [G]
    rw [taylorWithinEval_self, show z d = y x by simp [z, hσd], htay]
  have hBd : B d = M / ((n + 1).factorial : ℝ) * d ^ (n + 1) := by
    dsimp only [B]; rw [sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero]
  simpa only [hGd, hBd] using hres

/-- Sharp signed-step linear Taylor remainder bound on `[a, b]` for `C^2` curves:
`‖y x - (y t₀ + (x - t₀) • iteratedDerivWithin 1 y (Icc a b) t₀)‖ ≤ M₂ / 2 * (x - t₀) ^ 2`. -/
theorem norm_sub_taylor_one_le {y : ℝ → E} {a b M₂ : ℝ}
    (hy : ContDiffOn ℝ 2 y (Icc a b)) {t₀ x : ℝ} (ht₀ : t₀ ∈ Icc a b) (hx : x ∈ Icc a b)
    (hM₂ : ∀ t ∈ Icc a b, ‖iteratedDerivWithin 2 y (Icc a b) t‖ ≤ M₂) :
    ‖y x - (y t₀ + (x - t₀) • iteratedDerivWithin 1 y (Icc a b) t₀)‖ ≤
      M₂ / 2 * (x - t₀) ^ 2 := by
  have h := norm_sub_taylorSum_Icc_le (n := 1) hy ht₀ hx hM₂
  simpa [Finset.sum_range_succ, iteratedDerivWithin_zero, sq_abs, div_eq_inv_mul] using h

/-- Sharp signed-step quadratic Taylor remainder bound on `[a, b]` for `C^3` curves:
`‖y x - (y t₀ + (x - t₀) • y'(t₀) + ((x - t₀)^2 / 2) • y''(t₀))‖ ≤ M₃ / 6 * |x - t₀| ^ 3`. -/
theorem norm_sub_taylor_two_le {y : ℝ → E} {a b M₃ : ℝ}
    (hy : ContDiffOn ℝ 3 y (Icc a b)) {t₀ x : ℝ} (ht₀ : t₀ ∈ Icc a b) (hx : x ∈ Icc a b)
    (hM₃ : ∀ t ∈ Icc a b, ‖iteratedDerivWithin 3 y (Icc a b) t‖ ≤ M₃) :
    ‖y x - (y t₀ + (x - t₀) • iteratedDerivWithin 1 y (Icc a b) t₀ +
        ((x - t₀) ^ 2 / 2) • iteratedDerivWithin 2 y (Icc a b) t₀)‖ ≤
      M₃ / 6 * |x - t₀| ^ 3 := by
  have h := norm_sub_taylorSum_Icc_le (n := 2) hy ht₀ hx hM₃
  simpa [Finset.sum_range_succ, iteratedDerivWithin_zero, Nat.factorial_succ, div_eq_inv_mul,
    add_assoc, mul_comm, mul_left_comm, mul_assoc] using h

/-- Second-order autonomous ODE coefficient `(D f)(x) (f x)`, giving
`y''(t) = odeSecondCoeff f (y t)` along solutions of `y'(t) = f(y(t))`. -/
noncomputable def odeSecondCoeff (f : E → E) (x : E) : E := fderiv ℝ f x (f x)

/-- Definitional unfolding of `odeSecondCoeff`. -/
lemma odeSecondCoeff_def (f : E → E) :
    odeSecondCoeff f = fun x ↦ fderiv ℝ f x (f x) := by
  unfold odeSecondCoeff
  rfl

/-- Evaluation formula for `odeSecondCoeff`. -/
@[simp, grind =] lemma odeSecondCoeff_apply (f : E → E) (x : E) :
    odeSecondCoeff f x = fderiv ℝ f x (f x) := by
  unfold odeSecondCoeff
  rfl

/-- If `f : E → E` is `C^2` on an open set `Ω`, then `odeSecondCoeff f` is `C^1` on `Ω`. -/
theorem contDiffOn_odeSecondCoeff {Ω : Set E} {f : E → E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) : ContDiffOn ℝ 1 (odeSecondCoeff f) Ω := by
  rw [odeSecondCoeff_def]
  exact (hf.fderiv_of_isOpen hΩ (by norm_num)).clm_apply (hf.of_le (by norm_num))

private lemma ode_continuousJet_two {Ω : Set E} {f : E → E} {γ : ℝ → E} {a b : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t) :
    let J : ℕ → ℝ → E := fun j t ↦ match j with
      | 0 => γ t
      | 1 => f (γ t)
      | _ + 2 => odeSecondCoeff f (γ t)
    EqOn (J 0) γ (Icc a b) ∧
      (∀ j ≤ 2, ContinuousOn (J j) (Icc a b)) ∧
      (∀ j < 2, ∀ t ∈ Ioo a b, HasDerivAt (J j) (J (j + 1) t) t) := by
  intro J
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦
    (hγ t ht).2.continuousAt.continuousWithinAt
  have hγ_mem : MapsTo γ (Icc a b) Ω := fun t ht ↦ (hγ t ht).1
  have hf_cont : ContinuousOn f Ω := hf.continuousOn
  have h2_cont : ContinuousOn (odeSecondCoeff f) Ω := by
    rw [odeSecondCoeff_def]
    exact (hf.fderiv_of_isOpen hΩ (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.clm_apply
      hf_cont
  refine ⟨fun _ _ ↦ rfl, fun j hj ↦ ?_, fun j hj t ht ↦ ?_⟩
  · match j with
    | 0 => exact hγ_cont
    | 1 => exact hf_cont.comp hγ_cont hγ_mem
    | 2 => exact h2_cont.comp hγ_cont hγ_mem
  · have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hγt_mem : γ t ∈ Ω := (hγ t htIcc).1
    have hγt_deriv : HasDerivAt γ (f (γ t)) t := (hγ t htIcc).2
    match j with
    | 0 => exact hγt_deriv
    | 1 =>
      have hf_diff : DifferentiableAt ℝ f (γ t) :=
        (hf.contDiffAt (hΩ.mem_nhds hγt_mem)).differentiableAt one_ne_zero
      exact hf_diff.hasFDerivAt.comp_hasDerivAt t hγt_deriv

private lemma ode_continuousJet_deriv {Ω : Set E} {f : E → E} {γ : ℝ → E} {a b : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t) :
    let J : ℕ → ℝ → E := fun j t ↦ match j with
      | 0 => γ t
      | 1 => f (γ t)
      | 2 => odeSecondCoeff f (γ t)
      | _ + 3 => fderiv ℝ (odeSecondCoeff f) (γ t) (f (γ t))
    EqOn (J 0) γ (Icc a b) ∧
      (∀ j ≤ 3, ContinuousOn (J j) (Icc a b)) ∧
      (∀ j < 3, ∀ t ∈ Ioo a b, HasDerivAt (J j) (J (j + 1) t) t) := by
  intro J
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦
    (hγ t ht).2.continuousAt.continuousWithinAt
  have hγ_mem : MapsTo γ (Icc a b) Ω := fun t ht ↦ (hγ t ht).1
  have hf_cont : ContinuousOn f Ω := hf.continuousOn
  have h2_contDiff : ContDiffOn ℝ 1 (odeSecondCoeff f) Ω := contDiffOn_odeSecondCoeff hΩ hf
  have h2_cont : ContinuousOn (odeSecondCoeff f) Ω := h2_contDiff.continuousOn
  have h3_cont : ContinuousOn (fun x ↦ fderiv ℝ (odeSecondCoeff f) x (f x)) Ω :=
    ((h2_contDiff.fderiv_of_isOpen hΩ
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn).clm_apply hf_cont
  refine ⟨fun _ _ ↦ rfl, fun j hj ↦ ?_, fun j hj t ht ↦ ?_⟩
  · match j with
    | 0 => exact hγ_cont
    | 1 => exact hf_cont.comp hγ_cont hγ_mem
    | 2 => exact h2_cont.comp hγ_cont hγ_mem
    | 3 => exact h3_cont.comp hγ_cont hγ_mem
  · have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hγt_mem : γ t ∈ Ω := (hγ t htIcc).1
    have hγt_deriv : HasDerivAt γ (f (γ t)) t := (hγ t htIcc).2
    match j with
    | 0 => exact hγt_deriv
    | 1 =>
      have hf_diff : DifferentiableAt ℝ f (γ t) :=
        (hf.contDiffAt (hΩ.mem_nhds hγt_mem)).differentiableAt (by norm_num)
      exact hf_diff.hasFDerivAt.comp_hasDerivAt t hγt_deriv
    | 2 =>
      have h2_diff : DifferentiableAt ℝ (odeSecondCoeff f) (γ t) :=
        (h2_contDiff.contDiffAt (hΩ.mem_nhds hγt_mem)).differentiableAt one_ne_zero
      exact h2_diff.hasFDerivAt.comp_hasDerivAt t hγt_deriv

/-- Every trajectory `γ` of `γ'(t) = f(γ(t))` on `[a, b]` inside an open set `Ω` on which `f`
is `C^1` belongs to `C^2([a, b])`. -/
theorem contDiffOn_odeSolution_two {Ω : Set E} {f : E → E} {γ : ℝ → E} {a b : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t) :
    ContDiffOn ℝ 2 γ (Icc a b) := by
  obtain ⟨h0, hc, hd⟩ := ode_continuousJet_two hΩ hf hγ
  exact TauCeti.contDiffOn_Icc_of_continuous_jet h0 hc hd

/-- Every trajectory `γ` of `γ'(t) = f(γ(t))` on `[a, b]` inside an open set `Ω` on which `f`
is `C^2` belongs to `C^3([a, b])`. -/
theorem contDiffOn_odeSolution_three {Ω : Set E} {f : E → E} {γ : ℝ → E} {a b : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t) :
    ContDiffOn ℝ 3 γ (Icc a b) := by
  obtain ⟨h0, hc, hd⟩ := ode_continuousJet_deriv hΩ hf hγ
  exact TauCeti.contDiffOn_Icc_of_continuous_jet h0 hc hd

/-- Along a trajectory `γ` of `γ'(t) = f(γ(t))` on `[a, b]` (`a < b`), the within-interval first
derivative is `iteratedDerivWithin 1 γ (Icc a b) t = f (γ t)`. -/
theorem iteratedDerivWithin_one_odeSolution {f : E → E} {γ : ℝ → E} {a b : ℝ}
    (hab : a < b) (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (f (γ t)) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin 1 γ (Icc a b) t = f (γ t) := by
  rw [iteratedDerivWithin_one]
  exact (hγ t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

/-- Along a `C^1`-vector-field ODE trajectory `γ` on `[a, b]` (`a < b`), the within-interval
second derivative is `iteratedDerivWithin 2 γ (Icc a b) t = odeSecondCoeff f (γ t)`. -/
theorem iteratedDerivWithin_two_odeSolution {Ω : Set E} {f : E → E} {γ : ℝ → E} {a b : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin 2 γ (Icc a b) t = odeSecondCoeff f (γ t) := by
  obtain ⟨h0, hc, hd⟩ := ode_continuousJet_two hΩ hf hγ
  exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab h0 hc hd le_rfl ht

/-- Along a `C^2`-vector-field ODE trajectory `γ` on `[a, b]` (`a < b`), the within-interval
third derivative is
`iteratedDerivWithin 3 γ (Icc a b) t = fderiv ℝ (odeSecondCoeff f) (γ t) (f (γ t))`. -/
theorem iteratedDerivWithin_three_odeSolution {Ω : Set E} {f : E → E} {γ : ℝ → E} {a b : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hab : a < b)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    iteratedDerivWithin 3 γ (Icc a b) t = fderiv ℝ (odeSecondCoeff f) (γ t) (f (γ t)) := by
  obtain ⟨h0, hc, hd⟩ := ode_continuousJet_deriv hΩ hf hγ
  exact TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab h0 hc hd le_rfl ht

/-- Signed-step zeroth-order increment bound `‖γ h - γ 0‖ ≤ M_f * |h|` along an ODE trajectory
`γ'(t) = f(γ(t))` on `[-h₀, h₀]`. -/
theorem norm_ode_sub_le {f : E → E} {γ : ℝ → E} {h₀ M_f : ℝ} (hh₀ : 0 < h₀)
    (hγ : ∀ t ∈ Icc (-h₀) h₀, HasDerivAt γ (f (γ t)) t)
    (hMf : ∀ t ∈ Icc (-h₀) h₀, ‖f (γ t)‖ ≤ M_f)
    {h : ℝ} (hh : |h| ≤ h₀) :
    ‖γ h - γ 0‖ ≤ M_f * |h| := by
  have hh_mem : h ∈ Icc (-h₀) h₀ := abs_le.mp hh
  rcases le_total 0 h with hh0 | hh0
  · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := h)
      (fun t ht ↦ (hγ t ⟨by linarith [hh₀, ht.1], ht.2.trans hh_mem.2⟩).hasDerivWithinAt)
      (fun t ht ↦ hMf t ⟨by linarith [hh₀, ht.1], ht.2.le.trans hh_mem.2⟩)
      h (right_mem_Icc.mpr hh0)
    simpa [abs_of_nonneg hh0] using hmvt
  · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (a := h) (b := 0)
      (fun t ht ↦ (hγ t ⟨hh_mem.1.trans ht.1, ht.2.trans hh₀.le⟩).hasDerivWithinAt)
      (fun t ht ↦ hMf t ⟨hh_mem.1.trans ht.1, ht.2.le.trans hh₀.le⟩)
      0 (right_mem_Icc.mpr hh0)
    rw [norm_sub_rev]
    simpa [abs_of_nonpos hh0] using hmvt

/-- Signed-step first-order Taylor bound `‖γ h - (γ 0 + h • f (γ 0))‖ ≤ M₂ / 2 * h ^ 2` along
an ODE trajectory of a `C^1` vector field on `[-h₀, h₀]`. -/
theorem norm_ode_sub_taylor_one_le {Ω : Set E} {f : E → E} {γ : ℝ → E} {h₀ M₂ : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) (hh₀ : 0 < h₀)
    (hγ : ∀ t ∈ Icc (-h₀) h₀, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t)
    (hM₂ : ∀ t ∈ Icc (-h₀) h₀, ‖odeSecondCoeff f (γ t)‖ ≤ M₂)
    {h : ℝ} (hh : |h| ≤ h₀) :
    ‖γ h - (γ 0 + h • f (γ 0))‖ ≤ M₂ / 2 * h ^ 2 := by
  have hab : -h₀ < h₀ := by linarith
  have h0_mem : (0 : ℝ) ∈ Icc (-h₀) h₀ := ⟨by linarith, hh₀.le⟩
  have hh_mem : h ∈ Icc (-h₀) h₀ := abs_le.mp hh
  have hcont2 := contDiffOn_odeSolution_two hΩ hf hγ
  have h1 := iteratedDerivWithin_one_odeSolution hab (fun t ht ↦ (hγ t ht).2) h0_mem
  have h2 : ∀ t ∈ Icc (-h₀) h₀, ‖iteratedDerivWithin 2 γ (Icc (-h₀) h₀) t‖ ≤ M₂ := fun t ht ↦ by
    rw [iteratedDerivWithin_two_odeSolution hΩ hf hab hγ ht]
    exact hM₂ t ht
  simpa [h1] using norm_sub_taylor_one_le hcont2 h0_mem hh_mem h2

/-- Signed-step quadratic Taylor bound
`‖γ h - (γ 0 + h • f (γ 0) + (h ^ 2 / 2) • odeSecondCoeff f (γ 0))‖ ≤ M₃ / 6 * |h| ^ 3`
along an ODE trajectory of a `C^2` vector field on `[-h₀, h₀]`. -/
theorem norm_ode_sub_taylor_two_le {Ω : Set E} {f : E → E} {γ : ℝ → E} {h₀ M₃ : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hh₀ : 0 < h₀)
    (hγ : ∀ t ∈ Icc (-h₀) h₀, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t)
    (hM₃ : ∀ t ∈ Icc (-h₀) h₀, ‖iteratedDerivWithin 3 γ (Icc (-h₀) h₀) t‖ ≤ M₃)
    {h : ℝ} (hh : |h| ≤ h₀) :
    ‖γ h - (γ 0 + h • f (γ 0) + (h ^ 2 / 2) • odeSecondCoeff f (γ 0))‖ ≤
      M₃ / 6 * |h| ^ 3 := by
  have hab : -h₀ < h₀ := by linarith
  have h0_mem : (0 : ℝ) ∈ Icc (-h₀) h₀ := ⟨by linarith, hh₀.le⟩
  have hh_mem : h ∈ Icc (-h₀) h₀ := abs_le.mp hh
  have hcont3 := contDiffOn_odeSolution_three hΩ hf hγ
  have h1 := iteratedDerivWithin_one_odeSolution hab (fun t ht ↦ (hγ t ht).2) h0_mem
  have h2 := iteratedDerivWithin_two_odeSolution hΩ (hf.of_le (by norm_num)) hab hγ h0_mem
  simpa [h1, h2] using norm_sub_taylor_two_le hcont3 h0_mem hh_mem hM₃

end ClosedIntervalTaylor

/-! ### Hairer–Lubich–Wanner Symmetric One-Step Order-2 Theorem -/

section SymmetricOrderTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma symmetric_secondOrder_error_coeff_eq_zero_along
    {Φ : ℝ → E → E} {ψ : ℝ → E} {e₂ : E → E} {y : E} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hΦ_symm : ∀ h, |h| ≤ h₀ → Φ (-h) (Φ h y) = y)
    (hψ_tendsto : Tendsto ψ (𝓝 0) (𝓝 y))
    (hΦ_lip : ∃ Λ ≥ 0, ∀ h, |h| ≤ h₀ →
      ‖(Φ (-h) (Φ h y) - Φ h y) - (Φ (-h) (ψ h) - ψ h)‖ ≤ |h| * Λ * ‖Φ h y - ψ h‖)
    (he₂ : ContinuousAt e₂ y)
    (h₁ : ∃ C₁ ≥ 0, ∀ h, |h| ≤ h₀ → ‖Φ h y - ψ h - h ^ 2 • e₂ y‖ ≤ C₁ * |h| ^ 3)
    (h₂ : ∃ C₂ ≥ 0, ∀ h, |h| ≤ h₀ → ‖Φ (-h) (ψ h) - y - (-h) ^ 2 • e₂ (ψ h)‖ ≤ C₂ * |h| ^ 3) :
    e₂ y = 0 := by
  obtain ⟨Λ, hΛ, hlip⟩ := hΦ_lip
  obtain ⟨C₁, hC₁, hr₁_le⟩ := h₁
  obtain ⟨C₂, hC₂, hr₂_le⟩ := h₂
  let K : ℝ := C₁ + C₂ + Λ * ‖e₂ y‖ + Λ * C₁ * h₀
  have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ‖e₂ y + e₂ (ψ h)‖ ≤ K * |h| := by
    have hIcc : Icc (-h₀) h₀ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hh₀
    filter_upwards [nhdsWithin_le_nhds hIcc, self_mem_nhdsWithin] with h hh_Icc hne
    have hh : |h| ≤ h₀ := abs_le.mpr hh_Icc
    let r₁ : E := Φ h y - ψ h - h ^ 2 • e₂ y
    let r₂ : E := Φ (-h) (ψ h) - y - (-h) ^ 2 • e₂ (ψ h)
    let Δ : E := (Φ (-h) (Φ h y) - Φ h y) - (Φ (-h) (ψ h) - ψ h)
    have hid : -(h ^ 2 • (e₂ y + e₂ (ψ h))) = r₁ + Δ + r₂ := by
      dsimp only [r₁, r₂, Δ]; rw [hΦ_symm h hh, neg_sq, smul_add]; abel
    have hΦψ : ‖Φ h y - ψ h‖ ≤ h ^ 2 * ‖e₂ y‖ + C₁ * |h| ^ 3 := by
      rw [show Φ h y - ψ h = h ^ 2 • e₂ y + r₁ by simp only [r₁]; abel]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hr₁_le h hh))
      rw [norm_smul, Real.norm_eq_abs, abs_pow, sq_abs]
    have hΔ : ‖Δ‖ ≤ |h| ^ 3 * (Λ * ‖e₂ y‖ + Λ * C₁ * h₀) := by
      have h1 := (hlip h hh).trans (mul_le_mul_of_nonneg_left hΦψ (mul_nonneg (abs_nonneg h) hΛ))
      have hsq : |h| * h ^ 2 = |h| ^ 3 := by rw [← sq_abs h]; ring
      have hquart : |h| * |h| ^ 3 ≤ |h| ^ 3 * h₀ := by
        rw [mul_comm |h|]; exact mul_le_mul_of_nonneg_left hh (by positivity)
      calc
        ‖Δ‖ ≤ |h| * Λ * (h ^ 2 * ‖e₂ y‖ + C₁ * |h| ^ 3) := h1
        _ = (|h| * h ^ 2) * (Λ * ‖e₂ y‖) + (Λ * C₁) * (|h| * |h| ^ 3) := by ring
        _ ≤ |h| ^ 3 * (Λ * ‖e₂ y‖) + (Λ * C₁) * (|h| ^ 3 * h₀) := by
          rw [hsq]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hquart (mul_nonneg hΛ hC₁))
        _ = |h| ^ 3 * (Λ * ‖e₂ y‖ + Λ * C₁ * h₀) := by ring
    have hsum_norm : h ^ 2 * ‖e₂ y + e₂ (ψ h)‖ ≤ (K * |h|) * h ^ 2 := by
      have hnorm_lhs : ‖-(h ^ 2 • (e₂ y + e₂ (ψ h)))‖ = h ^ 2 * ‖e₂ y + e₂ (ψ h)‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_pow, sq_abs]
      rw [← hnorm_lhs, hid]
      calc
        ‖r₁ + Δ + r₂‖ ≤ (‖r₁‖ + ‖Δ‖) + ‖r₂‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (C₁ * |h| ^ 3 + |h| ^ 3 * (Λ * ‖e₂ y‖ + Λ * C₁ * h₀)) + C₂ * |h| ^ 3 :=
          add_le_add (add_le_add (hr₁_le h hh) hΔ) (hr₂_le h hh)
        _ = (K * |h|) * h ^ 2 := by
          have hcub : |h| ^ 3 = |h| * h ^ 2 := by rw [← sq_abs h]; ring
          dsimp only [K]; rw [hcub]; ring
    exact le_of_mul_le_mul_right
      ((mul_comm (‖e₂ y + e₂ (ψ h)‖) (h ^ 2)).trans_le hsum_norm) (sq_pos_of_ne_zero hne)
  have hlim_zero : Tendsto (fun h ↦ e₂ y + e₂ (ψ h)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hK_lim : Tendsto (fun h : ℝ ↦ K * |h|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ ↦ K * |h|) (𝓝 (0 : ℝ)) (𝓝 (K * |0|)) :=
        (continuous_const.mul continuous_abs).continuousAt
      rw [abs_zero, mul_zero] at h0
      exact tendsto_nhdsWithin_of_tendsto_nhds h0
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)
  have hlim_sum : Tendsto (fun h ↦ e₂ y + e₂ (ψ h)) (𝓝[≠] (0 : ℝ)) (𝓝 (e₂ y + e₂ y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.add (he₂.tendsto.comp hψ_tendsto))
  have heq : e₂ y + e₂ y = 0 := tendsto_nhds_unique hlim_sum hlim_zero
  rw [← two_smul ℝ (e₂ y)] at heq
  exact (smul_eq_zero.mp heq).resolve_left two_ne_zero

/-- **Abstract Hairer–Lubich–Wanner Symmetric Second-Order Cancellation Theorem**:
if `Φ` and `φ` are locally time-symmetric at `y` on `|h| ≤ h₀`, `φ h y → y` as `h → 0`,
`Φ(-h)` has a local increment Lipschitz comparison between `Φ h y` and `φ h y`, `e₂` is
continuous at `y`, and both `Φ h y - φ h y - h^2 • e₂ y` and
`Φ (-h) (φ h y) - φ (-h) (φ h y) - (-h)^2 • e₂ (φ h y)` are `O(|h|^3)`, then `e₂ y = 0`. -/
theorem symmetric_secondOrder_error_coeff_eq_zero {Φ φ : ℝ → E → E} {e₂ : E → E} {y : E}
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hΦ_symm : ∀ h, |h| ≤ h₀ → Φ (-h) (Φ h y) = y)
    (hφ_symm : ∀ h, |h| ≤ h₀ → φ (-h) (φ h y) = y)
    (hφ_tendsto : Tendsto (fun h ↦ φ h y) (𝓝 0) (𝓝 y))
    (hΦ_lip : ∃ Λ ≥ 0, ∀ h, |h| ≤ h₀ →
      ‖(Φ (-h) (Φ h y) - Φ h y) - (Φ (-h) (φ h y) - φ h y)‖ ≤ |h| * Λ * ‖Φ h y - φ h y‖)
    (he₂ : ContinuousAt e₂ y)
    (hΦ_err : ∃ C ≥ 0, ∀ h, |h| ≤ h₀ →
      ‖Φ h y - φ h y - h ^ 2 • e₂ y‖ ≤ C * |h| ^ 3 ∧
      ‖Φ (-h) (φ h y) - φ (-h) (φ h y) - (-h) ^ 2 • e₂ (φ h y)‖ ≤ C * |h| ^ 3) :
    e₂ y = 0 := by
  obtain ⟨C, hC, hPQ⟩ := hΦ_err
  exact symmetric_secondOrder_error_coeff_eq_zero_along (ψ := fun h ↦ φ h y) hh₀ hΦ_symm
    hφ_tendsto hΦ_lip he₂ ⟨C, hC, fun h hh ↦ (hPQ h hh).1⟩
    ⟨C, hC, fun h hh ↦ by simpa only [hφ_symm h hh] using (hPQ h hh).2⟩

/-- **Symmetric One-Step Order-2 Coefficient Theorem**:
if a locally time-symmetric one-step map `Φ` has increment Lipschitz comparison around `y` and
satisfies the quadratic expansion
`Φ h z = z + h • f z + h ^ 2 • a z + O(|h|^3)` at `z = y` and `z = γ h` for a `C^2` vector field
`f` and `a` continuous at `y`, then `a y = (1 / 2 : ℝ) • odeSecondCoeff f y`. -/
theorem symmetric_secondOrder_coeff_eq_half_odeSecondCoeff {Ω : Set E} {Φ : ℝ → E → E}
    {f a : E → E} {γ : ℝ → E} {y : E} {h₀ : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (ha : ContinuousAt a y) (hh₀ : 0 < h₀)
    (hy0 : γ 0 = y) (hγ : ∀ t ∈ Icc (-h₀) h₀, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t)
    (hΦ_symm : ∀ h, |h| ≤ h₀ → Φ (-h) (Φ h y) = y)
    (hΦ_lip : ∃ Λ ≥ 0, ∀ h, |h| ≤ h₀ →
      ‖(Φ (-h) (Φ h y) - Φ h y) - (Φ (-h) (γ h) - γ h)‖ ≤ |h| * Λ * ‖Φ h y - γ h‖)
    (hΦ_exp : ∃ C_Φ ≥ 0, ∀ h, |h| ≤ h₀ →
      ‖Φ h y - (y + h • f y + h ^ 2 • a y)‖ ≤ C_Φ * |h| ^ 3 ∧
      ‖Φ (-h) (γ h) - (γ h + (-h) • f (γ h) + (-h) ^ 2 • a (γ h))‖ ≤ C_Φ * |h| ^ 3) :
    a y = (1 / 2 : ℝ) • odeSecondCoeff f y := by
  have hab : -h₀ < h₀ := by linarith
  have h0_mem : (0 : ℝ) ∈ Icc (-h₀) h₀ := ⟨by linarith, hh₀.le⟩
  have hyΩ : y ∈ Ω := hy0 ▸ (hγ 0 h0_mem).1
  have hcont3 := contDiffOn_odeSolution_three hΩ hf hγ
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont3.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab))
  have hM₃_nonneg : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 h0_mem)
  obtain ⟨C_Φ, hCΦ, hΦ_bound⟩ := hΦ_exp
  let e₂ : E → E := fun x ↦ a x - (1 / 2 : ℝ) • odeSecondCoeff f x
  have he₂_contAt : ContinuousAt e₂ y := ha.sub (continuousAt_const.smul
    ((contDiffOn_odeSecondCoeff hΩ hf).continuousOn.continuousAt (hΩ.mem_nhds hyΩ)))
  have hγ_tendsto : Tendsto γ (𝓝 0) (𝓝 y) := by rw [← hy0]; exact (hγ 0 h0_mem).2.continuousAt
  refine sub_eq_zero.mp (symmetric_secondOrder_error_coeff_eq_zero_along (e₂ := e₂) (y := y) hh₀
    hΦ_symm hγ_tendsto hΦ_lip he₂_contAt ⟨C_Φ + M₃ / 6, by positivity, fun h hh ↦ ?_⟩
    ⟨C_Φ + M₃ / 6, by positivity, fun h hh ↦ ?_⟩)
  · have hode := norm_ode_sub_taylor_two_le hΩ hf hh₀ hγ hM₃ hh
    rw [hy0] at hode
    have hsplit : Φ h y - γ h - h ^ 2 • e₂ y =
        (Φ h y - (y + h • f y + h ^ 2 • a y)) -
          (γ h - (y + h • f y + (h ^ 2 / 2) • odeSecondCoeff f y)) := by
      dsimp only [e₂]; rw [smul_sub, smul_smul, show h ^ 2 * (1 / 2 : ℝ) = h ^ 2 / 2 by ring]; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add (hΦ_bound h hh).1 hode).trans_eq (by ring))
  · have hh_mem : h ∈ Icc (-h₀) h₀ := abs_le.mp hh
    have h1 := iteratedDerivWithin_one_odeSolution hab (fun t ht ↦ (hγ t ht).2) hh_mem
    have h2 := iteratedDerivWithin_two_odeSolution hΩ (hf.of_le (by norm_num)) hab hγ hh_mem
    have hode := norm_sub_taylor_two_le hcont3 hh_mem h0_mem hM₃
    rw [hy0, h1, h2, zero_sub, abs_neg] at hode
    have hsplit : Φ (-h) (γ h) - y - (-h) ^ 2 • e₂ (γ h) =
        (Φ (-h) (γ h) - (γ h + (-h) • f (γ h) + (-h) ^ 2 • a (γ h))) -
          (y - (γ h + (-h) • f (γ h) + ((-h) ^ 2 / 2) • odeSecondCoeff f (γ h))) := by
      dsimp only [e₂]
      rw [smul_sub, smul_smul, show (-h) ^ 2 * (1 / 2 : ℝ) = (-h) ^ 2 / 2 by ring]; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add (hΦ_bound h hh).2 hode).trans_eq (by ring))

/-- Under the hypotheses of `symmetric_secondOrder_coeff_eq_half_odeSecondCoeff`, together with
explicit `C_Φ ≥ 0` and third-derivative bound `M₃`, any locally time-symmetric consistent one-step
method satisfies the cubic local truncation error bound
`‖Φ h y - γ h‖ ≤ (C_Φ + M₃ / 6) * |h| ^ 3` for all `|h| ≤ h₀`. -/
theorem norm_sub_ode_le_cubic_of_symmetric {Ω : Set E} {Φ : ℝ → E → E} {f a : E → E}
    {γ : ℝ → E} {y : E} {h₀ C_Φ M₃ : ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (ha : ContinuousAt a y) (hh₀ : 0 < h₀)
    (hCΦ_nonneg : 0 ≤ C_Φ) (hy0 : γ 0 = y)
    (hγ : ∀ t ∈ Icc (-h₀) h₀, γ t ∈ Ω ∧ HasDerivAt γ (f (γ t)) t)
    (hM₃ : ∀ t ∈ Icc (-h₀) h₀, ‖iteratedDerivWithin 3 γ (Icc (-h₀) h₀) t‖ ≤ M₃)
    (hΦ_symm : ∀ h, |h| ≤ h₀ → Φ (-h) (Φ h y) = y)
    (hΦ_lip : ∃ Λ ≥ 0, ∀ h, |h| ≤ h₀ →
      ‖(Φ (-h) (Φ h y) - Φ h y) - (Φ (-h) (γ h) - γ h)‖ ≤ |h| * Λ * ‖Φ h y - γ h‖)
    (hΦ_exp : ∀ h, |h| ≤ h₀ →
      ‖Φ h y - (y + h • f y + h ^ 2 • a y)‖ ≤ C_Φ * |h| ^ 3 ∧
      ‖Φ (-h) (γ h) - (γ h + (-h) • f (γ h) + (-h) ^ 2 • a (γ h))‖ ≤ C_Φ * |h| ^ 3) :
    ∀ h, |h| ≤ h₀ → ‖Φ h y - γ h‖ ≤ (C_Φ + M₃ / 6) * |h| ^ 3 := by
  have ha_eq := symmetric_secondOrder_coeff_eq_half_odeSecondCoeff hΩ hf ha hh₀ hy0 hγ hΦ_symm
    hΦ_lip ⟨C_Φ, hCΦ_nonneg, hΦ_exp⟩
  intro h hh
  have hode := norm_ode_sub_taylor_two_le hΩ hf hh₀ hγ hM₃ hh
  rw [hy0] at hode
  have hsplit : Φ h y - γ h =
      (Φ h y - (y + h • f y + h ^ 2 • a y)) -
        (γ h - (y + h • f y + (h ^ 2 / 2) • odeSecondCoeff f y)) := by
    rw [ha_eq, smul_smul, show h ^ 2 * (1 / 2 : ℝ) = h ^ 2 / 2 by ring]; abel
  rw [hsplit]
  exact (norm_sub_le _ _).trans ((add_le_add (hΦ_exp h hh).1 hode).trans_eq (by ring))

end SymmetricOrderTwo

/-! ### Local Closed-Ball Discrete Grönwall Global Convergence -/

section ClosedBallGronwall

/-- For `0 ≤ Λ`, the Grönwall amplification envelope `gronwallEnvelope Λ` is nondecreasing. -/
theorem gronwallEnvelope_mono_right {Λ t₁ t₂ : ℝ} (hΛ : 0 ≤ Λ) (ht : t₁ ≤ t₂) :
    gronwallEnvelope Λ t₁ ≤ gronwallEnvelope Λ t₂ := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simpa using ht
  · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
    gcongr

private lemma mul_geom_sum_le_gronwallEnvelope_local {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (n : ℕ) : h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ (n * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · rw [geom_sum_eq (by linarith [mul_pos hh_pos hΛ_pos]),
        gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_natCast_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

variable {E : Type*} [NormedAddCommGroup E]

/-- **Local Closed-Ball Discrete Grönwall Global Convergence**:
if the exact trajectory `γ` stays in `Metric.closedBall c r_in` on `[0, T]`, `Φ h` satisfies the
one-step Lipschitz comparison `‖Φ h u - Φ h v‖ ≤ (1 + h * Λ) * ‖u - v‖` for
`u ∈ Metric.closedBall c r` and `v ∈ Metric.closedBall c r_in`, the local defect on `[0, T - h]`
is at most `C_loc * h ^ (p + 1)`, and the Grönwall error envelope at time `T` fits inside the
margin `r - r_in`, then every iterate `(Φ h)^[k] y₀` (`k ≤ n`) stays in `Metric.closedBall c r`
and satisfies the exponential Grönwall error bound. -/
theorem norm_iterate_closedBall_sub_le {Φ : ℝ → E → E} {γ : ℝ → E} {c y₀ : E}
    {r r_in h Λ C_loc T : ℝ} {p n : ℕ}
    (hr : 0 < r) (hr_in : r_in ≤ r) (hh : 0 < h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hnT : (n : ℝ) * h ≤ T)
    (hγ_ball : ∀ t ∈ Icc 0 T, γ t ∈ Metric.closedBall c r_in)
    (hstab : ∀ u ∈ Metric.closedBall c r, ∀ v ∈ Metric.closedBall c r_in,
      ‖Φ h u - Φ h v‖ ≤ (1 + h * Λ) * ‖u - v‖)
    (hloc : ∀ t ∈ Icc 0 (T - h), ‖Φ h (γ t) - γ (t + h)‖ ≤ C_loc * h ^ (p + 1))
    (hmargin : Real.exp (Λ * T) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ T ≤
      r - r_in) :
    ∀ k ≤ n, (Φ h)^[k] y₀ ∈ Metric.closedBall c r ∧
      ‖(Φ h)^[k] y₀ - γ (k * h)‖ ≤
        Real.exp (Λ * (k * h)) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (k * h) := by
  have _ := hr; have _ := hr_in
  have hT_nonneg : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg n) hh.le) hnT
  have h_env_le : ∀ {k : ℕ}, k ≤ n →
      (1 + h * Λ) ^ k * ‖y₀ - γ 0‖ +
          C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j ≤
        Real.exp (Λ * (k * h)) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (k * h) := by
    intro k _
    have hpow : (1 + h * Λ) ^ k ≤ Real.exp (Λ * (k * h)) := calc
      (1 + h * Λ) ^ k ≤ (Real.exp (h * Λ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) k
      _ = Real.exp (Λ * (k * h)) := by rw [← Real.exp_natCast_mul]; ring_nf
    calc
      (1 + h * Λ) ^ k * ‖y₀ - γ 0‖ + C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j
          = (1 + h * Λ) ^ k * ‖y₀ - γ 0‖ +
              C_loc * h ^ p * (h * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j) := by
            rw [pow_succ]; ring
      _ ≤ Real.exp (Λ * (k * h)) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (k * h) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (mul_geom_sum_le_gronwallEnvelope_local hh.le hΛ k)
            (mul_nonneg hC (pow_nonneg hh.le p)))
  have h_exp_le : ∀ {k : ℕ}, k ≤ n →
      Real.exp (Λ * (k * h)) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (k * h) ≤
        r - r_in := fun {k} hk ↦ by
    have hkT : (k : ℝ) * h ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans hnT
    calc
      Real.exp (Λ * (k * h)) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (k * h)
          ≤ Real.exp (Λ * T) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ T :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkT hΛ)) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (gronwallEnvelope_mono_right hΛ hkT)
            (mul_nonneg hC (pow_nonneg hh.le p)))
      _ ≤ r - r_in := hmargin
  have h_geom : ∀ k ≤ n, (Φ h)^[k] y₀ ∈ Metric.closedBall c r ∧
      ‖(Φ h)^[k] y₀ - γ (k * h)‖ ≤
        (1 + h * Λ) ^ k * ‖y₀ - γ 0‖ +
          C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j := by
    intro k hk
    induction k with
    | zero =>
      have herr0 : ‖y₀ - γ 0‖ ≤ r - r_in := by
        simpa using (h_env_le (Nat.zero_le n)).trans (h_exp_le (Nat.zero_le n))
      have hy0_ball : y₀ ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall]
        exact (dist_triangle y₀ (γ 0) c).trans (by
          rw [dist_eq_norm]
          linarith [Metric.mem_closedBall.mp (hγ_ball 0 ⟨le_rfl, hT_nonneg⟩)])
      exact ⟨by simpa using hy0_ball, by simp⟩
    | succ m ih =>
      have hm_le : m ≤ n := Nat.le_of_succ_le hk
      obtain ⟨hu_ball, hu_err⟩ := ih hm_le
      have hm_mem : (m : ℝ) * h ∈ Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg m) hh.le,
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hh.le).trans hnT⟩
      have hm1_T : ((m + 1 : ℕ) : ℝ) * h ≤ T :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans hnT
      have hm_loc_mem : (m : ℝ) * h ∈ Icc 0 (T - h) :=
        ⟨mul_nonneg (Nat.cast_nonneg m) hh.le, by
          rw [Nat.cast_add, Nat.cast_one] at hm1_T; linarith⟩
      have hm1_mem : ((m + 1 : ℕ) : ℝ) * h ∈ Icc 0 T :=
        ⟨mul_nonneg (Nat.cast_nonneg (m + 1)) hh.le, hm1_T⟩
      have h_next_err : ‖(Φ h)^[m + 1] y₀ - γ (((m + 1 : ℕ) : ℝ) * h)‖ ≤
          (1 + h * Λ) ^ (m + 1) * ‖y₀ - γ 0‖ +
            C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
        rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have hsplit : Φ h ((Φ h)^[m] y₀) - γ (m * h + h) =
            (Φ h ((Φ h)^[m] y₀) - Φ h (γ (m * h))) + (Φ h (γ (m * h)) - γ (m * h + h)) := by
          abel
        calc
          ‖Φ h ((Φ h)^[m] y₀) - γ (m * h + h)‖
              ≤ ‖Φ h ((Φ h)^[m] y₀) - Φ h (γ (m * h))‖ +
                  ‖Φ h (γ (m * h)) - γ (m * h + h)‖ := hsplit ▸ norm_add_le _ _
          _ ≤ (1 + h * Λ) * ‖(Φ h)^[m] y₀ - γ (m * h)‖ + C_loc * h ^ (p + 1) :=
            add_le_add (hstab _ hu_ball _ (hγ_ball (m * h) hm_mem)) (hloc (m * h) hm_loc_mem)
          _ ≤ (1 + h * Λ) * ((1 + h * Λ) ^ m * ‖y₀ - γ 0‖ +
                C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) +
                C_loc * h ^ (p + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hu_err (by positivity)) le_rfl
          _ = (1 + h * Λ) ^ (m + 1) * ‖y₀ - γ 0‖ +
                C_loc * h ^ (p + 1) * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
            ring
      have h_next_ball : (Φ h)^[m + 1] y₀ ∈ Metric.closedBall c r := by
        rw [Metric.mem_closedBall]
        have hdiff_le := h_next_err.trans ((h_env_le hk).trans (h_exp_le hk))
        exact (dist_triangle _ (γ (((m + 1 : ℕ) : ℝ) * h)) c).trans (by
          rw [dist_eq_norm]
          linarith [Metric.mem_closedBall.mp (hγ_ball _ hm1_mem)])
      exact ⟨h_next_ball, h_next_err⟩
  intro k hk
  exact ⟨(h_geom k hk).1, (h_geom k hk).2.trans (h_env_le hk)⟩

/-- Quarter-radius specialization of `norm_iterate_closedBall_sub_le`: if `γ` stays inside
`Metric.closedBall c (r / 4)`, `Φ h` satisfies the Lipschitz comparison between
`Metric.closedBall c r` and `Metric.closedBall c (r / 4)`, and the Grönwall error envelope at
time `T` is at most `r / 2`, then every iterate `(Φ h)^[k] y₀` (`k ≤ n`) remains in
`Metric.closedBall c (3 * r / 4)` with the exponential Grönwall error bound. -/
theorem norm_iterate_three_quarter_closedBall_sub_le {Φ : ℝ → E → E} {γ : ℝ → E} {c y₀ : E}
    {r h Λ C_loc T : ℝ} {p n : ℕ}
    (hr : 0 < r) (hh : 0 < h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (hnT : (n : ℝ) * h ≤ T)
    (hγ_ball : ∀ t ∈ Icc 0 T, γ t ∈ Metric.closedBall c (r / 4))
    (hstab : ∀ u ∈ Metric.closedBall c r, ∀ v ∈ Metric.closedBall c (r / 4),
      ‖Φ h u - Φ h v‖ ≤ (1 + h * Λ) * ‖u - v‖)
    (hloc : ∀ t ∈ Icc 0 (T - h), ‖Φ h (γ t) - γ (t + h)‖ ≤ C_loc * h ^ (p + 1))
    (hmargin : Real.exp (Λ * T) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ T ≤
      r / 2) :
    ∀ k ≤ n, (Φ h)^[k] y₀ ∈ Metric.closedBall c (3 * r / 4) ∧
      ‖(Φ h)^[k] y₀ - γ (k * h)‖ ≤
        Real.exp (Λ * (k * h)) * ‖y₀ - γ 0‖ + C_loc * h ^ p * gronwallEnvelope Λ (k * h) := by
  refine norm_iterate_closedBall_sub_le (r := 3 * r / 4) (r_in := r / 4) (by linarith)
    (by linarith) hh hΛ hC hnT hγ_ball ?_ hloc (by linarith)
  intro u hu v hv
  exact hstab u (Metric.closedBall_subset_closedBall (by linarith) hu) v hv

end ClosedBallGronwall

/-! ### Canonical Linear-ODE Examples -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact implicit midpoint one-step map `Φ_h(x) = ((1 + h / 2) / (1 - h / 2)) • x` for the
linear autonomous ODE `y' = y`. -/
noncomputable def implicitMidpointLinearStep (h : ℝ) (x : E) : E :=
  ((1 + h / 2) / (1 - h / 2)) • x

/-- Definitional unfolding of `implicitMidpointLinearStep`. -/
lemma implicitMidpointLinearStep_def :
    implicitMidpointLinearStep (E := E) = fun h x ↦ ((1 + h / 2) / (1 - h / 2)) • x := by
  unfold implicitMidpointLinearStep; rfl

/-- Evaluation formula for `implicitMidpointLinearStep`. -/
@[simp, grind =] lemma implicitMidpointLinearStep_apply (h : ℝ) (x : E) :
    implicitMidpointLinearStep h x = ((1 + h / 2) / (1 - h / 2)) • x := by
  unfold implicitMidpointLinearStep; rfl

/-- Local time-symmetry of `implicitMidpointLinearStep` on `|h| ≤ 1`:
`Φ_{-h}(Φ_h(y)) = y`. -/
theorem implicitMidpointLinearStep_local_symm (y : E) {h : ℝ} (hh : |h| ≤ 1) :
    implicitMidpointLinearStep (-h) (implicitMidpointLinearStep h y) = y := by
  have hh_mem := abs_le.mp hh
  have h1 : 1 - h / 2 ≠ 0 := by linarith
  have h2 : 1 + h / 2 ≠ 0 := by linarith
  rw [implicitMidpointLinearStep_apply, implicitMidpointLinearStep_apply, smul_smul,
    show (1 + -h / 2) / (1 - -h / 2) * ((1 + h / 2) / (1 - h / 2)) = 1 by
      rw [show 1 + -h / 2 = 1 - h / 2 by ring, show 1 - -h / 2 = 1 + h / 2 by ring,
        div_mul_div_cancel₀ h2, div_self h1],
    one_smul]

private lemma norm_iteratedDerivWithin_three_exp_smul (y : E) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖iteratedDerivWithin 3 (fun s ↦ Real.exp s • y) (Icc (-1 : ℝ) 1) t‖ ≤
      Real.exp 1 * ‖y‖ := by
  have hf : ContDiffOn ℝ 2 (id : E → E) univ := contDiff_id.contDiffOn
  have hγ : ∀ s ∈ Icc (-1 : ℝ) 1,
      Real.exp s • y ∈ (univ : Set E) ∧
        HasDerivAt (fun r ↦ Real.exp r • y) (id (Real.exp s • y)) s :=
    fun s _ ↦ ⟨mem_univ _, by simpa using (Real.hasDerivAt_exp s).smul_const y⟩
  have h3 := iteratedDerivWithin_three_odeSolution isOpen_univ hf (by norm_num : (-1 : ℝ) < 1)
    hγ ht
  have hode2 : odeSecondCoeff (id : E → E) = id := by
    ext x; rw [odeSecondCoeff_apply]; simp [fderiv_id]
  rw [h3, hode2]
  simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos t)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (norm_nonneg y)

/-- On any normed space `E`, `implicitMidpointLinearStep` satisfies all hypotheses of
`symmetric_secondOrder_coeff_eq_half_odeSecondCoeff` and `norm_sub_ode_le_cubic_of_symmetric`
for `y' = y` (`γ t = Real.exp t • y`) on `|h| ≤ 1`, forcing its quadratic Taylor coefficient to
equal `(1 / 2 : ℝ) • odeSecondCoeff id y` and yielding an `O(|h|^3)` local truncation error
bound. -/
theorem norm_implicitMidpointLinearStep_sub_exp_le (y : E) :
    (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • odeSecondCoeff (id : E → E) y ∧
      ∀ h, |h| ≤ 1 →
        ‖implicitMidpointLinearStep h y - Real.exp h • y‖ ≤
          (Real.exp 1 * ‖y‖ / 2 + Real.exp 1 * ‖y‖ / 6) * |h| ^ 3 := by
  let f : E → E := id
  let a : E → E := fun x ↦ (1 / 2 : ℝ) • x
  let γ : ℝ → E := fun t ↦ Real.exp t • y
  have hf : ContDiffOn ℝ 2 f univ := contDiff_id.contDiffOn
  have ha : ContinuousAt a y := (continuous_const.smul continuous_id).continuousAt
  have hγ : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ (univ : Set E) ∧ HasDerivAt γ (f (γ t)) t :=
    fun t _ ↦ ⟨mem_univ _, by simpa [γ, f] using (Real.hasDerivAt_exp t).smul_const y⟩
  have hsymm : ∀ h, |h| ≤ 1 →
      implicitMidpointLinearStep (-h) (implicitMidpointLinearStep h y) = y :=
    fun _ hh ↦ implicitMidpointLinearStep_local_symm y hh
  have hlip : ∃ Λ ≥ 0, ∀ h, |h| ≤ 1 →
      ‖(implicitMidpointLinearStep (-h) (implicitMidpointLinearStep h y) -
          implicitMidpointLinearStep h y) -
        (implicitMidpointLinearStep (-h) (γ h) - γ h)‖ ≤
        |h| * Λ * ‖implicitMidpointLinearStep h y - γ h‖ := by
    refine ⟨2, by norm_num, fun h hh ↦ ?_⟩
    have hh_mem := abs_le.mp hh
    have hid : (implicitMidpointLinearStep (-h) (implicitMidpointLinearStep h y) -
          implicitMidpointLinearStep h y) -
        (implicitMidpointLinearStep (-h) (γ h) - γ h) =
        (-h / (1 + h / 2)) • (implicitMidpointLinearStep h y - γ h) := by
      simp only [implicitMidpointLinearStep_apply]
      have hcoeff : (1 + -h / 2) / (1 - -h / 2) - 1 = -h / (1 + h / 2) := by
        have hne : 1 + h / 2 ≠ 0 := by linarith
        have hne' : 1 - -h / 2 ≠ 0 := by linarith
        have h2h : 2 + h ≠ 0 := by linarith
        field_simp [hne, hne', h2h]; ring
      rw [← hcoeff]; module
    rw [hid, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by linarith : 0 < 1 + h / 2)]
    have hdiv : |h| / (1 + h / 2) ≤ |h| * 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + h / 2)]; nlinarith [abs_nonneg h]
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  let C_Φ : ℝ := Real.exp 1 * ‖y‖ / 2
  have hCΦ_nonneg : 0 ≤ C_Φ := by positivity
  have hstep_bound : ∀ (x : E) (s : ℝ), |s| ≤ 1 →
      ‖implicitMidpointLinearStep s x - (x + s • f x + s ^ 2 • a x)‖ ≤
        (‖x‖ / 2) * |s| ^ 3 := fun x s hs ↦ by
    have hs_mem := abs_le.mp hs
    have hid : implicitMidpointLinearStep s x - (x + s • f x + s ^ 2 • a x) =
        (s ^ 3 / (4 * (1 - s / 2))) • x := by
      have hne : 1 - s / 2 ≠ 0 := by linarith
      have h2s : 2 - s ≠ 0 := by linarith
      simp only [implicitMidpointLinearStep_apply, f, a, id_eq]
      have hcoeff : (1 + s / 2) / (1 - s / 2) - (1 + s + s ^ 2 * (1 / 2)) =
          s ^ 3 / (4 * (1 - s / 2)) := by
        field_simp [hne, h2s]; ring
      rw [smul_smul, ← hcoeff]; module
    rw [hid, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by linarith : 0 < 4 * (1 - s / 2))]
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 2) (by linarith))
      (norm_nonneg x)).trans_eq (by ring)
  have hexp : ∀ h, |h| ≤ 1 →
      ‖implicitMidpointLinearStep h y - (y + h • f y + h ^ 2 • a y)‖ ≤ C_Φ * |h| ^ 3 ∧
      ‖implicitMidpointLinearStep (-h) (γ h) -
          (γ h + (-h) • f (γ h) + (-h) ^ 2 • a (γ h))‖ ≤ C_Φ * |h| ^ 3 := fun h hh ↦ by
    have hh_mem := abs_le.mp hh
    have h1e : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hγ_norm : ‖γ h‖ ≤ Real.exp 1 * ‖y‖ := by
      dsimp only [γ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos h)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh_mem.2) (norm_nonneg y)
    have hforw : ‖y‖ / 2 ≤ C_Φ := by dsimp only [C_Φ]; nlinarith [norm_nonneg y]
    have h1 := (hstep_bound y h hh).trans (mul_le_mul_of_nonneg_right hforw (by positivity))
    have hback := hstep_bound (γ h) (-h) (by simpa only [abs_neg] using hh)
    rw [abs_neg] at hback
    exact ⟨h1, hback.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C_Φ]; linarith) (by positivity))⟩
  have hM₃ : ∀ t ∈ Icc (-1 : ℝ) 1, ‖iteratedDerivWithin 3 γ (Icc (-1 : ℝ) 1) t‖ ≤
      Real.exp 1 * ‖y‖ := fun t ht ↦ norm_iteratedDerivWithin_three_exp_smul y ht
  exact ⟨symmetric_secondOrder_coeff_eq_half_odeSecondCoeff (γ := γ) isOpen_univ hf ha zero_lt_one
      (by dsimp [γ]; simp) hγ hsymm hlip ⟨C_Φ, hCΦ_nonneg, hexp⟩,
    norm_sub_ode_le_cubic_of_symmetric (γ := γ) isOpen_univ hf ha zero_lt_one hCΦ_nonneg
      (by dsimp [γ]; simp) hγ hM₃ hsymm hlip hexp⟩

/-- On any nontrivial normed space `E`, there exists a nonzero `y : E` instantiating
`implicitMidpointLinearStep_local_symm` and `norm_implicitMidpointLinearStep_sub_exp_le`. -/
theorem exists_implicitMidpointLinearStep_witness [Nontrivial E] :
    ∃ y : E, y ≠ 0 ∧
      (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • odeSecondCoeff (id : E → E) y ∧
      (∀ h, |h| ≤ 1 →
        implicitMidpointLinearStep (-h) (implicitMidpointLinearStep h y) = y ∧
        ‖implicitMidpointLinearStep h y - Real.exp h • y‖ ≤
          (Real.exp 1 * ‖y‖ / 2 + Real.exp 1 * ‖y‖ / 6) * |h| ^ 3) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  obtain ⟨ha, hcubic⟩ := norm_implicitMidpointLinearStep_sub_exp_le y
  exact ⟨y, hy, ha, fun h hh ↦ ⟨implicitMidpointLinearStep_local_symm y hh, hcubic h hh⟩⟩

/-- Scalar `ℝ` specialization of `norm_implicitMidpointLinearStep_sub_exp_le` for
`Φ_h(y) = ((1 + h / 2) / (1 - h / 2)) * y` and `y' = y` (`|h| ≤ 1`). -/
theorem norm_implicitMidpointScalar_sub_exp_le (y : ℝ) {h : ℝ} (hh : |h| ≤ 1) :
    |((1 + h / 2) / (1 - h / 2)) * y - Real.exp h * y| ≤
      (Real.exp 1 * |y| / 2 + Real.exp 1 * |y| / 6) * |h| ^ 3 := by
  simpa [implicitMidpointLinearStep_apply, smul_eq_mul, Real.norm_eq_abs] using
    (norm_implicitMidpointLinearStep_sub_exp_le y).2 h hh

/-- Forward Euler `forwardEulerStep id h y = y + h • y` fails to be time-symmetric at `h = 1`
for every `y ≠ 0` and carries a nonzero `h^2` local truncation error coefficient
`e₂ y = -(1 / 2 : ℝ) • y ≠ 0` relative to `γ h = Real.exp h • y`. -/
theorem not_isTimeSymmetric_forwardEulerLinear [Nontrivial E] :
    ∃ y : E, y ≠ 0 ∧
      forwardEulerStep (id : E → E) (-1) (forwardEulerStep (id : E → E) 1 y) ≠ y ∧
      -(1 / 2 : ℝ) • y ≠ 0 ∧
      ∃ C ≥ 0, ∀ h, |h| ≤ 1 →
        ‖forwardEulerStep (id : E → E) h y - Real.exp h • y -
            h ^ 2 • (-(1 / 2 : ℝ) • y)‖ ≤ C * |h| ^ 3 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  let γ : ℝ → E := fun t ↦ Real.exp t • y
  have hf : ContDiffOn ℝ 2 (id : E → E) univ := contDiff_id.contDiffOn
  have hγ : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ (univ : Set E) ∧ HasDerivAt γ (id (γ t)) t :=
    fun t _ ↦ ⟨mem_univ _, by simpa [γ] using (Real.hasDerivAt_exp t).smul_const y⟩
  refine ⟨y, hy, ?_, ?_, Real.exp 1 * ‖y‖ / 6, by positivity, fun h hh ↦ ?_⟩
  · have heq : forwardEulerStep (id : E → E) (-1) (forwardEulerStep (id : E → E) 1 y) = 0 := by
      simp [forwardEulerStep_apply]
    rw [heq]; exact hy.symm
  · intro h0
    have heq : -(1 / 2 : ℝ) • y = ((-1 / 2 : ℝ)) • y := by module
    rw [heq, smul_eq_zero] at h0
    rcases h0 with hhalf | hy0
    · norm_num at hhalf
    · exact hy hy0
  · have hode := norm_ode_sub_taylor_two_le isOpen_univ hf zero_lt_one hγ
      (fun t ht ↦ norm_iteratedDerivWithin_three_exp_smul y ht) hh
    have hode2y : odeSecondCoeff (id : E → E) y = y := by
      rw [odeSecondCoeff_apply]; simp [fderiv_id]
    simp only [γ, Real.exp_zero, one_smul, id_eq, hode2y] at hode
    have hsplit : forwardEulerStep (id : E → E) h y - Real.exp h • y -
          h ^ 2 • (-(1 / 2 : ℝ) • y) =
        -(Real.exp h • y - (y + h • y + (h ^ 2 / 2) • y)) := by
      rw [forwardEulerStep_apply, id_eq]; module
    rw [hsplit, norm_neg]; exact hode

end Witnesses

end NumericalAnalysis
