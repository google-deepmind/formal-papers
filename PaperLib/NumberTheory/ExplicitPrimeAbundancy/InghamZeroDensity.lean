module
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFourthMoment
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic
/-! # Ingham's Zero-Density Theorem for the Riemann Zeta Function
Proves `N(σ, T) ≪ T^(3(1 - σ)/(2 - σ)) (log T)^7` for `1/2 ≤ σ ≤ 1` and `T ≥ 3`.
## Main declarations
- `RiemannZeta.exists_ingham_zero_density`: `N(σ, T) ≤ C * T^(3(1 - σ)/(2 - σ)) * (Real.log T)^7`.
## References
- SeungJu Lee, *The Hardy-Littlewood asymptotic for prime pairs of fixed even difference from a
  uniform zeta-ratios conjecture*, arXiv:2610.32672 (2026) (CC BY 4.0). -/
open scoped Real Topology ArithmeticFunction ArithmeticFunction.Moebius LSeries.notation
open Complex Filter MeasureTheory Set Finset
namespace RiemannZeta
/-! ### Section 1: Parametric Mellin Contour Shift and Zero-Detection Dichotomy -/
private lemma ingham_T_basics {T : ℝ} (hT : Real.exp 200 ≤ T) :
    0 < T ∧ (1 : ℝ) ≤ T ∧ 200 ≤ Real.log T ∧ 0 < Real.log T := by
  have hlogT : 200 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 200) hT
  exact ⟨(Real.exp_pos 200).trans_le hT, by linarith [Real.add_one_le_exp 200], hlogT, by linarith⟩
private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
private lemma ingham_params_bounds {T σ : ℝ} (hT : Real.exp 200 ≤ T)
    (hσ_lo : (1 / 2 : ℝ) + (Real.log T)⁻¹ ≤ σ) (hσ_hi : σ ≤ 1) :
    1 ≤ Nat.floor (T ^ (1 / (2 - σ))) ∧ (Nat.floor (T ^ (1 / (2 - σ))) : ℝ) ≤ T ∧
    T ^ (1 / (2 - σ)) / 2 ≤ (Nat.floor (T ^ (1 / (2 - σ))) : ℝ) ∧
    0 < T ^ (3 / (2 * (2 - σ))) / Real.log T ∧ 16 ≤ T ^ (3 / (2 * (2 - σ))) / Real.log T ∧
    T ^ (3 / (2 * (2 - σ))) / Real.log T ≤ T ^ (3 / 2 : ℝ) ∧
    (Nat.ceil (8 * (T ^ (3 / (2 * (2 - σ))) / Real.log T) * Real.log T) : ℝ) ≤
      9 * T ^ (3 / (2 * (2 - σ))) ∧
    (Nat.ceil (8 * (T ^ (3 / (2 * (2 - σ))) / Real.log T) * Real.log T) : ℝ) ≤ T ^ (3 : ℕ) := by
  let logT : ℝ := Real.log T; let X : ℝ := T ^ (1 / (2 - σ))
  let Y : ℝ := T ^ (3 / (2 * (2 - σ))) / logT; let U : ℕ := Nat.ceil (8 * Y * logT)
  obtain ⟨hT_pos, hT_ge1, hL_ge, hL_pos⟩ := ingham_T_basics hT
  have hinv_pos : 0 < (Real.log T)⁻¹ := inv_pos.mpr hL_pos
  have h100 : Real.exp 100 ≤ T ^ (2 / 3 : ℝ) := by
    rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hX_ge : Real.exp 100 ≤ X := h100.trans
    (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by rw [le_div_iff₀ (by linarith)]; linarith))
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have hY_ge16 : (16 : ℝ) ≤ Y := by
    have hlog_le : logT ≤ T ^ (1 / 2 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by dsimp only [logT]; linarith)
        (by linarith [Real.add_one_le_exp (logT / 4)] : logT / 4 + 1 ≤ Real.exp (logT / 4)) 2
      rw [← Real.exp_natCast_mul, show Real.exp (((2 : ℕ) : ℝ) * (logT / 4)) = T ^ (1 / 2 : ℝ) by
        rw [Real.rpow_def_of_pos hT_pos]; push_cast; congr 1; ring] at h1; nlinarith
    have hT12_ge : (16 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hT_pos]; linarith
        [Real.add_one_le_exp 100, Real.exp_le_exp.mpr (by linarith : (100 : ℝ) ≤ logT * (1 / 2))]
    have hTY_ge : T ≤ T ^ (3 / (2 * (2 - σ))) := (Real.rpow_one T).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by rw [le_div_iff₀ (by linarith)]; linarith))
    have hsqT : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    dsimp only [Y, logT] at hlog_le ⊢; rw [le_div_iff₀ hL_pos]; nlinarith
  have hU_le_9TY : (U : ℝ) ≤ 9 * T ^ (3 / (2 * (2 - σ))) := by
    have hge1 : 1 ≤ T ^ (3 / (2 * (2 - σ))) :=
      Real.one_le_rpow hT_ge1 (div_nonneg (by norm_num) (by linarith))
    have h8 : 8 * Y * logT = 8 * T ^ (3 / (2 * (2 - σ))) := by
      dsimp only [Y]; rw [mul_assoc, div_mul_cancel₀ _ hL_pos.ne']
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 8 * Y * logT by positivity)]
  have hU_le_T3 : (U : ℝ) ≤ T ^ (3 : ℕ) := by
    have h9_le : (9 : ℝ) ≤ T ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hT_pos]; linarith
        [Real.add_one_le_exp 300, Real.exp_le_exp.mpr (by linarith : (300 : ℝ) ≤ logT * (3 / 2))]
    have hpow_le : T ^ (3 / (2 * (2 - σ))) ≤ T ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le
      hT_ge1 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    exact (hU_le_9TY.trans (mul_le_mul h9_le hpow_le (by positivity) (by positivity))).trans_eq
      (by rw [← Real.rpow_add hT_pos, ← Real.rpow_natCast]; congr 1; norm_num)
  exact ⟨Nat.le_floor (by push_cast; linarith [hX_ge, Real.add_one_le_exp 100]),
    (Nat.floor_le (by positivity)).trans ((Real.rpow_le_rpow_of_exponent_le hT_ge1
      (div_le_one_of_le₀ (by linarith) (by linarith))).trans_eq (Real.rpow_one T)),
    by linarith [Nat.sub_one_lt_floor X, hX_ge, Real.add_one_le_exp 100], hY_pos, hY_ge16,
    (div_le_self (by positivity) (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hT_ge1
      (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)), hU_le_9TY, hU_le_T3⟩
private lemma exists_one_add_rpow_mul_exp_neg_le_ingham (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ A * Real.exp (-c * x) ≤ C := by
  let n : ℕ := Nat.ceil A; refine ⟨(2 : ℝ) ^ n * (1 + (n.factorial : ℝ) / c ^ n), by positivity, ?_⟩
  intro x hx; have h12 : (1 + x) ^ A ≤ (2 : ℝ) ^ n * (1 + x ^ n) :=
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)).trans_eq
      (Real.rpow_natCast _ n)).trans (by
        rcases le_or_gt x 1 with hx1 | hx1
        · have := pow_le_pow_left₀ (by linarith) (by linarith : 1 + x ≤ 2) n
          nlinarith [pow_nonneg hx n, pow_pos (by norm_num : (0 : ℝ) < 2) n]
        · have h1x := pow_le_pow_left₀ (by linarith) (by linarith : 1 + x ≤ 2 * x) n
          rw [mul_pow] at h1x; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
  have hxn : x ^ n * Real.exp (-c * x) ≤ (n.factorial : ℝ) / c ^ n := by
    have hpow := Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx) n
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hpow
    rw [show -c * x = -(c * x) by ring, Real.exp_neg, le_div_iff₀ (pow_pos hc n),
      mul_right_comm, mul_inv_le_iff₀ (Real.exp_pos _)]
    nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]
  have hexp_le1 : Real.exp (-c * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-c * x), pow_pos (by norm_num : (0 : ℝ) < 2) n,
    show ((2 : ℝ) ^ n * (1 + x ^ n)) * Real.exp (-c * x) =
      (2 : ℝ) ^ n * (Real.exp (-c * x) + x ^ n * Real.exp (-c * x)) by ring]
private lemma exists_norm_Gamma_strip_mul_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 → w ≠ 0 →
      ‖Complex.Gamma w‖ ≤ C * ‖w‖⁻¹ * Real.exp (-|w.im|) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 3) (by norm_num)
  let c₀ : ℝ := π / 2 - 1; obtain ⟨Cp, hCp, hpoly⟩ := exists_one_add_rpow_mul_exp_neg_le_ingham 3
    (c := c₀) (by have := Real.pi_gt_three; dsimp only [c₀]; linarith)
  refine ⟨c₂ * Cp, by positivity, fun w hlo hhi hw0 ↦ ?_⟩
  have hst1 := (hst (w + 1) (by simp; linarith) (by simp; linarith)).2
  simp only [add_im, one_im, add_zero] at hst1
  rw [show Complex.Gamma w = Complex.Gamma (w + 1) / w by
    rw [Complex.Gamma_add_one w hw0, mul_div_cancel_left₀ _ hw0], norm_div, div_eq_mul_inv]
  have hexp_c0 : Real.exp (-c₀ * |w.im|) * Real.exp (-|w.im|) = Real.exp (-π * |w.im| / 2) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c₀]; ring
  have h1 : ‖Complex.Gamma (w + 1)‖ * ‖w‖⁻¹ ≤
      (c₂ * (1 + |w.im|) ^ (3 : ℝ) * (Real.exp (-c₀ * |w.im|) * Real.exp (-|w.im|))) * ‖w‖⁻¹ := by
    rw [hexp_c0]
    exact mul_le_mul_of_nonneg_right (hst1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im])
        (by simp; linarith)) hc₂.le) (Real.exp_pos _).le)) (by positivity)
  dsimp only [c₀] at h1; have := hpoly |w.im| (abs_nonneg _)
  nlinarith [show 0 ≤ c₂ * ‖w‖⁻¹ * Real.exp (-|w.im|) by positivity, show (c₂ * (1 + |w.im|) ^
    (3 : ℝ) * (Real.exp (-(π / 2 - 1) * |w.im|) * Real.exp (-|w.im|))) * ‖w‖⁻¹ = c₂ * ((1 +
      |w.im|) ^ (3 : ℝ) * Real.exp (-(π / 2 - 1) * |w.im|)) * ‖w‖⁻¹ * Real.exp (-|w.im|) by ring]
private lemma differentiable_mollifierDirichlet_shift (X₀ : ℕ) (ρ : ℂ) :
    Differentiable ℂ fun w : ℂ ↦ mollifierDirichlet X₀ (w + ρ) :=
  Differentiable.fun_sum (u := Finset.Icc 1 X₀) fun m hm ↦ by
    rw [Finset.mem_Icc] at hm; exact (Differentiable.const_cpow
      (differentiable_id.add_const ρ).neg (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).const_mul _
private lemma residues_mellin_mollifier_strip {X₀ : ℕ} {Y : ℝ} (hY : 0 < Y) {ρ : ℂ}
    (hζρ : riemannZeta ρ = 0) (hρ1 : ρ ≠ 1) (hρre : ρ.re < 1) :
    let G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
    TauCeti.Contour.residue G 0 = 0 ∧ TauCeti.Contour.residue G (1 - ρ) =
      (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 := by
  intro G; have hpow_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (Y : ℂ) ^ w) z := fun z ↦
    (Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.mpr hY.ne'))).analyticAt
      z; have hM_an := (differentiable_mollifierDirichlet_shift X₀ ρ).analyticAt
  have hGamma_an_pos : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ Complex.Gamma z := fun z hz ↦
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with u hu
      exact Complex.differentiableAt_Gamma u fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hG0_an : AnalyticAt ℂ (fun w : ℂ ↦ (Y : ℂ) ^ w * Complex.Gamma (w + 1) *
      riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)) 0 :=
    (((hpow_an 0).mul ((hGamma_an_pos 1 (by simp)).comp_of_eq (analyticAt_id.add analyticAt_const)
      (zero_add 1))).mul (Complex.analyticAt_iff_eventually_differentiableAt.mpr (by
        filter_upwards [((isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds
          (by change (0 : ℂ) + ρ ≠ 1; rw [zero_add]; exact hρ1))] with w hw
        exact (differentiableAt_riemannZeta hw).comp w (differentiableAt_id.add
          (differentiableAt_const ρ))))).mul (hM_an 0)
  have hmero0 : MeromorphicAt G 0 := ((analyticAt_id.sub
    (analyticAt_const (v := (0 : ℂ)))).meromorphicAt.inv.mul hG0_an.meromorphicAt).congr (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      dsimp only [G, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, id_eq]
      rw [sub_zero, Complex.Gamma_add_one w hw]; field_simp [hw])
  have hnum_an : AnalyticAt ℂ (fun w : ℂ ↦ (Y : ℂ) ^ w * Complex.Gamma w *
      riemannZeta₁ (w + ρ) * mollifierDirichlet X₀ (w + ρ)) (1 - ρ) :=
    (((hpow_an (1 - ρ)).mul (hGamma_an_pos (1 - ρ) (by simp [hρre]))).mul
      ((analyticAt_riemannZeta₁ 1).comp_of_eq (analyticAt_id.add (analyticAt_const (v := ρ)))
        (sub_add_cancel 1 ρ))).mul (hM_an (1 - ρ))
  have hmero1 : MeromorphicAt G (1 - ρ) := (((analyticAt_id.sub
    (analyticAt_const (v := 1 - ρ))).meromorphicAt.inv).mul hnum_an.meromorphicAt).congr (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 1 - ρ)
      dsimp only [G, Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, id_eq]
      rw [riemannZeta_eq_inv_sub_mul (fun h ↦ hw (by linear_combination h)),
        show w + ρ - 1 = w - (1 - ρ) by ring]; ring)
  have ht0 : Tendsto (fun w : ℂ ↦ (w - 0) * G w) (𝓝[≠] 0) (𝓝 0) :=
    (by simpa [hζρ] using hG0_an.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)) :
      Tendsto (fun w : ℂ ↦ (Y : ℂ) ^ w * Complex.Gamma (w + 1) *
        riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)) (𝓝[≠] 0) (𝓝 0)).congr' (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      dsimp only [G]; rw [sub_zero, Complex.Gamma_add_one w hw]; ring)
  have ht1 : Tendsto (fun w : ℂ ↦ (w - (1 - ρ)) * G w) (𝓝[≠] (1 - ρ))
      (𝓝 ((Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1)) :=
    (by simpa [sub_add_cancel, riemannZeta₁_one] using
      hnum_an.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {1 - ρ}ᶜ)) :
      Tendsto (fun w : ℂ ↦ (Y : ℂ) ^ w * Complex.Gamma w *
        riemannZeta₁ (w + ρ) * mollifierDirichlet X₀ (w + ρ)) (𝓝[≠] (1 - ρ))
        (𝓝 ((Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1))).congr' (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 1 - ρ)
      dsimp only [G]; rw [riemannZeta_eq_inv_sub_mul (fun h ↦ hw (by linear_combination h)),
        show w + ρ - 1 = w - (1 - ρ) by ring]; field_simp [sub_ne_zero.mpr hw])
  exact ⟨TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero0 ht0,
    TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero1 ht1⟩
private lemma norm_Gamma_neg_re_le {CΓ u v : ℝ} (hCΓ : 0 < CΓ)
    (hΓ : ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 → w ≠ 0 →
      ‖Complex.Gamma w‖ ≤ CΓ * ‖w‖⁻¹ * Real.exp (-|w.im|))
    (hu_lo : (-1 / 2 : ℝ) < u) (hu_neg : u < 0) :
    ‖Complex.Gamma ((u : ℂ) + (v : ℂ) * I)‖ ≤ CΓ * (-u)⁻¹ * Real.exp (-|v|) := by
  let w : ℂ := (u : ℂ) + (v : ℂ) * I
  have h := hΓ w (by simp [w]; linarith) (by simp [w]; linarith)
    (fun h ↦ hu_neg.ne (by simpa [w] using congrArg Complex.re h))
  have habs : -u ≤ ‖w‖ :=
    (abs_of_neg hu_neg).symm.trans_le (by simpa [w] using Complex.abs_re_le_norm w)
  have hinv : ‖w‖⁻¹ ≤ (-u)⁻¹ := inv_anti₀ (by linarith) habs
  rw [show |w.im| = |v| by simp [w]] at h; exact h.trans (by gcongr)
private lemma mellin_mollifier_contour_shift_strip {X₀ : ℕ} {Y : ℝ} (hY : 0 < Y) {ρ : ℂ}
    (hζρ : riemannZeta ρ = 0) (hρ_lo : (1 / 2 : ℝ) < ρ.re) :
    let G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
    HasSum (fun n : ℕ ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ))
      ((Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 +
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I)) := by
  intro G; have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hρ_lt1; linarith
  let u₀ : ℝ := 1 / 2 - ρ.re; let f : ℕ → ℂ := fun n ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ)
  have hu₀_lo : (-1 / 2 : ℝ) < u₀ := by dsimp only [u₀]; linarith
  have hu₀_neg : u₀ < 0 := by dsimp only [u₀]; linarith
  have hterm_eq : ∀ (w : ℂ) (n : ℕ),
      LSeries.term f w n = LSeries.term (mollifierConv X₀) (w + ρ) n := fun w n ↦ by
    rcases eq_or_ne n 0 with rfl | hn; · simp [LSeries.term]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term, hn, ↓reduceIte, f, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)]
  have hhasSum := TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries (f := f) (by simp [f])
    (by norm_num : (0 : ℝ) < 2) (((LSeries_mollifierConv_eq (X₀ := X₀) (s := (2 : ℂ) + ρ)
      (by simp; linarith)).1).congr fun n ↦ (hterm_eq 2 n).symm) (inv_pos.mpr hY)
  let c2pi : ℂ := ((2 * π : ℝ) : ℂ)⁻¹
  have hmel_eq : mellinInv 2 (fun w ↦ Complex.Gamma w * LSeries f w) Y⁻¹ =
      c2pi * ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) := by
    rw [mellinInv, Complex.real_smul, one_div, ofReal_inv]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have hLw : LSeries f ((2 : ℂ) + (v : ℂ) * I) = riemannZeta ((2 : ℂ) + (v : ℂ) * I + ρ) *
        mollifierDirichlet X₀ ((2 : ℂ) + (v : ℂ) * I + ρ) := by
      rw [LSeries, tsum_congr (hterm_eq ((2 : ℂ) + (v : ℂ) * I)), ← LSeries,
        (LSeries_mollifierConv_eq X₀ (by simp; linarith)).2]
    have hYpow : ((Y⁻¹ : ℝ) : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I)) =
        (Y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (inv_pos.mpr hY).ne'),
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hY.ne'), ← Complex.ofReal_log
        (inv_pos.mpr hY).le, ← Complex.ofReal_log hY.le, Real.log_inv]; push_cast; ring_nf
    simp only [smul_eq_mul, G]; rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hYpow, hLw]; ring
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_mul_norm_le
  have hG_diffAt : ∀ w : ℂ, (-3 / 4 : ℝ) < w.re → w.re < 3 → w ≠ 0 → w ≠ 1 - ρ →
      DifferentiableAt ℂ G w := fun w _ _ hw0 hw1ρ ↦
    (((Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.mpr hY.ne'))) w).mul
      (Complex.differentiableAt_Gamma w fun m h ↦ by
        have hre : w.re = -(m : ℝ) := by simpa using congrArg Complex.re h
        rcases m with _ | m; · exact hw0 (by simpa using h)
        · linarith [show (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos m])).mul
      (DifferentiableAt.comp (g := riemannZeta) (f := fun z : ℂ ↦ z + ρ) w
        (differentiableAt_riemannZeta fun h ↦ hw1ρ (by linear_combination h))
        (differentiableAt_id.add (differentiableAt_const ρ))) |>.mul
      ((differentiable_mollifierDirichlet_shift X₀ ρ) w)
  have hG_cont_line : ∀ u : ℝ, (-1 / 2 : ℝ) < u → u < 3 → u ≠ 0 → u ≠ 1 - ρ.re →
      Continuous fun v : ℝ ↦ G ((u : ℂ) + (v : ℂ) * I) := fun u hu0 _ hu_nz hu1 ↦
    continuous_iff_continuousAt.mpr fun v ↦ ContinuousAt.comp
      (f := fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I)
      (hG_diffAt ((u : ℂ) + (v : ℂ) * I) (by simp; linarith) (by simp; linarith)
        (fun h ↦ hu_nz (by simpa using congrArg Complex.re h))
        (fun h ↦ hu1 (by have := congrArg Complex.re h; simp at this; linarith))).continuousAt
      (by fun_prop : Continuous fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I).continuousAt
  have hG2 : Continuous fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
    simpa only [ofReal_ofNat] using
      hG_cont_line 2 (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hInt_right : Integrable fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
    refine ((integrable_exp_neg_abs_mul zero_lt_one).const_mul (Y ^ (2 : ℝ) * CΓ * 2 *
      (2 * Real.sqrt (X₀ : ℝ)))).mono' hG2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    let w : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-|v|) := by
      have h := hΓ w (by simp [w]; norm_num) (by simp [w])
        (fun h ↦ by have := congrArg Complex.re h; simp [w] at this)
      rw [show |w.im| = |v| by simp [w]] at h
      exact h.trans (by gcongr; exact mul_le_of_le_one_right hCΓ.le (inv_le_one_of_one_le₀
        (by have := Complex.abs_re_le_norm w; simp [w] at this; linarith)))
    have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ 2 := by
      have : 1 / ((w + ρ).re - 1) ≤ 1 := by
        rw [div_le_one (by simp [w]; linarith [hρ_lo])]; simp [w]; linarith [hρ_lo]
      linarith [norm_riemannZeta_le_one_add_inv
        (by simp [w]; linarith [hρ_lo] : (1 : ℝ) < (w + ρ).re)]
    dsimp only [G]; rw [norm_mul, norm_mul, norm_mul, show -(1 : ℝ) * |v| = -|v| by ring,
      show ‖(Y : ℂ) ^ w‖ = Y ^ (2 : ℝ) by rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [w]]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hG_bd (by positivity)) hζ_bd
      (norm_nonneg _) (by positivity)) (norm_mollifierDirichlet_le_two_sqrt (by simp; linarith))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hInt_left : Integrable fun v : ℝ ↦ G ((u₀ : ℂ) + (v : ℂ) * I) := by
    refine ((integrable_norm_riemannZeta_half_mul_exp ρ.im).const_mul (Y ^ u₀ * (CΓ * (-u₀)⁻¹) *
      (2 * Real.sqrt (X₀ : ℝ)))).mono' (hG_cont_line u₀ hu₀_lo (by linarith) hu₀_neg.ne
      (by dsimp only [u₀]; linarith)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    let w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
    let sv : ℂ := ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I
    dsimp only [G]; rw [norm_mul, norm_mul, norm_mul,
      show ‖(Y : ℂ) ^ w‖ = Y ^ u₀ by rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [w],
      show w + ρ = sv by apply Complex.ext <;> simp [w, sv, u₀]; ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (norm_Gamma_neg_re_le (v := v) hCΓ hΓ hu₀_lo hu₀_neg) (Real.rpow_pos_of_pos hY u₀).le)
      (norm_nonneg _)) (norm_mollifierDirichlet_le_two_sqrt (X₀ := X₀) (s := sv) (by simp [sv]))
      (norm_nonneg _) (by have : 0 < (-u₀)⁻¹ := inv_pos.mpr (by linarith); positivity)).trans_eq
      (by ring)
  let res : ℂ := (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1
  obtain ⟨hres0, hres1⟩ := residues_mellin_mollifier_strip hY hζρ hρ1 hρ_lt1
  have hrect_eq : ∀ R : ℝ, |ρ.im| + 2 ≤ R → c2pi * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      c2pi * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) -
      (2 * (π : ℂ) * I)⁻¹ * ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
        (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I))) = res := fun R hR ↦ by
    let z_bl : ℂ := (u₀ : ℂ) + ((-R : ℝ) : ℂ) * I; let w_tr : ℂ := (2 : ℂ) + (R : ℂ) * I
    let γ := Complex.rectBoundary z_bl w_tr
    let U : Set ℂ := {w : ℂ | (-3 / 4 : ℝ) < w.re ∧ w.re < 3}; let S_sing : Finset ℂ := {0, 1 - ρ}
    have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun w hw ↦ by
      rw [Complex.Rectangle, Complex.mem_reProdIm, show z_bl.re = u₀ by simp [z_bl],
        show w_tr.re = 2 by simp [w_tr], Set.uIcc_of_le (by linarith)] at hw
      exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hG_diff : DifferentiableOn ℂ G (U \ (S_sing : Set ℂ)) := fun w ⟨hwU, hwS⟩ ↦
      (hG_diffAt w hwU.1 hwU.2 (fun h ↦ hwS (Finset.mem_coe.mpr (by rw [h]; simp [S_sing])))
        (fun h ↦ hwS (Finset.mem_coe.mpr (by rw [h]; simp [S_sing])))).differentiableWithinAt
    have hρim_lt : -R < ρ.im ∧ ρ.im < R := abs_lt.mp (by linarith : |ρ.im| < R)
    have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_sing : Set ℂ) := by
      intro s hs hmem; rw [Complex.frontier_rectangle, show z_bl.re = u₀ by simp [z_bl],
        show w_tr.re = 2 by simp [w_tr], show z_bl.im = -R by simp [z_bl],
        show w_tr.im = R by simp [w_tr], Set.uIcc_of_le (by linarith),
        Set.uIcc_of_le (by linarith [abs_nonneg ρ.im])] at hs
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> simp only [Set.mem_union, Complex.mem_reProdIm,
        Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc, zero_re, zero_im, sub_re,
        one_re, sub_im, one_im, zero_sub] at hs <;>
        rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [abs_nonneg ρ.im]
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)) hG_diff
      (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
      (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have hw0 : TauCeti.Contour.windingNumber γ 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one ⟨⟨by simp [z_bl]; linarith, by simp [w_tr]⟩,
        ⟨by simp [z_bl]; linarith [abs_nonneg ρ.im], by simp [w_tr]; linarith [abs_nonneg ρ.im]⟩⟩
    have hw1 : TauCeti.Contour.windingNumber γ 0 4 (1 - ρ) = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one ⟨⟨by simp [z_bl]; linarith,
        by simp [w_tr]; linarith⟩, ⟨by simp [z_bl]; linarith, by simp [w_tr]; linarith⟩⟩
    have hsum_res : ∑ s ∈ S_sing, TauCeti.Contour.windingNumber γ 0 4 s *
        TauCeti.Contour.residue G s = res := by
      dsimp only [S_sing]; rw [Finset.sum_pair fun h ↦ hρ1 (sub_eq_zero.mp h.symm).symm,
        hw0, hw1, one_mul, one_mul]; dsimp only [G, res]; rw [hres0, hres1, zero_add]
    have hrect_int := Complex.integral_rectBoundary (hG_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
    change _ = 2 * (π : ℂ) * I * ∑ s ∈ S_sing, TauCeti.Contour.windingNumber γ 0 4 s *
      TauCeti.Contour.residue G s at hres_thm
    simp only [z_bl, w_tr, smul_eq_mul] at hres_thm hrect_int hsum_res
    norm_num at hres_thm hrect_int hsum_res; rw [hrect_int, hsum_res] at hres_thm
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hres_thm
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero), one_mul] at hmul
    rw [← hmul]; dsimp only [c2pi]; simp only [ofReal_mul, ofReal_ofNat]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; norm_num
    simp only [mul_comm _ I, sub_eq_add_neg, mul_add, mul_neg]; abel
  obtain ⟨Cζ, A, hCζ, hA, hζ_st⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) 3
  obtain ⟨Ce, hCe, hpoly_A⟩ :=
    exists_one_add_rpow_mul_exp_neg_le_ingham A (c := 1 / 2) (by norm_num)
  have hhor_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn; let K_hor : ℝ :=
      max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A * Ce
    have hbd : ∀ᶠ R : ℝ in atTop, ‖∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤
        ((2 - u₀) * K_hor) * Real.exp (-R / 2) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * |ρ.im| + 4)] with R hR
      have hR_pos : 0 < R := by linarith [abs_nonneg ρ.im]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K_hor * Real.exp (-R / 2))
        fun u hu ↦ ?_).trans (by rw [abs_of_nonneg (by linarith)]; ring_nf; exact le_rfl)
      rw [Set.uIoc_of_le (by linarith)] at hu; let w : ℂ := (u : ℂ) + ((sgn * R : ℝ) : ℂ) * I
      have hw_im : |w.im| = R := by simp [w, abs_mul, hsgn, abs_of_pos hR_pos]
      have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im; linarith
      have hinv_w : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀
        (by have := Complex.abs_im_le_norm w; linarith [abs_nonneg ρ.im])
      have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-R) :=
        (hΓ w (by simp [w]; linarith [hu.1]) (by simp [w]; linarith [hu.2]) hw_ne).trans
          (by rw [hw_im]; gcongr; exact mul_le_of_le_one_right hCΓ.le hinv_w)
      have hwρ_im_ge : 1 ≤ |(w + ρ).im| := by
        have h2 := abs_sub_abs_le_abs_sub (sgn * R) (-ρ.im)
        rw [sub_neg_eq_add, abs_neg, abs_mul, hsgn, one_mul, abs_of_pos hR_pos] at h2
        simp [w]; linarith
      have hwρ_im_le : 1 + |(w + ρ).im| ≤ 2 * (1 + R) := by
        have h2 : |sgn * R + ρ.im| ≤ R + |ρ.im| := (abs_add_le _ _).trans_eq
          (by rw [abs_mul, hsgn, one_mul, abs_of_pos hR_pos])
        simp [w]; linarith [abs_nonneg ρ.im]
      have hwρ_re_ge : (1 / 2 : ℝ) ≤ (w + ρ).re := by
        have hu_lo : u₀ < u := hu.1; dsimp only [u₀] at hu_lo; simp [w]; linarith
      have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ Cζ * ((2 : ℝ) ^ A * (1 + R) ^ A) :=
        (hζ_st (w + ρ) hwρ_re_ge (by simp [w]; linarith [hu.2]) hwρ_im_ge).trans
          (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) hwρ_im_le hA).trans_eq
            (Real.mul_rpow (by norm_num) (by linarith))) hCζ.le)
      have hpow_bd : ‖(Y : ℂ) ^ w‖ ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, show w.re = u by simp [w]]
        rcases le_or_gt 1 Y with hY1 | hY1
        · exact (Real.rpow_le_rpow_of_exponent_le hY1 hu.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hY hY1.le hu.1.le).trans (le_max_left _ _)
      have he_rpow : (1 + R) ^ A * Real.exp (-R) ≤ Ce * Real.exp (-R / 2) := by
        rw [show Real.exp (-R) = Real.exp (-(1 / 2 : ℝ) * R) * Real.exp (-R / 2) by
          rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hpoly_A R hR_pos.le) (Real.exp_pos _).le
      have hm_bd := norm_mollifierDirichlet_le_two_sqrt (X₀ := X₀) hwρ_re_ge
      dsimp only [G, K_hor]; rw [norm_mul, norm_mul, norm_mul]
      have hprod := (mul_le_mul (mul_le_mul (mul_le_mul hpow_bd hG_bd (norm_nonneg _)
        (by positivity)) hζ_bd (norm_nonneg _) (by positivity)) hm_bd (norm_nonneg _)
        (by positivity)).trans_eq (by ring :
          max (Y ^ u₀) (Y ^ (2 : ℝ)) * (CΓ * Real.exp (-R)) *
            (Cζ * ((2 : ℝ) ^ A * (1 + R) ^ A)) * (2 * Real.sqrt (X₀ : ℝ)) =
            ((1 + R) ^ A * Real.exp (-R)) * (max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ *
              (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A))
      exact hprod.trans ((mul_le_mul_of_nonneg_right he_rpow (by positivity)).trans_eq (by ring))
    exact squeeze_zero_norm' hbd (by simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (by norm_num))).const_mul _)
  have htop : Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhor_zero 1 (by norm_num)
  have hbot : Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhor_zero (-1) (by norm_num)
  have hshift_eq : c2pi * (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) =
      res + c2pi * (∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I)) := by
    have h := tendsto_nhds_unique ((((MeasureTheory.intervalIntegral_tendsto_integral hInt_right
      tendsto_neg_atTop_atBot tendsto_id).const_mul c2pi).sub
      ((MeasureTheory.intervalIntegral_tendsto_integral hInt_left
      tendsto_neg_atTop_atBot tendsto_id).const_mul c2pi)).sub
      ((htop.sub hbot).const_mul ((2 * (π : ℂ) * I)⁻¹))) (tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop (|ρ.im| + 2)] with R hR
        simpa only [id_eq] using (hrect_eq R hR).symm))
    simp only [sub_zero, mul_zero] at h; linear_combination h
  rw [hmel_eq, hshift_eq, show (u₀ : ℂ) = ((1 / 2 - ρ.re : ℝ) : ℂ) by rfl] at hhasSum
  exact hhasSum.congr_fun fun n ↦ by dsimp only [f]; rw [div_eq_mul_inv]
private lemma hasSum_mellin_tail_bound_ingham {X₀ U : ℕ} {T Y : ℝ} {ρ : ℂ} {S : ℂ}
    (hT : Real.exp 200 ≤ T) (hY_ge16 : 16 ≤ Y) (hY_le : Y ≤ T ^ (3 / 2 : ℝ))
    (hU : 8 * Y * Real.log T ≤ (U : ℝ)) (hρ_re : 0 ≤ ρ.re)
    (hsum : HasSum (fun n : ℕ ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ) *
      (Real.exp (-(n : ℝ) / Y) : ℂ)) S) : ‖S - ∑ n ∈ Finset.range (U + 1),
      mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ ≤ 1 / 8 := by
  obtain ⟨hT_pos, _, hlogT_ge, _⟩ := ingham_T_basics hT; let logT : ℝ := Real.log T
  have hY_pos : 0 < Y := by linarith
  let term : ℕ → ℂ := fun n ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
  have htail_hasSum : HasSum (fun k : ℕ ↦ term (U + 1 + k))
      (S - ∑ n ∈ Finset.range (U + 1), term n) := ((hasSum_nat_add_iff' (U + 1)).mpr
      hsum).congr_fun fun k ↦ by dsimp only [term]; rw [add_comm (U + 1) k]
  let r : ℝ := Real.exp (-(1 : ℝ) / (2 * Y)); have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have h1mr : 1 / (4 * Y) ≤ 1 - r := by
    have hinv : r ≤ 1 / (1 + (2 * Y)⁻¹) := by
      dsimp only [r]; rw [show -(1 : ℝ) / (2 * Y) = -((2 * Y)⁻¹) by ring, one_div]
      exact exp_neg_le_inv_one_add (by positivity)
    have h4 : 1 / (4 * Y) ≤ 1 - 1 / (1 + (2 * Y)⁻¹) := by
      rw [sub_div' (by positivity : 1 + (2 * Y)⁻¹ ≠ 0),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 * Y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [show 4 * Y * (2 * Y)⁻¹ = 2 by field_simp [hY_pos.ne']; ring]
    linarith
  have hterm_tail : ∀ k : ℕ, ‖term (U + 1 + k)‖ ≤
      (2 * Y * Real.exp (-(U : ℝ) / (2 * Y))) * r ^ k := fun k ↦ by
    let n : ℕ := U + 1 + k; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hconv_le : ‖mollifierConv X₀ n‖ ≤ (n : ℝ) :=
      (norm_mollifierConv_le_iterDivCount X₀ n).trans (by exact_mod_cast iterDivCount_two_le n)
    have hnpow : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have hue : (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y)) ≤ 2 * Y := by
      have h1 : (n : ℝ) / (2 * Y) * Real.exp (-((n : ℝ) / (2 * Y))) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp ((n : ℝ) / (2 * Y))]
      nlinarith [show (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y)) = (2 * Y) * ((n : ℝ) / (2 * Y) *
        Real.exp (-((n : ℝ) / (2 * Y)))) by rw [show -(n : ℝ) / (2 * Y) = -((n : ℝ) / (2 * Y))
          by ring, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]]
    have hrk : Real.exp (-(n : ℝ) / (2 * Y)) ≤ Real.exp (-(U : ℝ) / (2 * Y)) * r ^ k := by
      rw [show r ^ k = Real.exp (-(k : ℝ) / (2 * Y)) by
        dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hn_cast : (n : ℝ) = (U : ℝ) + 1 + (k : ℝ) := by dsimp only [n]; push_cast; ring
      rw [hn_cast]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < 2 * Y), show -((U : ℝ) +
        1 + (k : ℝ)) / (2 * Y) = -(U : ℝ) / (2 * Y) + -(k : ℝ) / (2 * Y) - 1 / (2 * Y) by ring]
    dsimp only [term]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le, show Real.exp (-(n : ℝ) / Y) = Real.exp (-(n : ℝ) / (2 * Y)) *
      Real.exp (-(n : ℝ) / (2 * Y)) by rw [← Real.exp_add]; congr 1; ring]
    exact (((by gcongr : ‖mollifierConv X₀ n‖ * ‖(n : ℂ) ^ (-ρ)‖ * (Real.exp (-(n : ℝ) / (2 * Y))
      * Real.exp (-(n : ℝ) / (2 * Y))) ≤ (n : ℝ) * 1 * (Real.exp (-(n : ℝ) / (2 * Y)) *
      Real.exp (-(n : ℝ) / (2 * Y)))).trans_eq (by ring)).trans ((mul_le_mul hue hrk
        (Real.exp_pos _).le (by positivity)).trans_eq (by ring)))
  have hgeom :=
    (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (2 * Y * Real.exp (-(U : ℝ) / (2 * Y)))
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖term (U + 1 + k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_tail hgeom.summable
  have hr1_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hY2 : Y ^ (2 : ℕ) ≤ T ^ (3 : ℕ) := (pow_le_pow_left₀ hY_pos.le hY_le 2).trans_eq
    (by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, ← Real.rpow_natCast]; congr 1; simp)
  have hU_div : 4 * logT ≤ (U : ℝ) / (2 * Y) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hexp_le : Real.exp (-(U : ℝ) / (2 * Y)) ≤ Real.exp (-(4 * logT)) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have htsum_bd : ‖S - ∑ n ∈ Finset.range (U + 1), term n‖ ≤
      (2 * Y * Real.exp (-(4 * logT))) / (1 - r) := by
    rw [div_eq_mul_inv, ← htail_hasSum.tsum_eq]
    exact (((norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_tail
      hgeom.summable)).trans_eq hgeom.tsum_eq).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity))
  have hdiv_le : (2 * Y * Real.exp (-(4 * logT))) / (1 - r) ≤
      8 * Y ^ (2 : ℕ) * Real.exp (-(4 * logT)) := by
    rw [div_le_iff₀ hr1_pos]; have hmul := mul_le_mul_of_nonneg_left h1mr
      (by positivity : 0 ≤ 8 * Y ^ (2 : ℕ) * Real.exp (-(4 * logT)))
    nlinarith [show 8 * Y ^ (2 : ℕ) * Real.exp (-(4 * logT)) * (1 / (4 * Y)) =
      2 * Y * Real.exp (-(4 * logT)) by field_simp [hY_pos.ne']; ring]
  have hT3_eq : Real.exp (3 * logT) = T ^ (3 : ℕ) := by
    rw [show (3 : ℝ) * logT = Real.log (T ^ (3 : ℕ)) by rw [Real.log_pow]; push_cast; rfl,
      Real.exp_log (by positivity)]
  refine ((htsum_bd.trans hdiv_le).trans ((by rw [Real.exp_add, ← mul_assoc, hT3_eq]; gcongr :
    8 * Y ^ (2 : ℕ) * Real.exp (-(4 * logT)) ≤ 8 * Real.exp (3 * logT + -(4 * logT))))).trans ?_
  linarith [Real.exp_le_exp.mpr (by linarith : 3 * logT + -(4 * logT) ≤ -64),
    exp_neg_le_inv_one_add (by norm_num : (0 : ℝ) ≤ 64)]
private lemma continuous_norm_riemannZeta_half :
    Continuous fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ :=
  Continuous.norm (continuous_iff_continuousAt.mpr fun t ↦
    (differentiableAt_riemannZeta fun h ↦ by have := congrArg Complex.re h; simp at this
      ).continuousAt.comp (by fun_prop : Continuous fun t : ℝ ↦
        ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).continuousAt)
private lemma continuous_norm_mollifierDirichlet_half (X₀ : ℕ) :
    Continuous fun t : ℝ ↦ ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖ :=
  Continuous.norm (continuous_finsetSum _ fun m hm ↦ Continuous.mul continuous_const
    ((by fun_prop : Continuous fun t : ℝ ↦ -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hm; omega)))))
private lemma exists_ingham_zero_detection_dichotomy :
    ∃ T₀ C_II : ℝ, Real.exp 200 ≤ T₀ ∧ 0 < C_II ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) + (Real.log T)⁻¹ ≤ σ → σ ≤ 1 →
        let X : ℝ := T ^ (1 / (2 - σ)); let Y : ℝ := T ^ (3 / (2 * (2 - σ))) / Real.log T
        let X₀ : ℕ := Nat.floor X; let U : ℕ := Nat.ceil (8 * Y * Real.log T)
        ∀ ρ : ℂ, riemannZeta ρ = 0 → σ ≤ ρ.re → (Real.log T) ^ 2 ≤ |ρ.im| → |ρ.im| ≤ T →
          (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X₀ U,
              (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)‖ ∨
          (1 / 4 : ℝ) ≤ C_II * Real.log T * Y ^ (1 / 2 - ρ.re) *
              ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
                ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
                Real.exp (-|v|) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_mul_norm_le
  refine ⟨max (Real.exp 200) (4 * CΓ + 1), CΓ / (2 * π), le_max_left _ _, by positivity, ?_⟩
  intro T hT σ hσ_lo hσ_hi X Y X₀ U ρ hζρ hρ_lo him_lo _
  have hT_exp : Real.exp 200 ≤ T := (le_max_left _ _).trans hT
  obtain ⟨hT_pos, hT_ge1, _, hL_pos⟩ := ingham_T_basics hT_exp; let logT : ℝ := Real.log T
  obtain ⟨hX₀_ge1, hX₀_le_T, _, hY_pos, hY_ge16, hY_le_T32, _, _⟩ :=
    ingham_params_bounds hT_exp hσ_lo hσ_hi
  change 1 ≤ X₀ at hX₀_ge1; change (X₀ : ℝ) ≤ T at hX₀_le_T
  have hX₀_le_U : X₀ ≤ U := Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans ((by
    dsimp only [X, Y, logT]; rw [mul_div_assoc', div_mul_cancel₀ _ hL_pos.ne']
    linarith [Real.rpow_pos_of_pos hT_pos (3 / (2 * (2 - σ))), Real.rpow_le_rpow_of_exponent_le
      hT_ge1 (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith :
        1 / (2 - σ) ≤ 3 / (2 * (2 - σ)))] : X ≤ 8 * Y * logT).trans (Nat.le_ceil _)))
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
  let term : ℕ → ℂ := fun n ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
  let res : ℂ := (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1
  let u₀ : ℝ := 1 / 2 - ρ.re; let sv : ℝ → ℂ := fun v ↦ (1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I
  let left_int : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, (Y : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) *
    Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) * riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
      mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)
  have hshift := mellin_mollifier_contour_shift_strip (X₀ := X₀) hY_pos hζρ
    (by linarith [inv_pos.mpr hL_pos])
  have hres_bd : ‖res‖ ≤ 1 / 4 := by
    have hG_bd : ‖Complex.Gamma (1 - ρ)‖ ≤ CΓ * Real.exp (-|ρ.im|) := by
      have h := hΓ (1 - ρ) (by simp; linarith) (by simp; linarith [hρ_lo, inv_pos.mpr hL_pos])
        (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith)
      simp only [sub_im, one_im, zero_sub, abs_neg] at h
      exact h.trans (by gcongr; exact mul_le_of_le_one_right hCΓ.le (inv_le_one_of_one_le₀
        (by have h := Complex.abs_im_le_norm (1 - ρ); simp at h
            nlinarith [(ingham_T_basics hT_exp).2.2.1])))
    have hpow_bd : ‖(Y : ℂ) ^ (1 - ρ)‖ ≤ T := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]
      have h1 := (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by simp; linarith [inv_pos.mpr hL_pos] : (1 - ρ).re ≤ 1 / 2)).trans
        (Real.rpow_le_rpow hY_pos.le hY_le_T32 (by norm_num))
      rw [← Real.rpow_mul hT_pos.le] at h1; exact h1.trans
        ((Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)).trans_eq (Real.rpow_one T))
    have hM1_bd : ‖mollifierDirichlet X₀ 1‖ ≤ T := by
      have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hX₀_le_T
      have h4 := Real.add_one_le_exp logT; rw [Real.exp_log hT_pos] at h4
      linarith [norm_mollifierDirichlet_one_le hX₀_ge1]
    have hT3_exp : T ^ (3 : ℕ) * Real.exp (-logT ^ 2) ≤ 1 := by
      rw [show T ^ (3 : ℕ) = Real.exp (3 * logT) by rw [show (3 : ℝ) * logT =
        Real.log (T ^ (3 : ℕ)) by rw [Real.log_pow]; push_cast; rfl, Real.exp_log (by
          positivity)], ← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [res]; rw [norm_mul, norm_mul]
    have h2 := (mul_le_mul (mul_le_mul hpow_bd (hG_bd.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hCΓ.le)) (norm_nonneg _) (by positivity)) hM1_bd
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hT_pos.ne'] :
        T * (CΓ * Real.exp (-logT ^ 2)) * T = (CΓ / T) * (T ^ (3 : ℕ) * Real.exp (-logT ^ 2)))
    have hCT : CΓ / T ≤ 1 / 4 :=
      (div_le_iff₀ hT_pos).mpr (by linarith [(le_max_right (Real.exp 200) (4 * CΓ + 1)).trans hT])
    linarith [mul_le_mul hCT hT3_exp (by positivity) (by norm_num)]
  let I_v : ℝ := ∫ v : ℝ, ‖riemannZeta (sv v)‖ * ‖mollifierDirichlet X₀ (sv v)‖ * Real.exp (-|v|)
  have hleft_bd : ‖left_int‖ ≤ (CΓ / (2 * π)) * logT * Y ^ (1 / 2 - ρ.re) * I_v := by
    dsimp only [left_int]; rw [norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hpt : ∀ v : ℝ, ‖(Y : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) * Complex.Gamma ((u₀ : ℂ) + (v :
        ℂ) * I) * riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
        mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ ≤ (CΓ * logT * Y ^ (1 / 2 - ρ.re)) *
        (‖riemannZeta (sv v)‖ * ‖mollifierDirichlet X₀ (sv v)‖ * Real.exp (-|v|)) := fun v ↦ by
      let w : ℂ := (u₀ : ℂ) + (v : ℂ) * I; have hinv_u : (-u₀)⁻¹ ≤ logT := by
        simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hL_pos)
          (by dsimp only [u₀]; linarith [inv_pos.mpr hL_pos] : logT⁻¹ ≤ -u₀)
      have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * logT * Real.exp (-|v|) :=
        (norm_Gamma_neg_re_le (v := v) hCΓ hΓ (by dsimp only [u₀]; linarith)
          (by dsimp only [u₀]; linarith [inv_pos.mpr hL_pos])).trans (by gcongr)
      rw [norm_mul, norm_mul, norm_mul,
        show ‖(Y : ℂ) ^ w‖ = Y ^ (1 / 2 - ρ.re) by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]; dsimp only [Y]; simp [w, u₀],
        show w + ρ = sv v by apply Complex.ext <;> simp [w, sv, u₀]; ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG_bd (by positivity)) (norm_nonneg _))
        (norm_nonneg _)).trans_eq (by ring)
    have hint_dom : Integrable fun v : ℝ ↦
        ‖riemannZeta (sv v)‖ * ‖mollifierDirichlet X₀ (sv v)‖ * Real.exp (-|v|) := by
      refine ((integrable_norm_riemannZeta_half_mul_exp ρ.im).const_mul (2 * Real.sqrt
        (X₀ : ℝ))).mono' (((continuous_norm_riemannZeta_half.comp (continuous_const.add
        continuous_id)).mul ((continuous_norm_mollifierDirichlet_half X₀).comp
        (continuous_const.add continuous_id))).mul (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ ?_); rw [Real.norm_of_nonneg (by positivity)]
      have hM := norm_mollifierDirichlet_le_two_sqrt (X₀ := X₀) (s := sv v) (by simp [sv])
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
        (by positivity)).trans_eq (by ring)
    rw [show (CΓ / (2 * π)) * logT * Y ^ (1 / 2 - ρ.re) * I_v =
        ((2 * π : ℝ))⁻¹ * ((CΓ * logT * Y ^ (1 / 2 - ρ.re)) * I_v) by ring,
      ← MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hint_dom.const_mul _) (Filter.Eventually.of_forall hpt))) (by positivity)
  have htail_bd := hasSum_mellin_tail_bound_ingham (U := U) hT_exp hY_ge16 hY_le_T32
    (Nat.le_ceil _) (by linarith [inv_pos.mpr hL_pos]) hshift
  have hfin_split : ∑ n ∈ Finset.range (U + 1), term n =
      term 1 + ∑ n ∈ Finset.Ioc X₀ U, term n := by
    rw [← Finset.sum_insert
      (fun h ↦ by rw [Finset.mem_Ioc] at h; omega : (1 : ℕ) ∉ Finset.Ioc X₀ U)]
    refine (Finset.sum_subset (Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (by omega),
      fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hn; omega)⟩)
      fun n hn hnot ↦ ?_).symm
    rw [Finset.mem_range] at hn; rw [Finset.mem_insert, Finset.mem_Ioc] at hnot; push Not at hnot
    rcases eq_or_ne n 0 with rfl | hn0; · simp [term]
    · simp [term, mollifierConv_eq_zero_of_le (by omega)
        (by by_contra hgt; have := hnot.2 (by omega); omega : n ≤ X₀)]
  have hterm1 : (7 / 8 : ℝ) ≤ ‖term 1‖ := by
    rw [show term 1 = (Real.exp (-1 / Y) : ℂ) by simp [term, mollifierConv_one hX₀_ge1],
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_div]
    have h1Y : 1 / Y ≤ 1 / 8 :=
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) hY_ge16).trans (by norm_num)
    linarith [Real.add_one_le_exp (-(1 / Y))]
  let sumI : ℂ := ∑ n ∈ Finset.Ioc X₀ U,
    (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)
  let tailE : ℂ := res + left_int - ∑ n ∈ Finset.range (U + 1), term n
  have htri : ‖term 1‖ ≤ ‖res‖ + ‖left_int‖ + ‖sumI‖ + ‖tailE‖ := by
    rw [show term 1 = res + left_int - sumI - tailE by
      dsimp only [tailE, sumI]; rw [hfin_split]; simp only [term, mul_comm, mul_left_comm]; ring]
    linarith [norm_sub_le (res + left_int - sumI) tailE,
      norm_sub_le (res + left_int) sumI, norm_add_le res left_int]
  rcases le_or_gt (1 / 4 : ℝ) ‖sumI‖ with hI | hI; · exact Or.inl hI
  · refine Or.inr ?_; by_contra hII; push Not at hII
    have hleft_lt : ‖left_int‖ < 1 / 4 := by
      dsimp only [I_v, sv] at hleft_bd; exact hleft_bd.trans_lt hII
    have htail : ‖tailE‖ ≤ 1 / 8 := htail_bd
    linarith
/-! ### Section 2: Type I Cardinality Bound via Dyadic Mean Value -/
private lemma sum_Ioc_dyadic_split_ingham {β : Type*} [AddCommMonoid β]
    (f : ℕ → β) (A numBlocks : ℕ) : ∑ n ∈ Finset.Ioc A (A * 2 ^ numBlocks), f n =
      ∑ j ∈ Finset.range numBlocks, ∑ n ∈ Finset.Ioc (A * 2 ^ j) (2 * (A * 2 ^ j)), f n := by
  induction numBlocks with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, show 2 * (A * 2 ^ k) = A * 2 ^ (k + 1) by ring]
    exact (Finset.sum_Ioc_consecutive f (Nat.le_mul_of_pos_right A (Nat.two_pow_pos k))
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))).symm
private lemma exists_ingham_dyadic_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (b : ℕ → ℂ) (T σ V : ℝ) (S : Finset ℂ),
      1 ≤ M → 2 ≤ T → 0 ≤ σ → 0 < V → (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S, V ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), b m * (m : ℂ) ^ (-ρ)‖) →
      (S.card : ℝ) ≤ C * (T + (M : ℝ)) *
        ((∑ m ∈ Finset.Ioc M (2 * M), ‖b m‖ ^ 2 * (m : ℝ) ^ (-2 * σ)) / V ^ 2) := by
  obtain ⟨Cmv, hCmv, hmv⟩ := exists_sum_norm_dyadic_dirichletSum_sq_le
  refine ⟨4 * Real.exp 4 * Cmv, by positivity, fun M b T σ V S hM hT hσ hV hS hsep hlarge ↦ ?_⟩
  have hshift := card_large_values_shift_le (M := M) hM (σ := σ) (V := V)
    (A := Cmv * (T + (M : ℝ))) (B := 0) hV (by positivity) le_rfl (b := b) (S := S)
    (fun ρ hρ ↦ ⟨(hS ρ hρ).1, by linarith [(hS ρ hρ).2.1]⟩) hlarge fun j ↦ ?_
  · simp only [mul_zero, zero_mul, add_zero] at hshift; exact hshift.trans_eq (by ring)
  · dsimp only
    let a_j : ℕ → ℂ := fun m ↦ b m * (m : ℂ) ^ (-(σ : ℂ)) * ((Real.log ((m : ℝ) / (M : ℝ)) : ℝ)
      : ℂ) ^ j
    let V_j : ℝ := (j.factorial : ℝ) / (2 : ℝ) ^ (j + 1) * V
    let S_j : Finset ℂ := S.filter fun ρ ↦
      V_j ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(ρ.im : ℂ) * I)‖
    have hV_j_pos : 0 < V_j := by positivity
    have him_inj : (S_j.image Complex.im).card = S_j.card ∧ (∀ t ∈ S_j.image Complex.im, |t| ≤ T)
        ∧ ((S_j.image Complex.im : Set ℝ).Pairwise fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) :=
      ⟨Finset.card_image_of_injOn fun ρ₁ h₁ ρ₂ h₂ heq ↦ by
        by_contra hne; have := hsep ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S
          h₂) hne; rw [heq, sub_self, abs_zero] at this; linarith,
       fun t ht ↦ by obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht; exact (hS ρ
         (Finset.filter_subset _ S hρ)).2.2,
       fun t₁ ht₁ t₂ ht₂ hne ↦ by
        obtain ⟨ρ₁, hρ₁, rfl⟩ := Finset.mem_image.mp ht₁; obtain ⟨ρ₂, hρ₂, rfl⟩ :=
          Finset.mem_image.mp ht₂
        exact hsep ρ₁ (Finset.filter_subset _ S hρ₁) ρ₂ (Finset.filter_subset _ S hρ₂)
          fun h ↦ hne (congrArg Complex.im h)⟩
    have hlb : (S_j.card : ℝ) * V_j ^ 2 ≤ ∑ t ∈ S_j.image Complex.im,
        ‖∑ m ∈ Finset.Ioc M (2 * M), a_j m * (m : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 := by
      rw [← him_inj.1, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun t ht ↦ ?_; obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ht
      exact pow_le_pow_left₀ hV_j_pos.le (Finset.mem_filter.mp hρ).2 2
    simpa only [zero_mul, add_zero] using ((le_div_iff₀ (sq_pos_of_pos hV_j_pos)).mpr (hlb.trans
      (hmv M a_j T (S_j.image Complex.im) hM hT him_inj.2.1 him_inj.2.2))).trans_eq
      (mul_div_assoc _ _ _)
private lemma sum_two_rpow_neg_mul_le {s : Finset ℕ} {T α : ℝ}
    (hlogT : 200 ≤ Real.log T) (hα : (2 * Real.log T)⁻¹ ≤ α) :
    ∑ k ∈ s, (2 : ℝ) ^ (-((k : ℕ) : ℝ) * α) ≤ 8 * Real.log T := by
  have hlogT_pos : 0 < Real.log T := by linarith
  have hα_pos : 0 < α := lt_of_lt_of_le (inv_pos.mpr (by positivity)) hα
  let r : ℝ := (2 : ℝ) ^ (-α); have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hgeom := hasSum_geometric_of_lt_one hr_pos.le
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos))
  simp_rw [show ∀ k : ℕ, (2 : ℝ) ^ (-((k : ℕ) : ℝ) * α) = r ^ k by intro k; dsimp only [r]; rw [
    ← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul two_pos.le]; congr 1; ring]
  have h1mr : 1 / (8 * Real.log T) ≤ 1 - r := by
    have hr_le : r ≤ 1 / (1 + α * Real.log 2) := by
      dsimp only [r]; rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * -α = -(α * Real.log 2)
        by ring, one_div]; exact exp_neg_le_inv_one_add (by positivity)
    have hα_logT : 1 ≤ α * (2 * Real.log T) :=
      (inv_mul_cancel₀ (by positivity)).symm.trans_le (mul_le_mul_of_nonneg_right hα (by
        positivity))
    have h3 : 1 / (8 * Real.log T) ≤ (α * Real.log 2) / (1 + α * Real.log 2) := by
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hb1 : (2 : ℝ) ≤ α * Real.log 2 * (8 * Real.log T) := by nlinarith
      have hb2 : 2 * (α * Real.log 2) ≤ α * Real.log 2 * (8 * Real.log T) := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      linarith
    linarith [show 1 - 1 / (1 + α * Real.log 2) = (α * Real.log 2) / (1 + α * Real.log 2) by
      field_simp [show 1 + α * Real.log 2 ≠ 0 by positivity]; ring]
  have hinv := inv_anti₀ (by positivity : 0 < 1 / (8 * Real.log T)) h1mr
  rw [one_div, inv_inv] at hinv
  linarith [(hgeom.summable.sum_le_tsum s fun _ _ ↦ pow_nonneg hr_pos.le _).trans_eq
    hgeom.tsum_eq]
private lemma exists_ingham_type_I_block_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T σ wj : ℝ} {N : ℕ} {g : ℕ → ℂ} {S : Finset ℂ},
      Real.exp 200 ≤ T → (1 / 2 : ℝ) ≤ σ → 1 ≤ N → (N : ℝ) ≤ T ^ (3 : ℕ) → 0 < wj →
      (∀ n, ‖g n‖ ≤ (iterDivCount 2 n : ℝ)) → (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S, Real.sqrt wj / (64 * Real.log T) ≤
        ‖∑ m ∈ Finset.Ioc N (2 * N), g m * (m : ℂ) ^ (-ρ)‖) →
      (S.card : ℝ) ≤ C * (Real.log T) ^ 5 *
        (wj⁻¹ * (T * (N : ℝ) ^ (1 - 2 * σ) + (N : ℝ) ^ (2 - 2 * σ))) := by
  obtain ⟨Cdy, hCdy, hdy⟩ := exists_ingham_dyadic_card_le
  refine ⟨Cdy * 256 * 4096, by positivity,
    fun {T σ wj N g S} hT hσ_lo hN_ge1 hN_le_T3 hwj hg_bd hS hsep hlarge ↦ ?_⟩
  obtain ⟨hT_pos, _, _, _⟩ := ingham_T_basics hT
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let V : ℝ := Real.sqrt wj / (64 * Real.log T)
  have hdy_j := hdy N g T σ V S hN_ge1 (by linarith [Real.add_one_le_exp 200]) (by linarith)
    (div_pos (Real.sqrt_pos.mpr hwj) (by positivity)) hS hsep hlarge
  have hlog2N : 1 + Real.log (2 * N : ℝ) ≤ 5 * Real.log T := by
    have h := Real.log_le_log (by positivity) (show (2 * N : ℝ) ≤ T ^ (4 : ℕ) by
      rw [pow_succ]; nlinarith [pow_pos hT_pos 3, Real.add_one_le_exp 200])
    rw [Real.log_pow] at h; norm_num at h; linarith
  have hG₀ : ∑ m ∈ Finset.Ioc N (2 * N), ‖g m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) ≤
      256 * (Real.log T) ^ 3 * (N : ℝ) ^ (1 - 2 * σ) := by
    have h2N : (1 : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hnn : 1 ≤ 1 + Real.log (2 * N : ℝ) := by linarith [Real.log_nonneg h2N]
    have hsum_d4 : ∑ m ∈ Finset.Ioc N (2 * N), ‖g m‖ ^ 2 ≤ (2 * N : ℝ) * (5 * Real.log T) ^ 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
        rw [Finset.mem_Ioc] at hm; exact Finset.mem_Icc.mpr ⟨by omega, hm.2⟩)
        fun _ _ _ ↦ sq_nonneg _).trans ((Finset.sum_le_sum fun m _ ↦
          (pow_le_pow_left₀ (norm_nonneg _) (hg_bd m) 2).trans
            (by rw [sq]; exact_mod_cast iterDivCount_mul_iterDivCount_le 2 2 m)).trans
        ((sum_iterDivCount_le 4 (by norm_num) (2 * N) (by omega)).trans (by push_cast; gcongr)))
    have hNpow1 : (N : ℝ) * (N : ℝ) ^ (-2 * σ) = (N : ℝ) ^ (1 - 2 * σ) := by
      rw [show (1 - 2 * σ : ℝ) = -2 * σ + 1 by ring, Real.rpow_add_one hN_pos.ne', mul_comm]
    have h1 := ((by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun m hm ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hN_pos (Nat.cast_le.mpr
        (Finset.mem_Ioc.mp hm).1.le) (by linarith)) (sq_nonneg _) :
        ∑ m ∈ Finset.Ioc N (2 * N), ‖g m‖ ^ 2 * (m : ℝ) ^ (-2 * σ) ≤
          (∑ m ∈ Finset.Ioc N (2 * N), ‖g m‖ ^ 2) * (N : ℝ) ^ (-2 * σ))).trans
      ((mul_le_mul_of_nonneg_right hsum_d4 (by positivity)).trans_eq (by
        have hrw : 2 * (N : ℝ) * (5 * Real.log T) ^ 3 * (N : ℝ) ^ (-2 * σ) =
            2 * ((N : ℝ) * (N : ℝ) ^ (-2 * σ)) * (5 * Real.log T) ^ 3 := by ring
        rw [hrw, hNpow1]))
    nlinarith [show 0 ≤ (Real.log T) ^ 3 * (N : ℝ) ^ (1 - 2 * σ) by positivity]
  have hNpow2 : (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ) = (N : ℝ) ^ (2 - 2 * σ) := by
    rw [show (2 - 2 * σ : ℝ) = (1 - 2 * σ) + 1 by ring, Real.rpow_add_one hN_pos.ne', mul_comm]
  rw [div_eq_mul_inv, ← mul_assoc] at hdy_j
  exact hdy_j.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hG₀ (by positivity))
    (by dsimp only [V]; rw [div_pow, inv_div, Real.sq_sqrt hwj.le, mul_pow, div_eq_mul_inv]
        norm_num : (V ^ 2)⁻¹ ≤ 4096 * (Real.log T) ^ 2 * wj⁻¹)
    (by positivity) (by positivity)).trans_eq (by
      have hmul : Cdy * (T + (N : ℝ)) * (256 * Real.log T ^ 3 * (N : ℝ) ^ (1 - 2 * σ)) *
          (4096 * Real.log T ^ 2 * wj⁻¹) = Cdy * 256 * 4096 * Real.log T ^ 5 *
            (wj⁻¹ * (T * (N : ℝ) ^ (1 - 2 * σ) + (N : ℝ) * (N : ℝ) ^ (1 - 2 * σ))) := by ring
      rw [hmul, hNpow2]))
private lemma exists_ingham_type_I_card_le : ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (1 / 2 : ℝ) + (Real.log T)⁻¹ ≤ σ → σ ≤ 1 - (Real.log T)⁻¹ →
      let X : ℝ := T ^ (1 / (2 - σ)); let Y : ℝ := T ^ (3 / (2 * (2 - σ))) / Real.log T
      let X₀ : ℕ := Nat.floor X; let U : ℕ := Nat.ceil (8 * Y * Real.log T)
      (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) → (∀ ρ ∈ S, (1 / 4 : ℝ) ≤
        ‖∑ n ∈ Finset.Ioc X₀ U, (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) *
          (n : ℂ) ^ (-ρ)‖) → (S.card : ℝ) ≤ C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 6 := by
  obtain ⟨Cblk, hCblk, hblk⟩ := exists_ingham_type_I_block_card_le
  refine ⟨Cblk * 88, by positivity, fun T σ S hT hσ_lo hσ_hi ↦ ?_⟩
  dsimp only; intro hS hsep hI; let logT : ℝ := Real.log T
  let X : ℝ := T ^ (1 / (2 - σ)); let Y : ℝ := T ^ (3 / (2 * (2 - σ))) / logT
  let X₀ : ℕ := Nat.floor X; let U : ℕ := Nat.ceil (8 * Y * logT)
  let E : ℝ := T ^ (3 * (1 - σ) / (2 - σ))
  let c : ℕ → ℂ := fun n ↦ mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)
  obtain ⟨hT_pos, _, hL_ge, hL_pos⟩ := ingham_T_basics hT
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  obtain ⟨hX₀_ge1, _, hX₀_half, hY_pos, _, _, hU_le_9TY, hU_le_T3⟩ :=
    ingham_params_bounds hT hσ_lo (by linarith [inv_pos.mpr hL_pos])
  let numBlocks : ℕ := Nat.log 2 U + 1
  let g : ℕ → ℂ := fun n ↦ if n ∈ Finset.Ioc X₀ U then c n else 0
  have hg_bd : ∀ n, ‖g n‖ ≤ (iterDivCount 2 n : ℝ) := fun n ↦ by
    dsimp only [g, c]; split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) hY_pos.le)) (norm_nonneg _)).trans
        (by rw [mul_one]; exact norm_mollifierConv_le_iterDivCount X₀ n)
    · simp only [norm_zero]; exact Nat.cast_nonneg _
  let J : Finset ℕ := (Finset.range numBlocks).filter fun j ↦ X₀ * 2 ^ j < U
  have hsum_eq_J : ∀ ρ : ℂ, ∑ n ∈ Finset.Ioc X₀ U, c n * (n : ℂ) ^ (-ρ) =
      ∑ j ∈ J, ∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ) := by
    intro ρ; rw [show ∑ n ∈ Finset.Ioc X₀ U, c n * (n : ℂ) ^ (-ρ) =
        ∑ n ∈ Finset.Ioc X₀ (X₀ * 2 ^ numBlocks), g n * (n : ℂ) ^ (-ρ) by
      rw [← Finset.sum_subset (Finset.Ioc_subset_Ioc_right
        ((Nat.lt_pow_succ_log_self one_lt_two U).le.trans (Nat.le_mul_of_pos_left _ hX₀_ge1)))
        (fun n _ hn ↦ by simp only [g, hn, ↓reduceIte, zero_mul])]
      exact Finset.sum_congr rfl fun n hn ↦ by simp only [g, hn, ↓reduceIte],
      sum_Ioc_dyadic_split_ingham (fun n ↦ g n * (n : ℂ) ^ (-ρ)) X₀ numBlocks]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_).symm
    have hge : U ≤ X₀ * 2 ^ j := not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hj, hlt⟩)
    exact Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_Ioc] at hn; simp only [g, Finset.mem_Ioc]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul]
  rcases J.eq_empty_or_nonempty with hJ0 | hJne
  · exfalso; obtain ⟨ρ, hρ⟩ := hSne; have h14 := hI ρ hρ
    rw [hsum_eq_J ρ, hJ0, Finset.sum_empty, norm_zero] at h14; linarith
  let j_max : ℕ := J.max' hJne
  have hNjmax_lt_U : X₀ * 2 ^ j_max < U := (Finset.mem_filter.mp (Finset.max'_mem J hJne)).2
  let N : ℕ → ℝ := fun j ↦ ((X₀ * 2 ^ j : ℕ) : ℝ); let w : ℕ → ℝ := fun j ↦
    (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (σ - 1 / 2)) + (2 : ℝ) ^ (-((j_max - j : ℕ) : ℝ) * (1 - σ))
  have hgeom_rev : ∀ α : ℝ, (2 * logT)⁻¹ ≤ α →
      ∑ j ∈ J, (2 : ℝ) ^ (-((j_max - j : ℕ) : ℝ) * α) ≤ 8 * logT := fun α hα ↦ by
    rw [(Finset.sum_image (f := fun k : ℕ ↦ (2 : ℝ) ^ (-((k : ℕ) : ℝ) * α))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have hle1 := Finset.le_max' J j₁ hj₁; have hle2 := Finset.le_max' J j₂ hj₂
        omega)).symm]
    exact sum_two_rpow_neg_mul_le hL_ge hα
  have hsqrt_w_sum : ∑ j ∈ J, Real.sqrt (w j) ≤ 16 * logT := by
    have hsq : ∀ x : ℝ, (2 : ℝ) ^ (2 * x) = ((2 : ℝ) ^ x) ^ 2 := fun x ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    have hpt : ∀ j ∈ J, Real.sqrt (w j) ≤ (2 : ℝ) ^ (-((j : ℕ) : ℝ) * ((σ - 1 / 2) / 2)) +
          (2 : ℝ) ^ (-((j_max - j : ℕ) : ℝ) * ((1 - σ) / 2)) := fun j _ ↦ by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      dsimp only [w]; rw [show -((j : ℕ) : ℝ) * (σ - 1 / 2) =
        2 * (-((j : ℕ) : ℝ) * ((σ - 1 / 2) / 2)) by ring, show -((j_max - j : ℕ) : ℝ) * (1 - σ) =
        2 * (-((j_max - j : ℕ) : ℝ) * ((1 - σ) / 2)) by ring, hsq, hsq]
      nlinarith [Real.rpow_pos_of_pos two_pos (-((j : ℕ) : ℝ) * ((σ - 1 / 2) / 2)),
        Real.rpow_pos_of_pos two_pos (-((j_max - j : ℕ) : ℝ) * ((1 - σ) / 2))]
    have hhalf_inv : (2 * Real.log T)⁻¹ = (Real.log T)⁻¹ / 2 := by
      rw [mul_inv, div_eq_mul_inv, mul_comm]
    exact ((Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib).trans
      ((add_le_add (sum_two_rpow_neg_mul_le hL_ge (by linarith))
        (hgeom_rev _ (by linarith))).trans_eq (by ring))
  let Sj : ℕ → Finset ℂ := fun j ↦ S.filter fun ρ ↦ Real.sqrt (w j) / (64 * logT) ≤
    ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖
  have hS_cov : S ⊆ J.biUnion Sj := fun ρ hρ ↦ by
    have htri : (1 / 4 : ℝ) ≤ ∑ j ∈ J,
        ‖∑ n ∈ Finset.Ioc (X₀ * 2 ^ j) (2 * (X₀ * 2 ^ j)), g n * (n : ℂ) ^ (-ρ)‖ :=
      (hI ρ hρ).trans (by rw [hsum_eq_J ρ]; exact norm_sum_le _ _)
    by_contra hnone; rw [Finset.mem_biUnion] at hnone; push Not at hnone
    have hlt_sum := Finset.sum_lt_sum_of_nonempty hJne fun j hj ↦ by
      have hnot := hnone j hj; rw [Finset.mem_filter] at hnot; push Not at hnot; exact hnot hρ
    rw [← Finset.sum_div] at hlt_sum; linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 64 *
      logT)).mpr (by linarith : ∑ j ∈ J, Real.sqrt (w j) ≤ (1 / 4 : ℝ) * (64 * logT))]
  have hSj_bd : ∀ j ∈ J, ((Sj j).card : ℝ) ≤ Cblk * logT ^ 5 *
      ((w j)⁻¹ * (T * N j ^ (1 - 2 * σ) + N j ^ (2 - 2 * σ))) := fun j hj ↦
    hblk hT (by linarith [inv_pos.mpr hL_pos])
      (hX₀_ge1.trans (Nat.le_mul_of_pos_right X₀ (by positivity)))
      ((Nat.cast_le.mpr (Finset.mem_filter.mp hj).2.le).trans hU_le_T3)
      (by dsimp only [w]; positivity) hg_bd (fun ρ hρ ↦ hS ρ (Finset.filter_subset _ S hρ))
      (fun ρ₁ h₁ ρ₂ h₂ hne ↦ hsep ρ₁ (Finset.filter_subset _ S h₁) ρ₂
        (Finset.filter_subset _ S h₂) hne) (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
  have hinv_pos : 0 < (Real.log T)⁻¹ := inv_pos.mpr hL_pos
  have hinv_le : (2 * logT)⁻¹ ≤ logT⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have hsum_term1 : ∑ j ∈ J, (w j)⁻¹ * (T * N j ^ (1 - 2 * σ)) ≤ (8 * 2) * logT * E := by
    have hX₀_rpow : T * (X₀ : ℝ) ^ (1 - 2 * σ) ≤ 2 * E := by
      have h2 := mul_le_mul_of_nonneg_left (by
        rw [show X ^ (1 - 2 * σ) * (2 : ℝ) ^ (2 * σ - 1) = (X / 2) ^ (1 - 2 * σ) by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul two_pos.le]; congr 2; ring]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hX₀_half (by linarith) :
          (X₀ : ℝ) ^ (1 - 2 * σ) ≤ X ^ (1 - 2 * σ) * (2 : ℝ) ^ (2 * σ - 1)) hT_pos.le
      have h2pow : (2 : ℝ) ^ (2 * σ - 1) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
      have hTXE : T * X ^ (1 - 2 * σ) = E := by
        change T * (T ^ (1 / (2 - σ))) ^ (1 - 2 * σ) = T ^ (3 * (1 - σ) / (2 - σ))
        rw [← Real.rpow_mul hT_pos.le, mul_comm T, ← Real.rpow_add_one hT_pos.ne']
        congr 1; field_simp [show (2 - σ : ℝ) ≠ 0 by linarith]; ring
      rw [← mul_assoc, hTXE] at h2; nlinarith [show 0 ≤ E by positivity]
    refine ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (Finset.mul_sum ..).symm).trans
      ((mul_le_mul hX₀_rpow (sum_two_rpow_neg_mul_le (α := σ - 1 / 2) hL_ge
        (by dsimp only [logT] at hinv_le ⊢; linarith))
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring))
    have hwinv : (w j)⁻¹ ≤ (2 : ℝ) ^ (((j : ℕ) : ℝ) * (σ - 1 / 2)) := by
      have h := inv_anti₀ (by positivity) (le_add_of_nonneg_right (by positivity) :
        (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (σ - 1 / 2)) ≤ w j)
      dsimp only [w]
      rw [← Real.rpow_neg two_pos.le] at h; simpa only [neg_mul, neg_neg] using h
    have hNpow : N j ^ (1 - 2 * σ) =
        (X₀ : ℝ) ^ (1 - 2 * σ) * (2 : ℝ) ^ (((j : ℕ) : ℝ) * (1 - 2 * σ)) := by
      dsimp only [N]; push_cast; rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le]
    calc (w j)⁻¹ * (T * N j ^ (1 - 2 * σ))
        = (T * (X₀ : ℝ) ^ (1 - 2 * σ)) *
            ((w j)⁻¹ * (2 : ℝ) ^ (((j : ℕ) : ℝ) * (1 - 2 * σ))) := by rw [hNpow]; ring
      _ ≤ (T * (X₀ : ℝ) ^ (1 - 2 * σ)) *
            ((2 : ℝ) ^ (((j : ℕ) : ℝ) * (σ - 1 / 2)) *
              (2 : ℝ) ^ (((j : ℕ) : ℝ) * (1 - 2 * σ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hwinv (by positivity)) (by positivity)
      _ = (T * (X₀ : ℝ) ^ (1 - 2 * σ)) * (2 : ℝ) ^ (-((j : ℕ) : ℝ) * (σ - 1 / 2)) := by
          rw [← Real.rpow_add two_pos]; congr 1; congr 1; ring
  have hsum_term2 : ∑ j ∈ J, (w j)⁻¹ * N j ^ (2 - 2 * σ) ≤ 72 * logT * E := by
    have hU_rpow : (U : ℝ) ^ (2 - 2 * σ) ≤ 9 * E := by
      have h1 := (Real.rpow_le_rpow (Nat.cast_nonneg _) hU_le_9TY
        (by linarith : (0 : ℝ) ≤ 2 - 2 * σ)).trans_eq (Real.mul_rpow (by norm_num) (by positivity))
      rw [← Real.rpow_mul hT_pos.le, show 3 / (2 * (2 - σ)) * (2 - 2 * σ) =
        3 * (1 - σ) / (2 - σ) by field_simp [show 2 - σ ≠ 0 by linarith]] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (by linarith : 2 - 2 * σ ≤ 1)).trans_eq (Real.rpow_one 9)) (by positivity))
    refine ((Finset.sum_le_sum fun j hj ↦ ?_).trans_eq (Finset.mul_sum ..).symm).trans
      ((mul_le_mul hU_rpow (hgeom_rev _ hinv_le)
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring))
    have hwinv : (w j)⁻¹ ≤ (2 : ℝ) ^ (((j_max - j : ℕ) : ℝ) * (1 - σ)) := by
      have h0 := inv_anti₀ (by positivity) (le_add_of_nonneg_left (by positivity) :
        (2 : ℝ) ^ (-((j_max - j : ℕ) : ℝ) * (1 - σ)) ≤ w j)
      dsimp only [w]
      rw [← Real.rpow_neg two_pos.le] at h0; simpa only [neg_mul, neg_neg] using h0
    have hN_le : N j ≤ (U : ℝ) * (2 : ℝ) ^ (-((j_max - j : ℕ) : ℝ)) := by
      dsimp only [N]
      rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast (show (X₀ * 2 ^ j) * 2 ^ (j_max - j) ≤ U by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.le_max' J j hj)]; exact hNjmax_lt_U.le)
    have hNpow : N j ^ (2 - 2 * σ) ≤
        (U : ℝ) ^ (2 - 2 * σ) * (2 : ℝ) ^ (-((j_max - j : ℕ) : ℝ) * (2 - 2 * σ)) := by
      have hexp : 0 ≤ 2 - 2 * σ := by linarith
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le hexp).trans_eq (by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg two_pos.le _),
          ← Real.rpow_mul two_pos.le])
    have hexp_le : -((j_max - j : ℕ) : ℝ) * (1 - σ) ≤ -((j_max - j : ℕ) : ℝ) * logT⁻¹ := by
      have hnonneg : (0 : ℝ) ≤ (j_max - j : ℕ) := Nat.cast_nonneg _
      nlinarith
    exact ((mul_le_mul hwinv hNpow (by positivity) (by positivity)).trans_eq (by
      rw [mul_left_comm, ← Real.rpow_add two_pos]; congr 1; congr 1; ring)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
        (by positivity))
  have hsum_both : ∑ j ∈ J, (w j)⁻¹ * (T * N j ^ (1 - 2 * σ) + N j ^ (2 - 2 * σ)) ≤
      88 * logT * E := by
    rw [Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _, Finset.sum_add_distrib]; linarith
  exact ((by rw [← Nat.cast_sum J (fun j ↦ (Sj j).card)]; exact_mod_cast (Finset.card_le_card
    hS_cov).trans Finset.card_biUnion_le : (S.card : ℝ) ≤ ∑ j ∈ J, ((Sj j).card : ℝ)).trans
    ((Finset.sum_le_sum hSj_bd).trans_eq (Finset.mul_sum ..).symm)).trans
    ((mul_le_mul_of_nonneg_left hsum_both (by positivity)).trans_eq
      (by dsimp only [E]; rw [show logT ^ 6 = logT ^ 5 * logT by ring]; ring))
/-! ### Section 3: Type II Cardinality Bound via Fourth Moment and Mean Value -/
private lemma sum_exp_neg_abs_sub_le_ingham {c : ℝ} (hc : 0 < c) (t : ℝ) {S : Finset ℂ}
    (hsep : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) :
    ∑ ρ ∈ S, Real.exp (-c * |t - ρ.im|) ≤ 2 / (1 - Real.exp (-c)) := by
  let r : ℝ := Real.exp (-c); have hr_pos : 0 < r := Real.exp_pos _
  have hgeom := hasSum_geometric_of_lt_one hr_pos.le (Real.exp_lt_one_iff.mpr (by linarith))
  have hside : ∀ (W : Finset ℂ) (φ : ℂ → ℕ), Set.InjOn φ W →
      (∀ ρ ∈ W, (φ ρ : ℝ) ≤ |t - ρ.im|) →
      ∑ ρ ∈ W, Real.exp (-c * |t - ρ.im|) ≤ (1 - r)⁻¹ := fun W φ hinj hle ↦
    ((Finset.sum_le_sum fun ρ hρ ↦ by
      rw [show r ^ (φ ρ) = Real.exp (-c * (φ ρ : ℝ)) by
        dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by nlinarith [hle ρ hρ])).trans_eq
      (Finset.sum_image fun x hx y hy hxy ↦ hinj hx hy hxy).symm).trans
      ((hgeom.summable.sum_le_tsum _ fun _ _ ↦ pow_nonneg hr_pos.le _).trans_eq hgeom.tsum_eq)
  have hfloor_inj : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → 1 ≤ |u - v| → Nat.floor u ≠ Nat.floor v := by
    intro u v hu hv _ heq; have heqR : (Nat.floor u : ℝ) = (Nat.floor v : ℝ) := by
      exact_mod_cast heq
    have hlt : |u - v| < 1 := abs_lt.mpr
      ⟨by linarith [heqR, Nat.floor_le hu, Nat.lt_floor_add_one v],
       by linarith [heqR, Nat.floor_le hv, Nat.lt_floor_add_one u]⟩; linarith
  have h1 := hside (S.filter fun ρ ↦ ρ.im ≤ t) (fun ρ ↦ Nat.floor (t - ρ.im))
    (fun ρ₁ h₁ ρ₂ h₂ heq ↦ by
      by_contra hne; have := hsep ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S
        h₂) hne; exact hfloor_inj (by linarith [(Finset.mem_filter.mp h₁).2]) (by linarith
        [(Finset.mem_filter.mp h₂).2])
        (by rwa [show (t - ρ₁.im) - (t - ρ₂.im) = -(ρ₁.im - ρ₂.im) by ring, abs_neg]) heq)
    fun ρ hρ ↦ by have hnn : 0 ≤ t - ρ.im := by linarith [(Finset.mem_filter.mp hρ).2]
                  rw [abs_of_nonneg hnn]; exact Nat.floor_le hnn
  have h2 := hside (S.filter fun ρ ↦ ¬ ρ.im ≤ t) (fun ρ ↦ Nat.floor (ρ.im - t))
    (fun ρ₁ h₁ ρ₂ h₂ heq ↦ by
      by_contra hne; have := hsep ρ₁ (Finset.filter_subset _ S h₁) ρ₂ (Finset.filter_subset _ S
        h₂) hne; exact hfloor_inj (by have := (Finset.mem_filter.mp h₁).2; linarith)
        (by have := (Finset.mem_filter.mp h₂).2; linarith)
        (by rwa [show (ρ₁.im - t) - (ρ₂.im - t) = ρ₁.im - ρ₂.im by ring]) heq)
    fun ρ hρ ↦ by have hnn : 0 ≤ ρ.im - t := by have := (Finset.mem_filter.mp hρ).2; linarith
                  rw [abs_sub_comm, abs_of_nonneg hnn]; exact Nat.floor_le hnn
  rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ ↦ ρ.im ≤ t) (fun ρ ↦ Real.exp (-c * |t -
    ρ.im|)), div_eq_mul_inv]; linarith
private lemma exists_ingham_type_II_in_box_le :
    ∃ C_box : ℝ, 0 < C_box ∧ ∀ (T : ℝ) (X₀ : ℕ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (X₀ : ℝ) ≤ T → S.Nonempty →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) → (Integrable fun t : ℝ ↦
        (‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ *
          ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖) *
          ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)) →
      ∫ t in Set.Ioc (-2 * T) (2 * T), (‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ *
          ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖) * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
        C_box * T ^ (3 / 4 : ℝ) * (S.card : ℝ) ^ (1 / 4 : ℝ) * (Real.log T) ^ (3 / 2 : ℝ) := by
  obtain ⟨C₄, hC₄, hfourth⟩ := exists_integral_norm_riemannZeta_pow_four_le
  let I₁ : ℝ := ∫ t : ℝ, Real.exp (-|t|)
  have hI₁_int : Integrable fun t : ℝ ↦ Real.exp (-|t|) := by
    simpa using integrable_exp_neg_abs_mul zero_lt_one
  refine ⟨16 * C₄ + 32 * I₁ + 15, by positivity, fun T X₀ S hT hX₀_le hSne hsep hFK_int ↦ ?_⟩
  obtain ⟨hT_pos, _, _, hL_pos⟩ := ingham_T_basics hT; let logT : ℝ := Real.log T
  have hN_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  let s : ℝ → ℂ := fun t ↦ (1 / 2 : ℝ) + (t : ℂ) * I
  let Z : ℝ → ℝ := fun t ↦ ‖riemannZeta (s t)‖; let M : ℝ → ℝ := fun t ↦ ‖mollifierDirichlet X₀
    (s t)‖
  let K : ℝ → ℝ := fun t ↦ ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)
  have hK_nn : ∀ t, 0 ≤ K t := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hK_cont : Continuous K := continuous_finsetSum S fun _ _ ↦
    Real.continuous_exp.comp (continuous_abs.comp (by fun_prop)).neg
  have hsum4 : ∀ t : ℝ, K t ≤ 4 := fun t ↦ by
    have hexp : Real.exp (-1) ≤ 1 / 2 := (exp_neg_le_inv_one_add zero_le_one).trans (by norm_num)
    simpa [K] using (sum_exp_neg_abs_sub_le_ingham zero_lt_one t hsep).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  let a : ℝ := logT ^ (-(3 / 4 : ℝ)); let b : ℝ := (T * logT / (S.card : ℝ)) ^ (1 / 4 : ℝ)
  have ⟨ha_pos, hb_pos⟩ : 0 < a ∧ 0 < b :=
    ⟨Real.rpow_pos_of_pos hL_pos _, Real.rpow_pos_of_pos (by positivity) _⟩
  let g4 : ℝ → ℝ := fun t ↦ (2 * a ^ 4 * Z t ^ 4 + 2 * b ^ 4 * K t ^ 4 + M t ^ 2) / (4 * a * b)
  have hg4_cont : Continuous g4 := (((continuous_const.mul (continuous_norm_riemannZeta_half.pow
    4)).add (continuous_const.mul (hK_cont.pow 4))).add ((continuous_norm_mollifierDirichlet_half
    X₀).pow 2)).div_const _
  have hbox_mono : ∫ t in Set.Ioc (-2 * T) (2 * T), Z t * M t * K t ≤
      ∫ t in (-(2 * T))..(2 * T), g4 t := by
    rw [intervalIntegral.integral_of_le (by linarith), neg_mul]
    refine MeasureTheory.setIntegral_mono_on hFK_int.integrableOn
      (hg4_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun t _ ↦ ?_
    dsimp only [g4]; rw [le_div_iff₀ (by positivity)]; have hm_nn : 0 ≤ M t := norm_nonneg _
    have h4 : 4 * a * b * (Z t * M t * K t) ≤ 2 * ((a * Z t) ^ 2 + (b * K t) ^ 2) * M t := by
      rw [show 4 * a * b * (Z t * M t * K t) = (2 * (a * Z t) * (b * K t)) * (2 * M t) by ring]
      nlinarith [sq_nonneg (a * Z t - b * K t)]
    nlinarith [sq_nonneg (M t - ((a * Z t) ^ 2 + (b * K t) ^ 2)),
      sq_nonneg ((a * Z t) ^ 2 - (b * K t) ^ 2),
      show ((a * Z t) ^ 2) ^ 2 = a ^ 4 * Z t ^ 4 by ring,
      show ((b * K t) ^ 2) ^ 2 = b ^ 4 * K t ^ 4 by ring]
  have h4th : ∫ t in (-(2 * T))..(2 * T), Z t ^ 4 ≤ 32 * C₄ * T * logT ^ 4 := by
    have h1 := hfourth (2 * T) (by linarith)
    rw [← show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] at h1
    have hlog2T1 : Real.log (2 * T) ≤ 2 * logT := by
      rw [Real.log_mul (by norm_num) hT_pos.ne']
      linarith [Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp 200] : (2 : ℝ) ≤
        T)]
    exact h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
      hlog2T1 4) (by positivity)).trans_eq (by ring))
  have hM_mv : ∫ t in (-(2 * T))..(2 * T), M t ^ 2 ≤ 60 * T * logT := by
    let c : ℕ → ℂ := fun m ↦ (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-((1 / 2 : ℝ) : ℂ))
    have hMeq : ∀ t : ℝ, mollifierDirichlet X₀ (s t) =
        ∑ m ∈ Finset.Icc (1 : ℕ) X₀, c m * (m : ℂ) ^ (-(t : ℂ) * I) := fun t ↦ by
      change ∑ m ∈ Finset.Icc 1 X₀, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(s t)) = _
      dsimp only [c, s]; refine Finset.sum_congr rfl fun (m : ℕ) hm ↦ ?_
      rw [Finset.mem_Icc] at hm; rw [show -(((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = -((1 / 2 : ℝ) : ℂ)
        + -(t : ℂ) * I by ring, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)), mul_assoc]
    have hc_sum : ∑ m ∈ Finset.Icc 1 X₀, ‖c m‖ ^ 2 ≤ 2 * logT := by
      have h1 : ∑ m ∈ Finset.Icc 1 X₀, ‖c m‖ ^ 2 ≤ ∑ m ∈ Finset.Icc 1 X₀, (m : ℝ)⁻¹ :=
        Finset.sum_le_sum fun m hm ↦ by
          rw [Finset.mem_Icc] at hm; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by
            omega)
          dsimp only [c]; rw [norm_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
          have hμ : ‖(ArithmeticFunction.moebius m : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n
              := m)
          have hsq : ((m : ℝ) ^ (-((1 / 2 : ℝ) : ℂ)).re) ^ 2 = (m : ℝ)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_neg_one]; congr 1;
              simp
          exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hμ (by positivity))
            2).trans_eq (by rw [one_mul, hsq])
      have h2 : ∑ m ∈ Finset.Icc 1 X₀, (m : ℝ)⁻¹ ≤ 1 + logT := by
        rcases eq_or_ne X₀ 0 with h0 | hne; · rw [h0]; simp; linarith
        · have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hX₀_le; simpa only [one_div] using
            (harmonic_sum_le_one_add_log X₀ (by omega)).trans (by linarith)
      linarith
    dsimp only [M]; simp_rw [hMeq]
    exact (integral_norm_dirichletSum_sq_le X₀ c (by linarith)).trans ((mul_le_mul (by linarith :
      10 * (2 * T + (X₀ : ℝ)) ≤ 10 * (3 * T)) hc_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)).trans_eq (by ring))
  have hK4_int : ∫ t in (-(2 * T))..(2 * T), K t ^ 4 ≤ 64 * I₁ * (S.card : ℝ) := by
    have hK_int : Integrable (fun t : ℝ ↦ ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)) :=
      integrable_finsetSum S fun ρ _ ↦ by simpa [sub_eq_add_neg] using hI₁_int.comp_sub_right ρ.im
    have hK_box : ∫ t in (-(2 * T))..(2 * T), K t ≤ (S.card : ℝ) * I₁ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine (MeasureTheory.setIntegral_le_integral hK_int
        (Filter.Eventually.of_forall hK_nn)).trans_eq ?_
      change ∫ t : ℝ, ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) = (S.card : ℝ) * I₁
      rw [integral_finsetSum S fun ρ _ ↦ by
        simpa [sub_eq_add_neg] using hI₁_int.comp_sub_right ρ.im]
      simp_rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-|t|))]; simp [I₁]
    have hmono : ∫ t in (-(2 * T))..(2 * T), K t ^ 4 ≤ ∫ t in (-(2 * T))..(2 * T), 64 * K t := by
      simp only [intervalIntegral.integral_of_le (by linarith : -(2 * T) ≤ 2 * T)]
      refine MeasureTheory.setIntegral_mono_on ((hK_cont.pow 4).integrableOn_Ioc)
        ((hK_cont.const_mul 64).integrableOn_Ioc) measurableSet_Ioc fun t _ ↦ ?_
      have hK3 : K t ^ 3 ≤ 64 := (pow_le_pow_left₀ (hK_nn t) (hsum4 t) 3).trans_eq (by norm_num)
      exact (show K t ^ 4 = K t ^ 3 * K t by ring).trans_le (mul_le_mul_of_nonneg_right hK3
        (hK_nn t))
    rw [intervalIntegral.integral_const_mul (64 : ℝ) K] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hK_box (by norm_num)).trans_eq (by ring))
  have ha4_eq : a ^ 4 * (T * logT ^ 4) = T * logT := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le,
      show -(3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = (-3 : ℝ) by norm_num, Real.rpow_neg hL_pos.le]
    norm_cast; rw [show T * logT ^ 4 = logT ^ 3 * (T * logT) by ring, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hb4_eq : b ^ 4 * (S.card : ℝ) = T * logT := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      div_mul_cancel₀ _ hN_pos.ne']
  have hab_div : (T * logT) / (a * b) =
      T ^ (3 / 4 : ℝ) * (S.card : ℝ) ^ (1 / 4 : ℝ) * logT ^ (3 / 2 : ℝ) := by
    rw [div_eq_iff (mul_ne_zero ha_pos.ne' hb_pos.ne')]; dsimp only [a, b]
    rw [Real.div_rpow (by positivity) hN_pos.le, Real.mul_rpow hT_pos.le hL_pos.le,
      div_eq_mul_inv (T ^ (1 / 4 : ℝ) * logT ^ (1 / 4 : ℝ))]
    have hT1 : T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ) = T := by rw [← Real.rpow_add hT_pos]; norm_num
    have hL_pos' : 0 < logT := hL_pos
    have hL1 : logT ^ (3 / 2 : ℝ) * (logT ^ (-(3 / 4 : ℝ)) * logT ^ (1 / 4 : ℝ)) = logT := by
      rw [← Real.rpow_add hL_pos', ← Real.rpow_add hL_pos']; norm_num
    have hN1 : (S.card : ℝ) ^ (1 / 4 : ℝ) * ((S.card : ℝ) ^ (1 / 4 : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    have h1 : (T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) *
        (logT ^ (3 / 2 : ℝ) * (logT ^ (-(3 / 4 : ℝ)) * logT ^ (1 / 4 : ℝ))) *
        ((S.card : ℝ) ^ (1 / 4 : ℝ) * ((S.card : ℝ) ^ (1 / 4 : ℝ))⁻¹) = T * logT := by
      rw [hT1, hL1, hN1, mul_one]
    linarith [show T ^ (3 / 4 : ℝ) * (S.card : ℝ) ^ (1 / 4 : ℝ) * logT ^ (3 / 2 : ℝ) *
      (logT ^ (-(3 / 4 : ℝ)) * (T ^ (1 / 4 : ℝ) * logT ^ (1 / 4 : ℝ) *
        ((S.card : ℝ) ^ (1 / 4 : ℝ))⁻¹)) = (T ^ (3 / 4 : ℝ) * T ^ (1 / 4 : ℝ)) *
      (logT ^ (3 / 2 : ℝ) * (logT ^ (-(3 / 4 : ℝ)) * logT ^ (1 / 4 : ℝ))) *
      ((S.card : ℝ) ^ (1 / 4 : ℝ) * ((S.card : ℝ) ^ (1 / 4 : ℝ))⁻¹) by ring]
  refine hbox_mono.trans ?_; dsimp only [g4]; rw [intervalIntegral.integral_div]
  have hIntZ : IntervalIntegrable (fun t : ℝ ↦ 2 * a ^ 4 * Z t ^ 4) volume (-(2 * T)) (2 * T) :=
    ((continuous_norm_riemannZeta_half.pow 4).const_mul _).intervalIntegrable _ _
  have hIntK : IntervalIntegrable (fun t : ℝ ↦ 2 * b ^ 4 * K t ^ 4) volume (-(2 * T)) (2 * T) :=
    ((hK_cont.pow 4).const_mul _).intervalIntegrable _ _
  have hIntM : IntervalIntegrable (fun t : ℝ ↦ M t ^ 2) volume (-(2 * T)) (2 * T) :=
    ((continuous_norm_mollifierDirichlet_half X₀).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hIntZ.add hIntK) hIntM, intervalIntegral.integral_add hIntZ
    hIntK, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hnum_le : 2 * a ^ 4 * (∫ t in (-(2 * T))..(2 * T), Z t ^ 4) +
      2 * b ^ 4 * (∫ t in (-(2 * T))..(2 * T), K t ^ 4) +
      (∫ t in (-(2 * T))..(2 * T), M t ^ 2) ≤ 4 * (16 * C₄ + 32 * I₁ + 15) * (T * logT) :=
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h4th (by positivity))
      (mul_le_mul_of_nonneg_left hK4_int (by positivity))) hM_mv).trans_eq (by
        calc 2 * a ^ 4 * (32 * C₄ * T * logT ^ 4) + 2 * b ^ 4 * (64 * I₁ * (S.card : ℝ)) +
                60 * T * logT
              = 64 * C₄ * (a ^ 4 * (T * logT ^ 4)) + 128 * I₁ * (b ^ 4 * (S.card : ℝ)) +
                60 * T * logT := by ring
            _ = 4 * (16 * C₄ + 32 * I₁ + 15) * (T * logT) := by rw [ha4_eq, hb4_eq]; ring)
  exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq (by
    rw [show 4 * (16 * C₄ + 32 * I₁ + 15) * (T * logT) / (4 * a * b) =
      (16 * C₄ + 32 * I₁ + 15) * ((T * logT) / (a * b)) by ring, hab_div]; ring)
private lemma exists_ingham_type_II_compl_box_le :
    ∃ C_out : ℝ, 0 < C_out ∧ ∀ (T : ℝ) (X₀ : ℕ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (X₀ : ℝ) ≤ T → S.Nonempty → (∀ ρ ∈ S, |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) → (Integrable fun t : ℝ ↦
        (‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ *
          ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖) *
          ∑ ρ ∈ S, Real.exp (-|t - ρ.im|)) →
      ∫ t in (Set.Ioc (-2 * T) (2 * T))ᶜ, (‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ *
          ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + (t : ℂ) * I)‖) * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
        C_out * T ^ (3 / 4 : ℝ) * (S.card : ℝ) ^ (1 / 4 : ℝ) * (Real.log T) ^ (3 / 2 : ℝ) := by
  obtain ⟨Cζ, A, hCζ, hA, hζ_st⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) 1
  obtain ⟨Cp, hCp, hpoly⟩ :=
    exists_one_add_rpow_mul_exp_neg_le_ingham A (by norm_num : (0 : ℝ) < 1 / 8)
  let I_tail : ℝ := ∫ t : ℝ, Real.exp (-(1 / 8 : ℝ) * |t|)
  refine ⟨20 * Cζ * Cp * I_tail + 1, by positivity,
    fun T X₀ S hT hX₀_le hSne hS hsep hFK_int ↦ ?_⟩
  obtain ⟨hT_pos, _, hlogT_ge, _⟩ := ingham_T_basics hT
  let s : ℝ → ℂ := fun t ↦ (1 / 2 : ℝ) + (t : ℂ) * I
  have hsum10 : ∀ t : ℝ, ∑ ρ ∈ S, Real.exp (-(1 / 4 : ℝ) * |t - ρ.im|) ≤ 10 := fun t ↦ by
    have hexp : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 :=
      (exp_neg_le_inv_one_add (by norm_num)).trans (by norm_num)
    exact (sum_exp_neg_abs_sub_le_ingham (by norm_num : (0 : ℝ) < 1 / 4) t hsep).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hsqrtX₀_le_T : Real.sqrt (X₀ : ℝ) ≤ T :=
    (Real.sqrt_le_sqrt hX₀_le).trans (Real.sqrt_le_iff.mpr ⟨hT_pos.le, by nlinarith⟩)
  have hpt_c : ∀ t : ℝ, t ∈ (Set.Ioc (-2 * T) (2 * T))ᶜ →
      (‖riemannZeta (s t)‖ * ‖mollifierDirichlet X₀ (s t)‖) * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
        (20 * Cζ * Cp * T ^ (3 / 4 : ℝ)) * Real.exp (-(1 / 8 : ℝ) * |t|) := fun t ht ↦ by
    have htabs : 2 * T ≤ |t| := by
      rw [Set.mem_compl_iff, Set.mem_Ioc] at ht; push Not at ht
      rcases le_or_gt t (-2 * T) with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have h2 := ht hgt; rw [abs_of_pos (by linarith)]; linarith
    have hζ_t : ‖riemannZeta (s t)‖ ≤ Cζ * (1 + |t|) ^ A := by
      simpa [s] using hζ_st (s t) (by simp [s]) (by simp [s]; norm_num) (by simp [s]; linarith)
    have hM_t : ‖mollifierDirichlet X₀ (s t)‖ ≤ 2 * T :=
      (norm_mollifierDirichlet_le_two_sqrt (by simp [s])).trans (by linarith)
    have hsum_le : ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ 10 * Real.exp (-(3 / 8 : ℝ) * |t|) := by
      have h1 : ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤ Real.exp (-(3 / 8 : ℝ) * |t|) *
          ∑ ρ ∈ S, Real.exp (-(1 / 4 : ℝ) * |t - ρ.im|) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_; rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [htabs, abs_sub_abs_le_abs_sub t ρ.im, hS ρ hρ])
      nlinarith [hsum10 t, Real.exp_pos (-(3 / 8 : ℝ) * |t|)]
    have hexp_mid : Real.exp (-(1 / 8 : ℝ) * |t|) ≤ T ^ (-(1 / 4 : ℝ)) := by
      have hT_pow4 : T ≤ (T / 4) ^ (4 : ℕ) := by
        have h2 : 50 ≤ T / 4 := by linarith [Real.add_one_le_exp 200]
        have h4 : 2500 ≤ (T / 4) ^ 2 := by nlinarith
        have h125 : (125000 : ℝ) ≤ (T / 4) ^ 3 := by nlinarith
        nlinarith [show T = 4 * (T / 4) by ring, show (T / 4) ^ (4 : ℕ) = (T / 4) * (T / 4) ^ 3
          by ring]
      have h2 : T ^ (1 / 4 : ℝ) ≤ Real.exp (T / 4) :=
        ((Real.rpow_le_rpow hT_pos.le hT_pow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq
          (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num)).trans
          ((by linarith : T / 4 ≤ T / 4 + 1).trans (Real.add_one_le_exp _))
      exact (Real.exp_le_exp.mpr (by linarith : -(1 / 8 : ℝ) * |t| ≤ -(T / 4))).trans
        (by rw [Real.exp_neg, Real.rpow_neg hT_pos.le]; exact inv_anti₀ (by positivity) h2)
    have hexp38 : Real.exp (-(3 / 8 : ℝ) * |t|) = Real.exp (-(1 / 8 : ℝ) * |t|) *
        Real.exp (-(1 / 8 : ℝ) * |t|) * Real.exp (-(1 / 8 : ℝ) * |t|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 := (mul_le_mul (mul_le_mul hζ_t hM_t (norm_nonneg _) (by positivity)) hsum_le
      (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (by positivity)).trans_eq
      (by rw [hexp38])
    have hT34 : T * T ^ (-(1 / 4 : ℝ)) = T ^ (3 / 4 : ℝ) := by
      rw [show T * T ^ (-(1 / 4 : ℝ)) = T ^ (1 : ℝ) * T ^ (-(1 / 4 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hT_pos]; congr 1; norm_num
    have h2 : Cζ * (1 + |t|) ^ A * (2 * T) *
        (10 * (Real.exp (-(1 / 8 : ℝ) * |t|) * Real.exp (-(1 / 8 : ℝ) * |t|) *
          Real.exp (-(1 / 8 : ℝ) * |t|))) =
        20 * Cζ * ((1 + |t|) ^ A * Real.exp (-(1 / 8 : ℝ) * |t|)) *
          (T * Real.exp (-(1 / 8 : ℝ) * |t|)) * Real.exp (-(1 / 8 : ℝ) * |t|) := by ring
    rw [h2] at h1
    rw [← hT34]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left (hpoly |t| (abs_nonneg t)) (by positivity))
      (mul_le_mul_of_nonneg_left hexp_mid hT_pos.le) (by positivity) (by positivity))
      (Real.exp_pos _).le)
  have hN14 : 1 ≤ (S.card : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (Nat.one_le_cast.mpr
    hSne.card_pos) (by norm_num)
  have hL32 : 1 ≤ (Real.log T) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  exact ((MeasureTheory.setIntegral_mono_on hFK_int.integrableOn (((integrable_exp_neg_abs_mul
    (by norm_num : (0 : ℝ) < 1 / 8)).const_mul (20 * Cζ * Cp * T ^ (3 / 4 : ℝ)))).integrableOn
    measurableSet_Ioc.compl fun t ht ↦ hpt_c t ht).trans ((MeasureTheory.setIntegral_le_integral
      ((integrable_exp_neg_abs_mul (by norm_num)).const_mul _) (Filter.Eventually.of_forall
        fun _ ↦ by positivity)).trans_eq (MeasureTheory.integral_const_mul _ _))).trans ((by
    dsimp only [I_tail]
    nlinarith [Real.rpow_pos_of_pos hT_pos (3 / 4 : ℝ)] :
      (20 * Cζ * Cp * T ^ (3 / 4 : ℝ)) * (∫ t : ℝ, Real.exp (-(1 / 8 : ℝ) * |t|)) ≤
        (20 * Cζ * Cp * I_tail + 1) * T ^ (3 / 4 : ℝ) * 1 * 1).trans (by gcongr))
private lemma exists_ingham_type_II_card_le {C_II : ℝ} (hC_II : 0 < C_II) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ) (S : Finset ℂ),
      Real.exp 200 ≤ T → (1 / 2 : ℝ) + (Real.log T)⁻¹ ≤ σ → σ ≤ 1 - (Real.log T)⁻¹ →
      let X : ℝ := T ^ (1 / (2 - σ)); let Y : ℝ := T ^ (3 / (2 * (2 - σ))) / Real.log T
      let X₀ : ℕ := Nat.floor X; (∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
      (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
      (∀ ρ ∈ S, (1 / 4 : ℝ) ≤ C_II * Real.log T * Y ^ (1 / 2 - ρ.re) *
          ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)) →
      (S.card : ℝ) ≤ C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 4 := by
  obtain ⟨C_box, hC_box, hin_box⟩ := exists_ingham_type_II_in_box_le
  obtain ⟨C_out, hC_out, hcompl_box⟩ := exists_ingham_type_II_compl_box_le
  refine ⟨(4 * C_II * (C_box + C_out)) ^ (4 / 3 : ℝ) + 1, by positivity, ?_⟩
  intro T σ S hT hσ_lo hσ_hi; dsimp only; intro hS hsep hII; let logT : ℝ := Real.log T
  let X : ℝ := T ^ (1 / (2 - σ)); let Y : ℝ := T ^ (3 / (2 * (2 - σ))) / logT
  let X₀ := Nat.floor X; let E : ℝ := T ^ (3 * (1 - σ) / (2 - σ))
  obtain ⟨hT_pos, hT_ge1, _, hL_pos⟩ := ingham_T_basics hT
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  have hN_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  obtain ⟨_, hX₀_le_T, _, hY_pos, hY_ge16, _, _, _⟩ :=
    ingham_params_bounds hT hσ_lo (by linarith [inv_pos.mpr hL_pos])
  let s : ℝ → ℂ := fun t ↦ (1 / 2 : ℝ) + (t : ℂ) * I
  let F : ℝ → ℝ := fun t ↦ ‖riemannZeta (s t)‖ * ‖mollifierDirichlet X₀ (s t)‖
  have hF_exp_int : ∀ t₀ : ℝ, Integrable fun t : ℝ ↦ F t * Real.exp (-|t - t₀|) := fun t₀ ↦ by
    refine (((integrable_norm_riemannZeta_half_mul_exp t₀).comp_sub_right t₀).const_mul
      (2 * Real.sqrt (X₀ : ℝ))).mono' (((continuous_norm_riemannZeta_half.mul
        (continuous_norm_mollifierDirichlet_half X₀)).mul (by fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by dsimp only [F]; positivity) (Real.exp_pos _).le)]
    have hM := norm_mollifierDirichlet_le_two_sqrt (X₀ := X₀) (s := s t) (by simp [s])
    exact (by dsimp only [F]; gcongr : F t * Real.exp (-|t - t₀|) ≤ ‖riemannZeta (s t)‖ *
      (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-|t - t₀|)).trans_eq (by dsimp [s]; push_cast; ring_nf)
  have hFK_int : Integrable fun t : ℝ ↦ F t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) := by
    simpa only [Finset.mul_sum] using integrable_finsetSum S fun ρ _ ↦ hF_exp_int ρ.im
  have hsum_int : (S.card : ℝ) / 4 ≤
      C_II * logT * Y ^ (1 / 2 - σ) * ∫ t : ℝ, F t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) := by
    simp_rw [Finset.mul_sum]; rw [integral_finsetSum S fun ρ _ ↦ hF_exp_int ρ.im, Finset.mul_sum,
      div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
    have hshift : ∫ v : ℝ, F (ρ.im + v) * Real.exp (-|v|) = ∫ t : ℝ, F t * Real.exp (-|t - ρ.im|)
      := by simpa only [add_sub_cancel_left] using
        MeasureTheory.integral_add_left_eq_self (fun t : ℝ ↦ F t * Real.exp (-|t - ρ.im|)) ρ.im
    have hYρ := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
      (by linarith [(hS ρ hρ).1] : 1 / 2 - ρ.re ≤ 1 / 2 - σ)
    have hInt_nn : 0 ≤ ∫ t : ℝ, F t * Real.exp (-|t - ρ.im|) :=
      MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (by dsimp only [F]; positivity)
        (Real.exp_pos _).le
    have h1 : (1 / 4 : ℝ) ≤ C_II * logT * Y ^ (1 / 2 - σ) *
        ∫ t : ℝ, F t * Real.exp (-|t - ρ.im|) := by
      rw [← hshift]; exact (hII ρ hρ).trans (by gcongr)
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hfull_int : ∫ t : ℝ, F t * ∑ ρ ∈ S, Real.exp (-|t - ρ.im|) ≤
      (C_box + C_out) * T ^ (3 / 4 : ℝ) * (S.card : ℝ) ^ (1 / 4 : ℝ) * logT ^ (3 / 2 : ℝ) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Ioc hFK_int]
    exact (add_le_add (hin_box T X₀ S hT hX₀_le_T hSne hsep hFK_int) (hcompl_box T X₀ S hT
      hX₀_le_T hSne (fun ρ hρ ↦ (hS ρ hρ).2.2) hsep hFK_int)).trans_eq (by ring)
  have hN34 : (S.card : ℝ) ^ (3 / 4 : ℝ) ≤ (4 * C_II * (C_box + C_out)) *
      Y ^ (1 / 2 - σ) * T ^ (3 / 4 : ℝ) * logT ^ (5 / 2 : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left (hsum_int.trans (mul_le_mul_of_nonneg_left hfull_int
      (by positivity))) (by norm_num : (0 : ℝ) ≤ 4)
    rw [show 4 * ((S.card : ℝ) / 4) = (S.card : ℝ) ^ (3 / 4 : ℝ) * (S.card : ℝ) ^ (1 / 4 : ℝ) by
      rw [← Real.rpow_add hN_pos, show (3 / 4 : ℝ) + (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      ring] at h2
    have hL52 : logT * logT ^ (3 / 2 : ℝ) = logT ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hL_pos.le (by norm_num)]; congr 1; norm_num
    exact le_of_mul_le_mul_right (h2.trans_eq (by
      rw [show 4 * (C_II * logT * Y ^ (1 / 2 - σ) * ((C_box + C_out) * T ^ (3 / 4 : ℝ) *
        (S.card : ℝ) ^ (1 / 4 : ℝ) * logT ^ (3 / 2 : ℝ))) = 4 * C_II * (C_box + C_out) *
        Y ^ (1 / 2 - σ) * T ^ (3 / 4 : ℝ) * (logT * logT ^ (3 / 2 : ℝ)) *
        (S.card : ℝ) ^ (1 / 4 : ℝ) by ring, hL52])) (Real.rpow_pos_of_pos hN_pos _)
  have hY43 : Y ^ ((4 / 3 : ℝ) * (1 / 2 - σ)) * T ≤ E * logT ^ (2 / 3 : ℝ) := by
    have hsplit : Y ^ ((4 / 3 : ℝ) * (1 / 2 - σ)) * T =
        E * logT ^ ((4 / 3 : ℝ) * (σ - 1 / 2)) := by
      dsimp only [Y, E]; rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hT_pos.le, ← Real.rpow_neg_one logT, ← Real.rpow_mul hL_pos.le,
        mul_right_comm, ← Real.rpow_add_one hT_pos.ne']
      congr 1; · congr 1; field_simp [show 2 - σ ≠ 0 by linarith [inv_pos.mpr hL_pos]]; ring
      · congr 1; ring
    have hL_exp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ logT)
      (by linarith [inv_pos.mpr hL_pos] : (4 / 3 : ℝ) * (σ - 1 / 2) ≤ 2 / 3)
    rw [hsplit]; gcongr
  have h1 : (S.card : ℝ) ≤ (4 * C_II * (C_box + C_out)) ^ (4 / 3 : ℝ) *
      Y ^ ((4 / 3 : ℝ) * (1 / 2 - σ)) * T * logT ^ ((5 / 2 : ℝ) * (4 / 3 : ℝ)) := by
    have hpow := Real.rpow_le_rpow (by positivity) hN34 (by norm_num : (0 : ℝ) ≤ 4 / 3)
    rw [← Real.rpow_mul hN_pos.le, show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
        (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hY_pos.le,
      ← Real.rpow_mul hT_pos.le, ← Real.rpow_mul hL_pos.le,
      show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, Real.rpow_one, mul_comm (1 / 2 - σ)] at hpow
    simpa only [Y, logT] using hpow
  have hL4 : logT ^ (2 / 3 : ℝ) * logT ^ ((5 / 2 : ℝ) * (4 / 3 : ℝ)) = logT ^ 4 := by
    rw [← Real.rpow_add hL_pos, show (2 / 3 : ℝ) + (5 / 2 : ℝ) * (4 / 3 : ℝ) = ((4 : ℕ) : ℝ) by
      norm_num, Real.rpow_natCast]
  have h2 : (4 * C_II * (C_box + C_out)) ^ (4 / 3 : ℝ) * Y ^ ((4 / 3 : ℝ) * (1 / 2 - σ)) * T *
      logT ^ ((5 / 2 : ℝ) * (4 / 3 : ℝ)) ≤ (4 * C_II * (C_box + C_out)) ^ (4 / 3 : ℝ) * E *
        logT ^ 4 := by
    rw [mul_assoc _ (Y ^ _), ← hL4]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY43 (by positivity))
      (by positivity)).trans_eq (by ring)
  dsimp only [E, logT] at h2
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_le_of_nonneg le_rfl zero_le_one) (by positivity)) (by positivity))
/-! ### Section 4: Main Zero-Density Theorems -/
/-- **Ingham's Zero-Density Theorem (1940)** for the Riemann zeta function:
there exists an absolute constant `C > 0` such that for all `T ≥ 3` and all `1/2 ≤ σ ≤ 1`,
`N(σ, T) ≤ C * T^(3(1 - σ)/(2 - σ)) * (log T)^7`. -/
public theorem exists_ingham_zero_density :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 7 := by
  obtain ⟨T₀, C_II, hT₀_exp, hC_II, hdich⟩ := exists_ingham_zero_detection_dichotomy
  obtain ⟨C_I, hC_I, htypeI⟩ := exists_ingham_type_I_card_le; obtain ⟨C_2, hC_2, htypeII⟩ :=
    exists_ingham_type_II_card_le hC_II
  obtain ⟨C₀, hC₀, hzero⟩ := exists_zetaZeroCount_zero_le; obtain ⟨Csep, hCsep, hsep_red⟩ :=
    exists_separated_zero_reduction
  let C_mid : ℝ := 2 * C₀ + 2 * Csep * (C_I + C_2); let C_all : ℝ :=
    max (max (C₀ * T₀ * Real.log T₀) (C₀ * Real.exp 2)) (max (C_mid * Real.exp 3) C_mid)
  refine ⟨C_all, lt_of_lt_of_le (by dsimp only [C_mid]; positivity : 0 < C_mid)
    ((le_max_right _ _).trans (le_max_right _ _)), fun T hT σ hσ_lo hσ_hi ↦ ?_⟩
  have ⟨hT_pos, hT_ge1⟩ : 0 < T ∧ (1 : ℝ) ≤ T := ⟨by linarith, by linarith⟩
  let logT : ℝ := Real.log T; let E : ℝ := T ^ (3 * (1 - σ) / (2 - σ))
  have hL_ge1 : 1 ≤ logT := by
    simpa using Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hL_pos : 0 < logT := by linarith
  by_cases hT_lt : T < T₀
  · have hT₀_pos : 0 < T₀ := (Real.exp_pos 200).trans_le hT₀_exp
    have hle := ((Nat.cast_le.mpr (zetaZeroCount_anti_left (by linarith : (0 : ℝ) ≤ σ))).trans
      (hzero T (by linarith))).trans (mul_le_mul (mul_le_mul_of_nonneg_left hT_lt.le hC₀.le)
        (Real.log_le_log hT_pos hT_lt.le) (Real.log_nonneg hT_ge1) (by positivity))
    have hE_ge1 : 1 ≤ E := Real.one_le_rpow hT_ge1
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hσ_hi)) (by linarith))
    have hCall_pos : 0 ≤ C_all := by dsimp only [C_all]; positivity
    have hEL7 : (1 : ℝ) ≤ E * logT ^ 7 :=
      one_mul (1 : ℝ) ▸ mul_le_mul hE_ge1 (one_le_pow₀ hL_ge1) zero_le_one (by positivity)
    have hC0T0 : C₀ * T₀ * Real.log T₀ ≤ C_all := (le_max_left _ _).trans (le_max_left _ _)
    nlinarith
  push Not at hT_lt; have hT_exp : Real.exp 200 ≤ T := hT₀_exp.trans hT_lt
  have hmid : ∀ σ' : ℝ, (1 / 2 : ℝ) + logT⁻¹ ≤ σ' → σ' ≤ 1 - logT⁻¹ →
      (zetaZeroCount σ' T : ℝ) ≤ C_mid * T ^ (3 * (1 - σ') / (2 - σ')) * logT ^ 7 := by
    intro σ' hσ'_lo hσ'_hi; let E' : ℝ := T ^ (3 * (1 - σ') / (2 - σ'))
    let Z := zetaZerosInBox σ' T
    let Z_lo := Z.filter fun ρ ↦ |ρ.im| < logT ^ 2; let Z_hi := Z.filter fun ρ ↦ ¬ |ρ.im| < logT ^ 2
    have hZ_lo_bd : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ 2 * C₀ * logT ^ 3 := by
      have hle1 : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ (zetaZeroCount 0 (logT ^ 2) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast Finset.sum_le_sum_of_subset fun ρ hρ ↦ by
          rw [Finset.mem_filter] at hρ; obtain ⟨hζ, _, hre_hi, _⟩ := mem_zetaZerosInBox.mp hρ.1
          exact mem_zetaZerosInBox.mpr ⟨hζ, by linarith [inv_pos.mpr hL_pos], hre_hi, hρ.2.le⟩
      have hlog_sq : Real.log (logT ^ 2) ≤ 2 * logT := by
        rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hL_pos]
      have hL_200 : 200 ≤ logT := (ingham_T_basics hT_exp).2.2.1
      exact (hle1.trans (hzero (logT ^ 2) (by nlinarith))).trans
        ((mul_le_mul_of_nonneg_left hlog_sq (by positivity)).trans_eq (by ring))
    obtain ⟨S₁, S₂, hS₁, hS₂, hsep₁, hsep₂, hhi_bd⟩ := hsep_red T Z_hi hT fun ρ hρ ↦ by
      obtain ⟨hζ, _, hre_hi, him⟩ := mem_zetaZerosInBox.mp (Finset.filter_subset _ Z hρ)
      exact ⟨hζ, by linarith [inv_pos.mpr hL_pos], hre_hi, him⟩
    have hsep_card_bd : ∀ S : Finset ℂ, S ⊆ Z_hi →
        (∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) →
        (S.card : ℝ) ≤ (C_I + C_2) * E' * logT ^ 6 := fun S hSZ hsepS ↦ by
      let X : ℝ := T ^ (1 / (2 - σ')); let Y : ℝ := T ^ (3 / (2 * (2 - σ'))) / logT
      let X₀ := Nat.floor X; let U := Nat.ceil (8 * Y * logT)
      let S_I : Finset ℂ := S.filter fun ρ ↦ (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X₀ U,
          (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)‖
      let S_II : Finset ℂ := S.filter fun ρ ↦ (1 / 4 : ℝ) ≤ C_II * logT * Y ^ (1 / 2 - ρ.re) *
          ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            ‖mollifierDirichlet X₀ ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)
      have hcov : S ⊆ S_I ∪ S_II := fun ρ hρ ↦ by
        have hρ_hi := hSZ hρ; rw [Finset.mem_filter] at hρ_hi
        obtain ⟨hζ, hre_lo, _, him_hi⟩ := mem_zetaZerosInBox.mp hρ_hi.1
        exact (hdich T hT_lt σ' hσ'_lo (by linarith [inv_pos.mpr hL_pos]) ρ hζ hre_lo
          (not_lt.mp hρ_hi.2) him_hi).elim
          (fun h1 ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hρ, h1⟩))
          (fun h2 ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hρ, h2⟩))
      have hS_sub : ∀ S' : Finset ℂ, S' ⊆ S → (∀ ρ ∈ S', σ' ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) ∧
          (∀ ρ₁ ∈ S', ∀ ρ₂ ∈ S', ρ₁ ≠ ρ₂ → 1 ≤ |ρ₁.im - ρ₂.im|) := fun S' hS' ↦
        ⟨fun ρ hρ ↦ (mem_zetaZerosInBox.mp (Finset.filter_subset _ Z (hSZ (hS' hρ)))).2,
         fun ρ₁ h₁ ρ₂ h₂ ↦ hsepS ρ₁ (hS' h₁) ρ₂ (hS' h₂)⟩
      have hSI_bd := htypeI T σ' S_I hT_exp hσ'_lo hσ'_hi
        (hS_sub S_I (Finset.filter_subset _ S)).1 (hS_sub S_I (Finset.filter_subset _ S)).2
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
      have hSII_bd0 := htypeII T σ' S_II hT_exp hσ'_lo hσ'_hi
        (hS_sub S_II (Finset.filter_subset _ S)).1 (hS_sub S_II (Finset.filter_subset _ S)).2
        (fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2)
      have hSII_bd : (S_II.card : ℝ) ≤ C_2 * E' * logT ^ 6 := hSII_bd0.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL_ge1 (by norm_num)) (by positivity))
      have hS_union : (S.card : ℝ) ≤ (S_I.card : ℝ) + (S_II.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le S_I S_II)
      dsimp only [E', logT] at hSI_bd hSII_bd ⊢; linarith
    have hZ_hi_bd : ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) ≤ 2 * Csep * (C_I + C_2) * E' * logT ^ 7 :=
      hhi_bd.trans ((mul_le_mul_of_nonneg_left (by
        linarith [hsep_card_bd S₁ hS₁ hsep₁, hsep_card_bd S₂ hS₂ hsep₂] :
          (S₁.card : ℝ) + (S₂.card : ℝ) ≤ 2 * (C_I + C_2) * E' * logT ^ 6)
        (by positivity)).trans_eq (by ring))
    have hE'_ge1 : 1 ≤ E' := Real.one_le_rpow hT_ge1
      (div_nonneg (mul_nonneg (by norm_num) (by linarith [inv_pos.mpr hL_pos]))
        (by linarith [inv_pos.mpr hL_pos]))
    have hlo_final : ∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ) ≤ 2 * C₀ * E' * logT ^ 7 :=
      (hZ_lo_bd.trans (mul_le_mul_of_nonneg_left ((one_mul _).symm.trans_le (mul_le_mul hE'_ge1
        (pow_le_pow_right₀ hL_ge1 (by norm_num : (3 : ℕ) ≤ 7)) (by positivity)
        (by positivity))) (by positivity))).trans_eq (by ring)
    rw [show (zetaZeroCount σ' T : ℝ) = (∑ ρ ∈ Z_lo, (zetaZeroOrder ρ : ℝ)) +
        ∑ ρ ∈ Z_hi, (zetaZeroOrder ρ : ℝ) by
      rw [show zetaZeroCount σ' T = ∑ ρ ∈ Z, zetaZeroOrder ρ from rfl, Nat.cast_sum]
      simpa [Z_lo, Z_hi] using (Finset.sum_filter_add_sum_filter_not Z
        (fun ρ ↦ |ρ.im| < logT ^ 2) (fun ρ ↦ (zetaZeroOrder ρ : ℝ))).symm]
    dsimp only [C_mid, E'] at hZ_hi_bd hlo_final ⊢
    exact (add_le_add hlo_final hZ_hi_bd).trans_eq (by ring)
  have hT_rpow_inv : ∀ c : ℝ, T ^ (c * logT⁻¹) = Real.exp c := fun c ↦ by
    rw [Real.rpow_def_of_pos hT_pos, show logT * (c * logT⁻¹) = c by field_simp [hL_pos.ne']]
  by_cases hσ_small : σ ≤ 1 / 2 + logT⁻¹
  · have hexp_ge : 1 - 2 * logT⁻¹ ≤ 3 * (1 - σ) / (2 - σ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [inv_pos.mpr hL_pos]
    have hT_le : T ≤ Real.exp 2 * E := by
      rw [show T = Real.exp 2 * T ^ (1 - 2 * logT⁻¹) by
        rw [← hT_rpow_inv 2, ← Real.rpow_add hT_pos, add_sub_cancel, Real.rpow_one]]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT_ge1 hexp_ge) (by positivity)
    have hC_le : C₀ * Real.exp 2 ≤ C_all := (le_max_right _ _).trans (le_max_left _ _)
    have hL7 : logT ≤ logT ^ 7 :=
      (pow_one logT).symm.trans_le (pow_le_pow_right₀ hL_ge1 (by norm_num))
    exact ((Nat.cast_le.mpr (zetaZeroCount_anti_left (by linarith))).trans
      (hzero T (by linarith))).trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hT_le hC₀.le) hL_pos.le).trans_eq (by ring)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hC_le (by positivity)) hL7
          (by positivity) (by dsimp only [C_all]; positivity)))
  push Not at hσ_small; by_cases hσ_large : σ ≤ 1 - logT⁻¹
  · exact (hmid σ hσ_small.le hσ_large).trans
      (by dsimp [logT]; gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  push Not at hσ_large; let σ₁ : ℝ := 1 - logT⁻¹
  have hσ₁_lo : (1 / 2 : ℝ) + logT⁻¹ ≤ σ₁ := by
    have hL_200 : 200 ≤ logT := (ingham_T_basics hT_exp).2.2.1; dsimp only [σ₁]
    have h200 : logT⁻¹ ≤ 1 / 200 := (inv_le_comm₀ hL_pos (by norm_num)).mpr (by linarith); linarith
  have hT₁_le : T ^ (3 * (1 - σ₁) / (2 - σ₁)) ≤ Real.exp 3 := (Real.rpow_le_rpow_of_exponent_le
    hT_ge1 (by dsimp only [σ₁]; rw [div_le_iff₀ (by linarith [inv_pos.mpr hL_pos])]
               nlinarith [inv_pos.mpr hL_pos])).trans_eq (hT_rpow_inv 3)
  have hE_ge1 : 1 ≤ E := Real.one_le_rpow hT_ge1 (div_nonneg (by linarith) (by linarith))
  have hC_mid : C_mid * Real.exp 3 ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
  exact (((Nat.cast_le.mpr (zetaZeroCount_anti_left hσ_large.le)).trans
    (hmid σ₁ hσ₁_lo le_rfl)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT₁_le
      (by positivity)) (by positivity))).trans ((mul_le_mul hC_mid ((one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right hE_ge1 (by positivity))) (by positivity)
        (by dsimp only [C_all]; positivity)).trans_eq (by dsimp only [E]; ring))
end RiemannZeta
