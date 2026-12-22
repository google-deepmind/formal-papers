module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Analytic Convex Classes, Ma–Minda Realization, and Logarithmic Coefficients

Develops three pillars of univalent function theory on `Metric.ball (0 : ℂ) 1`:
(1) the analytic convex class $\mathcal{C}$ (`Complex.IsConvexAnalytic`), its univalence via the
boundary winding-number criterion, and Study's convex image theorem;
(2) the Ma–Minda convex class $\mathcal{C}(\Phi)$ (`Complex.IsMaMindaConvex`), Carathéodory
bridges, ODE realization, and explicit second/third Taylor coefficients;
(3) logarithmic coefficients $\gamma_n(f)$ (`Complex.logCoeff`), local/global holomorphic inverses
(`Complex.IsLocalInverseAtZero`, `Complex.localInvZero`), inverse logarithmic coefficients
$\Gamma_n(f)$ (`Complex.invLogCoeff`), global half-logarithm series on `ball 0 1` and
`ball 0 (1 / 4)` (via Koebe's $1/4$ theorem), and Ma–Minda logarithmic coefficient identities.

## Main declarations

- `Complex.IsConvexAnalytic`, `Complex.IsConvexAnalytic.isSchlicht`,
  `Complex.IsConvexAnalytic.convex_image_ball`
- `Complex.IsMaMindaConvex`, `Complex.IsMaMindaConvex.isConvexAnalytic`,
  `Complex.exists_isMaMindaConvex_eq_comp_cayleySchwarzMap`,
  `Complex.coeff_two_three_of_eq_comp_cayleySchwarzMap`,
  `Complex.IsMaMindaConvex.exists_isNormalizedCaratheodory_coeff_two_three`
- `Complex.logCoeff`, `Complex.IsSchlicht.exists_holomorphic_half_log_dslope`,
  `Complex.IsLocalInverseAtZero`, `Complex.localInvZero`, `Complex.invLogCoeff`,
  `Complex.IsSchlicht.exists_holomorphic_half_log_invFunOn`,
  `Complex.logCoeff_one_two_of_eq_comp_cayleySchwarzMap`,
  `Complex.invLogCoeff_one_two_of_eq_comp_cayleySchwarzMap`

## References

* Prachi Prajna Dash, Jugal Kishore Prajapat, *On certain analytic functions defined by
  differential inequality*, arXiv:2406.13298 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped Interval Real

namespace Complex

/-! ### Private holomorphic logarithm helper on a disc -/

private lemma exists_holomorphic_log_on_ball {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧ L 0 = Complex.log (g 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt L (deriv g z / g z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = g z := by
  obtain ⟨H, hH⟩ := ((hg.deriv isOpen_ball).div hg hne).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ H z - H 0 + Complex.log (g 0)
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt L (deriv g z / g z) z :=
    fun z hz ↦ ((hH z hz).sub_const (H 0)).add_const (Complex.log (g 0))
  have hL0 : L 0 = Complex.log (g 0) := by simp [L]
  let k : ℂ → ℂ := fun z ↦ g z * Complex.exp (-L z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt k 0 z := fun z hz ↦
    (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hL z hz).neg.cexp).congr_deriv (by have := hne z hz; field_simp [this]; ring)
  have hk0 : k 0 = 1 := by
    have hg0 := hne 0 (mem_ball_self hr)
    simp only [k, hL0, Complex.exp_neg, Complex.exp_log hg0, mul_inv_cancel₀ hg0]
  refine ⟨L, fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt, hL0, hL, fun z hz ↦ ?_⟩
  have hkz : g z * Complex.exp (-L z) = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self hr)).trans hk0
  rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

/-! ### Pillar 1: Analytic convex class $\mathcal{C}$ and univalence -/

section ConvexAnalytic

/-- The analytic convex class $\mathcal{C}$ on `Metric.ball (0 : ℂ) 1`: functions in $\mathcal{A}$
with nonvanishing derivative satisfying `0 < (1 + z * f''(z) / f'(z)).re`. -/
def IsConvexAnalytic (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * deriv (deriv f) z / deriv f z).re

/-- Definitional characterization of `Complex.IsConvexAnalytic`. -/
@[simp, grind =]
theorem isConvexAnalytic_iff {f : ℂ → ℂ} :
    IsConvexAnalytic f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * deriv (deriv f) z / deriv f z).re := Iff.rfl

/-- Every function in `Complex.IsConvexAnalytic` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsConvexAnalytic.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsConvexAnalytic` has nonvanishing derivative on `ball 0 1`. -/
theorem IsConvexAnalytic.deriv_ne_zero {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1 z hz

/-- Every function in `Complex.IsConvexAnalytic` satisfies `0 < (1 + z * f''(z) / f'(z)).re`. -/
theorem IsConvexAnalytic.re_one_add_mul_deriv_div_pos {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (1 + z * deriv (deriv f) z / deriv f z).re := hf.2.2 z hz

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

/-- Membership in `Complex.IsConvexAnalytic` is preserved by agreement on `ball 0 1`. -/
theorem IsConvexAnalytic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsConvexAnalytic f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsConvexAnalytic f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq; have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ by rw [← hd1 hz]; exact hf.deriv_ne_zero hz,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.re_one_add_mul_deriv_div_pos hz⟩

/-- The identity map belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_id : IsConvexAnalytic id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero,
    fun _ _ ↦ by rw [hd, deriv_const]; simp⟩

/-- No constant function belongs to `Complex.IsConvexAnalytic`. -/
theorem not_isConvexAnalytic_const (c : ℂ) : ¬ IsConvexAnalytic (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `Complex.IsConvexAnalytic`. -/
theorem exists_isConvexAnalytic : ∃ f : ℂ → ℂ, IsConvexAnalytic f := ⟨id, isConvexAnalytic_id⟩

/-- Negative non-tautology witness for `Complex.IsConvexAnalytic`. -/
theorem exists_not_isConvexAnalytic : ∃ f : ℂ → ℂ, ¬ IsConvexAnalytic f :=
  ⟨fun _ ↦ 0, not_isConvexAnalytic_const 0⟩

private lemma abs_pathAngleVar_lt_two_pi_of_injOn_im {η : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d)
    (hη : TauCeti.IsPiecewiseC1On η c d) (hne : ∀ t ∈ Icc c d, η t ≠ 0)
    (hinj : Set.InjOn (fun t ↦ (η t).im) (Icc c d)) : |pathAngleVar η c d| < 2 * Real.pi := by
  by_cases hzero : ∃ t₀ ∈ Icc c d, (η t₀).im = 0
  · obtain ⟨t₀, ht₀, him0⟩ := hzero
    rcases lt_or_gt_of_ne (fun hre0 ↦ hne t₀ ht₀ (Complex.ext hre0 him0)) with hre | hre
    · refine abs_pathAngleVar_lt_two_pi_of_slitPlane hη (u := -1) (by norm_num) fun t ht ↦ ?_
      rw [uIcc_of_le hcd] at ht; rw [Complex.mem_slitPlane_iff]
      by_cases htt₀ : t = t₀
      · subst htt₀; left; simpa using hre
      · right; simpa using fun h ↦ htt₀ (hinj ht ht₀ (h.trans him0.symm))
    · refine abs_pathAngleVar_lt_two_pi_of_slitPlane hη (u := 1) one_ne_zero fun t ht ↦ ?_
      rw [uIcc_of_le hcd] at ht; rw [one_mul, Complex.mem_slitPlane_iff]
      by_cases htt₀ : t = t₀
      · subst htt₀; exact Or.inl hre
      · exact Or.inr fun h ↦ htt₀ (hinj ht ht₀ (h.trans him0.symm))
  · push Not at hzero
    refine abs_pathAngleVar_lt_two_pi_of_slitPlane hη (u := 1) one_ne_zero fun t ht ↦ ?_
    rw [uIcc_of_le hcd] at ht; rw [one_mul, Complex.mem_slitPlane_iff]; exact Or.inr (hzero t ht)

private lemma exists_phase_split {φ : ℝ → ℝ} (hmono : StrictMono φ) (hcont : Continuous φ)
    (hper : ∀ t : ℝ, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) :
    ∃ (k : ℤ) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧
      φ a = (k : ℝ) * (2 * Real.pi) ∧ φ b = (k : ℝ) * (2 * Real.pi) + Real.pi ∧
      φ (a + 2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
  let k : ℤ := ⌊φ 0 / (2 * Real.pi)⌋ + 1; let y₀ : ℝ := (k : ℝ) * (2 * Real.pi)
  have hy₀_lo : φ 0 ≤ y₀ := (div_le_iff₀ Real.two_pi_pos).mp
    (by push_cast [k]; exact (Int.lt_floor_add_one _).le)
  have hy₀_hi : y₀ ≤ φ (2 * Real.pi) := by
    have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (φ 0 / (2 * Real.pi)))
    have hper0 : φ (2 * Real.pi) = φ 0 + 2 * Real.pi := by simpa using hper 0
    rw [hper0]; dsimp [y₀, k]; push_cast; linarith
  obtain ⟨a, _, hφa⟩ :=
    intermediate_value_Icc Real.two_pi_pos.le hcont.continuousOn ⟨hy₀_lo, hy₀_hi⟩
  have hφa2 : φ (a + 2 * Real.pi) = y₀ + 2 * Real.pi := by rw [hper a, hφa]
  obtain ⟨b, _, hφb⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] : a ≤ a + 2 * Real.pi)
    hcont.continuousOn (show y₀ + Real.pi ∈ Icc (φ a) (φ (a + 2 * Real.pi)) from
      ⟨by linarith [hφa, Real.pi_pos], by linarith [hφa2, Real.pi_pos]⟩)
  exact ⟨k, a, b, hmono.lt_iff_lt.mp (by linarith [hφa, hφb, Real.pi_pos]),
    hmono.lt_iff_lt.mp (by linarith [hφb, hφa2, Real.pi_pos]), hφa, hφb, hφa2⟩

private lemma re_unitCircleWindingNumber_le_one_of_scaled_convex {f L : ℂ → ℂ}
    (hf : IsConvexAnalytic f) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hg_an : AnalyticOnNhd ℂ (fun z ↦ f ((r : ℂ) * z)) (Metric.closedBall 0 1))
    (hL_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv (deriv f) z / deriv f z) z)
    (hL_exp : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = deriv f z)
    {w : ℂ} (hw : w ∉ (fun z ↦ f ((r : ℂ) * z)) '' Metric.sphere 0 1) :
    (unitCircleWindingNumber (fun z ↦ f ((r : ℂ) * z)) w).re ≤ 1 := by
  let g : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z)
  let ζ : ℝ → ℂ := fun t ↦ (r : ℂ) * Complex.exp ((t : ℂ) * I)
  let η : ℝ → ℂ := fun t ↦ g (Complex.exp ((t : ℂ) * I)) - w
  have hζ_mem : ∀ t : ℝ, ζ t ∈ Metric.ball (0 : ℂ) 1 := fun t ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1
  have hζ_per : ∀ t : ℝ, ζ (t + 2 * Real.pi) = ζ t := fun t ↦ by
    simp only [ζ, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hζ_deriv : ∀ t : ℝ, HasDerivAt ζ (I * ζ t) t := fun t ↦
    (((by simpa using (hasDerivAt_id t).ofReal_comp.mul_const I :
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I t).cexp).const_mul (r : ℂ)).congr_deriv
      (by dsimp [ζ]; ring)
  have hη_ne : ∀ t : ℝ, η t ≠ 0 := fun t h0 ↦
    hw ⟨Complex.exp ((t : ℂ) * I), by simp [Complex.norm_exp_ofReal_mul_I], sub_eq_zero.mp h0⟩
  have hη_c1 : ∀ a b : ℝ, TauCeti.IsPiecewiseC1On η a b := fun a b ↦
    (isPiecewiseC1On_comp_exp_mul_I (hg_an.mono sphere_subset_closedBall) a b).sub
      (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const)
  let φ : ℝ → ℝ := fun t ↦ t + Real.pi / 2 + (L (ζ t)).im
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (1 + ζ t * deriv (deriv f) (ζ t) / deriv f (ζ t)).re t := fun t ↦ by
    have hLζ : HasDerivAt (fun s : ℝ ↦ L (ζ s))
        (I * (ζ t * deriv (deriv f) (ζ t) / deriv f (ζ t))) t :=
      ((hL_deriv (ζ t) (hζ_mem t)).scomp t (hζ_deriv t)).congr_deriv (by rw [smul_eq_mul]; ring)
    refine (((hasDerivAt_id t).add_const (Real.pi / 2)).add
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hLζ)).congr_deriv ?_
    simp only [imCLM_apply, I_mul_im, add_re, one_re]
  have hφ_mono : StrictMono φ := strictMono_of_deriv_pos fun t ↦ by
    rw [(hφ_deriv t).deriv]; exact hf.re_one_add_mul_deriv_div_pos (hζ_mem t)
  obtain ⟨k, a, b, hab, hba2, hφa, hφb, hφa2⟩ := exists_phase_split hφ_mono
    (continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt)
    (fun t ↦ by dsimp [φ]; rw [hζ_per t]; ring)
  have hy_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (η s).im) (r * Real.exp (L (ζ t)).re * Real.sin (φ t)) t := fun t ↦ by
    have hηd : HasDerivAt η (I * ζ t * deriv f (ζ t)) t :=
      ((((hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hζ_mem t))).hasDerivAt).scomp t (hζ_deriv t)).congr_deriv
        (by rw [smul_eq_mul])).sub_const w
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hηd).congr_deriv ?_
    have hpolar : I * ζ t * deriv f (ζ t) =
        ((r * Real.exp (L (ζ t)).re : ℝ) : ℂ) * Complex.exp ((φ t : ℂ) * I) := by
      have hLsplit : deriv f (ζ t) =
          Complex.exp ((L (ζ t)).re : ℂ) * Complex.exp (((L (ζ t)).im : ℂ) * I) := by
        rw [← Complex.exp_add, Complex.re_add_im, hL_exp (ζ t) (hζ_mem t)]
      rw [hLsplit, Complex.ofReal_mul, Complex.ofReal_exp]; dsimp only [ζ, φ]; push_cast
      rw [show ((t : ℂ) + (Real.pi : ℂ) / 2 + ((L (ζ t)).im : ℂ)) * I =
          (Real.pi : ℂ) / 2 * I + (t : ℂ) * I + ((L (ζ t)).im : ℂ) * I by ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
    simp only [imCLM_apply, hpolar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hy_cont : Continuous (fun s : ℝ ↦ (η s).im) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  have hmono_ab : StrictMonoOn (fun s : ℝ ↦ (η s).im) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hy_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hy_deriv t).deriv]
    have h1 := hφa ▸ hφ_mono ht.1; have h2 := hφb ▸ hφ_mono ht.2
    have hsin : 0 < Real.sin (φ t) := by
      have h := Real.sin_add_int_mul_two_pi (φ t - (k : ℝ) * (2 * Real.pi)) k
      rw [sub_add_cancel] at h; rw [h]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hanti_ba : StrictAntiOn (fun s : ℝ ↦ (η s).im) (Icc b (a + 2 * Real.pi)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc b (a + 2 * Real.pi)) hy_cont.continuousOn
      fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hy_deriv t).deriv]
    have h1 := hφb ▸ hφ_mono ht.1; have h2 := hφa2 ▸ hφ_mono ht.2
    have hsin : Real.sin (φ t) < 0 := by
      set u := φ t - ((k : ℝ) * (2 * Real.pi) + Real.pi)
      have h2' := Real.sin_add_int_mul_two_pi (u + Real.pi) k
      rw [show u + Real.pi + (k : ℤ) * (2 * Real.pi) = φ t by dsimp [u]; ring,
        Real.sin_add_pi] at h2'
      have hpos := Real.sin_pos_of_pos_of_lt_pi (x := u) (by linarith) (by linarith)
      linarith
    exact mul_neg_of_pos_of_neg (by positivity) hsin
  have hvar1 := abs_pathAngleVar_lt_two_pi_of_injOn_im hab.le (hη_c1 a b) (fun t _ ↦ hη_ne t)
    hmono_ab.injOn
  have hvar2 := abs_pathAngleVar_lt_two_pi_of_injOn_im hba2.le (hη_c1 b (a + 2 * Real.pi))
    (fun t _ ↦ hη_ne t) hanti_ba.injOn
  have hshift : pathAngleVar η (-Real.pi) Real.pi = pathAngleVar η a (a + 2 * Real.pi) := by
    rw [pathAngleVar_eq_integral (hη_c1 (-Real.pi) Real.pi) (fun t _ ↦ hη_ne t),
      pathAngleVar_eq_integral (hη_c1 a (a + 2 * Real.pi)) (fun t _ ↦ hη_ne t)]
    have hη_per : Function.Periodic η (2 * Real.pi) := fun t ↦ by
      dsimp [η, g]; exact congrArg (fun z ↦ f z - w) (hζ_per t)
    have hper : Function.Periodic (fun t : ℝ ↦ (deriv η t / η t).im) (2 * Real.pi) := fun t ↦ by
      have hd : deriv η (t + 2 * Real.pi) = deriv η t := by
        simpa only [Function.comp_def, funext hη_per] using
          (deriv_comp_add_const η (2 * Real.pi) t).symm
      dsimp only; rw [hd, hη_per t]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq (-Real.pi) a
  have hlt2 : |(unitCircleWindingNumber g w).re| < 2 := by
    rw [re_unitCircleWindingNumber_eq_pathAngleVar_div, hshift,
      ← pathAngleVar_add (hη_c1 a b) (hη_c1 b (a + 2 * Real.pi))
        (fun t _ ↦ hη_ne t) (fun t _ ↦ hη_ne t),
      abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    linarith [abs_add_le (pathAngleVar η a b) (pathAngleVar η b (a + 2 * Real.pi))]
  obtain ⟨m, hm⟩ := exists_int_unitCircleWindingNumber
    (isPiecewiseC1On_comp_exp_mul_I (hg_an.mono sphere_subset_closedBall) (-Real.pi) Real.pi) hw
  rw [hm, Complex.intCast_re] at hlt2 ⊢
  exact_mod_cast Int.le_sub_one_of_lt (show m < 2 by exact_mod_cast (abs_lt.mp hlt2).2)

private lemma injOn_scaled_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) : Set.InjOn (fun z ↦ f ((r : ℂ) * z)) (Metric.ball 0 1) := by
  let g : ℂ → ℂ := fun z ↦ f ((r : ℂ) * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r⁻¹) :=
    hf.isNormalizedAnalytic.differentiableOn.comp
      ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left hz hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall 0 1) := fun _ hz ↦
    hg_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hz).trans_lt ((one_lt_inv₀ hr0).mpr hr1))))
  have hg_nc : ¬ Set.EqOn g (fun _ ↦ g 0) (Metric.ball 0 1) := fun hconst ↦ by
    have h0 := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)
    have hf0 : HasDerivAt f 1 ((r : ℂ) * 0) := by
      simpa [hf.isNormalizedAnalytic.deriv_zero] using
        (hf.isNormalizedAnalytic.differentiableOn.differentiableAt h0).hasDerivAt
    have hd1 : HasDerivAt g (r : ℂ) 0 := by
      simpa [g, Function.comp_def] using
        hf0.comp 0 (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ))
    exact (Complex.ofReal_ne_zero.mpr hr0.ne') (hd1.unique
      ((hasDerivAt_const (0 : ℂ) (g 0)).congr_of_eventuallyEq (hconst.eventuallyEq_of_mem h0)))
  obtain ⟨L, _, _, hL_deriv, hL_exp⟩ := exists_holomorphic_log_on_ball one_pos
    (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball) (fun _ hz ↦ hf.deriv_ne_zero hz)
  exact injOn_ball_of_re_unitCircleWindingNumber_le_one hg_an hg_nc fun _ hw ↦
    re_unitCircleWindingNumber_le_one_of_scaled_convex hf hr0 hr1 hg_an hL_deriv hL_exp hw

/-- **Univalence of analytic convex functions.** Every function in `Complex.IsConvexAnalytic` is
univalent on `Metric.ball (0 : ℂ) 1` and hence belongs to `Complex.IsSchlicht`. -/
theorem IsConvexAnalytic.isSchlicht {f : ℂ → ℂ} (hf : IsConvexAnalytic f) : IsSchlicht f := by
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  refine ⟨hf.isNormalizedAnalytic, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_⟩
  let r : ℝ := (1 + max ‖z₁‖ ‖z₂‖) / 2
  have hmax : max ‖z₁‖ ‖z₂‖ < 1 := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  have hr0 : 0 < r := by dsimp [r]; linarith [le_max_left ‖z₁‖ ‖z₂‖, norm_nonneg z₁]
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hdiv_mem : ∀ z : ℂ, ‖z‖ ≤ max ‖z₁‖ ‖z₂‖ → z / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun z h ↦ by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
    dsimp [r]; linarith
  exact (div_left_inj₀ hrc_ne).mp (injOn_scaled_of_isConvexAnalytic hf hr0 (by dsimp [r]; linarith)
    (hdiv_mem z₁ (le_max_left _ _)) (hdiv_mem z₂ (le_max_right _ _))
    (by dsimp only; rw [mul_div_cancel₀ _ hrc_ne, mul_div_cancel₀ _ hrc_ne, hfeq]))

/-- **Convex image theorem for $\mathcal{C}$.** Every function in `Complex.IsConvexAnalytic` maps
`Metric.ball (0 : ℂ) 1` onto a real-convex subset of `ℂ`. -/
theorem IsConvexAnalytic.convex_image_ball {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    Convex ℝ (f '' Metric.ball 0 1) :=
  convex_image_ball_of_re_one_add_mul_deriv_div_pos hf.isNormalizedAnalytic.differentiableOn
    hf.isSchlicht.injOn fun _ hz ↦ hf.re_one_add_mul_deriv_div_pos hz

end ConvexAnalytic

/-! ### Pillar 2: Ma–Minda convex class $\mathcal{C}(\Phi)$, ODE realization, and coefficients -/

section MaMindaConvex

/-- The Ma–Minda convex class $\mathcal{C}(\Phi)$ on `Metric.ball (0 : ℂ) 1`: functions in
$\mathcal{A}$ with nonvanishing derivative such that `z ↦ 1 + z * f''(z) / f'(z)` is subordinate to
`Φ`. -/
def IsMaMindaConvex (Φ f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) Φ

/-- Definitional characterization of `Complex.IsMaMindaConvex`. -/
@[simp, grind =]
theorem isMaMindaConvex_iff {Φ f : ℂ → ℂ} :
    IsMaMindaConvex Φ f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
      IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) Φ := Iff.rfl

/-- Every function in `Complex.IsMaMindaConvex Φ` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsMaMindaConvex.isNormalizedAnalytic {Φ f : ℂ → ℂ} (hf : IsMaMindaConvex Φ f) :
    IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsMaMindaConvex Φ` has nonvanishing derivative on `ball 0 1`. -/
theorem IsMaMindaConvex.deriv_ne_zero {Φ f : ℂ → ℂ} (hf : IsMaMindaConvex Φ f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1 z hz

/-- Every function in `Complex.IsMaMindaConvex Φ` satisfies `1 + z * f''(z) / f'(z) ≺ Φ(z)`. -/
theorem IsMaMindaConvex.isSubordinate {Φ f : ℂ → ℂ} (hf : IsMaMindaConvex Φ f) :
    IsSubordinate (fun z ↦ 1 + z * deriv (deriv f) z / deriv f z) Φ := hf.2.2

/-- Membership in `Complex.IsMaMindaConvex Φ` is preserved by agreement of `f` on `ball 0 1`. -/
theorem IsMaMindaConvex.congr {Φ f₁ f₂ : ℂ → ℂ} (hf : IsMaMindaConvex Φ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsMaMindaConvex Φ f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq; have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ by rw [← hd1 hz]; exact hf.deriv_ne_zero hz,
    hf.isSubordinate.congr_left fun z hz ↦ by dsimp only; rw [hd1 hz, hd2 hz]⟩

/-- Membership in `Complex.IsMaMindaConvex Φ` is preserved by agreement of `Φ` on `ball 0 1`. -/
theorem IsMaMindaConvex.congr_subord {Φ₁ Φ₂ f : ℂ → ℂ} (hf : IsMaMindaConvex Φ₁ f)
    (heq : Set.EqOn Φ₁ Φ₂ (Metric.ball 0 1)) : IsMaMindaConvex Φ₂ f :=
  ⟨hf.isNormalizedAnalytic, hf.2.1, hf.isSubordinate.congr_right heq⟩

/-- For any `Φ` with `Φ 0 = 1`, the identity map belongs to `Complex.IsMaMindaConvex Φ`. -/
theorem isMaMindaConvex_id_of_map_zero_eq_one {Φ : ℂ → ℂ} (hΦ0 : Φ 0 = 1) :
    IsMaMindaConvex Φ id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero,
    isSubordinate_iff.mpr ⟨fun _ ↦ 0, isSchwarzMap_zero,
      fun _ _ ↦ by dsimp only [Function.comp_apply]; rw [hΦ0, hd, deriv_const]; simp⟩⟩

/-- Positive non-vacuity witness for `Complex.IsMaMindaConvex`. -/
theorem exists_isMaMindaConvex : ∃ Φ f : ℂ → ℂ, IsMaMindaConvex Φ f :=
  ⟨cayleyCaratheodoryKernel, id,
    isMaMindaConvex_id_of_map_zero_eq_one cayleyCaratheodoryKernel_zero⟩

/-- Negative non-tautology witness for `Complex.IsMaMindaConvex`. -/
theorem exists_not_isMaMindaConvex : ∃ Φ f : ℂ → ℂ, ¬ IsMaMindaConvex Φ f :=
  ⟨cayleyCaratheodoryKernel, fun _ ↦ 0, fun hf ↦
    not_isNormalizedAnalytic_const 0 hf.isNormalizedAnalytic⟩

/-- When `Φ ∈ IsNormalizedCaratheodory`, every `f ∈ IsMaMindaConvex Φ` is analytic convex. -/
theorem IsMaMindaConvex.isConvexAnalytic {Φ f : ℂ → ℂ} (hΦ : IsNormalizedCaratheodory Φ)
    (hf : IsMaMindaConvex Φ f) : IsConvexAnalytic f := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  exact ⟨hf.isNormalizedAnalytic, hf.2.1, fun z hz ↦ by
    rw [show 1 + z * deriv (deriv f) z / deriv f z = Φ (ω z) from hsub hz]
    exact hΦ.re_pos (hω.mapsTo hz)⟩

/-- When `Φ ∈ IsNormalizedCaratheodory`, every `f ∈ IsMaMindaConvex Φ` is schlicht. -/
theorem IsMaMindaConvex.isSchlicht {Φ f : ℂ → ℂ} (hΦ : IsNormalizedCaratheodory Φ)
    (hf : IsMaMindaConvex Φ f) : IsSchlicht f := (hf.isConvexAnalytic hΦ).isSchlicht

/-- When `Φ ∈ IsNormalizedCaratheodory`, every `f ∈ IsMaMindaConvex Φ` has convex image. -/
theorem IsMaMindaConvex.convex_image_ball {Φ f : ℂ → ℂ} (hΦ : IsNormalizedCaratheodory Φ)
    (hf : IsMaMindaConvex Φ f) : Convex ℝ (f '' Metric.ball 0 1) :=
  (hf.isConvexAnalytic hΦ).convex_image_ball

/-- **Ma–Minda ODE realization theorem.** Given `Φ` holomorphic on `Metric.ball (0 : ℂ) 1` with
`Φ 0 = 1` and `h ∈ IsNormalizedCaratheodory`, there exists `f ∈ IsMaMindaConvex Φ` realizing
`1 + z * f''(z) / f'(z) = Φ (cayleySchwarzMap h z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem exists_isMaMindaConvex_eq_comp_cayleySchwarzMap {Φ h : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hh : IsNormalizedCaratheodory h) :
    ∃ f : ℂ → ℂ, IsMaMindaConvex Φ f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap h z) := by
  obtain ⟨hω_diff, hω0, hω_norm, _⟩ := hh.cayleySchwarzMap_spec
  set ω : ℂ → ℂ := cayleySchwarzMap h
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩
  let u : ℂ → ℂ := Φ ∘ ω; let ψ : ℂ → ℂ := dslope u 0
  have hu0 : u 0 = 1 := by simp [u, hω.map_zero, hΦ0]
  have hmul_ψ : ∀ z : ℂ, z * ψ z = u z - 1 := fun z ↦ by
    have h1 := sub_smul_dslope u 0 z; rw [sub_zero, smul_eq_mul, hu0] at h1; exact h1
  obtain ⟨G₀, hG₀⟩ := ((_root_.Complex.differentiableOn_dslope
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    (hΦ.comp hω.differentiableOn hω.mapsTo)).isExactOn_ball
  let G : ℂ → ℂ := fun z ↦ G₀ z - G₀ 0; let q : ℂ → ℂ := fun z ↦ Complex.exp (G z)
  have hq_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt q (q z * ψ z) z :=
    fun z hz ↦ ((hG₀ z hz).sub_const (G₀ 0)).cexp
  obtain ⟨f₀, hf₀⟩ := (show DifferentiableOn ℂ q (Metric.ball 0 1) from
    fun z hz ↦ (hq_deriv z hz).differentiableAt.differentiableWithinAt).isExactOn_ball
  let f : ℂ → ℂ := fun z ↦ f₀ z - f₀ 0
  have hf_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (q z) z :=
    fun z hz ↦ (hf₀ z hz).sub_const (f₀ 0)
  have hdf_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z = q z := fun z hz ↦ (hf_deriv z hz).deriv
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (ω z) := fun z hz ↦ by
    have hev : deriv f =ᶠ[𝓝 z] q := Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdf_eq
    rw [hdf_eq z hz, hev.deriv_eq, (hq_deriv z hz).deriv, ← mul_assoc, mul_comm z (q z), mul_assoc,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), hmul_ψ z]; simp [u]
  refine ⟨f, ⟨isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hf_deriv z hz).differentiableAt.differentiableWithinAt, sub_self _,
        by rw [hdf_eq 0 (mem_ball_self one_pos)]; simp [q, G]⟩,
    fun z hz ↦ by rw [hdf_eq z hz]; exact Complex.exp_ne_zero _,
    isSubordinate_iff.mpr ⟨ω, hω, hode⟩⟩, hode⟩

private lemma deriv_one_two_cayleySchwarzMap {h : ℂ → ℂ} (hh : IsNormalizedCaratheodory h) :
    deriv (cayleySchwarzMap h) 0 = deriv h 0 / 2 ∧
      iteratedDeriv 2 (cayleySchwarzMap h) 0 / 2 =
        (iteratedDeriv 2 h 0 / 2) / 2 - (deriv h 0) ^ 2 / 4 := by
  obtain ⟨hω_diff, hω0, hω_norm, hh_eq⟩ := hh.cayleySchwarzMap_spec
  set ω : ℂ → ℂ := cayleySchwarzMap h
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hh).1).1
  have hh0 : h 0 = 1 := (isNormalizedCaratheodory_iff.mp hh).2
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hrel : (fun z ↦ h z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    rw [hh_eq z hz, div_mul_cancel₀ _
      (isUnit_one_sub_of_norm_lt_one ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero]
  have hderiv_rel : (fun z ↦ deriv h z * (1 - ω z) - h z * deriv ω z) =ᶠ[𝓝 (0 : ℂ)] deriv ω := by
    filter_upwards [isOpen_ball.mem_nhds h0, hrel.eventuallyEq_nhds] with z hz heq
    linear_combination ((hd hh_diff z hz).fun_mul ((hd hω_diff z hz).const_sub 1)).deriv.symm.trans
      (heq.deriv_eq.trans ((hd hω_diff z hz).const_add 1).deriv)
  have hc1 : deriv ω 0 = deriv h 0 / 2 := by
    have h1 := hderiv_rel.self_of_nhds; dsimp only at h1; rw [hh0, hω0] at h1
    linear_combination -h1 / 2
  have hc2 : iteratedDeriv 2 ω 0 / 2 = (iteratedDeriv 2 h 0 / 2) / 2 - (deriv h 0) ^ 2 / 4 := by
    have hh2 := hd (hh_diff.deriv isOpen_ball) 0 h0
    have hω2 := hd (hω_diff.deriv isOpen_ball) 0 h0
    have hEq := ((hh2.fun_mul ((hd hω_diff 0 h0).const_sub 1)).fun_sub
      ((hd hh_diff 0 h0).fun_mul hω2)).deriv.symm.trans (hderiv_rel.deriv_eq.trans hω2.deriv)
    rw [hh0, hω0, hc1] at hEq
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; linear_combination -hEq / 4
  exact ⟨hc1, hc2⟩

/-- **Ma–Minda second and third Taylor coefficient identities.** Under
`1 + z * f''(z) / f'(z) = Φ (cayleySchwarzMap h z)` on `Metric.ball (0 : ℂ) 1` for holomorphic `Φ`
(`Φ 0 = 1`), `f ∈ IsNormalizedAnalytic` (`f' ≠ 0`), and `h ∈ IsNormalizedCaratheodory`, expresses
`a₂ = f''(0)/2` and `a₃ = f'''(0)/6` explicitly in terms of `Φ` and `h`. -/
theorem coeff_two_three_of_eq_comp_cayleySchwarzMap {Φ f h : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hh : IsNormalizedCaratheodory h)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap h z)) :
    iteratedDeriv 2 f 0 / 2 = (deriv Φ 0 / 4) * deriv h 0 ∧
      iteratedDeriv 3 f 0 / 6 =
        ((-deriv Φ 0 + (deriv Φ 0) ^ 2 + iteratedDeriv 2 Φ 0 / 2) / 24) * (deriv h 0) ^ 2 +
          (deriv Φ 0 / 12) * (iteratedDeriv 2 h 0 / 2) := by
  obtain ⟨hω_diff, hω0, hω_norm, _⟩ := hh.cayleySchwarzMap_spec
  set ω : ℂ → ℂ := cayleySchwarzMap h
  have hω_maps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  let u : ℂ → ℂ := Φ ∘ ω
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) := hΦ.comp hω_diff hω_maps
  have hu0 : u 0 = 1 := by dsimp only [u, Function.comp_apply]; rw [hω0, hΦ0]
  have hdu_ev : deriv u =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv Φ (ω z) * deriv ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact ((hd hΦ _ (hω_maps hz)).comp z (hd hω_diff z hz)).deriv
  obtain ⟨hc1, hc2⟩ := deriv_one_two_cayleySchwarzMap hh
  have hu1 : deriv u 0 = deriv Φ 0 * (deriv h 0 / 2) := by
    have h1 := hdu_ev.self_of_nhds; dsimp only at h1; rw [hω0, hc1] at h1; exact h1
  have hu2 : deriv (deriv u) 0 =
      iteratedDeriv 2 Φ 0 * (deriv h 0 / 2) ^ 2 + deriv Φ 0 * iteratedDeriv 2 ω 0 := by
    have hΦ2 : HasDerivAt (deriv Φ) (iteratedDeriv 2 Φ 0) (ω 0) := by
      rw [hω0, iteratedDeriv_succ, iteratedDeriv_one]; exact hd (hΦ.deriv isOpen_ball) 0 h0
    have hω2 : HasDerivAt (deriv ω) (iteratedDeriv 2 ω 0) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd (hω_diff.deriv isOpen_ball) 0 h0
    have hEq := hdu_ev.deriv_eq.trans ((hΦ2.comp 0 (hd hω_diff 0 h0)).mul hω2).deriv
    dsimp only [Function.comp_apply] at hEq; rw [hω0, hc1] at hEq; linear_combination hEq
  have hmul_ev : (fun z ↦ z * deriv (deriv f) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (u z - 1) * deriv f z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h2 : z * deriv (deriv f) z / deriv f z = u z - 1 := by
      dsimp only [u, Function.comp_apply]; linear_combination heq z hz
    rw [← h2, div_mul_cancel₀ _ (hf' z hz)]
  have hf1 := hf.differentiableOn.deriv isOpen_ball
  have hf2 := hf1.deriv isOpen_ball; have hf3 := hf2.deriv isOpen_ball
  have hd_mul_ev : (fun z ↦ deriv (deriv f) z + z * deriv (deriv (deriv f)) z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv u z * deriv f z + (u z - 1) * deriv (deriv f) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hmul_ev.eventuallyEq_nhds] with z hz hev
    simpa [one_mul] using ((hasDerivAt_id' z).fun_mul (hd hf2 z hz)).deriv.symm.trans
      (hev.deriv_eq.trans (((hd hu_diff z hz).sub_const 1).fun_mul (hd hf1 z hz)).deriv)
  have ha2_raw : deriv (deriv f) 0 = deriv u 0 := by
    have h1 := hd_mul_ev.self_of_nhds
    simp only [zero_mul, add_zero, hf.deriv_zero, mul_one, hu0, sub_self] at h1; exact h1
  have ha3_raw : 2 * deriv (deriv (deriv f)) 0 =
      deriv (deriv u) 0 + 2 * deriv u 0 * deriv (deriv f) 0 := by
    have hL := (hd hf2 0 h0).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd hf3 0 h0))
    have hR := ((hd (hu_diff.deriv isOpen_ball) 0 h0).fun_mul (hd hf1 0 h0)).fun_add
      (((hd hu_diff 0 h0).sub_const 1).fun_mul (hd hf2 0 h0))
    have hEq := hL.deriv.symm.trans (hd_mul_ev.deriv_eq.trans hR.deriv)
    simp only [one_mul, zero_mul, add_zero, hf.deriv_zero, mul_one, hu0, sub_self] at hEq
    linear_combination hEq
  refine ⟨by rw [iteratedDeriv_succ, iteratedDeriv_one, ha2_raw, hu1]; ring, ?_⟩
  rw [(by simp only [iteratedDeriv_succ, iteratedDeriv_zero] :
    iteratedDeriv 3 f 0 = deriv (deriv (deriv f)) 0)]
  linear_combination ha3_raw / 12 + hu2 / 12 + (deriv Φ 0 / 6) * hc2 +
    (deriv u 0 / 6) * ha2_raw + ((deriv u 0 + deriv Φ 0 * (deriv h 0 / 2)) / 6) * hu1

/-- **Carathéodory parameterization of Ma–Minda convex functions.** For `f ∈ IsMaMindaConvex Φ`
with `Φ` holomorphic on `Metric.ball (0 : ℂ) 1` and `Φ 0 = 1`, there exists
`h ∈ IsNormalizedCaratheodory` realizing `1 + z * f''(z) / f'(z) = Φ (cayleySchwarzMap h z)` on
`Metric.ball (0 : ℂ) 1`, together with the formulas for `a₂` and `a₃`. -/
theorem IsMaMindaConvex.exists_isNormalizedCaratheodory_coeff_two_three {Φ f : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1) (hf : IsMaMindaConvex Φ f) :
    ∃ h : ℂ → ℂ, IsNormalizedCaratheodory h ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap h z)) ∧
      iteratedDeriv 2 f 0 / 2 = (deriv Φ 0 / 4) * deriv h 0 ∧
      iteratedDeriv 3 f 0 / 6 =
        ((-deriv Φ 0 + (deriv Φ 0) ^ 2 + iteratedDeriv 2 Φ 0 / 2) / 24) * (deriv h 0) ^ 2 +
          (deriv Φ 0 / 12) * (iteratedDeriv 2 h 0 / 2) := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  let h : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hh : IsNormalizedCaratheodory h := isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap h z) := fun z hz ↦ by
    have h1ω := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    have hden : h z + 1 ≠ 0 := by
      rw [show h z + 1 = 2 / (1 - ω z) by dsimp [h]; field_simp [h1ω]; ring]
      exact div_ne_zero two_ne_zero h1ω
    rw [show cayleySchwarzMap h z = ω z by
      rw [cayleySchwarzMap_apply]; dsimp [h] at hden ⊢; field_simp [h1ω, hden]; ring]
    exact hsub hz
  exact ⟨h, hh, heq, coeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0 hf.isNormalizedAnalytic
    hf.2.1 hh heq⟩

end MaMindaConvex

/-! ### Pillar 3: Logarithmic and inverse logarithmic coefficients $\gamma_n, \Gamma_n$ -/

section LogarithmicCoeff

/-- The `n`-th logarithmic coefficient $\gamma_n(f)$: the `n`-th Taylor coefficient at `0` of
`z ↦ (1 / 2) * Complex.log (dslope f 0 z)`. -/
noncomputable def logCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 / (n.factorial : ℂ)

/-- Definitional formula for `Complex.logCoeff`. -/
theorem logCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    logCoeff f n =
      iteratedDeriv n (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 / (n.factorial : ℂ) := by
  rw [logCoeff]

/-- `Complex.logCoeff f n` depends only on the germ of `f` at `0`. -/
theorem logCoeff_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    logCoeff f₁ n = logCoeff f₂ n := by
  have hdslope : dslope f₁ 0 =ᶠ[𝓝 (0 : ℂ)] dslope f₂ 0 := by
    filter_upwards [h] with z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, h.deriv_eq]
    · simp [dslope_of_ne _ hz0, slope_def_field, hz, h.self_of_nhds]
  have hlog : (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f₁ 0 z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f₂ 0 z) :=
    hdslope.mono fun _ hz ↦ by dsimp only; rw [hz]
  simp only [logCoeff_def, hlog.iteratedDeriv_eq n]

private lemma logCoeff_zero_one_two_of_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) (hg' : deriv g 0 = 1) :
    logCoeff g 0 = 0 ∧
      logCoeff g 1 = (iteratedDeriv 2 g 0 / 2) / 2 ∧
      logCoeff g 2 = (2 * (iteratedDeriv 3 g 0 / 6) - (iteratedDeriv 2 g 0 / 2) ^ 2) / 4 := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  set q : ℂ → ℂ := dslope g 0; have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr0
  have hq : DifferentiableOn ℂ q (Metric.ball 0 r) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr
      fun _ hz ↦ (hball (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  have hq1 := hq.deriv isOpen_ball; have hq2 := hq1.deriv isOpen_ball
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hg']
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 r) →
      ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg_eq : g = fun z ↦ z * q z := funext fun z ↦ by
    have h1 := sub_smul_dslope g 0 z; rw [sub_zero, smul_eq_mul, hg0, sub_zero] at h1; exact h1.symm
  have hd1 : deriv g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z + z * deriv q z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h := (hasDerivAt_id' z).fun_mul (hd hq z hz); rw [← hg_eq] at h; simpa using h.deriv
  have hd2 : deriv (deriv g) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 2 * deriv q z + z * deriv (deriv q) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1.eventuallyEq_nhds] with z hz hev
    linear_combination hev.deriv_eq.trans
      ((hd hq z hz).fun_add ((hasDerivAt_id' z).fun_mul (hd hq1 z hz))).deriv
  have hq'0 : deriv q 0 = iteratedDeriv 2 g 0 / 2 := by
    have h := hd2.self_of_nhds; simp only [zero_mul, add_zero] at h
    rw [iteratedDeriv_succ, iteratedDeriv_one, h]; ring
  have hq''0 : deriv (deriv q) 0 = iteratedDeriv 3 g 0 / 3 := by
    have hEq := hd2.deriv_eq.trans
      (((hd hq1 0 h0).const_mul 2).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd hq2 0 h0))).deriv
    simp only [one_mul, zero_mul, add_zero] at hEq
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]; linear_combination -hEq / 3
  have hslit_ev : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ Complex.slitPlane := (hd hq 0 h0).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds (by rw [hq0]; exact Complex.one_mem_slitPlane))
  have hL_deriv : deriv (fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (1 / 2 : ℂ) * (deriv q z / q z) := by
    filter_upwards [isOpen_ball.mem_nhds h0, hslit_ev] with z hz hslit
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (((Complex.hasDerivAt_log hslit).comp z (hd hq z hz)).const_mul (1 / 2 : ℂ)).deriv
  refine ⟨by rw [logCoeff_def]; simp [dslope_same, hg'],
    by rw [logCoeff_def, iteratedDeriv_one, hL_deriv.self_of_nhds]; dsimp only
       rw [hq0, hq'0]; simp; ring, ?_⟩
  rw [logCoeff_def, iteratedDeriv_succ, iteratedDeriv_one, hL_deriv.deriv_eq,
    (((hd hq1 0 h0).fun_div (hd hq 0 h0) (by simp [hq0])).const_mul (1 / 2 : ℂ)).deriv,
    hq0, hq'0, hq''0]; simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one]; ring

private lemma analyticAt_zero_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    AnalyticAt ℂ f 0 :=
  hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

/-- For `IsNormalizedAnalytic f`, `logCoeff f 0 = 0`. -/
theorem IsNormalizedAnalytic.logCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 0 = 0 :=
  (logCoeff_zero_one_two_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).1

/-- For `IsNormalizedAnalytic f`, `logCoeff f 1 = (iteratedDeriv 2 f 0 / 2) / 2`. -/
theorem IsNormalizedAnalytic.logCoeff_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 1 = (iteratedDeriv 2 f 0 / 2) / 2 :=
  (logCoeff_zero_one_two_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).2.1

/-- For `IsNormalizedAnalytic f`,
`logCoeff f 2 = (2 * (iteratedDeriv 3 f 0 / 6) - (iteratedDeriv 2 f 0 / 2) ^ 2) / 4`. -/
theorem IsNormalizedAnalytic.logCoeff_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 2 = (2 * (iteratedDeriv 3 f 0 / 6) - (iteratedDeriv 2 f 0 / 2) ^ 2) / 4 :=
  (logCoeff_zero_one_two_of_analyticAt (analyticAt_zero_of_isNormalizedAnalytic hf)
    hf.map_zero hf.deriv_zero).2.2

private lemma exists_holomorphic_half_log_dslope_on_ball {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hg0 : g 0 = 0) (hg' : deriv g 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (2 * L z) = dslope g 0 z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ logCoeff g n * z ^ n) (L z) := by
  have h0 : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self hr)
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) r, dslope g 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hg']
    · rw [dslope_of_ne _ hz0, slope_def_field, hg0, sub_zero, sub_zero]
      exact div_ne_zero (hne z hz hz0) hz0
  obtain ⟨H, hH, hH0, _, hH_exp⟩ := exists_holomorphic_log_on_ball hr
    ((_root_.Complex.differentiableOn_dslope h0).mpr hg) hq_ne
  rw [dslope_same, hg', Complex.log_one] at hH0
  let L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * H z
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 r) :=
    (differentiableOn_const (1 / 2 : ℂ)).mul hH
  have hL_ev : L =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope g 0 z) := by
    have him : ∀ᶠ z in 𝓝 (0 : ℂ), (H z).im ∈ Ioo (-Real.pi) Real.pi :=
      (Complex.continuous_im.continuousAt.comp (hH.differentiableAt h0).continuousAt).eventually
        (isOpen_Ioo.mem_nhds ⟨by simp [hH0, Real.pi_pos], by simp [hH0, Real.pi_pos]⟩)
    filter_upwards [h0, him] with z hz hI
    dsimp only [L]; rw [← hH_exp z hz, Complex.log_exp hI.1 hI.2.le]
  refine ⟨L, hL_diff, by simp [L, hH0],
    fun z hz ↦ by rw [show 2 * L z = H z by dsimp [L]; ring, hH_exp z hz],
    fun z hz ↦ (Complex.hasSum_taylorSeries_on_ball hL_diff hz).congr_fun fun n ↦ ?_⟩
  rw [logCoeff_def, ← hL_ev.iteratedDeriv_eq n]; simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]
  ring

/-- **Global holomorphic half-logarithm for schlicht functions.** Every `f ∈ Complex.IsSchlicht`
admits a holomorphic `L` on `Metric.ball (0 : ℂ) 1` with `L 0 = 0`, `exp (2 * L z) = dslope f 0 z`,
and convergent power series `L z = ∑' n, logCoeff f n * z ^ n`. -/
theorem IsSchlicht.exists_holomorphic_half_log_dslope {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (2 * L z) = dslope f 0 z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ logCoeff f n * z ^ n) (L z) :=
  exists_holomorphic_half_log_dslope_on_ball one_pos hf.differentiableOn hf.map_zero hf.deriv_zero
    fun _ hz hz0 hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))

/-! ### Local holomorphic inverses at `0` and inverse logarithmic coefficients -/

/-- `g` is a local holomorphic right inverse of `f` at `0`: complex differentiable at `0` with
`g 0 = 0` and `(f ∘ g) =ᶠ[𝓝 0] id`. -/
def IsLocalInverseAtZero (f g : ℂ → ℂ) : Prop :=
  DifferentiableAt ℂ g 0 ∧ g 0 = 0 ∧ (f ∘ g) =ᶠ[𝓝 (0 : ℂ)] id

/-- Definitional characterization of `Complex.IsLocalInverseAtZero`. -/
@[simp, grind =]
theorem isLocalInverseAtZero_iff {f g : ℂ → ℂ} :
    IsLocalInverseAtZero f g ↔ DifferentiableAt ℂ g 0 ∧ g 0 = 0 ∧ (f ∘ g) =ᶠ[𝓝 (0 : ℂ)] id :=
  Iff.rfl

/-- Positive non-vacuity witness for `Complex.IsLocalInverseAtZero`. -/
theorem exists_isLocalInverseAtZero : ∃ f g : ℂ → ℂ, IsLocalInverseAtZero f g :=
  ⟨id, id, differentiableAt_id, rfl, EventuallyEq.rfl⟩

/-- Negative non-tautology witness for `Complex.IsLocalInverseAtZero`. -/
theorem exists_not_isLocalInverseAtZero : ∃ f g : ℂ → ℂ, ¬ IsLocalInverseAtZero f g :=
  ⟨id, fun _ ↦ 1, fun h ↦ one_ne_zero h.2.1⟩

private lemma exists_analyticAt_isLocalInverseAtZero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ IsLocalInverseAtZero f g := by
  have han := analyticAt_zero_of_isNormalizedAnalytic hf
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  have hg_an : AnalyticAt ℂ (han.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd) 0 := by
    have := han.analyticAt_localInverse hd; rwa [hf.map_zero] at this
  refine ⟨_, hg_an, hg_an.differentiableAt, ?_, ?_⟩
  · simpa [HasStrictDerivAt.localInverse, hf.map_zero] using
      HasStrictFDerivAt.localInverse_apply_image (han.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
  · have := han.hasStrictDerivAt.eventually_right_inverse hd; rwa [hf.map_zero] at this

/-- Every function in `Complex.IsNormalizedAnalytic` admits a local holomorphic inverse at `0`. -/
theorem IsNormalizedAnalytic.exists_isLocalInverseAtZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) : ∃ g : ℂ → ℂ, IsLocalInverseAtZero f g :=
  let ⟨g, _, hinv⟩ := exists_analyticAt_isLocalInverseAtZero hf; ⟨g, hinv⟩

/-- Uniqueness of local holomorphic inverse germs at `0` for `IsNormalizedAnalytic f`. -/
theorem IsNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero {f g₁ g₂ : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (h₁ : IsLocalInverseAtZero f g₁)
    (h₂ : IsLocalInverseAtZero f g₂) : g₁ =ᶠ[𝓝 (0 : ℂ)] g₂ := by
  have han := analyticAt_zero_of_isNormalizedAnalytic hf
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  let e := (han.hasStrictDerivAt.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f
  have h0e : (0 : ℂ) ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hg₁ := h₁.1.continuousAt.eventually (e.open_source.mem_nhds (by rw [h₁.2.1]; exact h0e))
  have hg₂ := h₂.1.continuousAt.eventually (e.open_source.mem_nhds (by rw [h₂.2.1]; exact h0e))
  filter_upwards [hg₁, hg₂, h₁.2.2, h₂.2.2] with w hw₁ hw₂ hfg₁ hfg₂
  have hcoe : (e : ℂ → ℂ) = f := HasStrictFDerivAt.toOpenPartialHomeomorph_coe _
  exact e.injOn hw₁ hw₂ (by simp only [hcoe]; exact hfg₁.trans hfg₂.symm)

/-- For `IsSchlicht f`, `Function.invFunOn f (Metric.ball 0 1)` is a local inverse at `0`. -/
theorem IsSchlicht.isLocalInverseAtZero_invFunOn {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsLocalInverseAtZero f (Function.invFunOn f (Metric.ball 0 1)) := by
  have hopen := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf.differentiableOn
    hf.injOn
  have h0mem : (0 : ℂ) ∈ f '' Metric.ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos, hf.map_zero⟩
  refine ⟨(DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn).differentiableAt
      (hopen.mem_nhds h0mem), ?_, ?_⟩
  · have h := hf.injOn.leftInvOn_invFunOn (mem_ball_self one_pos); rwa [hf.map_zero] at h
  · filter_upwards [hopen.mem_nhds h0mem] with w hw using Function.invFunOn_eq hw

/-- Canonical choice of a local holomorphic inverse of `f` at `0` (defaulting to `id`). -/
noncomputable def localInvZero (f : ℂ → ℂ) : ℂ → ℂ := by
  classical exact if h : ∃ g, IsLocalInverseAtZero f g then Classical.choose h else id

/-- For `IsNormalizedAnalytic f`, `Complex.localInvZero f` is a local inverse of `f` at `0`. -/
theorem IsNormalizedAnalytic.localInvZero_spec {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsLocalInverseAtZero f (localInvZero f) := by
  classical
  have hex : ∃ g, IsLocalInverseAtZero f g := hf.exists_isLocalInverseAtZero
  simp only [localInvZero, hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- The `n`-th inverse logarithmic coefficient $\Gamma_n(f)$: `logCoeff (localInvZero f) n`. -/
noncomputable def invLogCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := logCoeff (localInvZero f) n

/-- Definitional formula for `Complex.invLogCoeff`. -/
theorem invLogCoeff_def (f : ℂ → ℂ) (n : ℕ) : invLogCoeff f n = logCoeff (localInvZero f) n := by
  rw [invLogCoeff]

/-- For `IsNormalizedAnalytic f`, `invLogCoeff f n` agrees with `logCoeff g n` for every local
holomorphic inverse `g` of `f` at `0`. -/
theorem IsNormalizedAnalytic.invLogCoeff_eq_logCoeff {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) (n : ℕ) : invLogCoeff f n = logCoeff g n :=
  logCoeff_congr_nhds (hf.eq_eventuallyEq_of_isLocalInverseAtZero hf.localInvZero_spec hg) n

/-- For `IsSchlicht f`, `invLogCoeff f n` agrees with `logCoeff` of the global inverse. -/
theorem IsSchlicht.invLogCoeff_eq_logCoeff_invFunOn {f : ℂ → ℂ} (hf : IsSchlicht f) (n : ℕ) :
    invLogCoeff f n = logCoeff (Function.invFunOn f (Metric.ball 0 1)) n :=
  hf.isNormalizedAnalytic.invLogCoeff_eq_logCoeff hf.isLocalInverseAtZero_invFunOn n

private lemma analyticAt_of_isLocalInverseAtZero {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) : AnalyticAt ℂ g 0 :=
  let ⟨_, hg₀_an, hg₀_inv⟩ := exists_analyticAt_isLocalInverseAtZero hf
  hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)

private lemma localInv_derivs_zero {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) :
    deriv g 0 = 1 ∧ iteratedDeriv 2 g 0 / 2 = -(iteratedDeriv 2 f 0 / 2) ∧
      iteratedDeriv 3 g 0 / 6 =
        2 * (iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6 := by
  have hgan := analyticAt_of_isLocalInverseAtZero hf hg
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf1 := hf.differentiableOn.deriv isOpen_ball; have hf2 := hf1.deriv isOpen_ball
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg_mem : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
    hg.1.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hg.2.1]; exact h0))
  have hd1_ev : (fun w ↦ deriv f (g w) * deriv g w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [hg_mem, hgan.eventually_analyticAt, hg.2.2.eventuallyEq_nhds]
      with w hw hga hev
    exact ((hd hf.differentiableOn _ hw).comp w hga.differentiableAt.hasDerivAt).deriv.symm.trans
      (hev.deriv_eq.trans (deriv_id w))
  have hg1 : deriv g 0 = 1 := by
    have h1 := hd1_ev.self_of_nhds; dsimp only at h1; rwa [hg.2.1, hf.deriv_zero, one_mul] at h1
  have hd2_ev : (fun w ↦ deriv (deriv f) (g w) * (deriv g w) ^ 2 +
      deriv f (g w) * deriv (deriv g) w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hg_mem, hgan.eventually_analyticAt, hd1_ev.eventuallyEq_nhds]
      with w hw hga hev
    have hEq := (((hd hf1 _ hw).comp w hga.differentiableAt.hasDerivAt).mul
      hga.deriv.differentiableAt.hasDerivAt).deriv.symm.trans
      (hev.deriv_eq.trans (deriv_const w (1 : ℂ)))
    dsimp only [Function.comp_apply] at hEq; linear_combination hEq
  have hg2_raw : deriv (deriv g) 0 = -deriv (deriv f) 0 := by
    have h1 := hd2_ev.self_of_nhds; dsimp only at h1
    simp only [hg.2.1, hf.deriv_zero, hg1, one_pow, mul_one, one_mul] at h1; linear_combination h1
  have hg3_raw : deriv (deriv (deriv f)) 0 + 3 * deriv (deriv f) 0 * deriv (deriv g) 0 +
      deriv (deriv (deriv g)) 0 = 0 := by
    have ht1 := ((hg.2.1.symm ▸ hd hf2 0 h0).comp 0 hgan.differentiableAt.hasDerivAt).mul
      (hgan.deriv.differentiableAt.hasDerivAt.pow 2)
    have ht2 := ((hg.2.1.symm ▸ hd hf1 0 h0).comp 0 hgan.differentiableAt.hasDerivAt).mul
      hgan.deriv.deriv.differentiableAt.hasDerivAt
    have hEq := (ht1.add ht2).deriv.symm.trans (hd2_ev.deriv_eq.trans (deriv_const (0 : ℂ) 0))
    simp only [Function.comp_apply, Pi.pow_apply, hg.2.1, hf.deriv_zero, hg1, one_pow, mul_one,
      one_mul, Nat.cast_ofNat] at hEq
    linear_combination hEq
  refine ⟨hg1, by simp only [iteratedDeriv_succ, iteratedDeriv_zero, hg2_raw]; ring, ?_⟩
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  linear_combination hg3_raw / 6 - (deriv (deriv f) 0 / 2) * hg2_raw

/-- For `IsNormalizedAnalytic f` and any local holomorphic inverse `g` at `0`, `deriv g 0 = 1`. -/
theorem IsNormalizedAnalytic.deriv_localInv_zero {f g : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hg : IsLocalInverseAtZero f g) : deriv g 0 = 1 := (localInv_derivs_zero hf hg).1

/-- For `IsNormalizedAnalytic f` and any local holomorphic inverse `g` at `0`,
`iteratedDeriv 2 g 0 / 2 = -(iteratedDeriv 2 f 0 / 2)`. -/
theorem IsNormalizedAnalytic.iteratedDeriv_two_localInv_zero_div_two {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    iteratedDeriv 2 g 0 / 2 = -(iteratedDeriv 2 f 0 / 2) := (localInv_derivs_zero hf hg).2.1

/-- For `IsNormalizedAnalytic f` and any local holomorphic inverse `g` at `0`,
`iteratedDeriv 3 g 0 / 6 = 2 * (iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6`. -/
theorem IsNormalizedAnalytic.iteratedDeriv_three_localInv_zero_div_six {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    iteratedDeriv 3 g 0 / 6 = 2 * (iteratedDeriv 2 f 0 / 2) ^ 2 - iteratedDeriv 3 f 0 / 6 :=
  (localInv_derivs_zero hf hg).2.2

/-- For `IsNormalizedAnalytic f`, `invLogCoeff f 0 = 0`. -/
theorem IsNormalizedAnalytic.invLogCoeff_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 0 = 0 :=
  (logCoeff_zero_one_two_of_analyticAt (analyticAt_of_isLocalInverseAtZero hf hf.localInvZero_spec)
    hf.localInvZero_spec.2.1 (hf.deriv_localInv_zero hf.localInvZero_spec)).1

/-- For `IsNormalizedAnalytic f`, `invLogCoeff f 1 = -(iteratedDeriv 2 f 0 / 2) / 2`. -/
theorem IsNormalizedAnalytic.invLogCoeff_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 1 = -(iteratedDeriv 2 f 0 / 2) / 2 := by
  have hs := hf.localInvZero_spec
  rw [invLogCoeff_def, (logCoeff_zero_one_two_of_analyticAt
    (analyticAt_of_isLocalInverseAtZero hf hs) hs.2.1 (hf.deriv_localInv_zero hs)).2.1,
    hf.iteratedDeriv_two_localInv_zero_div_two hs]

/-- For `IsNormalizedAnalytic f`,
`invLogCoeff f 2 = (-2 * (iteratedDeriv 3 f 0 / 6) + 3 * (iteratedDeriv 2 f 0 / 2) ^ 2) / 4`. -/
theorem IsNormalizedAnalytic.invLogCoeff_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    invLogCoeff f 2 = (-2 * (iteratedDeriv 3 f 0 / 6) + 3 * (iteratedDeriv 2 f 0 / 2) ^ 2) / 4 := by
  have hs := hf.localInvZero_spec
  rw [invLogCoeff_def, (logCoeff_zero_one_two_of_analyticAt
    (analyticAt_of_isLocalInverseAtZero hf hs) hs.2.1 (hf.deriv_localInv_zero hs)).2.2,
    hf.iteratedDeriv_two_localInv_zero_div_two hs,
    hf.iteratedDeriv_three_localInv_zero_div_six hs]; ring

/-- **Global holomorphic half-logarithm for inverses of schlicht functions.** By Koebe's
one-quarter theorem, for every `f ∈ Complex.IsSchlicht`, there exists a holomorphic `L` on
`Metric.ball (0 : ℂ) (1 / 4)` with `L 0 = 0`,
`exp (2 * L w) = dslope (Function.invFunOn f (Metric.ball 0 1)) 0 w`, and convergent series
`L w = ∑' n, invLogCoeff f n * w ^ n`. -/
theorem IsSchlicht.exists_holomorphic_half_log_invFunOn {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 (1 / 4)) ∧ L 0 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) (1 / 4),
        Complex.exp (2 * L w) = dslope (Function.invFunOn f (Metric.ball 0 1)) 0 w) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) (1 / 4), HasSum (fun n : ℕ ↦ invLogCoeff f n * w ^ n) (L w) := by
  have hsub := ball_one_fourth_subset_image_of_isSchlicht hf
  obtain ⟨L, hL_diff, hL0, hL_exp, hL_sum⟩ := exists_holomorphic_half_log_dslope_on_ball
    (by norm_num : (0 : ℝ) < 1 / 4)
    ((DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn).mono hsub)
    hf.isLocalInverseAtZero_invFunOn.2.1
    (hf.isNormalizedAnalytic.deriv_localInv_zero hf.isLocalInverseAtZero_invFunOn)
    fun w hw hw0 hgw ↦ by
      have heq := Function.invFunOn_eq (hsub hw); rw [hgw, hf.map_zero] at heq; exact hw0 heq.symm
  exact ⟨L, hL_diff, hL0, hL_exp, fun w hw ↦
    (hL_sum w hw).congr_fun fun n ↦ by rw [hf.invLogCoeff_eq_logCoeff_invFunOn n]⟩

/-- **Ma–Minda logarithmic coefficient identities for $\gamma_1$ and $\gamma_2$.** Under
`1 + z * f''(z) / f'(z) = Φ (cayleySchwarzMap h z)` on `Metric.ball (0 : ℂ) 1`, expresses
`logCoeff f 1` and `logCoeff f 2` explicitly in terms of `Φ` and `h`. -/
theorem logCoeff_one_two_of_eq_comp_cayleySchwarzMap {Φ f h : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hh : IsNormalizedCaratheodory h)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap h z)) :
    logCoeff f 1 = (deriv Φ 0 / 8) * deriv h 0 ∧
      logCoeff f 2 =
        ((-4 * deriv Φ 0 + (deriv Φ 0) ^ 2 + 4 * (iteratedDeriv 2 Φ 0 / 2)) / 192) *
            (deriv h 0) ^ 2 +
          (deriv Φ 0 / 24) * (iteratedDeriv 2 h 0 / 2) := by
  obtain ⟨ha2, ha3⟩ := coeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0 hf hf' hh heq
  rw [hf.logCoeff_one, hf.logCoeff_two, ha2, ha3]; constructor <;> ring

/-- **Ma–Minda inverse logarithmic coefficient identities for $\Gamma_1$ and $\Gamma_2$.** Under
`1 + z * f''(z) / f'(z) = Φ (cayleySchwarzMap h z)` on `Metric.ball (0 : ℂ) 1`, expresses
`invLogCoeff f 1` and `invLogCoeff f 2` explicitly in terms of `Φ` and `h`. -/
theorem invLogCoeff_one_two_of_eq_comp_cayleySchwarzMap {Φ f h : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (Metric.ball 0 1)) (hΦ0 : Φ 0 = 1)
    (hf : IsNormalizedAnalytic f) (hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hh : IsNormalizedCaratheodory h)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = Φ (cayleySchwarzMap h z)) :
    invLogCoeff f 1 = -(deriv Φ 0 / 8) * deriv h 0 ∧
      invLogCoeff f 2 =
        ((5 * (deriv Φ 0) ^ 2 + 4 * deriv Φ 0 - 4 * (iteratedDeriv 2 Φ 0 / 2)) / 192) *
            (deriv h 0) ^ 2 -
          (deriv Φ 0 / 24) * (iteratedDeriv 2 h 0 / 2) := by
  obtain ⟨ha2, ha3⟩ := coeff_two_three_of_eq_comp_cayleySchwarzMap hΦ hΦ0 hf hf' hh heq
  rw [hf.invLogCoeff_one, hf.invLogCoeff_two, ha2, ha3]; constructor <;> ring

end LogarithmicCoeff

end Complex
