module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.CountableLevels
import TauCeti.Analysis.Fourier.TwistedWirtinger
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
public import TauCeti.Analysis.PDE.Spectrum.Interval.Basic

/-!
# One-Dimensional Dirichlet--Wirtinger and Modified Poincaré Inequalities

Sharp `L²` Poincaré inequalities on a bounded interval `[a, b]` (`a < b`) for real-valued
functions with vanishing or bounded endpoint data, together with their `W^{1,2}(a, b)`
formulations and sharpness witnesses:

1. **Dirichlet--Wirtinger Poincaré inequality**: for any absolutely continuous real function
   `f : ℝ → ℝ` on `[a, b]` with `f a = f b = 0` and a.e. derivative `f' ∈ L²(Ioc a b)`,
   `∫ t in a..b, f t ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, f' t ^ 2`, obtained by
   applying `TauCeti.mul_integral_norm_sq_le_integral_norm_sq_of_eq_exp_mul` at `θ = 1 / 2` to
   `fun t ↦ (f t : ℂ)` (`wirtinger_poincare_ac_of_eq_zero`). Continuous versions off countable
   sets (`wirtinger_poincare_of_eq_zero_off_countable`, `wirtinger_poincare_of_eq_zero`) follow via
   `ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable`.
2. **Modified Poincaré inequality under endpoint bounds**: given `M ≥ 0` with `|f a| ≤ M` and
   `|f b| ≤ M`, Stampacchia clamping `T_M(y) = min (max y (-M)) M` decomposes `f = T_M(f) + g`,
   where `g` vanishes at `a` and `b` and has a.e. derivative `1_{|f| > M} f'` (using
   `Set.Countable.ae_deriv_eq_zero_on_preimage` on the boundary levels `±M`). Combining the
   Dirichlet--Wirtinger bound for `g` with `L²` Cauchy--Schwarz yields both the expanded quadratic
   estimate (`modified_poincare_inequality_ac`, `modified_poincare_inequality_off_countable`,
   `modified_poincare_inequality`) and the square-root `L²` norm bound
   (`sqrt_integral_sq_le_modified_poincare_ac`, `sqrt_integral_sq_le_modified_poincare`).
3. **Sobolev `W^{1,2}(a, b)` forms**: `W1p.integral_value_sq_le_of_intervalTraceL_eq_zero`,
   `W1p.norm_value_le_div_pi_mul_norm_gradient_of_mem_w1p0Submodule`,
   `W1p.integral_value_sq_le_of_abs_intervalTraceL_le`, and `W1p.norm_value_le_modified_poincare`.
4. **Sharpness witnesses**: exact equality for `sin (π * (t - a) / (b - a))` on `[a, b]` and
   `sin (π * t)` on `[0, 1]`, sharpness of `((b - a) / π) ^ 2`, equality for constant `M`, and
   necessity of vanishing boundary values via the constant `1` on `[0, 1]`.

## Main declarations

* `Sobolev.wirtinger_poincare_ac_of_eq_zero`: sharp Dirichlet--Wirtinger inequality for AC
  functions vanishing at `a` and `b`.
* `Sobolev.wirtinger_poincare_of_eq_zero_off_countable`,
  `Sobolev.wirtinger_poincare_of_eq_zero`: continuous + `HasDerivAt` versions.
* `TauCeti.W1p.integral_value_sq_le_of_intervalTraceL_eq_zero`,
  `TauCeti.W1p.norm_value_le_div_pi_mul_norm_gradient_of_mem_w1p0Submodule`: `W^{1,2}_0(a, b)`
  Dirichlet--Wirtinger inequalities.
* `Sobolev.modified_poincare_inequality_ac`, `Sobolev.modified_poincare_inequality_off_countable`,
  `Sobolev.modified_poincare_inequality`, `Sobolev.sqrt_integral_sq_le_modified_poincare_ac`,
  `Sobolev.sqrt_integral_sq_le_modified_poincare`: modified Poincaré inequalities under `|f a|,
  |f b| ≤ M`.
* `TauCeti.W1p.integral_value_sq_le_of_abs_intervalTraceL_le`,
  `TauCeti.W1p.norm_value_le_modified_poincare`: `W^{1,2}(a, b)` modified Poincaré inequalities.
* `Sobolev.integral_sin_pi_div_sq`, `Sobolev.wirtinger_poincare_eq_sin_pi_div`,
  `Sobolev.wirtinger_poincare_eq_sin_pi_zero_one`,
  `Sobolev.le_const_of_forall_wirtinger_poincare`, `Sobolev.modified_poincare_eq_const`,
  `Sobolev.const_one_strict_gt_wirtinger_poincare_zero_one`,
  `Sobolev.not_exists_wirtinger_poincare_without_boundary`: sharpness and counterexamples.

## References

* Markus Faulhuber, Stefan Steinerberger, *Maximal Polarization for Periodic Configurations on
  the Real Line*, arXiv:2305.01532 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Interval Topology

namespace Sobolev

/-! ### Dirichlet--Wirtinger Poincaré inequality -/

section DirichletWirtinger

private theorem ae_hasDerivAt_of_hasDerivAt_off_countable {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable)
    (hff' : ∀ t ∈ Ioo a b \ s, HasDerivAt f (f' t) t) :
    ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t := by
  filter_upwards [hs.ae_notMem volume, volume.ae_ne b] with t hts htb hmem
  rw [uIoc_of_le hab] at hmem
  exact hff' t ⟨⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩, hts⟩

private theorem absolutelyContinuousOnInterval_of_continuousOn_off_countable {a b : ℝ}
    (hab : a ≤ b) {f f' : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable)
    (hf_cont : ContinuousOn f (Icc a b))
    (hff' : ∀ t ∈ Ioo a b \ s, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b))) :
    AbsolutelyContinuousOnInterval f a b := by
  have hf_uIcc : ContinuousOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hff'_min : ∀ t ∈ Ioo (min a b) (max a b) \ s, HasDerivAt f (f' t) t := by
    rwa [min_eq_left hab, max_eq_right hab]
  have hf'_ii : IntervalIntegrable f' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hf'.integrable one_le_two)
  exact hf_uIcc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hs hff'_min hf'_ii

/-- **Dirichlet--Wirtinger Poincaré inequality** for an absolutely continuous real function on
`[a, b]` (`a < b`) vanishing at both endpoints, with square-integrable almost-everywhere
derivative: `∫ t in a..b, f t ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, f' t ^ 2`. -/
theorem wirtinger_poincare_ac_of_eq_zero {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    (hfa : f a = 0) (hfb : f b = 0) :
    ∫ t in a..b, f t ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, f' t ^ 2 := by
  let g : ℝ → ℂ := fun t ↦ (f t : ℂ)
  let g' : ℝ → ℂ := fun t ↦ (f' t : ℂ)
  have hg : AbsolutelyContinuousOnInterval g a b :=
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hf
  have hgg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t :=
    hff'.mono fun t ht hmem ↦ (ht hmem).ofReal_comp
  have hg' : MemLp g' 2 (volume.restrict (Ioc a b)) := Complex.ofRealCLM.comp_memLp' hf'
  have hgab : g b = Complex.exp (2 * Real.pi * (1 / 2 : ℝ) * Complex.I) * g a := by
    simp [g, hfa, hfb]
  have htw :=
    TauCeti.mul_integral_norm_sq_le_integral_norm_sq_of_eq_exp_mul hab hg hgg' hg' hgab
  have hround : |(1 / 2 : ℝ) - round (1 / 2 : ℝ)| = 1 / 2 := by
    have hr : round (2⁻¹ : ℝ) = 1 := round_two_inv
    rw [one_div, hr]
    norm_num
  have hconst : (2 * Real.pi * |(1 / 2 : ℝ) - round (1 / 2 : ℝ)| / (b - a)) ^ 2 =
      (Real.pi / (b - a)) ^ 2 := by
    rw [hround]
    ring
  have hnorm_g : ∫ t in a..b, ‖g t‖ ^ 2 = ∫ t in a..b, f t ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [g, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_g' : ∫ t in a..b, ‖g' t‖ ^ 2 = ∫ t in a..b, f' t ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [g', Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hconst, hnorm_g, hnorm_g'] at htw
  have hba : 0 < b - a := sub_pos.2 hab
  have hmul : ((b - a) / Real.pi) ^ 2 * ((Real.pi / (b - a)) ^ 2 * ∫ t in a..b, f t ^ 2) ≤
      ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, f' t ^ 2 :=
    mul_le_mul_of_nonneg_left htw (sq_nonneg _)
  have hcancel : ((b - a) / Real.pi) ^ 2 * ((Real.pi / (b - a)) ^ 2 * ∫ t in a..b, f t ^ 2) =
      ∫ t in a..b, f t ^ 2 := by
    field_simp [hba.ne', Real.pi_ne_zero]
  rwa [hcancel] at hmul

/-- **Dirichlet--Wirtinger Poincaré inequality** for a function continuous on `[a, b]`,
differentiable off a countable set `s` with `L²` derivative `f'`, and vanishing at `a` and `b`. -/
theorem wirtinger_poincare_of_eq_zero_off_countable {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable)
    (hf_cont : ContinuousOn f (Icc a b))
    (hff' : ∀ t ∈ Ioo a b \ s, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    (hfa : f a = 0) (hfb : f b = 0) :
    ∫ t in a..b, f t ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, f' t ^ 2 :=
  wirtinger_poincare_ac_of_eq_zero hab
    (absolutelyContinuousOnInterval_of_continuousOn_off_countable hab.le hs hf_cont hff' hf')
    (ae_hasDerivAt_of_hasDerivAt_off_countable hab.le hs hff') hf' hfa hfb

/-- **Dirichlet--Wirtinger Poincaré inequality** for a function continuous on `[a, b]`,
differentiable on `(a, b)` with `L²` derivative `f'`, and vanishing at both endpoints. -/
theorem wirtinger_poincare_of_eq_zero {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hff' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    (hfa : f a = 0) (hfb : f b = 0) :
    ∫ t in a..b, f t ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, f' t ^ 2 :=
  wirtinger_poincare_of_eq_zero_off_countable hab countable_empty hf_cont
    (fun t ht ↦ hff' t ht.1) hf' hfa hfb

end DirichletWirtinger

/-! ### Stampacchia clamping and the modified Poincaré inequality -/

section ModifiedPoincare

private def clampInterval (M y : ℝ) : ℝ :=
  min (max y (-M)) M

private def clampTail (M y : ℝ) : ℝ :=
  y - clampInterval M y

private lemma abs_clampInterval_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) :
    |clampInterval M y| ≤ M := by
  rw [abs_le]
  refine ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

private lemma clampTail_eq_zero_of_abs_le {M : ℝ} {y : ℝ} (hy : |y| ≤ M) :
    clampTail M y = 0 := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  simp only [clampTail, clampInterval, max_eq_left hy1, min_eq_left hy2, sub_self]

private lemma clampTail_eq_add_of_nonneg {M : ℝ} (hM : 0 ≤ M) (y : ℝ) :
    clampTail M y = max (y - M) 0 + min (y + M) 0 := by
  dsimp only [clampTail, clampInterval]
  rcases lt_or_ge y (-M) with hy1 | hy1
  · have hy2 : y ≤ M := by linarith
    rw [max_eq_right hy1.le, min_eq_left (by linarith : -M ≤ M),
      max_eq_right (by linarith : y - M ≤ 0), min_eq_left (by linarith : y + M ≤ 0)]
    ring
  · rcases le_or_gt y M with hy2 | hy2
    · rw [max_eq_left hy1, min_eq_left hy2,
        max_eq_right (by linarith : y - M ≤ 0), min_eq_right (by linarith : 0 ≤ y + M)]
      ring
    · rw [max_eq_left hy1, min_eq_right hy2.le,
        max_eq_left (by linarith : 0 ≤ y - M), min_eq_right (by linarith : 0 ≤ y + M)]
      ring

private lemma monotone_clampInterval (M : ℝ) : Monotone (clampInterval M) :=
  fun _ _ h ↦ min_le_min (max_le_max_right _ h) le_rfl

private lemma monotone_clampTail {M : ℝ} (hM : 0 ≤ M) : Monotone (clampTail M) := by
  intro y₁ y₂ hy
  rw [clampTail_eq_add_of_nonneg hM, clampTail_eq_add_of_nonneg hM]
  exact add_le_add (max_le_max (sub_le_sub_right hy M) le_rfl)
    (min_le_min (add_le_add_left hy M) le_rfl)

private lemma lipschitzWith_clampTail {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith 1 (clampTail M) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total y₁ y₂ with hy | hy
  · have h1 : 0 ≤ clampTail M y₂ - clampTail M y₁ :=
      sub_nonneg.2 (monotone_clampTail hM hy)
    have h2 : 0 ≤ clampInterval M y₂ - clampInterval M y₁ :=
      sub_nonneg.2 (monotone_clampInterval M hy)
    have hsum : clampTail M y₂ - clampTail M y₁ + (clampInterval M y₂ - clampInterval M y₁) =
        y₂ - y₁ := by
      simp only [clampTail]
      ring
    rw [abs_sub_comm y₁ y₂, abs_sub_comm (clampTail M y₁) (clampTail M y₂),
      abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 hy)]
    linarith
  · have h1 : 0 ≤ clampTail M y₁ - clampTail M y₂ :=
      sub_nonneg.2 (monotone_clampTail hM hy)
    have h2 : 0 ≤ clampInterval M y₁ - clampInterval M y₂ :=
      sub_nonneg.2 (monotone_clampInterval M hy)
    have hsum : clampTail M y₁ - clampTail M y₂ + (clampInterval M y₁ - clampInterval M y₂) =
        y₁ - y₂ := by
      simp only [clampTail]
      ring
    rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 hy)]
    linarith

private lemma hasDerivAt_clampTail_zero_of_hasDerivAt_zero {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℝ}
    {t : ℝ} (hfd : HasDerivAt f 0 t) :
    HasDerivAt (fun s ↦ clampTail M (f s)) 0 t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hfd ⊢
  have hbig : (fun h ↦ clampTail M (f (t + h)) - clampTail M (f t) - h • (0 : ℝ)) =O[𝓝 0]
      fun h ↦ f (t + h) - f t - h • (0 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ ?_)
    simp only [smul_zero, sub_zero, one_mul, Real.norm_eq_abs]
    simpa [Real.dist_eq] using (lipschitzWith_clampTail hM).dist_le_mul (f (t + h)) (f t)
  exact hbig.trans_isLittleO hfd

private lemma ae_hasDerivAt_clampTail {a b M : ℝ} (hM : 0 ≤ M) {f f' : ℝ → ℝ}
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t) :
    ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt (fun s ↦ clampTail M (f s)) (if M < |f t| then f' t else 0) t := by
  have hS : ({M, -M} : Set ℝ).Countable :=
    (Set.countable_singleton (-M)).insert M
  filter_upwards [hff', hS.ae_deriv_eq_zero_on_preimage f volume] with t hf_der h_level ht
  have hfd : HasDerivAt f (f' t) t := hf_der ht
  have hfc : ContinuousAt f t := hfd.continuousAt
  rcases lt_trichotomy (f t) M with hltM | heqM | hgtM
  · rcases lt_trichotomy (f t) (-M) with hltnegM | heqnegM | hgtnegM
    · have hev : ∀ᶠ s in 𝓝 t, f s < -M := hfc.eventually (eventually_lt_nhds hltnegM)
      have hcongr : (fun s ↦ clampTail M (f s)) =ᶠ[𝓝 t] fun s ↦ f s + M :=
        hev.mono fun s hs ↦ by
          dsimp only
          rw [clampTail_eq_add_of_nonneg hM, max_eq_right (by linarith),
            min_eq_left (by linarith)]
          ring
      have hgt : M < |f t| := by
        rw [abs_of_neg (hltnegM.trans_le (neg_nonpos.2 hM))]
        linarith
      simp only [hgt, ite_true]
      exact (hfd.add_const M).congr_of_eventuallyEq hcongr
    · have hderiv0 : deriv f t = 0 := h_level (by simp [heqnegM])
      have hf'0 : f' t = 0 := hfd.deriv.symm.trans hderiv0
      have hnot : ¬ M < |f t| := by simp [heqnegM, abs_of_nonneg hM]
      simp only [hnot, ite_false]
      exact hasDerivAt_clampTail_zero_of_hasDerivAt_zero hM (hf'0 ▸ hfd)
    · have hev : ∀ᶠ s in 𝓝 t, f s ∈ Ioo (-M) M :=
        (hfc.eventually (eventually_gt_nhds hgtnegM)).and
          (hfc.eventually (eventually_lt_nhds hltM))
      have hcongr : (fun s ↦ clampTail M (f s)) =ᶠ[𝓝 t] fun _ ↦ 0 :=
        hev.mono fun s hs ↦ clampTail_eq_zero_of_abs_le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
      have hnot : ¬ M < |f t| := by
        rw [not_lt, abs_le]
        exact ⟨hgtnegM.le, hltM.le⟩
      simp only [hnot, ite_false]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hcongr
  · have hderiv0 : deriv f t = 0 := h_level (by simp [heqM])
    have hf'0 : f' t = 0 := hfd.deriv.symm.trans hderiv0
    have hnot : ¬ M < |f t| := by simp [heqM, abs_of_nonneg hM]
    simp only [hnot, ite_false]
    exact hasDerivAt_clampTail_zero_of_hasDerivAt_zero hM (hf'0 ▸ hfd)
  · have hev : ∀ᶠ s in 𝓝 t, M < f s := hfc.eventually (eventually_gt_nhds hgtM)
    have hcongr : (fun s ↦ clampTail M (f s)) =ᶠ[𝓝 t] fun s ↦ f s - M :=
      hev.mono fun s hs ↦ by
        dsimp only
        rw [clampTail_eq_add_of_nonneg hM, max_eq_left (by linarith),
          min_eq_right (by linarith)]
        ring
    have hgt : M < |f t| := hgtM.trans_le (le_abs_self _)
    simp only [hgt, ite_true]
    exact (hfd.sub_const M).congr_of_eventuallyEq hcongr

private lemma memLp_clampTail_deriv {a b M : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b))) :
    MemLp (fun t ↦ if M < |f t| then f' t else 0) 2 (volume.restrict (Ioc a b)) := by
  let fext : ℝ → ℝ := fun t ↦ f (projIcc a b hab t)
  have hfext_cont : Continuous fext :=
    hf_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun t ↦
      (projIcc a b hab t).property
  have hopen : IsOpen {t : ℝ | M < |fext t|} := isOpen_lt continuous_const hfext_cont.abs
  have hae : {t : ℝ | M < |fext t|}.indicator f' =ᵐ[volume.restrict (Ioc a b)]
      fun t ↦ if M < |f t| then f' t else 0 := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_)
    have hproj : (projIcc a b hab t : ℝ) = t := by
      simp [projIcc_of_mem hab (Ioc_subset_Icc_self ht)]
    simp only [fext, hproj, Set.indicator_apply, mem_ofPred_eq]
  refine MemLp.ae_eq hae ?_
  refine MemLp.of_le hf' (hf'.aestronglyMeasurable.indicator hopen.measurableSet)
    (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : M < |fext t| <;> simp [ht]

/-- **Modified Poincaré inequality** for an absolutely continuous real function on `[a, b]`
(`a < b`) with square-integrable almost-everywhere derivative `f'` and endpoint bounds
`|f a| ≤ M`, `|f b| ≤ M` (`0 ≤ M`). -/
theorem modified_poincare_inequality_ac {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hfa : |f a| ≤ M) (hfb : |f b| ≤ M) :
    ∫ x in a..b, f x ^ 2 ≤
      M ^ 2 * (b - a) +
        2 * M * Real.sqrt (b - a) *
          Real.sqrt (((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2) +
        ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2 := by
  let h : ℝ → ℝ := fun x ↦ clampInterval M (f x)
  let g : ℝ → ℝ := fun x ↦ clampTail M (f x)
  let g' : ℝ → ℝ := fun x ↦ if M < |f x| then f' x else 0
  have hf_cont : ContinuousOn f (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hf.continuousOn
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    (lipschitzWith_clampTail hM).comp_absolutelyContinuousOnInterval hf
  have hga : g a = 0 := clampTail_eq_zero_of_abs_le hfa
  have hgb : g b = 0 := clampTail_eq_zero_of_abs_le hfb
  have hgg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t :=
    ae_hasDerivAt_clampTail hM hff'
  have hg'_mem : MemLp g' 2 (volume.restrict (Ioc a b)) :=
    memLp_clampTail_deriv hab.le hf_cont hf'
  have hg_poinc : ∫ x in a..b, g x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, g' x ^ 2 :=
    wirtinger_poincare_ac_of_eq_zero hab hg_ac hgg' hg'_mem hga hgb
  have hg'_le : ∫ x in a..b, g' x ^ 2 ≤ ∫ x in a..b, f' x ^ 2 := by
    refine intervalIntegral.integral_mono_ae_restrict hab.le
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
        ((memLp_two_iff_integrable_sq hg'_mem.aestronglyMeasurable).1 hg'_mem))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2
        ((memLp_two_iff_integrable_sq hf'.aestronglyMeasurable).1 hf'))
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g']
    split_ifs <;> simp [sq_nonneg]
  have hg_bound : ∫ x in a..b, g x ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2 :=
    hg_poinc.trans (mul_le_mul_of_nonneg_left hg'_le (sq_nonneg _))
  have hh_cont : ContinuousOn h (Icc a b) :=
    ((continuous_id.max continuous_const).min continuous_const).comp_continuousOn hf_cont
  have hg_cont : ContinuousOn g (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hg_ac.continuousOn
  have hh_mem : MemLp h 2 (volume.restrict (Ioc a b)) :=
    hh_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  have hg_mem : MemLp g 2 (volume.restrict (Ioc a b)) :=
    hg_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  have hh_bound : ∫ x in a..b, h x ^ 2 ≤ M ^ 2 * (b - a) := by
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ M ^ 2) volume a b :=
      intervalIntegrable_const
    have hint_h2 : IntervalIntegrable (fun x ↦ h x ^ 2) volume a b :=
      (hh_cont.pow 2).intervalIntegrable_of_Icc hab.le
    calc ∫ x in a..b, h x ^ 2 ≤ ∫ _ in a..b, M ^ 2 :=
          intervalIntegral.integral_mono_on hab.le hint_h2 hint_const fun x _ ↦ by
            rw [← sq_abs (h x)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampInterval_le hM (f x)) 2
      _ = M ^ 2 * (b - a) := by simp [mul_comm]
  have hcs : ∫ x in a..b, h x * g x ≤
      M * Real.sqrt (b - a) *
        Real.sqrt (((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2) := by
    have hsq_cs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hh_mem hg_mem
    rw [← intervalIntegral.integral_of_le hab.le] at hsq_cs
    simp_rw [← intervalIntegral.integral_of_le hab.le] at hsq_cs
    have hh_nonneg : 0 ≤ ∫ x in a..b, h x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hg_nonneg : 0 ≤ ∫ x in a..b, g x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hsqrt_le : ∫ x in a..b, h x * g x ≤
        Real.sqrt (∫ x in a..b, h x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
      rw [← Real.sqrt_mul hh_nonneg]
      exact Real.le_sqrt_of_sq_le hsq_cs
    have hh_sqrt : Real.sqrt (∫ x in a..b, h x ^ 2) ≤ M * Real.sqrt (b - a) := by
      calc Real.sqrt (∫ x in a..b, h x ^ 2) ≤ Real.sqrt (M ^ 2 * (b - a)) :=
            Real.sqrt_le_sqrt hh_bound
        _ = Real.sqrt (M ^ 2) * Real.sqrt (b - a) := Real.sqrt_mul (sq_nonneg _) _
        _ = M * Real.sqrt (b - a) := by rw [Real.sqrt_sq hM]
    have hg_sqrt : Real.sqrt (∫ x in a..b, g x ^ 2) ≤
        Real.sqrt (((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2) :=
      Real.sqrt_le_sqrt hg_bound
    exact hsqrt_le.trans (mul_le_mul hh_sqrt hg_sqrt (Real.sqrt_nonneg _) (by positivity))
  have hexpand : ∫ x in a..b, f x ^ 2 =
      (∫ x in a..b, h x ^ 2) + 2 * (∫ x in a..b, h x * g x) + ∫ x in a..b, g x ^ 2 := by
    have hf_eq : (fun x ↦ f x ^ 2) = fun x ↦ h x ^ 2 + 2 * (h x * g x) + g x ^ 2 := by
      funext x
      have hfg : f x = h x + g x := by simp [h, g, clampTail]
      rw [hfg]
      ring
    have hi1 : IntervalIntegrable (fun x ↦ h x ^ 2) volume a b :=
      (hh_cont.pow 2).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun x ↦ 2 * (h x * g x)) volume a b :=
      ((hh_cont.mul hg_cont).const_mul 2).intervalIntegrable_of_Icc hab.le
    have hi3 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
      (hg_cont.pow 2).intervalIntegrable_of_Icc hab.le
    rw [hf_eq, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  linarith

/-- **Modified Poincaré inequality** for a function continuous on `[a, b]`, differentiable off a
countable set `s` with `L²` derivative `f'`, and bounded at the endpoints by `M ≥ 0`. -/
theorem modified_poincare_inequality_off_countable {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    {s : Set ℝ} (hs : s.Countable) (hf_cont : ContinuousOn f (Icc a b))
    (hff' : ∀ t ∈ Ioo a b \ s, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hfa : |f a| ≤ M) (hfb : |f b| ≤ M) :
    ∫ x in a..b, f x ^ 2 ≤
      M ^ 2 * (b - a) +
        2 * M * Real.sqrt (b - a) *
          Real.sqrt (((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2) +
        ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2 :=
  modified_poincare_inequality_ac hab
    (absolutelyContinuousOnInterval_of_continuousOn_off_countable hab.le hs hf_cont hff' hf')
    (ae_hasDerivAt_of_hasDerivAt_off_countable hab.le hs hff') hf' hM hfa hfb

/-- **Modified Poincaré inequality** for a function continuous on `[a, b]`, differentiable on
`(a, b)` with `L²` derivative `f'`, and satisfying `|f a| ≤ M`, `|f b| ≤ M` (`0 ≤ M`). -/
theorem modified_poincare_inequality {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hff' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hfa : |f a| ≤ M) (hfb : |f b| ≤ M) :
    ∫ x in a..b, f x ^ 2 ≤
      M ^ 2 * (b - a) +
        2 * M * Real.sqrt (b - a) *
          Real.sqrt (((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2) +
        ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2 :=
  modified_poincare_inequality_off_countable hab countable_empty hf_cont
    (fun t ht ↦ hff' t ht.1) hf' hM hfa hfb

private lemma modified_poincare_rhs_eq_sq {a b M I : ℝ} (hab : a < b) (hI : 0 ≤ I) :
    M ^ 2 * (b - a) +
        2 * M * Real.sqrt (b - a) * Real.sqrt (((b - a) / Real.pi) ^ 2 * I) +
        ((b - a) / Real.pi) ^ 2 * I =
      (M * Real.sqrt (b - a) + ((b - a) / Real.pi) * Real.sqrt I) ^ 2 := by
  have hba : 0 ≤ b - a := (sub_pos.2 hab).le
  have hcoeff : 0 ≤ (b - a) / Real.pi := div_nonneg hba Real.pi_pos.le
  have hsqrt_prod :
      Real.sqrt (((b - a) / Real.pi) ^ 2 * I) = ((b - a) / Real.pi) * Real.sqrt I := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff]
  rw [hsqrt_prod, add_sq, mul_pow, mul_pow, Real.sq_sqrt hba, Real.sq_sqrt hI]
  ring

/-- **Factored `L²`-norm modified Poincaré inequality** for an absolutely continuous real function
on `[a, b]` (`a < b`) with endpoint bounds `|f a| ≤ M`, `|f b| ≤ M` (`0 ≤ M`). -/
theorem sqrt_integral_sq_le_modified_poincare_ac {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hff' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hfa : |f a| ≤ M) (hfb : |f b| ≤ M) :
    Real.sqrt (∫ x in a..b, f x ^ 2) ≤
      M * Real.sqrt (b - a) + ((b - a) / Real.pi) * Real.sqrt (∫ x in a..b, f' x ^ 2) := by
  have hI : 0 ≤ ∫ x in a..b, f' x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hba : 0 ≤ b - a := (sub_pos.2 hab).le
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [← modified_poincare_rhs_eq_sq hab hI]
  exact modified_poincare_inequality_ac hab hf hff' hf' hM hfa hfb

/-- **Factored `L²`-norm modified Poincaré inequality** for a function continuous on `[a, b]`,
differentiable on `(a, b)` with `L²` derivative `f'`, and bounded at the endpoints by `M ≥ 0`. -/
theorem sqrt_integral_sq_le_modified_poincare {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hff' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Ioc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hfa : |f a| ≤ M) (hfb : |f b| ≤ M) :
    Real.sqrt (∫ x in a..b, f x ^ 2) ≤
      M * Real.sqrt (b - a) + ((b - a) / Real.pi) * Real.sqrt (∫ x in a..b, f' x ^ 2) := by
  have hI : 0 ≤ ∫ x in a..b, f' x ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  have hba : 0 ≤ b - a := (sub_pos.2 hab).le
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [← modified_poincare_rhs_eq_sq hab hI]
  exact modified_poincare_inequality hab hf_cont hff' hf' hM hfa hfb

end ModifiedPoincare

end Sobolev

/-! ### Sobolev `W^{1,2}(a, b)` formulations -/

namespace TauCeti.W1p

open TauCeti

section SobolevInterval

private lemma intervalIntegral_value_sq_eq_norm_sq {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ t in a..b, W1p.value u t ^ 2 = ‖W1p.value u‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc,
    ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]

private lemma intervalIntegral_gradient_sq_eq_norm_sq {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ t in a..b, W1p.gradient u t ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc,
    ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]

private lemma intervalIntegral_value_sq_eq_representative {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ t in a..b, W1p.value u t ^ 2 =
      ∫ t in a..b, (W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)) ^ 2 := by
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    ← restrict_Ioo_eq_restrict_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with t ht
  rw [ht]

/-- **Dirichlet--Wirtinger inequality for `u ∈ W^{1,2}(a, b)` with vanishing boundary trace**. -/
theorem integral_value_sq_le_of_intervalTraceL_eq_zero {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (hu : W1p.intervalTraceL hab u = 0) :
    ∫ t in a..b, W1p.value u t ^ 2 ≤
      ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, W1p.gradient u t ^ 2 := by
  let w : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hw_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w (W1p.gradient u t) t :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab u
  have hg_mem : MemLp (W1p.gradient u) 2 (volume.restrict (Ioc a b)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact Lp.memLp _
  have htr := W1p.intervalTraceL_apply hab u
  rw [hu] at htr
  have hwa : w a = 0 := by
    simpa only [w, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), Prod.fst_zero] using
      (congrArg Prod.fst htr).symm
  have hwb : w b = 0 := by
    simpa only [w, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le), Prod.snd_zero] using
      (congrArg Prod.snd htr).symm
  rw [intervalIntegral_value_sq_eq_representative hab u]
  exact Sobolev.wirtinger_poincare_ac_of_eq_zero hab hw_ac hw_der hg_mem hwa hwb

/-- **Modified Poincaré inequality for `u ∈ W^{1,2}(a, b)`** whose endpoint traces satisfy
`|(W1p.intervalTraceL hab u).1| ≤ M` and `|(W1p.intervalTraceL hab u).2| ≤ M` (`0 ≤ M`). -/
theorem integral_value_sq_le_of_abs_intervalTraceL_le {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {M : ℝ} (hM : 0 ≤ M)
    (ha : |(W1p.intervalTraceL hab u).1| ≤ M) (hb : |(W1p.intervalTraceL hab u).2| ≤ M) :
    ∫ x in a..b, W1p.value u x ^ 2 ≤
      M ^ 2 * (b - a) +
        2 * M * Real.sqrt (b - a) *
          Real.sqrt (((b - a) / Real.pi) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2) +
        ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, W1p.gradient u x ^ 2 := by
  let w : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u
  have hw_der : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt w (W1p.gradient u t) t :=
    W1p.ae_hasDerivAt_intervalRepresentativeL hab u
  have hg_mem : MemLp (W1p.gradient u) 2 (volume.restrict (Ioc a b)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact Lp.memLp _
  have htr := W1p.intervalTraceL_apply hab u
  have hwa : |w a| ≤ M := by
    simpa only [w, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le), htr] using ha
  have hwb : |w b| ≤ M := by
    simpa only [w, projIcc_of_mem hab.le (right_mem_Icc.2 hab.le), htr] using hb
  rw [intervalIntegral_value_sq_eq_representative hab u]
  exact Sobolev.modified_poincare_inequality_ac hab hw_ac hw_der hg_mem hM hwa hwb

/-- **Factored `L²`-norm modified Poincaré inequality for `u ∈ W^{1,2}(a, b)`** under endpoint
bounds `|(W1p.intervalTraceL hab u).1| ≤ M` and `|(W1p.intervalTraceL hab u).2| ≤ M`. -/
theorem norm_value_le_modified_poincare {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {M : ℝ} (hM : 0 ≤ M)
    (ha : |(W1p.intervalTraceL hab u).1| ≤ M) (hb : |(W1p.intervalTraceL hab u).2| ≤ M) :
    ‖W1p.value u‖ ≤ M * Real.sqrt (b - a) + ((b - a) / Real.pi) * ‖W1p.gradient u‖ := by
  have hsq := integral_value_sq_le_of_abs_intervalTraceL_le hab u hM ha hb
  rw [intervalIntegral_value_sq_eq_norm_sq hab u,
    intervalIntegral_gradient_sq_eq_norm_sq hab u] at hsq
  have hI : 0 ≤ ‖W1p.gradient u‖ ^ 2 := sq_nonneg _
  have hrhs := Sobolev.modified_poincare_rhs_eq_sq (M := M) hab hI
  rw [Real.sqrt_sq (norm_nonneg _)] at hrhs
  rw [hrhs] at hsq
  have hba : 0 ≤ (b - a) / Real.pi := div_nonneg (sub_pos.2 hab).le Real.pi_pos.le
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

end SobolevInterval

end TauCeti.W1p

/-! ### Sharpness and boundary-condition necessity witnesses -/

namespace Sobolev

section Witnesses

/-- Integral of `sin (π * (t - a) / (b - a)) ^ 2` on `[a, b]` (`a < b`). -/
theorem integral_sin_pi_div_sq {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, Real.sin (Real.pi * (t - a) / (b - a)) ^ 2 = (b - a) / 2 := by
  let θ : ℝ → ℝ := fun t ↦ Real.pi * (t - a) / (b - a)
  let F : ℝ → ℝ := fun t ↦ t / 2 - (b - a) / (4 * Real.pi) * Real.sin (2 * θ t)
  have hba : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
  have hθ (t : ℝ) : HasDerivAt θ (Real.pi / (b - a)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - a) / (b - a))
        (Real.pi * 1 / (b - a)) t :=
      (((hasDerivAt_id' t).sub_const a).const_mul Real.pi).div_const (b - a)
    simpa only [mul_one] using h1
  have hF (t : ℝ) : HasDerivAt F (Real.sin (θ t) ^ 2) t := by
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * θ s))
        (Real.cos (2 * θ t) * (2 * (Real.pi / (b - a)))) t :=
      ((hθ t).const_mul 2).sin
    have hsub := ((hasDerivAt_id' t).div_const 2).sub
      (hsin.const_mul ((b - a) / (4 * Real.pi)))
    refine hsub.congr_deriv ?_
    have hcos : Real.cos (2 * θ t) = 1 - 2 * Real.sin (θ t) ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']
      ring
    rw [hcos]
    field_simp [hba, Real.pi_ne_zero]
    ring
  have hcont : Continuous (fun t ↦ Real.sin (θ t) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    (hcont.intervalIntegrable a b)]
  have hθa : θ a = 0 := by simp [θ]
  have hθb : θ b = Real.pi := by simp [θ, hba]
  simp only [F, hθa, hθb, mul_zero, Real.sin_zero, mul_zero, sub_zero, Real.sin_two_mul,
    Real.sin_pi, mul_zero, zero_mul]
  ring

/-- **Exact equality in the Dirichlet--Wirtinger inequality** for the fundamental mode
`t ↦ Real.sin (Real.pi * (t - a) / (b - a))` on `[a, b]` (`a < b`). -/
theorem wirtinger_poincare_eq_sin_pi_div {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, Real.sin (Real.pi * (t - a) / (b - a)) ^ 2 =
      ((b - a) / Real.pi) ^ 2 *
        ∫ t in a..b, deriv (fun s ↦ Real.sin (Real.pi * (s - a) / (b - a))) t ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * (t - a) / (b - a))
  have hba : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
  have hf_der (t : ℝ) :
      HasDerivAt f (Real.pi / (b - a) * Real.cos (Real.pi * (t - a) / (b - a))) t := by
    have hθ : HasDerivAt (fun s : ℝ ↦ Real.pi * (s - a) / (b - a))
        (Real.pi / (b - a)) t := by
      simpa only [mul_one] using
        (((hasDerivAt_id' t).sub_const a).const_mul Real.pi).div_const (b - a)
    have h := hθ.sin
    simpa only [mul_comm] using h
  have hderiv_sq :
      (fun t ↦ deriv f t ^ 2) =
        fun t ↦ (Real.pi / (b - a)) ^ 2 * (1 - Real.sin (Real.pi * (t - a) / (b - a)) ^ 2) := by
    funext t
    rw [(hf_der t).deriv, mul_pow, Real.cos_sq']
  have hsin_int : IntervalIntegrable (fun t ↦ Real.sin (Real.pi * (t - a) / (b - a)) ^ 2)
      volume a b := (by fun_prop : Continuous _).intervalIntegrable a b
  have hcos_val :
      ∫ t in a..b, (1 - Real.sin (Real.pi * (t - a) / (b - a)) ^ 2) = (b - a) / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hsin_int,
      intervalIntegral.integral_const, integral_sin_pi_div_sq hab, smul_eq_mul, mul_one]
    ring
  rw [hderiv_sq, intervalIntegral.integral_const_mul, hcos_val, integral_sin_pi_div_sq hab]
  field_simp [hba, Real.pi_ne_zero]

/-- **Exact equality on `[0, 1]`** for `t ↦ Real.sin (Real.pi * t)` in the Dirichlet--Wirtinger
inequality. -/
theorem wirtinger_poincare_eq_sin_pi_zero_one :
    ∫ t in (0 : ℝ)..1, Real.sin (Real.pi * t) ^ 2 =
      (1 / Real.pi) ^ 2 * ∫ t in (0 : ℝ)..1, deriv (fun s ↦ Real.sin (Real.pi * s)) t ^ 2 := by
  simpa only [sub_zero, div_one] using wirtinger_poincare_eq_sin_pi_div zero_lt_one

/-- **Sharpness of the Dirichlet--Wirtinger constant**: any `C : ℝ` satisfying the inequality for
all `C¹` functions vanishing at `a` and `b` must satisfy `((b - a) / Real.pi) ^ 2 ≤ C`. -/
theorem le_const_of_forall_wirtinger_poincare {a b C : ℝ} (hab : a < b)
    (hC : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → f a = 0 → f b = 0 →
      ∫ t in a..b, f t ^ 2 ≤ C * ∫ t in a..b, deriv f t ^ 2) :
    ((b - a) / Real.pi) ^ 2 ≤ C := by
  let f : ℝ → ℝ := fun t ↦ Real.sin (Real.pi * (t - a) / (b - a))
  have hf_cd : ContDiff ℝ 1 f := by
    have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ Real.pi * (t - a) / (b - a)) := by fun_prop
    exact Real.contDiff_sin.of_le le_top |>.comp hlin
  have hba : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
  have hfa : f a = 0 := by simp [f]
  have hfb : f b = 0 := by simp [f, hba]
  have hbound := hC f hf_cd hfa hfb
  have heq := wirtinger_poincare_eq_sin_pi_div hab
  have hpos_lhs : 0 < ∫ t in a..b, f t ^ 2 := by
    rw [integral_sin_pi_div_sq hab]
    positivity
  have hpos_rhs : 0 < ∫ t in a..b, deriv f t ^ 2 := by
    by_contra hle
    have hle' : ∫ t in a..b, deriv f t ^ 2 ≤ 0 := not_lt.1 hle
    have hc0 : 0 ≤ ((b - a) / Real.pi) ^ 2 := sq_nonneg _
    nlinarith [heq, hpos_lhs]
  rw [heq] at hbound
  exact le_of_mul_le_mul_right hbound hpos_rhs

/-- **Equality witness for the modified Poincaré inequality**: any constant function `f ≡ M`
(`M ≥ 0`) satisfies `|f a| ≤ M`, `|f b| ≤ M`, and attains exact equality on `[a, b]`. -/
theorem modified_poincare_eq_const (a b : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    |Function.const ℝ M a| ≤ M ∧ |Function.const ℝ M b| ≤ M ∧
      ∫ x in a..b, Function.const ℝ M x ^ 2 =
        M ^ 2 * (b - a) +
          2 * M * Real.sqrt (b - a) *
            Real.sqrt (((b - a) / Real.pi) ^ 2 *
              ∫ x in a..b, deriv (Function.const ℝ M) x ^ 2) +
          ((b - a) / Real.pi) ^ 2 *
            ∫ x in a..b, deriv (Function.const ℝ M) x ^ 2 := by
  refine ⟨by simp [abs_of_nonneg hM], by simp [abs_of_nonneg hM], ?_⟩
  have hval : (fun x : ℝ ↦ Function.const ℝ M x ^ 2) = fun _ ↦ M ^ 2 := rfl
  have hder : (fun x : ℝ ↦ deriv (Function.const ℝ M) x ^ 2) = fun _ ↦ 0 := by
    funext x
    rw [show Function.const ℝ M = fun _ ↦ M from rfl, deriv_const']
    norm_num
  rw [hval, hder, intervalIntegral.integral_const, intervalIntegral.integral_zero]
  simp [smul_eq_mul, mul_comm]

/-- **Necessity of zero boundary values on `[0, 1]`**: the constant function `1` strictly violates
the Dirichlet--Wirtinger bound. -/
theorem const_one_strict_gt_wirtinger_poincare_zero_one :
    (1 / Real.pi) ^ 2 * ∫ t in (0 : ℝ)..1, deriv (Function.const ℝ (1 : ℝ)) t ^ 2 <
      ∫ t in (0 : ℝ)..1, Function.const ℝ (1 : ℝ) t ^ 2 := by
  have hder : (fun t : ℝ ↦ deriv (Function.const ℝ (1 : ℝ)) t ^ 2) = fun _ ↦ 0 := by
    funext t
    rw [show Function.const ℝ (1 : ℝ) = fun _ ↦ 1 from rfl, deriv_const']
    norm_num
  have hval : (fun t : ℝ ↦ Function.const ℝ (1 : ℝ) t ^ 2) = fun _ ↦ 1 := by
    funext t
    simp
  rw [hder, hval, intervalIntegral.integral_zero, mul_zero, intervalIntegral.integral_const]
  simp

/-- **No boundary-free `L²`-gradient Poincaré inequality**: on any `[a, b]` (`a < b`), there is no
constant `C : ℝ` bounding `∫ f ^ 2 ≤ C * ∫ (deriv f) ^ 2` for all `C¹` functions. -/
theorem not_exists_wirtinger_poincare_without_boundary {a b : ℝ} (hab : a < b) :
    ¬ ∃ C : ℝ, ∀ f : ℝ → ℝ, ContDiff ℝ 1 f →
      ∫ t in a..b, f t ^ 2 ≤ C * ∫ t in a..b, deriv f t ^ 2 := by
  rintro ⟨C, hC⟩
  have h := hC (fun _ ↦ 1) contDiff_const
  simp only [one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    deriv_const', zero_pow (by norm_num : 2 ≠ 0), intervalIntegral.integral_zero, mul_zero] at h
  linarith

end Witnesses

end Sobolev

end
