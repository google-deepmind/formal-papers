module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Martingale.Convergence
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Csiszár and Ali–Silvey $f$-Divergences

This module develops measure-theoretic Csiszár / Ali–Silvey $f$-divergences $D_f(\mu \Vert \nu)$
valued in `ℝ≥0∞` for convex generators $f : (0, \infty) \to \mathbb{R}$ satisfying $f(1) = 0$.

## Main declarations

* `InformationTheory.fDivSubgrad`, `InformationTheory.fDivSubgrad_spec`: canonical left-derivative
  subgradient of $f$ at $1$ and global supporting-line inequality on $(0, \infty)$.
* `InformationTheory.fDivAtZero`, `InformationTheory.tendsto_fDivAtZero`,
  `InformationTheory.fDivAtZero_ne_bot`: right-hand boundary limit $f(0^+) \in (-\infty, +\infty]$.
* `InformationTheory.fDivShifted`, `InformationTheory.fDivIntegrand`,
  `InformationTheory.measurable_fDivShifted`, `InformationTheory.lowerSemicontinuousOn_fDivShifted`,
  `InformationTheory.fDivShifted_eq_iSup_affine`: extended-nonnegative shifted integrand on `ℝ`,
  regularity, and countable rational supporting-envelope representation.
* `InformationTheory.fDiv`, `InformationTheory.lintegral_fDivShifted_eq_of_ac`,
  `InformationTheory.fDiv_eq_lintegral_of_subgrad`,
  `InformationTheory.fDiv_eq_lintegral_of_nonneg`: Csiszár $f$-divergence, subgradient invariance,
  and direct unshifted integral formula for nonnegative right-continuous generators.
* `InformationTheory.fDiv_eq_of_rnDeriv_comp_ae`, `InformationTheory.fDiv_trim_le`,
  `InformationTheory.fDiv_map_le`, `InformationTheory.fDiv_compProd_left`,
  `InformationTheory.fDiv_comp_right_le`, `InformationTheory.fDiv_eq_of_mutual_kernel`:
  likelihood-ratio law invariance, data-processing inequalities, and Blackwell kernel invariance.
* `InformationTheory.monotone_fDiv_trim`, `InformationTheory.tendsto_fDiv_trim_iSup`,
  `InformationTheory.tendsto_fDiv_trim_of_iSup_eq`: upward filtration monotonicity and convergence.
* `InformationTheory.fDiv_abs_sub_one_div_two`, `InformationTheory.fDiv_mul_log`,
  `InformationTheory.fDiv_sqrt_sub_one_sq`, `InformationTheory.fDiv_sub_one_sq`: exact bridges to
  `tvDist`, `klDiv`, `hellingerSq`, and `chiSqDiv`.
* `InformationTheory.exists_bool_fDiv_pos_lt_top`,
  `InformationTheory.exists_bool_fDiv_neg_log_eq_top`: Bernoulli non-vacuity and infinite-boundary
  witnesses on `Bool`.

## References

* Song Liu, *Estimating the Arc Length of the Optimal ROC Curve and Lower Bounding the Maximal
  AUC*, arXiv:2110.09651 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Convex generator, subgradient, right-hand limit at `0`, and shifted integrand -/

section Generator

/-- Canonical left-derivative subgradient of a convex generator `f` at `1`, defined as the real
supremum of difference quotients `(f 1 - f t) / (1 - t)` over `t ∈ (0, 1)`. -/
noncomputable def fDivSubgrad (f : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ (f 1 - f t) / (1 - t)) '' Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `fDivSubgrad`. -/
theorem fDivSubgrad_def (f : ℝ → ℝ) :
    fDivSubgrad f = sSup ((fun t ↦ (f 1 - f t) / (1 - t)) '' Set.Ioo (0 : ℝ) 1) := by rfl

private lemma fDivSubgrad_eq_leftDeriv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    fDivSubgrad f = derivWithin f (Set.Iio 1) 1 := by
  rw [fDivSubgrad_def, hf.leftDeriv_eq_sSup_slope_of_mem_interior (by simp)]
  change sSup _ = sSup (slope f 1 '' Set.Ioo (0 : ℝ) 1); congr 2; ext t
  rw [slope_def_field, show f t - f 1 = -(f 1 - f t) by ring, show t - 1 = -(1 - t) by ring,
    neg_div_neg_eq]

/-- **Canonical subgradient support**: for any `f` convex on `(0, ∞)` with `f 1 = 0`, the
left-derivative subgradient `fDivSubgrad f` supports `f` globally on `(0, ∞)`. -/
theorem fDivSubgrad_spec {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {t : ℝ} (ht : 0 < t) : fDivSubgrad f * (t - 1) ≤ f t := by
  have h1_int : (1 : ℝ) ∈ interior (Set.Ioi (0 : ℝ)) := by simp
  rw [fDivSubgrad_eq_leftDeriv hf]; rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hsl := hf.slope_le_leftDeriv_of_mem_interior ht h1_int hlt
    rw [slope_def_field, hf1, zero_sub] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp [hf1]
  · have hsl : derivWithin f (Set.Iio 1) 1 ≤ (f t - f 1) / (t - 1) := by
      simpa [slope_def_field] using (hf.leftDeriv_le_rightDeriv_of_mem_interior h1_int).trans
        (hf.rightDeriv_le_slope_of_mem_interior h1_int ht hgt)
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne', hf1, sub_zero] at hmul

/-- Right-hand boundary limit `f(0⁺) ∈ [-∞, +∞]` of a generator `f` as `t ↓ 0` in `EReal`. -/
noncomputable def fDivAtZero (f : ℝ → ℝ) : EReal :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (f t : EReal))

/-- Definitional unfolding of `fDivAtZero`. -/
theorem fDivAtZero_def (f : ℝ → ℝ) :
    fDivAtZero f = limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ (f t : EReal)) := by rfl

private lemma convexOn_sub_affine {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a b : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ f t - (a * t + b)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hfx := hf.2 hx hy hu hv huv; simp only [smul_eq_mul] at hfx ⊢
  have hlin : a * (u * x + v * y) + b = u * (a * x + b) + v * (a * y + b) := by
    linear_combination -b * huv
  linarith

private lemma convexOn_sub_subgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ f t - a * (t - 1)) := by
  convert convexOn_sub_affine hf a (-a) using 1; ext t; ring

private lemma antitoneOn_sub_subgrad_Ioc {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    AntitoneOn (fun t ↦ f t - a * (t - 1)) (Set.Ioc 0 1) := by
  set g : ℝ → ℝ := fun t ↦ f t - a * (t - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_subgrad hf a
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_nn : ∀ t > 0, 0 ≤ g t := fun t ht ↦ sub_nonneg.mpr (ha t ht)
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt; · exact le_rfl
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · rw [hg1]; exact hg_nn s hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr (hlt.trans ht1)
  set u := (1 - t) / (1 - s); set v := (t - s) / (1 - s)
  have huv : u + v = 1 := by
    dsimp [u, v]; rw [← add_div, show 1 - t + (t - s) = 1 - s by ring, div_self hs1.ne']
  have hcomb : u • s + v • (1 : ℝ) = t := by
    change u * s + v * 1 = t; dsimp [u, v]; field_simp [hs1.ne']; ring
  have hineq := hg_cvx.2 hs.1 zero_lt_one
    (div_nonneg (sub_nonneg.mpr ht1.le) hs1.le) (div_nonneg (sub_nonneg.mpr hlt.le) hs1.le) huv
  rw [hcomb, hg1] at hineq; simp only [smul_eq_mul, mul_zero, add_zero] at hineq
  have hv_nn : 0 ≤ v := div_nonneg (sub_nonneg.mpr hlt.le) hs1.le
  exact hineq.trans (mul_le_of_le_one_left (hg_nn s hs.1) (by linarith))

private lemma tendsto_fDivAtZero_and_ne_bot {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    Tendsto (fun t ↦ (f t : EReal)) (𝓝[>] 0) (𝓝 (fDivAtZero f)) ∧ fDivAtZero f ≠ ⊥ := by
  let f₀ : ℝ → ℝ := fun t ↦ f t - (0 * t + f 1)
  have hf₀_cvx : ConvexOn ℝ (Set.Ioi 0) f₀ := convexOn_sub_affine hf 0 (f 1)
  have hf₀_1 : f₀ 1 = 0 := by simp [f₀]
  set a := fDivSubgrad f₀
  have ha : ∀ t > 0, a * (t - 1) ≤ f₀ t := fun t ht ↦ fDivSubgrad_spec hf₀_cvx hf₀_1 ht
  set g : ℝ → ℝ := fun t ↦ f₀ t - a * (t - 1)
  have hg_anti : AntitoneOn (fun t ↦ (g t : EReal)) (Set.Ioo 0 1) := fun s hs t ht hst ↦
    EReal.coe_le_coe_iff.mpr
      (antitoneOn_sub_subgrad_Ioc hf₀_cvx hf₀_1 ha ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ hst)
  set L : EReal := sSup ((fun t ↦ (g t : EReal)) '' Set.Ioo 0 1)
  have hL_tendsto : Tendsto (fun t ↦ (g t : EReal)) (𝓝[>] 0) (𝓝 L) :=
    hg_anti.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩ ⟨⊤, fun _ _ ↦ le_top⟩
  have hL_ge : ((0 : ℝ) : EReal) ≤ L :=
    (EReal.coe_le_coe_iff.mpr (sub_nonneg.mpr (ha (1 / 2) (by norm_num)))).trans
      (le_sSup ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
  set c : ℝ := f 1 - a
  have hlin_real : Tendsto (fun t : ℝ ↦ a * (t - 1) + f 1) (𝓝[>] 0) (𝓝 c) := by
    have hcont : Continuous (fun t : ℝ ↦ a * (t - 1) + f 1) := by fun_prop
    exact (show a * ((0 : ℝ) - 1) + f 1 = c by dsimp [c]; ring) ▸
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun t : ℝ ↦ (g t : EReal) + ((a * (t - 1) + f 1 : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (L + (c : EReal))) :=
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c))
      (Or.inl (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hL_ge)))).tendsto.comp
      (hL_tendsto.prodMk_nhds ((continuous_coe_real_ereal.tendsto c).comp hlin_real))
  have hf_tendsto : Tendsto (fun t ↦ (f t : EReal)) (𝓝[>] 0) (𝓝 (L + (c : EReal))) :=
    hsum.congr fun t ↦ by rw [← EReal.coe_add]; congr 1; dsimp [g, f₀]; ring
  have hlim_eq : fDivAtZero f = L + (c : EReal) := hf_tendsto.limUnder_eq
  exact ⟨hlim_eq ▸ hf_tendsto, hlim_eq ▸
    ne_of_gt ((EReal.bot_lt_coe c).trans_le (by simpa using add_le_add_left hL_ge (c : EReal)))⟩

/-- For any function `f` convex on `(0, ∞)`, `(f t : EReal)` converges to `fDivAtZero f` as
`t ↓ 0`. -/
theorem tendsto_fDivAtZero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    Tendsto (fun t ↦ (f t : EReal)) (𝓝[>] 0) (𝓝 (fDivAtZero f)) :=
  (tendsto_fDivAtZero_and_ne_bot hf).1

/-- For any function `f` convex on `(0, ∞)`, the right-hand boundary limit `fDivAtZero f` is
strictly greater than `-∞` (`≠ ⊥`). -/
theorem fDivAtZero_ne_bot {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    fDivAtZero f ≠ ⊥ := (tendsto_fDivAtZero_and_ne_bot hf).2

/-- Extended-nonnegative `a`-shifted integrand on `ℝ`: equal to
`ENNReal.ofReal (f t - a * (t - 1))` for `t > 0`, and to the supremum over `s ∈ (0, 1)` of
`ENNReal.ofReal (f s - a * (s - 1))` for `t ≤ 0`. -/
noncomputable def fDivShifted (f : ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ≥0∞ :=
  if 0 < t then ENNReal.ofReal (f t - a * (t - 1))
  else ⨆ s : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f s - a * (s - 1))

/-- Definitional unfolding of `fDivShifted`. -/
theorem fDivShifted_def (f : ℝ → ℝ) (a : ℝ) (t : ℝ) :
    fDivShifted f a t = if 0 < t then ENNReal.ofReal (f t - a * (t - 1))
      else ⨆ s : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f s - a * (s - 1)) := by rfl

/-- Evaluation of `fDivShifted` at positive arguments `t > 0`. -/
theorem fDivShifted_of_pos (f : ℝ → ℝ) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    fDivShifted f a t = ENNReal.ofReal (f t - a * (t - 1)) := by
  rw [fDivShifted_def, ite_eq_left ht]

/-- Evaluation of `fDivShifted` at nonpositive arguments `t ≤ 0`. -/
theorem fDivShifted_of_nonpos (f : ℝ → ℝ) (a : ℝ) {t : ℝ} (ht : t ≤ 0) :
    fDivShifted f a t = ⨆ s : Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f s - a * (s - 1)) := by
  rw [fDivShifted_def, ite_eq_right (not_lt.mpr ht)]

/-- Canonical extended-nonnegative $f$-divergence integrand shifted by `fDivSubgrad f`. -/
noncomputable def fDivIntegrand (f : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := fDivShifted f (fDivSubgrad f) t

/-- Definitional unfolding of `fDivIntegrand`. -/
theorem fDivIntegrand_def (f : ℝ → ℝ) (t : ℝ) :
    fDivIntegrand f t = fDivShifted f (fDivSubgrad f) t := by rfl

/-- Normalization of `fDivShifted` at `t = 1` when `f 1 = 0`. -/
@[simp, grind =]
theorem fDivShifted_one {f : ℝ → ℝ} (hf1 : f 1 = 0) (a : ℝ) :
    fDivShifted f a 1 = 0 := by rw [fDivShifted_of_pos f a zero_lt_one, hf1]; simp

/-- Normalization of `fDivIntegrand` at `t = 1` when `f 1 = 0`. -/
@[simp, grind =]
theorem fDivIntegrand_one {f : ℝ → ℝ} (hf1 : f 1 = 0) :
    fDivIntegrand f 1 = 0 := by rw [fDivIntegrand_def, fDivShifted_one hf1]

private lemma tendsto_fDivShifted_nhdsGT_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    Tendsto (fDivShifted f a) (𝓝[>] 0) (𝓝 (fDivShifted f a 0)) := by
  have hanti : AntitoneOn (fDivShifted f a) (Set.Ioo 0 1) := fun s hs t ht hst ↦ by
    rw [fDivShifted_of_pos f a hs.1, fDivShifted_of_pos f a ht.1]
    exact ENNReal.ofReal_le_ofReal
      (antitoneOn_sub_subgrad_Ioc hf hf1 ha ⟨hs.1, hs.2.le⟩ ⟨ht.1, ht.2.le⟩ hst)
  have htend := hanti.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩
    ⟨⊤, fun _ _ ↦ le_top⟩
  rwa [sSup_image', iSup_congr fun s ↦ fDivShifted_of_pos f a s.property.1,
    ← fDivShifted_of_nonpos f a le_rfl] at htend

/-- For any `f` convex on `(0, ∞)`, `fDivShifted f a` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_fDivShifted {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ) :
    Measurable (fDivShifted f a) := by
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf.continuousOn_interior
  exact (ENNReal.continuous_ofReal.comp_continuousOn
    (hf_cont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))))
    |>.measurable_piecewise continuousOn_const measurableSet_Ioi

/-- For any `f` convex on `(0, ∞)`, `fDivIntegrand f` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_fDivIntegrand {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    Measurable (fDivIntegrand f) := measurable_fDivShifted hf (fDivSubgrad f)

/-- For `f` convex on `(0, ∞)` with `f 1 = 0` and any subgradient `a` at `1`, `fDivShifted f a` is
continuous on `[0, ∞)` (valued in `ℝ≥0∞`). -/
theorem continuousOn_fDivShifted {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    ContinuousOn (fDivShifted f a) (Set.Ici 0) := by
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by simpa using hf.continuousOn_interior
  have hpos_cont : ContinuousOn (fDivShifted f a) (Set.Ioi 0) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (hf_cont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))).congr
      fun t ht ↦ fDivShifted_of_pos f a ht
  intro t ht; rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · change Tendsto (fDivShifted f a) (𝓝[Set.Ici 0] 0) (𝓝 (fDivShifted f a 0))
    rw [show 𝓝[Set.Ici 0] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 by rw [← Set.insert_Ioi, nhdsWithin_insert],
      tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, tendsto_fDivShifted_nhdsGT_zero hf hf1 ha⟩
  · exact (hpos_cont.continuousAt (Ioi_mem_nhds ht_pos)).continuousWithinAt

/-- For `f` convex on `(0, ∞)` with `f 1 = 0` and any subgradient `a` at `1`, `fDivShifted f a` is
lower semicontinuous on `[0, ∞)` (valued in `ℝ≥0∞`). -/
theorem lowerSemicontinuousOn_fDivShifted {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) :
    LowerSemicontinuousOn (fDivShifted f a) (Set.Ici 0) :=
  (continuousOn_fDivShifted hf hf1 ha).lowerSemicontinuousOn

/-- Right-hand supporting slope of `s ↦ f s - a * (s - 1)` at `x ∈ ℝ`. -/
noncomputable def fDivRightSlope (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  derivWithin (fun s ↦ f s - a * (s - 1)) (Set.Ioi x) x

/-- Definitional unfolding of `fDivRightSlope`. -/
theorem fDivRightSlope_def (f : ℝ → ℝ) (a x : ℝ) :
    fDivRightSlope f a x = derivWithin (fun s ↦ f s - a * (s - 1)) (Set.Ioi x) x := by rfl

private lemma sub_subgrad_support {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x - a * (x - 1) + fDivRightSlope f a x * (y - x) ≤ f y - a * (y - 1) := by
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_subgrad hf a
  have hx_int : x ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hx
  rw [fDivRightSlope_def]; change g x + derivWithin g (Set.Ioi x) x * (y - x) ≤ g y
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hle : (g x - g y) / (x - y) ≤ derivWithin g (Set.Ioi x) x := by
      simpa [slope_def_field] using (hg_cvx.slope_le_leftDeriv_of_mem_interior hy hx_int hlt).trans
        (hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior hx_int)
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul; linarith
  · simp
  · have hsl := hg_cvx.rightDeriv_le_slope_of_mem_interior hx_int hy hgt
    rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul; linarith

/-- **Countable rational supporting-envelope representation**: for `f` convex on `(0, ∞)` with
`f 1 = 0`, any subgradient `a` at `1`, and every `t ≥ 0`, `fDivShifted f a t` is the supremum over
positive rationals `q > 0` of the nonnegative truncated supporting affine functions
`ENNReal.ofReal (max 0 (f q - a * (q - 1) + fDivRightSlope f a q * (t - q)))`. -/
theorem fDivShifted_eq_iSup_affine {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    fDivShifted f a t = ⨆ q : {q : ℚ // (0 : ℝ) < q},
      ENNReal.ofReal (max 0 (f q - a * ((q : ℝ) - 1) + fDivRightSlope f a q * (t - q))) := by
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_subgrad hf a
  have hg_anti : AntitoneOn g (Set.Ioc 0 1) := antitoneOn_sub_subgrad_Ioc hf hf1 ha
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · apply le_antisymm
    · rw [fDivShifted_of_nonpos f a le_rfl]; refine iSup_le fun s ↦ ?_
      obtain ⟨q, hq0, hqs⟩ := exists_rat_btwn s.property.1
      have hgs_le : g s ≤ g q :=
        hg_anti ⟨hq0, (hqs.trans s.property.2).le⟩ ⟨s.property.1, s.property.2.le⟩ hqs.le
      have hsl := hg_cvx.rightDeriv_le_slope_of_mem_interior (by simpa using hq0) s.property.1 hqs
      rw [slope_def_field] at hsl
      have hslope_np : fDivRightSlope f a q ≤ 0 :=
        hsl.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgs_le) (sub_nonneg.mpr hqs.le))
      have hprod := mul_nonneg_of_nonpos_of_nonpos hslope_np (by linarith : 0 - (q : ℝ) ≤ 0)
      exact le_iSup_of_le ⟨q, hq0⟩
        (ENNReal.ofReal_le_ofReal ((by linarith : g s ≤ _).trans (le_max_right 0 _)))
    · refine iSup_le fun q ↦ ?_
      have hc : Continuous
          (fun s : ℝ ↦ ENNReal.ofReal (max 0 (g q + fDivRightSlope f a q * (s - q)))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      refine le_of_tendsto_of_tendsto ((hc.continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds) (tendsto_fDivShifted_nhdsGT_zero hf hf1 ha)
        (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      rw [fDivShifted_of_pos f a hs]
      exact ENNReal.ofReal_le_ofReal
        (max_le (sub_nonneg.mpr (ha s hs)) (sub_subgrad_support hf a q.property hs))
  · apply le_antisymm
    · rw [fDivShifted_of_pos f a ht_pos]
      have hg_cont : ContinuousOn g (Set.Ioi 0) := by simpa using hg_cvx.continuousOn_interior
      let M : ℝ := max |slope g (t / 2) t| |slope g (t + 1) (t + 2)| + 1
      have hslope_bd : ∀ᶠ s in 𝓝[>] t, |fDivRightSlope f a s| ≤ M := by
        filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t zero_lt_one)] with s ⟨hts, hst1⟩
        have ht_int : t ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using ht_pos
        have hs_int : s ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using ht_pos.trans hts
        have ht1_int : t + 1 ∈ interior (Set.Ioi (0 : ℝ)) := by simp; linarith
        have hlow : slope g (t / 2) t ≤ fDivRightSlope f a s :=
          (hg_cvx.slope_le_leftDeriv_of_mem_interior (half_pos ht_pos) ht_int
            (half_lt_self ht_pos)).trans ((hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior ht_int)
              |>.trans (hg_cvx.monotoneOn_rightDeriv ht_int hs_int hts.le))
        have hhigh : fDivRightSlope f a s ≤ slope g (t + 1) (t + 2) :=
          (hg_cvx.monotoneOn_rightDeriv hs_int ht1_int hst1.le).trans
            (hg_cvx.rightDeriv_le_slope_of_mem_interior ht1_int (by simp; linarith) (by linarith))
        rw [abs_le]; refine ⟨?_, ?_⟩
        · have h1 := neg_abs_le (slope g (t / 2) t)
          have h2 : |slope g (t / 2) t| ≤ M :=
            (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one); linarith
        · have h1 := le_abs_self (slope g (t + 1) (t + 2))
          have h2 : |slope g (t + 1) (t + 2)| ≤ M :=
            (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one); linarith
      have hrem0 : Tendsto (fun s : ℝ ↦ fDivRightSlope f a s * (t - s)) (𝓝[>] t) (𝓝 0) := by
        have hdom : Tendsto (fun s : ℝ ↦ M * |t - s|) (𝓝[>] t) (𝓝 0) := by
          have hc : Continuous (fun s : ℝ ↦ M * |t - s|) := by fun_prop
          simpa using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' (hslope_bd.mono fun s hs ↦ ?_) hdom
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      have htot : Tendsto (fun s : ℝ ↦ max 0 (g s + fDivRightSlope f a s * (t - s)))
          (𝓝[>] t) (𝓝 (g t)) := by
        have hg_t : Tendsto g (𝓝[>] t) (𝓝 (g t)) :=
          (hg_cont.continuousAt (Ioi_mem_nhds ht_pos)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [max_eq_right (show 0 ≤ g t from sub_nonneg.mpr (ha t ht_pos))] using
          (tendsto_const_nhds (x := (0 : ℝ))).max (hg_t.add hrem0)
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp
        (Metric.tendsto_nhds.mp htot ε (NNReal.coe_pos.mpr hε))
      obtain ⟨q, htq, hq_ub⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ_pos)
      have hq_dist : dist (q : ℝ) t < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htq)]; linarith
      have hclose : g t ≤ max 0 (g q + fDivRightSlope f a q * (t - q)) + ε := by
        have h := (abs_lt.mp (by simpa [Real.dist_eq] using hδ hq_dist htq)).1; linarith
      calc ENNReal.ofReal (g t)
          ≤ ENNReal.ofReal (max 0 (g q + fDivRightSlope f a q * (t - q))) + ↑ε := by
            rw [← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_add (le_max_left 0 _) (NNReal.coe_nonneg ε)]
            exact ENNReal.ofReal_le_ofReal hclose
        _ ≤ _ + ↑ε := add_le_add_left (le_iSup (fun r : {q : ℚ // (0 : ℝ) < q} ↦
            ENNReal.ofReal (max 0 (g r + fDivRightSlope f a r * (t - r))))
            ⟨q, ht_pos.trans htq⟩) ↑ε
    · refine iSup_le fun q ↦ ?_
      rw [fDivShifted_of_pos f a ht_pos]
      exact ENNReal.ofReal_le_ofReal
        (max_le (sub_nonneg.mpr (ha t ht_pos)) (sub_subgrad_support hf a q.property ht_pos))

end Generator

/-! ### Definition of $f$-divergence and subgradient invariance -/

section Definition

variable {α : Type*} [MeasurableSpace α]

/-- Csiszár / Ali–Silvey $f$-divergence `D_f(μ ‖ ν)` valued in `ℝ≥0∞`: equal to
`∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν` when `μ ≪ ν`, and `⊤` (`∞`) otherwise. -/
noncomputable def fDiv (f : ℝ → ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (μ ≪ ν) (Classical.propDecidable _)
    (∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν) ⊤

/-- Definitional formula for `fDiv`. -/
theorem fDiv_def (f : ℝ → ℝ) (μ ν : Measure α) :
    fDiv f μ ν = @ite ℝ≥0∞ (μ ≪ ν) (Classical.propDecidable _)
      (∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν) ⊤ := by rfl

/-- When `μ ≪ ν`, `fDiv f μ ν` is the Lebesgue integral of `fDivIntegrand f (μ.rnDeriv ν x).toReal`
against `ν`. -/
theorem fDiv_of_ac (f : ℝ → ℝ) {μ ν : Measure α} (h : μ ≪ ν) :
    fDiv f μ ν = ∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν := by
  rw [fDiv_def, ite_eq_left h]

/-- When `μ` is not absolutely continuous with respect to `ν`, `fDiv f μ ν = ⊤`. -/
@[simp, grind =]
theorem fDiv_of_not_ac (f : ℝ → ℝ) {μ ν : Measure α} (h : ¬ μ ≪ ν) :
    fDiv f μ ν = ⊤ := by rw [fDiv_def, ite_eq_right h]

/-- Self-divergence vanishes for any `σ`-finite measure when `f 1 = 0`. -/
@[simp, grind =]
theorem fDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (μ : Measure α) [SigmaFinite μ] :
    fDiv f μ μ = 0 := by
  rw [fDiv_of_ac f Measure.AbsolutelyContinuous.rfl]
  refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
  filter_upwards [μ.rnDeriv_self] with x hx using by simp [hx, fDivIntegrand_one hf1]

private lemma fDivShifted_add_subgrad_diff {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a b : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t)
    (hb : ∀ t > 0, b * (t - 1) ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    fDivShifted f a t + ENNReal.ofReal (max (a - b) 0) * ENNReal.ofReal t +
        ENNReal.ofReal (max (b - a) 0) =
      fDivShifted f b t + ENNReal.ofReal (max (b - a) 0) * ENNReal.ofReal t +
        ENNReal.ofReal (max (a - b) 0) := by
  set cp := max (a - b) 0; set cm := max (b - a) 0
  have hcp : 0 ≤ cp := le_max_right _ _; have hcm : 0 ≤ cm := le_max_right _ _
  have hdiff : cp - cm = a - b := by
    dsimp [cp, cm]; rcases le_total (a - b) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
  have hpos_eq (s : ℝ) (hs : 0 < s) :
      fDivShifted f a s + ENNReal.ofReal cp * ENNReal.ofReal s + ENNReal.ofReal cm =
        fDivShifted f b s + ENNReal.ofReal cm * ENNReal.ofReal s + ENNReal.ofReal cp := by
    rw [fDivShifted_of_pos f a hs, fDivShifted_of_pos f b hs,
      ← ENNReal.ofReal_mul hcp, ← ENNReal.ofReal_mul hcm,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (ha s hs)) (mul_nonneg hcp hs.le),
      ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr (ha s hs)) (mul_nonneg hcp hs.le)) hcm,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (hb s hs)) (mul_nonneg hcm hs.le),
      ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr (hb s hs)) (mul_nonneg hcm hs.le)) hcp]
    congr 1; linear_combination (s - 1) * hdiff
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have htend (d : ℝ) (hd : ∀ u > 0, d * (u - 1) ≤ f u) (c₁ c₂ : ℝ) :
        Tendsto (fun s : ℝ ↦
          fDivShifted f d s + ENNReal.ofReal c₁ * ENNReal.ofReal s + ENNReal.ofReal c₂)
          (𝓝[>] 0) (𝓝 (fDivShifted f d 0 + ENNReal.ofReal c₁ * ENNReal.ofReal 0 +
            ENNReal.ofReal c₂)) :=
      Tendsto.add (Tendsto.add (tendsto_fDivShifted_nhdsGT_zero hf hf1 hd)
        ((((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
          ENNReal.continuous_ofReal).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))
        tendsto_const_nhds
    have hev : (fun s : ℝ ↦
          fDivShifted f a s + ENNReal.ofReal cp * ENNReal.ofReal s + ENNReal.ofReal cm) =ᶠ[𝓝[>] 0]
        fun s : ℝ ↦
          fDivShifted f b s + ENNReal.ofReal cm * ENNReal.ofReal s + ENNReal.ofReal cp := by
      filter_upwards [self_mem_nhdsWithin] with s hs using hpos_eq s hs
    exact tendsto_nhds_unique ((htend a ha cp cm).congr' hev) (htend b hb cm cp)
  · exact hpos_eq t ht_pos

/-- **Subgradient invariance of the shifted integral**: for probability measures `μ ≪ ν`, convex
`f` on `(0, ∞)` with `f 1 = 0`, and any subgradient `a` at `1`, integrating `fDivShifted f a`
against `ν` equals integrating the canonical `fDivIntegrand f`. -/
theorem lintegral_fDivShifted_eq_of_ac {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    ∫⁻ x, fDivShifted f a (μ.rnDeriv ν x).toReal ∂ν =
      ∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν := by
  set b := fDivSubgrad f
  have hb : ∀ t > 0, b * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  set cp := max (a - b) 0; set cm := max (b - a) 0
  have hrn_meas : Measurable (fun x ↦ (μ.rnDeriv ν x).toReal) :=
    (μ.measurable_rnDeriv ν).ennreal_toReal
  have hrn_int : ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ν x).toReal) ∂ν = 1 := by
    have hae : (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal)) =ᵐ[ν] μ.rnDeriv ν := by
      filter_upwards [μ.rnDeriv_ne_top ν] with x hx using ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hμν, measure_univ]
  have hpt : ∀ x,
      fDivShifted f a (μ.rnDeriv ν x).toReal +
          ENNReal.ofReal cp * ENNReal.ofReal ((μ.rnDeriv ν x).toReal) + ENNReal.ofReal cm =
        fDivIntegrand f (μ.rnDeriv ν x).toReal +
          ENNReal.ofReal cm * ENNReal.ofReal ((μ.rnDeriv ν x).toReal) + ENNReal.ofReal cp :=
    fun x ↦ fDivShifted_add_subgrad_diff hf hf1 ha hb ENNReal.toReal_nonneg
  have hint := lintegral_congr hpt (μ := ν)
  have hm_rn : Measurable (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ν x).toReal)) :=
    ENNReal.measurable_ofReal.comp hrn_meas
  have hma : Measurable (fun x ↦ fDivShifted f a (μ.rnDeriv ν x).toReal) :=
    (measurable_fDivShifted hf a).comp hrn_meas
  have hmb : Measurable (fun x ↦ fDivIntegrand f (μ.rnDeriv ν x).toReal) :=
    (measurable_fDivIntegrand hf).comp hrn_meas
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hma, lintegral_const_mul _ hm_rn,
    lintegral_add_right _ measurable_const, lintegral_add_left hmb, lintegral_const_mul _ hm_rn,
    hrn_int, mul_one, mul_one, lintegral_const, lintegral_const, measure_univ,
    mul_one, mul_one, add_assoc, add_assoc, add_comm (ENNReal.ofReal cm) (ENNReal.ofReal cp)]
    at hint
  exact (ENNReal.add_left_inj
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)).mp hint

/-- For probability measures `μ ≪ ν`, convex `f` on `(0, ∞)` with `f 1 = 0`, and any subgradient `a`
at `1`, `fDiv f μ ν` equals `∫⁻ x, fDivShifted f a (μ.rnDeriv ν x).toReal ∂ν`. -/
theorem fDiv_eq_lintegral_of_subgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv f μ ν = ∫⁻ x, fDivShifted f a (μ.rnDeriv ν x).toReal ∂ν := by
  rw [fDiv_of_ac f hμν, lintegral_fDivShifted_eq_of_ac hf hf1 ha hμν]

/-- **Direct unshifted formula for nonnegative right-continuous generators**: when `f` is convex on
`(0, ∞)` with `f 1 = 0`, `0 ≤ f t` for all `t > 0`, and `f t → f 0` as `t ↓ 0`, `fDiv f μ ν` for
probability measures `μ ≪ ν` equals `∫⁻ x, ENNReal.ofReal (f (μ.rnDeriv ν x).toReal) ∂ν`. -/
theorem fDiv_eq_lintegral_of_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv f μ ν = ∫⁻ x, ENNReal.ofReal (f (μ.rnDeriv ν x).toReal) ∂ν := by
  have ha0 : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ f t := fun t ht ↦ by simpa using hnonneg t ht
  rw [fDiv_eq_lintegral_of_subgrad hf hf1 ha0 hμν]
  have h0_eq : fDivShifted f 0 0 = ENNReal.ofReal (f 0) := by
    have hev : fDivShifted f 0 =ᶠ[𝓝[>] 0] fun t ↦ ENNReal.ofReal (f t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [fDivShifted_of_pos f 0 ht, zero_mul, sub_zero]
    exact tendsto_nhds_unique ((tendsto_fDivShifted_nhdsGT_zero hf hf1 ha0).congr' hev)
      ((ENNReal.continuous_ofReal.tendsto (f 0)).comp hcont0)
  refine lintegral_congr fun x ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)) with hx0 | hx_pos
  · rw [← hx0, h0_eq]
  · rw [fDivShifted_of_pos f 0 hx_pos, zero_mul, sub_zero]

end Definition

/-! ### Dependence on likelihood-ratio law and data-processing inequalities -/

section DataProcessing

/-- **Dependence only on the law of the likelihood ratio**: if `P ≪ Q` and `P' ≪ Q'`, `G : β → α`
is measurable with `Q'.map G = Q`, and `P'.rnDeriv Q' =ᵐ[Q'] (P.rnDeriv Q) ∘ G`, then
`fDiv f P' Q' = fDiv f P Q` for any generator `f` convex on `(0, ∞)`. -/
theorem fDiv_eq_of_rnDeriv_comp_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {P Q : Measure α} {P' Q' : Measure β} (hPQ : P ≪ Q) (hP'Q' : P' ≪ Q')
    {G : β → α} (hG : Measurable G) (hQ : Q'.map G = Q)
    (hrn : P'.rnDeriv Q' =ᵐ[Q'] (P.rnDeriv Q) ∘ G) :
    fDiv f P' Q' = fDiv f P Q := by
  rw [fDiv_of_ac f hP'Q', fDiv_of_ac f hPQ]
  have hcongr : (fun y ↦ fDivIntegrand f (P'.rnDeriv Q' y).toReal) =ᵐ[Q']
      fun y ↦ fDivIntegrand f (P.rnDeriv Q (G y)).toReal := by
    filter_upwards [hrn] with y hy using by simp [Function.comp_apply, hy]
  have hmeas : Measurable (fun x ↦ fDivIntegrand f (P.rnDeriv Q x).toReal) :=
    (measurable_fDivIntegrand hf).comp ((P.measurable_rnDeriv Q).ennreal_toReal)
  rw [lintegral_congr_ae hcongr, ← lintegral_map hmeas hG, hQ]

private lemma lintegral_finset_sup_affine_condExp_le {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {ν : @Measure α m₀} [IsFiniteMeasure ν]
    {R : α → ℝ} (hR : Integrable R ν) {ι : Type*} :
    ∀ (S : Finset ι) (b c : ι → ℝ),
      ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (b i * (ν[R | m] x) + c i))) ∂ν ≤
        ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (b i * R x + c i))) ∂ν := by
  intro S b c; classical
  have hreal_props : ∀ T : Finset ι,
      ∃ φ : ℝ → ℝ,
        (∀ t, ENNReal.ofReal (φ t) = T.sup fun i ↦ ENNReal.ofReal (max 0 (b i * t + c i))) ∧
        (∀ t, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ Continuous φ ∧ Integrable (φ ∘ R) ν := by
    intro T; induction T using Finset.induction with
    | empty =>
        exact ⟨fun _ ↦ 0, by simp, fun _ ↦ le_rfl, convexOn_const 0 convex_univ,
          continuous_const, integrable_const 0⟩
    | @insert j U hjU ih =>
        obtain ⟨ψ, hψ_eq, hψ_nn, hψ_cvx, hψ_cont, hψ_int⟩ := ih
        let g : ℝ → ℝ := fun t ↦ max 0 (b j * t + c j)
        have hg_cvx : ConvexOn ℝ Set.univ g :=
          (convexOn_const 0 convex_univ).sup ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ by
            simp only [smul_eq_mul]; exact le_of_eq (by linear_combination -c j * huv)⟩
        have hg_cont : Continuous g := by fun_prop
        have hg_int : Integrable (g ∘ R) ν := by
          refine ((hR.abs.const_mul |b j|).add (integrable_const |c j|)).mono'
            (hg_cont.comp_aestronglyMeasurable hR.aestronglyMeasurable) ?_
          filter_upwards with x
          rw [Function.comp_apply, Real.norm_of_nonneg (le_max_left 0 _)]
          change max 0 (b j * R x + c j) ≤ |b j| * |R x| + |c j|
          refine max_le (by positivity) ?_
          have h1 := le_abs_self (b j * R x); rw [abs_mul] at h1
          have h2 := le_abs_self (c j); linarith
        refine ⟨fun t ↦ max (g t) (ψ t), fun t ↦ by rw [Finset.sup_insert, ENNReal.ofReal_max,
            hψ_eq t],
          fun t ↦ le_max_of_le_right (hψ_nn t), hg_cvx.sup hψ_cvx, hg_cont.max hψ_cont, ?_⟩
        refine (hg_int.add hψ_int).mono'
          ((hg_cont.max hψ_cont).comp_aestronglyMeasurable hR.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [Function.comp_apply, Real.norm_of_nonneg (le_max_of_le_right (hψ_nn (R x)))]
        exact max_le (le_add_of_nonneg_right (hψ_nn (R x)))
          (le_add_of_nonneg_left (le_max_left 0 _))
  obtain ⟨φ, hφ_eq, hφ_nn, hφ_cvx, hφ_cont, hφ_int⟩ := hreal_props S
  have : SigmaFinite (ν.trim hm) := by infer_instance
  have hjensen := ConvexOn.map_condExp_le_univ hm hφ_cvx hφ_cont.lowerSemicontinuous hR hφ_int
  have hce_φ : Integrable (ν[φ ∘ R | m]) ν := integrable_condExp
  have hce_R : Integrable (ν[R | m]) ν := integrable_condExp
  have hφ_cond_int : Integrable (fun x ↦ φ (ν[R | m] x)) ν := by
    refine hce_φ.mono (hφ_cont.comp_aestronglyMeasurable hce_R.aestronglyMeasurable) ?_
    filter_upwards [hjensen] with x hx
    rw [Real.norm_of_nonneg (hφ_nn _), Real.norm_eq_abs]; exact hx.trans (le_abs_self _)
  have hint_le : ∫ x, φ (ν[R | m] x) ∂ν ≤ ∫ x, (φ ∘ R) x ∂ν :=
    (integral_mono_ae hφ_cond_int hce_φ hjensen).trans_eq (integral_condExp hm)
  have hconv {Y : α → ℝ} (hY : Integrable (fun x ↦ φ (Y x)) ν) :
      ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (b i * Y x + c i))) ∂ν =
        ENNReal.ofReal (∫ x, φ (Y x) ∂ν) := by
    simp_rw [← hφ_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hY (ae_of_all _ fun _ ↦ hφ_nn _)).symm
  rw [hconv hφ_cond_int, hconv hφ_int]; exact ENNReal.ofReal_le_ofReal hint_le

private lemma aemeasurable_finset_sup_ennreal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ S, AEMeasurable (g i) μ) :
    AEMeasurable (fun x ↦ S.sup fun i ↦ g i x) μ := by
  classical
  induction S using Finset.induction with
  | empty => simp [aemeasurable_const]
  | @insert j U hjU ih =>
      rw [show (fun x ↦ (insert j U).sup fun i ↦ g i x) =
        fun x ↦ max (g j x) (U.sup fun i ↦ g i x) from funext fun _ ↦ Finset.sup_insert]
      exact (hg j (Finset.mem_insert_self j U)).max
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma lintegral_fDivIntegrand_condExp_le {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {ν : @Measure α m₀} [IsFiniteMeasure ν] {R : α → ℝ} (hR : Integrable R ν)
    (hR_nn : ∀ᵐ x ∂ν, 0 ≤ R x) :
    ∫⁻ x, fDivIntegrand f (ν[R | m] x) ∂ν ≤ ∫⁻ x, fDivIntegrand f (R x) ∂ν := by
  let Qpos := {q : ℚ // (0 : ℝ) < q}
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  let b : Qpos → ℝ := fun q ↦ fDivRightSlope f a q
  let c : Qpos → ℝ := fun q ↦ f q - a * ((q : ℝ) - 1) - fDivRightSlope f a q * q
  have haff_eq : ∀ (q : Qpos) (t : ℝ),
      f q - a * ((q : ℝ) - 1) + fDivRightSlope f a q * (t - q) = b q * t + c q :=
    fun q t ↦ by dsimp [b, c]; ring
  have hiSup_eq {Y : α → ℝ} (hY : ∀ᵐ x ∂ν, 0 ≤ Y x) :
      (fun x ↦ fDivIntegrand f (Y x)) =ᵐ[ν]
        fun x ↦ ⨆ S : Finset Qpos, S.sup fun q ↦ ENNReal.ofReal (max 0 (b q * Y x + c q)) := by
    filter_upwards [hY] with x hx
    rw [fDivIntegrand_def, fDivShifted_eq_iSup_affine hf hf1 ha hx]
    simp_rw [haff_eq]; rw [iSup_eq_iSup_finset]
    exact iSup_congr fun S ↦ (Finset.sup_eq_iSup S _).symm
  rw [lintegral_congr_ae (hiSup_eq (condExp_nonneg hR_nn)), lintegral_congr_ae (hiSup_eq hR_nn)]
  have hdir : Directed (· ≤ ·)
      (fun S : Finset Qpos ↦ fun x ↦ S.sup fun q ↦
        ENNReal.ofReal (max 0 (b q * (ν[R | m] x) + c q))) := by
    classical
    exact fun S₁ S₂ ↦ ⟨S₁ ∪ S₂, fun _ ↦ Finset.sup_mono Finset.subset_union_left,
      fun _ ↦ Finset.sup_mono Finset.subset_union_right⟩
  have hmeas : ∀ S : Finset Qpos, AEMeasurable
      (fun x ↦ S.sup fun q ↦ ENNReal.ofReal (max 0 (b q * (ν[R | m] x) + c q))) ν := fun S ↦
    aemeasurable_finset_sup_ennreal S fun q _ ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_const.max (((integrable_condExp (μ := ν) (m := m) (f := R)).aemeasurable
        |>.const_mul (b q)).add_const (c q)))
  rw [lintegral_iSup_directed hmeas hdir]
  refine iSup_le fun S ↦ (lintegral_finset_sup_affine_condExp_le hm hR S b c).trans ?_
  exact lintegral_mono fun x ↦ le_iSup
    (fun T : Finset Qpos ↦ T.sup fun q ↦ ENNReal.ofReal (max 0 (b q * R x + c q))) S

private lemma fDiv_trim_eq_lintegral_condExp {α : Type*} {m m₀ : MeasurableSpace α}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hm : m ≤ m₀)
    {μ ν : @Measure α m₀} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    @fDiv α m f (μ.trim hm) (ν.trim hm) =
      ∫⁻ x, fDivIntegrand f (ν[fun x ↦ (μ.rnDeriv ν x).toReal | m] x) ∂ν := by
  rw [@fDiv_of_ac α m f _ _ (hμν.trim hm)]
  have : SigmaFinite (ν.trim hm) := by infer_instance
  have hcongr : (fun x ↦ fDivIntegrand f ((μ.trim hm).rnDeriv (ν.trim hm) x).toReal) =ᵐ[ν.trim hm]
      fun x ↦ fDivIntegrand f (ν[fun x ↦ (μ.rnDeriv ν x).toReal | m] x) := by
    filter_upwards [toReal_rnDeriv_trim hm hμν] with x hx using by rw [hx]
  have hmeas : Measurable[m]
      (fun x ↦ fDivIntegrand f (ν[fun x ↦ (μ.rnDeriv ν x).toReal | m] x)) :=
    (measurable_fDivIntegrand hf).comp stronglyMeasurable_condExp.measurable
  rw [lintegral_congr_ae hcongr, lintegral_trim hm hmeas]

/-- **Data-processing inequality for sub-`σ`-algebras**: for `f` convex on `(0, ∞)` with `f 1 = 0`,
probability measures `μ, ν` on `(α, m₀)`, and `hm : m ≤ m₀`,
`fDiv f (μ.trim hm) (ν.trim hm) ≤ fDiv f μ ν`. -/
theorem fDiv_trim_le {α : Type*} {m m₀ : MeasurableSpace α}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : @Measure α m₀) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : m ≤ m₀) :
    @fDiv α m f (μ.trim hm) (ν.trim hm) ≤ fDiv f μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [fDiv_of_not_ac f hμν]; exact le_top
  rw [fDiv_trim_eq_lintegral_condExp hf hm hμν, fDiv_of_ac f hμν]
  exact lintegral_fDivIntegrand_condExp_le hm hf hf1 Measure.integrable_toReal_rnDeriv
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)

/-- **Data-processing inequality for measurable maps**: for `f` convex on `(0, ∞)` with `f 1 = 0`,
probability measures `μ, ν`, and measurable `g : α → β`,
`fDiv f (μ.map g) (ν.map g) ≤ fDiv f μ ν`. -/
theorem fDiv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → β} (hg : Measurable g) :
    fDiv f (μ.map g) (ν.map g) ≤ fDiv f μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [fDiv_of_not_ac f hμν]; exact le_top
  have hmeas_map : Measurable (fun y ↦ fDivIntegrand f ((μ.map g).rnDeriv (ν.map g) y).toReal) :=
    (measurable_fDivIntegrand hf).comp (((μ.map g).measurable_rnDeriv (ν.map g)).ennreal_toReal)
  rw [fDiv_of_ac f (hμν.map hg), fDiv_of_ac f hμν, lintegral_map hmeas_map hg]
  have hcongr : (fun x ↦ fDivIntegrand f ((μ.map g).rnDeriv (ν.map g) (g x)).toReal) =ᵐ[ν]
      fun x ↦ fDivIntegrand f
        (ν[fun x ↦ (μ.rnDeriv ν x).toReal | MeasurableSpace.comap g ‹MeasurableSpace β›] x) := by
    filter_upwards [toReal_rnDeriv_map hμν hg] with x hx using by rw [hx]
  rw [lintegral_congr_ae hcongr]
  exact lintegral_fDivIntegrand_condExp_le hg.comap_le hf hf1 Measure.integrable_toReal_rnDeriv
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)

/-- **Markov-kernel isometric dilation**: for `f` convex on `(0, ∞)`, probability measures `μ, ν`,
and Markov kernel `κ`, `fDiv f (μ ⊗ₘ κ) (ν ⊗ₘ κ) = fDiv f μ ν`. -/
theorem fDiv_compProd_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    fDiv f (μ ⊗ₘ κ) (ν ⊗ₘ κ) = fDiv f μ ν := by
  by_cases hμν : μ ≪ ν
  · exact fDiv_eq_of_rnDeriv_comp_ae hf hμν
      (Measure.absolutelyContinuous_compProd_left_iff.mpr hμν) measurable_fst
      (Measure.fst_compProd ν κ) (rnDeriv_measure_compProd_left μ ν κ)
  · rw [fDiv_of_not_ac f (mt Measure.absolutelyContinuous_compProd_left_iff.mp hμν),
      fDiv_of_not_ac f hμν]

/-- **Data-processing inequality for Markov kernels**: for `f` convex on `(0, ∞)` with `f 1 = 0`,
probability measures `μ, ν`, and Markov kernel `κ`,
`fDiv f (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ fDiv f μ ν`. -/
theorem fDiv_comp_right_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    fDiv f (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ fDiv f μ ν := by
  rw [← Measure.snd_compProd μ κ, ← Measure.snd_compProd ν κ, Measure.snd, Measure.snd]
  exact (fDiv_map_le hf hf1 (μ ⊗ₘ κ) (ν ⊗ₘ κ) measurable_snd).trans_eq
    (fDiv_compProd_left hf μ ν κ)

/-- **Blackwell mutual-kernel invariance**: if Markov kernels `κ₁` and `κ₂` map `(μ, ν)` to
`(μ', ν')` and `(μ', ν')` back to `(μ, ν)`, then `fDiv f μ' ν' = fDiv f μ ν`. -/
theorem fDiv_eq_of_mutual_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {μ' ν' : Measure β} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    {κ₁ : Kernel α β} [IsMarkovKernel κ₁] {κ₂ : Kernel β α} [IsMarkovKernel κ₂]
    (hμ₁ : κ₁ ∘ₘ μ = μ') (hν₁ : κ₁ ∘ₘ ν = ν')
    (hμ₂ : κ₂ ∘ₘ μ' = μ) (hν₂ : κ₂ ∘ₘ ν' = ν) :
    fDiv f μ' ν' = fDiv f μ ν :=
  le_antisymm (hμ₁ ▸ hν₁ ▸ fDiv_comp_right_le hf hf1 μ ν κ₁)
    (hμ₂ ▸ hν₂ ▸ fDiv_comp_right_le hf hf1 μ' ν' κ₂)

end DataProcessing

/-! ### Upward filtration convergence -/

section Filtration

private lemma isProbabilityMeasure_trim {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @Measure α m₀) [IsProbabilityMeasure μ] :
    @IsProbabilityMeasure α m (μ.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ m), measure_univ]⟩

private lemma fDiv_trim_eq_of_eq {α : Type*} {m m₀ : MeasurableSpace α}
    (f : ℝ → ℝ) (hm : m ≤ m₀) (heq : m = m₀) (μ ν : @Measure α m₀) :
    @fDiv α m f (μ.trim hm) (ν.trim hm) = fDiv f μ ν := by
  subst heq; simp [trim_eq_self]

/-- **Monotonicity along a filtration**: for `f` convex on `(0, ∞)` with `f 1 = 0`, probability
measures `μ, ν` on `(α, m₀)`, and a filtration `ℱ : Filtration ℕ m₀`,
`n ↦ fDiv f (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))` is monotone. -/
theorem monotone_fDiv_trim {α : Type*} {m₀ : MeasurableSpace α}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : @Measure α m₀) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ m₀) :
    Monotone (fun n ↦ @fDiv α (ℱ n) f (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))) := by
  intro i j hij; dsimp only
  rw [← trim_trim (μ := μ) (hm₁₂ := ℱ.mono hij) (hm₂ := ℱ.le j),
    ← trim_trim (μ := ν) (hm₁₂ := ℱ.mono hij) (hm₂ := ℱ.le j)]
  exact @fDiv_trim_le α (ℱ i) (ℱ j) f hf hf1 (μ.trim (ℱ.le j)) (ν.trim (ℱ.le j))
    (isProbabilityMeasure_trim (ℱ.le j) μ) (isProbabilityMeasure_trim (ℱ.le j) ν) (ℱ.mono hij)

/-- **Upward filtration convergence**: for `f` convex on `(0, ∞)` with `f 1 = 0`, probability
measures `μ ≪ ν` on `(α, m₀)`, and a filtration `ℱ : Filtration ℕ m₀`, the trimmed $f$-divergences
converge as `n → ∞` to `fDiv f (μ.trim (iSup_le ℱ.le)) (ν.trim (iSup_le ℱ.le))`. -/
theorem tendsto_fDiv_trim_iSup {α : Type*} {m₀ : MeasurableSpace α}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {μ ν : @Measure α m₀} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) (ℱ : Filtration ℕ m₀) :
    Tendsto (fun n ↦ @fDiv α (ℱ n) f (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))) atTop
      (𝓝 (@fDiv α (⨆ n, ℱ n) f (μ.trim (iSup_le ℱ.le)) (ν.trim (iSup_le ℱ.le)))) := by
  let m_inf : MeasurableSpace α := ⨆ n, ℱ n
  have hm_inf : m_inf ≤ m₀ := iSup_le ℱ.le
  set u : ℕ → ℝ≥0∞ := fun n ↦ @fDiv α (ℱ n) f (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))
  set u_inf : ℝ≥0∞ := @fDiv α m_inf f (μ.trim hm_inf) (ν.trim hm_inf)
  have hu_tendsto : Tendsto u atTop (𝓝 (⨆ n, u n)) :=
    tendsto_atTop_iSup (monotone_fDiv_trim hf hf1 μ ν ℱ)
  suffices h_eq : (⨆ n, u n) = u_inf by rwa [h_eq] at hu_tendsto
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    have hle : ℱ n ≤ m_inf := le_iSup ℱ n; dsimp only [u, u_inf]
    rw [← trim_trim (μ := μ) (hm₁₂ := hle) (hm₂ := hm_inf),
      ← trim_trim (μ := ν) (hm₁₂ := hle) (hm₂ := hm_inf)]
    exact @fDiv_trim_le α (ℱ n) m_inf f hf hf1 (μ.trim hm_inf) (ν.trim hm_inf)
      (isProbabilityMeasure_trim hm_inf μ) (isProbabilityMeasure_trim hm_inf ν) hle
  · set R : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
    have hR_nn : ∀ x, 0 ≤ R x := fun _ ↦ ENNReal.toReal_nonneg
    have hRn_nn : ∀ᵐ x ∂ν, ∀ n, 0 ≤ ν[R | ℱ n] x :=
      ae_all_iff.mpr fun n ↦ condExp_nonneg (ae_of_all _ hR_nn)
    have hcont_Ici := continuousOn_fDivShifted hf hf1 fun t ht ↦ fDivSubgrad_spec hf hf1 ht
    have hliminf_pt : (fun x ↦ fDivIntegrand f (ν[R | m_inf] x)) ≤ᵐ[ν]
        fun x ↦ liminf (fun n ↦ fDivIntegrand f (ν[R | ℱ n] x)) atTop := by
      filter_upwards [tendsto_ae_condExp R, hRn_nn, condExp_nonneg (ae_of_all _ hR_nn)]
        with x hx_lim hx_n hx_inf
      exact ((hcont_Ici _ hx_inf).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
          (Eventually.of_forall hx_n))).liminf_eq.symm.le
    have hmeas_seq : ∀ n, AEMeasurable (fun x ↦ fDivIntegrand f (ν[R | ℱ n] x)) ν := fun n ↦
      (measurable_fDivIntegrand hf).comp_aemeasurable
        (stronglyMeasurable_condExp.mono (ℱ.le n)).aemeasurable
    have hu_eq : ∀ n, u n = ∫⁻ x, fDivIntegrand f (ν[R | ℱ n] x) ∂ν :=
      fun n ↦ fDiv_trim_eq_lintegral_condExp hf (ℱ.le n) hμν
    dsimp only [u_inf]; rw [fDiv_trim_eq_lintegral_condExp hf hm_inf hμν]
    exact (lintegral_mono_ae hliminf_pt).trans
      ((lintegral_liminf_le' hmeas_seq).trans_eq (by simp_rw [← hu_eq]; exact hu_tendsto.liminf_eq))

/-- **Upward filtration recovery of the full $f$-divergence**: when `⨆ n, ℱ n = m₀` and `μ ≪ ν`,
`fDiv f (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))` converges to `fDiv f μ ν`. -/
theorem tendsto_fDiv_trim_of_iSup_eq {α : Type*} {m₀ : MeasurableSpace α}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {μ ν : @Measure α m₀} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : μ ≪ ν) {ℱ : Filtration ℕ m₀} (hℱ : (⨆ n, ℱ n) = m₀) :
    Tendsto (fun n ↦ @fDiv α (ℱ n) f (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))) atTop
      (𝓝 (fDiv f μ ν)) := by
  simpa only [fDiv_trim_eq_of_eq f (iSup_le ℱ.le) hℱ μ ν] using tendsto_fDiv_trim_iSup hf hf1 hμν ℱ

end Filtration

/-! ### Bridges to standard divergences -/

section Bridges

variable {α : Type*} [MeasurableSpace α]

/-- **Total-variation bridge**: for probability measures `μ ≪ ν`, the $f$-divergence generated by
`t ↦ |t - 1| / 2` equals `ENNReal.ofReal (tvDist μ ν / 2)`. -/
theorem fDiv_abs_sub_one_div_two {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv (fun t : ℝ ↦ |t - 1| / 2) μ ν = ENNReal.ofReal (tvDist μ ν / 2) := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ |t - 1| / 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : |u * x + v * y - 1| ≤ u * |x - 1| + v * |y - 1| := by
      rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linarith]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
    linarith
  have hcont : Continuous (fun t : ℝ ↦ |t - 1| / 2) := by fun_prop
  have hint : Integrable (fun x ↦ |1 - (μ.rnDeriv ν x).toReal| / 2) ν :=
    ((integrable_const (1 : ℝ)).sub Measure.integrable_toReal_rnDeriv).abs.div_const 2
  rw [fDiv_eq_lintegral_of_nonneg hcvx (by simp) (fun _ _ ↦ by positivity)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hμν,
    tvDist_eq_integral_abs_rnDeriv_of_ac hμν, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
  exact lintegral_congr fun _ ↦ by rw [abs_sub_comm]

/-- **Kullback–Leibler bridge**: for any probability measures `μ` and `ν`, the $f$-divergence
generated by `t ↦ t * Real.log t` coincides unconditionally with `klDiv μ ν`. -/
theorem fDiv_mul_log (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fDiv (fun t : ℝ ↦ t * Real.log t) μ ν = klDiv μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [fDiv_of_not_ac _ hμν, klDiv_of_not_ac hμν]
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have ha1 : ∀ t > 0, (1 : ℝ) * (t - 1) ≤ t * Real.log t := fun t ht ↦ by
    have h := klFun_nonneg ht.le; rw [klFun_apply] at h; linarith
  rw [fDiv_eq_lintegral_of_subgrad hcvx (by simp) ha1 hμν, klDiv_eq_lintegral_klFun_of_ac hμν]
  have h0 : fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 0 = ENNReal.ofReal (klFun 0) := by
    have hev : fDivShifted (fun t : ℝ ↦ t * Real.log t) 1 =ᶠ[𝓝[>] 0]
        fun t ↦ ENNReal.ofReal (klFun t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [fDivShifted_of_pos _ 1 ht, klFun_apply]; exact congrArg ENNReal.ofReal (by ring)
    exact tendsto_nhds_unique ((tendsto_fDivShifted_nhdsGT_zero hcvx (by simp) ha1).congr' hev)
      (((ENNReal.continuous_ofReal.comp continuous_klFun).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds)
  refine lintegral_congr fun x ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ.rnDeriv ν x)) with hx0 | hx_pos
  · rw [← hx0, h0]
  · rw [fDivShifted_of_pos _ 1 hx_pos, klFun_apply]; congr 1; ring

/-- **Squared Hellinger bridge**: for probability measures `μ ≪ ν`, the $f$-divergence generated by
`t ↦ (√t - 1) ^ 2` equals `ENNReal.ofReal (hellingerSq μ ν)`. -/
theorem fDiv_sqrt_sub_one_sq {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    fDiv (fun t : ℝ ↦ (√t - 1) ^ 2) μ ν = ENNReal.ofReal (hellingerSq μ ν) := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (√t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hx0 : 0 ≤ x := le_of_lt hx; have hy0 : 0 ≤ y := le_of_lt hy
    have hconc := strictConcaveOn_sqrt.concaveOn.2 hx0 hy0 hu hv huv
    simp only [smul_eq_mul] at hconc ⊢
    have hexp {z : ℝ} (hz : 0 ≤ z) : (√z - 1) ^ 2 = z - 2 * √z + 1 := by
      rw [sub_sq, Real.sq_sqrt hz]; ring
    rw [hexp (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)), hexp hx0, hexp hy0]; linarith
  have hcont : Continuous (fun t : ℝ ↦ (√t - 1) ^ 2) := by fun_prop
  rw [fDiv_eq_lintegral_of_nonneg hcvx (by simp) (fun _ _ ↦ sq_nonneg _)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hμν,
    hellingerSq_eq_integral_of_ac hμν Measure.AbsolutelyContinuous.rfl]
  have hae : (fun x ↦ (√((μ.rnDeriv ν x).toReal) - √((ν.rnDeriv ν x).toReal)) ^ 2) =ᵐ[ν]
      fun x ↦ (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 := by
    filter_upwards [ν.rnDeriv_self] with x hx using by simp [hx]
  rw [integral_congr_ae hae]
  have hint : Integrable (fun x ↦ (√((μ.rnDeriv ν x).toReal) - 1) ^ 2) ν := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).const_mul 2).add
      (integrable_const 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 ≤ 2 * (μ.rnDeriv ν x).toReal + 2
    have hsq : 0 ≤ (√((μ.rnDeriv ν x).toReal) + 1) ^ 2 := sq_nonneg _
    have hsum : (√((μ.rnDeriv ν x).toReal) - 1) ^ 2 + (√((μ.rnDeriv ν x).toReal) + 1) ^ 2 =
        2 * (μ.rnDeriv ν x).toReal + 2 := by
      rw [sub_sq, add_sq, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    linarith
  exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)).symm

/-- **Pearson `χ²` bridge**: for any probability measures `μ` and `ν`, the $f$-divergence generated
by `t ↦ (t - 1) ^ 2` coincides unconditionally with `chiSqDiv μ ν`. -/
theorem fDiv_sub_one_sq (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ ν = chiSqDiv μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [fDiv_of_not_ac _ hμν, chiSqDiv_of_not_ac hμν]
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hcont : Continuous (fun t : ℝ ↦ (t - 1) ^ 2) := by fun_prop
  rw [fDiv_eq_lintegral_of_nonneg hcvx (by simp) (fun _ _ ↦ sq_nonneg _)
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hμν, chiSqDiv_of_ac hμν]

end Bridges

/-! ### Non-vacuity and infinite-boundary witnesses on `Bool` -/

section Witnesses

private lemma bernoulliMeasure_half_singleton (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} = 1 / 2 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hreal : (bernoulliMeasure true false q).real {b} = 1 / 2 := by
    cases b
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
        (by simp) rfl]; norm_num [q]
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true)
        rfl (by simp)]
  rw [← ofReal_measureReal (μ := bernoulliMeasure true false q) (s := {b}), hreal,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma bernoulliMeasure_half_singleton_pos (b : Bool) :
    0 < bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} := by
  rw [bernoulliMeasure_half_singleton b]
  exact ENNReal.div_pos one_ne_zero (by norm_num)

/-- **Finite interior non-vacuity witness on `Bool`**: for `P = Ber(true, false, 1 / 4)` and
`Q = Ber(true, false, 1 / 2)` on `Bool` with `f(t) = (t - 1) ^ 2`, one has `P ≪ Q`,
`fDiv f P P = 0`, and `0 < fDiv f P Q = 1 / 4 < ⊤`. -/
theorem fDiv_sub_one_sq_bernoulli_quarter_half :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    P ≪ Q ∧
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P P = 0 ∧
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P Q = 1 / 4 ∧
      0 < fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P Q ∧
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P Q < ⊤ := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦
    (bernoulliMeasure_half_singleton_pos b).ne'
  have hP_false_real : P.real {false} = 3 / 4 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) rfl]
    norm_num [p]
  have hP_true_real : P.real {true} = 1 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hQ_false_real : Q.real {false} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
      (by simp) rfl]
    norm_num [q]
  have hQ_true_real : Q.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hrn_real (b : Bool) : (P.rnDeriv Q b).toReal = P.real {b} / Q.real {b} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (bernoulliMeasure_half_singleton_pos b).ne'
      (measure_ne_top Q {b}), ENNReal.toReal_div]; rfl
  have hfDiv_eq : fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P Q = 1 / 4 := by
    rw [fDiv_sub_one_sq P Q, chiSqDiv_of_ac hPQ, lintegral_fintype, Fintype.sum_bool,
      hrn_real false, hrn_real true, hP_false_real, hQ_false_real, hP_true_real, hQ_true_real,
      bernoulliMeasure_half_singleton false, bernoulliMeasure_half_singleton true]
    norm_num [ENNReal.ofReal_div_of_pos]
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  refine ⟨hPQ, fDiv_self (by simp) P, hfDiv_eq, ?_, ?_⟩
  · rw [hfDiv_eq]; exact ENNReal.div_pos one_ne_zero (by norm_num)
  · rw [hfDiv_eq]; exact ENNReal.div_lt_top ENNReal.one_ne_top (by norm_num)

/-- **Finite interior non-vacuity witness on `Bool`**: there exist Bernoulli probability measures
`P ≪ Q` on `Bool` satisfying `fDiv f P P = 0` and `0 < fDiv f P Q = 1 / 4 < ⊤` for
`f(t) = (t - 1) ^ 2`. -/
theorem exists_bool_fDiv_pos_lt_top :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P P = 0 ∧
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P Q = 1 / 4 ∧
      0 < fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P Q ∧
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) P Q < ⊤ := by
  obtain ⟨hPQ, hPP, hPQ_eq, hPQ_pos, hPQ_lt⟩ := fDiv_sub_one_sq_bernoulli_quarter_half
  exact ⟨_, _, inferInstance, inferInstance, hPQ, hPP, hPQ_eq, hPQ_pos, hPQ_lt⟩

/-- **Infinite-boundary witness under absolute continuity on `Bool`**: for
`P = Ber(true, false, 1) = Measure.dirac true`, `Q = Ber(true, false, 1 / 2)`, and
`f(t) = -Real.log t`, one has `ConvexOn ℝ (Set.Ioi 0) f`, `f 1 = 0`, `fDivAtZero f = ⊤`, `P ≪ Q`,
`Q {x | P.rnDeriv Q x = 0} = Q {false} = 1 / 2 > 0`, and `fDiv f P Q = ⊤`. -/
theorem fDiv_neg_log_bernoulli_one_half :
    let P : Measure Bool := bernoulliMeasure true false 1
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) ∧
      (fun t : ℝ ↦ -Real.log t) 1 = 0 ∧
      fDivAtZero (fun t : ℝ ↦ -Real.log t) = ⊤ ∧
      P = Measure.dirac true ∧
      P ≪ Q ∧
      Q {x | P.rnDeriv Q x = 0} = Q {false} ∧
      Q {false} = 1 / 2 ∧
      0 < Q {x | P.rnDeriv Q x = 0} ∧
      fDiv (fun t : ℝ ↦ -Real.log t) P Q = ⊤ := by
  set f : ℝ → ℝ := fun t ↦ -Real.log t
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := strictConcaveOn_log_Ioi.concaveOn.neg
  have hf1 : f 1 = 0 := by simp [f]
  have ht_neg_log : Tendsto f (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero
  have hat0 : fDivAtZero f = ⊤ :=
    tendsto_nhds_unique (tendsto_fDivAtZero hcvx) (EReal.tendsto_coe_atTop.comp ht_neg_log)
  let P : Measure Bool := bernoulliMeasure true false 1
  let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hP_dirac : P = Measure.dirac true := bernoulliMeasure_one true false
  have hQ_false_eq : Q {false} = 1 / 2 := bernoulliMeasure_half_singleton false
  have hQ_false_pos : 0 < Q {false} := bernoulliMeasure_half_singleton_pos false
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦
    (bernoulliMeasure_half_singleton_pos b).ne'
  have hP_false : P {false} = 0 := by
    rw [hP_dirac, Measure.dirac_apply' _ (measurableSet_singleton false)]; simp
  have hP_true : P {true} = 1 := by
    rw [hP_dirac, Measure.dirac_apply' _ (measurableSet_singleton true)]; simp
  have hrn_false : P.rnDeriv Q false = 0 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ_false_pos.ne' (measure_ne_top Q {false}),
      hP_false, ENNReal.zero_div]
  have hrn_true_ne : P.rnDeriv Q true ≠ 0 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (bernoulliMeasure_half_singleton_pos true).ne'
      (measure_ne_top Q {true}), hP_true]
    exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, measure_ne_top Q {true}⟩
  have hzero_set : {x : Bool | P.rnDeriv Q x = 0} = {false} := by
    ext x; cases x <;> simp [hrn_false, hrn_true_ne]
  have hQ_zero_eq : Q {x | P.rnDeriv Q x = 0} = Q {false} := by rw [hzero_set]
  have hQ_zero_pos : 0 < Q {x | P.rnDeriv Q x = 0} := by rwa [hQ_zero_eq]
  have ha : ∀ t > 0, (-1 : ℝ) * (t - 1) ≤ f t := fun t ht ↦ by
    have hlog := Real.log_le_sub_one_of_pos ht; dsimp [f]; linarith
  have hsh0 : fDivShifted f (-1) 0 = ⊤ := by
    by_contra hne_top
    set M := (fDivShifted f (-1) 0).toReal
    have ht1 : Tendsto (fun s : ℝ ↦ -Real.log s + (s - 1)) (𝓝[>] 0) atTop := by
      have hc : Continuous (fun s : ℝ ↦ s - 1) := by fun_prop
      exact Tendsto.atTop_add ht_neg_log
        (by simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    obtain ⟨s, hs_gt, hs_mem⟩ := ((ht1.eventually_gt_atTop (max 0 M + 1)).and
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
    have hle : ENNReal.ofReal (f s - (-1) * (s - 1)) ≤ fDivShifted f (-1) 0 := by
      rw [fDivShifted_of_nonpos f (-1) le_rfl]
      exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (f u - (-1) * (u - 1))) ⟨s, hs_mem⟩
    have hle_real := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
    have hMM : M ≤ max 0 M := le_max_right 0 M
    dsimp [f] at hle_real; linarith
  have hfDiv_top : fDiv f P Q = ⊤ := by
    rw [fDiv_eq_lintegral_of_subgrad hcvx hf1 ha hPQ, lintegral_fintype, Fintype.sum_bool,
      hrn_false, ENNReal.toReal_zero, hsh0, ENNReal.top_mul hQ_false_pos.ne', add_top]
  exact ⟨hcvx, hf1, hat0, hP_dirac, hPQ, hQ_zero_eq, hQ_false_eq, hQ_zero_pos, hfDiv_top⟩

/-- **Infinite-boundary witness under absolute continuity on `Bool`**: for the convex generator
`f(t) = -Real.log t` (`f 1 = 0`, `fDivAtZero f = ⊤`), there exist probability measures `P ≪ Q` on
`Bool` with `Q {x | P.rnDeriv Q x = 0} = 1 / 2`, `0 < Q {x | P.rnDeriv Q x = 0}`, and
`fDiv (fun t ↦ -Real.log t) P Q = ⊤`. -/
theorem exists_bool_fDiv_neg_log_eq_top :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ -Real.log t) ∧
    (fun t : ℝ ↦ -Real.log t) 1 = 0 ∧
    fDivAtZero (fun t : ℝ ↦ -Real.log t) = ⊤ ∧
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
      Q {x | P.rnDeriv Q x = 0} = 1 / 2 ∧
      0 < Q {x | P.rnDeriv Q x = 0} ∧
      fDiv (fun t : ℝ ↦ -Real.log t) P Q = ⊤ := by
  obtain ⟨hcvx, hf1, hat0, _, hPQ, hQ_eq, hQ_half, hQ_pos, hfDiv_top⟩ :=
    fDiv_neg_log_bernoulli_one_half
  exact ⟨hcvx, hf1, hat0, _, _, inferInstance, inferInstance, hPQ, hQ_eq.trans hQ_half, hQ_pos,
    hfDiv_top⟩

end Witnesses

end InformationTheory
