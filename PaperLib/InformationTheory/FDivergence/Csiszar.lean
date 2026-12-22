module

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Probability.Kernel.RadonNikodym

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Csiszár's General $f$-Divergence, Perspective Integrals, and Kernel Decomposition

This module extends `PaperLib.InformationTheory.FDivergence.Basic` to Csiszár's general
measure-theoretic $f$-divergence on arbitrary pairs of measures without assuming absolute
continuity $\mu \ll \nu$. When the shifted generator $t \mapsto f(t) - a(t - 1)$ has a finite
recession slope $f'(\infty) < \infty$ (as for reverse Kullback–Leibler divergence $f(t) = -\log t$,
total variation $f(t) = \lvert t - 1\rvert / 2$, and squared Hellinger distance
$f(t) = (\sqrt{t} - 1)^2$), Csiszár's $f$-divergence weights the singular mass
$\mu_{\mathrm{s}}(\Omega)$ by the recession slope rather than defaulting to $+\infty$.

## Main declarations

* `InformationTheory.fDivDual`, `InformationTheory.convexOn_fDivDual`,
  `InformationTheory.fDivDual_subgrad_le`: perspective dual generator `t ↦ t * f t⁻¹`,
  involution, convexity preservation, and subgradient negation.
* `InformationTheory.fDivSubgrad_eq_of_hasDerivAt`: identifies `fDivSubgrad f` with the derivative
  at $1$ whenever a convex generator $f$ is differentiable at $1$.
* `InformationTheory.fDivRecession`, `InformationTheory.fDivRecession_eq_iSup_rat`,
  `InformationTheory.fDivRecession_eq_fDivShifted_dual`: canonical shifted recession slope at
  $+\infty$, countable rational right-slope envelope, and identification with
  `fDivShifted (fDivDual f) (-a_f) 0`.
* `InformationTheory.csiszarPerspective`, `InformationTheory.measurable_csiszarPerspective`,
  `InformationTheory.csiszarPerspective_smul`,
  `InformationTheory.csiszarPerspective_eq_iSup_affine`: nonnegative homogeneous perspective
  integrand on $\mathbb{R}^2$, measurability, positive homogeneity, and countable affine supremum
  representation.
* `InformationTheory.csiszarFDiv`, `InformationTheory.csiszarFDiv_of_ac`,
  `InformationTheory.csiszarFDiv_eq_lintegral_of_ac`,
  `InformationTheory.csiszarFDiv_eq_lintegral_add`,
  `InformationTheory.csiszarFDiv_dual`,
  `InformationTheory.csiszarFDiv_eq_lintegral_of_nonneg`: Csiszár's general $f$-divergence via
  Lebesgue decomposition, dominating-measure invariance, dual-swap symmetry, and unshifted formula
  for bounded nonnegative generators.
* `InformationTheory.csiszarFDiv_mul_log`, `InformationTheory.csiszarFDiv_neg_log`,
  `InformationTheory.csiszarFDiv_abs_sub_one_div_two`,
  `InformationTheory.csiszarFDiv_sqrt_sub_one_sq`, `InformationTheory.csiszarFDiv_sub_one_sq`:
  unconditional bridges (without $\mu \ll \nu$) to forward and reverse `klDiv`, `etvDist`,
  `hellingerSq`, and `chiSqDiv`.
* `InformationTheory.csiszarFDiv_trim_le`, `InformationTheory.csiszarFDiv_map_le`,
  `InformationTheory.csiszarFDiv_compProd_left`, `InformationTheory.csiszarFDiv_prod_right`,
  `InformationTheory.csiszarFDiv_comp_right_le`,
  `InformationTheory.csiszarFDiv_eq_of_mutual_kernel`:
  unconditional data-processing inequalities, Markov dilation invariance, and Blackwell invariance.
* `InformationTheory.measurable_csiszarFDiv_kernel`,
  `InformationTheory.csiszarFDiv_compProd_right`,
  `InformationTheory.csiszarFDiv_compProd_const_right`: measurability of fiberwise Csiszár
  $f$-divergences and conditional / prior-mixture decomposition for composition-product measures.
* `InformationTheory.csiszarFDiv_neg_log_bernoulli_half_one`,
  `InformationTheory.exists_bool_not_ac_csiszarFDiv_pos_lt_top`: non-absolutely-continuous
  Bernoulli witnesses on `Bool` where `fDiv` is `⊤` while `csiszarFDiv` is finite and positive.

## Source correspondence

* I. Csiszár, *Information-type measures of difference of probability distributions and indirect
  observations*, Studia Sci. Math. Hungar. 2 (1967), 299–318.
* F. Liese and I. Vajda, *On divergences and informations in statistics and information theory*,
  IEEE Trans. Inform. Theory 52 (2006), 4394–4412.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Chapter 7.

## References

* Raghav Bongole, Amirreza Zamani, Tobias J. Oechtering, Mikael Skoglund, *Lower bounds for
  Bayesian CVaR in interactive problems with local differential privacy*, arXiv:2610.28153
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Perspective dual generator -/

section Dual

/-- The **Csiszár perspective dual generator** `t ↦ t * f t⁻¹` associated with `f : ℝ → ℝ`. -/
noncomputable def fDivDual (f : ℝ → ℝ) (t : ℝ) : ℝ := t * f t⁻¹

/-- Definitional unfolding of `fDivDual`. -/
theorem fDivDual_def (f : ℝ → ℝ) (t : ℝ) : fDivDual f t = t * f t⁻¹ := by rfl

/-- Normalization of `fDivDual` at `t = 1` when `f 1 = 0`. -/
@[simp, grind =]
theorem fDivDual_one {f : ℝ → ℝ} (hf1 : f 1 = 0) : fDivDual f 1 = 0 := by
  simp [fDivDual_def, hf1]

/-- Involution property of `fDivDual` on `(0, ∞)`. -/
theorem fDivDual_dual (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) : fDivDual (fDivDual f) t = f t := by
  rw [fDivDual_def, fDivDual_def, inv_inv, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

/-- The perspective dual `fDivDual f` preserves convexity on `(0, ∞)`. -/
theorem convexOn_fDivDual {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    ConvexOn ℝ (Set.Ioi 0) (fDivDual f) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
  rcases hu.eq_or_lt with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simp
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hu1 : u = 1 := by linarith
    subst hu1; simp
  set z : ℝ := u * x + v * y
  have hz_pos : 0 < z := add_pos (mul_pos hu_pos hx) (mul_pos hv_pos hy)
  set α : ℝ := (u * x) / z
  set β : ℝ := (v * y) / z
  have hα_nn : 0 ≤ α := div_nonneg (mul_nonneg hu hx.le) hz_pos.le
  have hβ_nn : 0 ≤ β := div_nonneg (mul_nonneg hv hy.le) hz_pos.le
  have hαβ : α + β = 1 := by
    dsimp [α, β]; rw [← add_div, div_self hz_pos.ne']
  have hcomb : α * x⁻¹ + β * y⁻¹ = z⁻¹ := by
    dsimp [α, β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one,
      mul_assoc, mul_inv_cancel₀ hy.ne', mul_one, ← add_div, huv, one_div]
  have hineq := hf.2 (inv_pos.mpr hx) (inv_pos.mpr hy) hα_nn hβ_nn hαβ
  simp only [smul_eq_mul] at hineq ⊢
  rw [hcomb] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq hz_pos.le
  dsimp [fDivDual]
  calc z * f z⁻¹
      ≤ z * (α * f x⁻¹ + β * f y⁻¹) := hmul
    _ = u * (x * f x⁻¹) + v * (y * f y⁻¹) := by
        dsimp [α, β]; field_simp [hz_pos.ne']

/-- If `a` is a subgradient of `f` at `1`, then `-a` is a subgradient of `fDivDual f` at `1`. -/
theorem fDivDual_subgrad_le {f : ℝ → ℝ} {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t)
    {t : ℝ} (ht : 0 < t) : (-a) * (t - 1) ≤ fDivDual f t := by
  have h := mul_le_mul_of_nonneg_left (ha t⁻¹ (inv_pos.mpr ht)) ht.le
  rw [fDivDual_def]
  calc (-a) * (t - 1) = t * (a * (t⁻¹ - 1)) := by field_simp [ht.ne']; ring
    _ ≤ t * f t⁻¹ := h

end Dual

/-! ### Subgradient identification and shifted recession slope -/

section Recession

private lemma convexOn_sub_subgrad_aux {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ f t - a * (t - 1)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hfx := hf.2 hx hy hu hv huv
  simp only [smul_eq_mul] at hfx ⊢
  have hlin : a * (u * x + v * y - 1) = u * (a * (x - 1)) + v * (a * (y - 1)) := by
    linear_combination a * huv
  linarith

private lemma rightSlope_support_aux {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (a : ℝ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x - a * (x - 1) + fDivRightSlope f a x * (y - x) ≤ f y - a * (y - 1) := by
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_subgrad_aux hf a
  have hx_int : x ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hx
  rw [fDivRightSlope_def]
  change g x + derivWithin g (Set.Ioi x) x * (y - x) ≤ g y
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hle : (g x - g y) / (x - y) ≤ derivWithin g (Set.Ioi x) x := by
      simpa [slope_def_field] using (hg_cvx.slope_le_leftDeriv_of_mem_interior hy hx_int hlt).trans
        (hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior hx_int)
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · simp
  · have hsl := hg_cvx.rightDeriv_le_slope_of_mem_interior hx_int hy hgt
    rw [slope_def_field] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
    linarith

/-- When `f` is convex on `(0, ∞)` and has derivative `a` at `1`, its canonical left-derivative
subgradient `fDivSubgrad f` equals `a`. -/
theorem fDivSubgrad_eq_of_hasDerivAt {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {a : ℝ} (hd : HasDerivAt f a 1) : fDivSubgrad f = a := by
  rw [fDivSubgrad_def]
  have hsl_eq : ∀ t : ℝ, (f 1 - f t) / (1 - t) = slope f 1 t := fun t ↦ by
    rw [slope_def_field, show f t - f 1 = -(f 1 - f t) by ring,
      show t - 1 = -(1 - t) by ring, neg_div_neg_eq]
  have htend : Tendsto (fun t ↦ (f 1 - f t) / (1 - t)) (𝓝[<] 1) (𝓝 a) := by
    simp_rw [hsl_eq]
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 1 fun _ hx ↦ ne_of_lt hx)
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
    rw [hsl_eq t, hsl_eq u, slope_def_field, slope_def_field]
    exact hf.secant_mono zero_lt_one ht.1 (ht.1.trans hu.1) ht.2.ne hu.2.ne hu.1.le
  · intro b hb
    obtain ⟨u, hu_gt, hu_mem⟩ :=
      ((htend.eventually (Ioi_mem_nhds hb)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    exact ⟨_, ⟨u, hu_mem, rfl⟩, hu_gt⟩

/-- Canonical shifted recession slope of a generator `f` at `+∞`, defined in `ℝ≥0∞` as the
supremum over `t > 1` of `ENNReal.ofReal ((f t - fDivSubgrad f * (t - 1)) / (t - 1))`. -/
noncomputable def fDivRecession (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal ((f t - fDivSubgrad f * (t - 1)) / (t - 1))

/-- Definitional unfolding of `fDivRecession`. -/
theorem fDivRecession_def (f : ℝ → ℝ) :
    fDivRecession f =
      ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal ((f t - fDivSubgrad f * (t - 1)) / (t - 1)) := by rfl

/-- **Countable rational right-slope formula for the recession slope**: for any `f` convex on
`(0, ∞)` with `f 1 = 0`, `fDivRecession f` equals the supremum over positive rationals `q > 0` of
`ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) q))`. -/
theorem fDivRecession_eq_iSup_rat {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) :
    fDivRecession f = ⨆ q : {q : ℚ // (0 : ℝ) < q},
      ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) q)) := by
  set a := fDivSubgrad f
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_subgrad_aux hf a
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_nn : ∀ s > 0, 0 ≤ g s := fun s hs ↦ sub_nonneg.mpr (fDivSubgrad_spec hf hf1 hs)
  apply le_antisymm
  · rw [fDivRecession_def]
    refine iSup_le fun t ↦ ?_
    have ht1 : (1 : ℝ) < t := t.property
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    obtain ⟨q, htq⟩ := exists_rat_gt (t : ℝ)
    have hq0 : (0 : ℝ) < q := ht0.trans htq
    have ht_int : (t : ℝ) ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using ht0
    have hq_int : (q : ℝ) ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hq0
    have hsl : g t / ((t : ℝ) - 1) ≤ fDivRightSlope f a q := by
      have h1 : slope g 1 t ≤ derivWithin g (Set.Iio (t : ℝ)) t :=
        hg_cvx.slope_le_leftDeriv_of_mem_interior zero_lt_one ht_int ht1
      have h2 : derivWithin g (Set.Iio (t : ℝ)) t ≤ derivWithin g (Set.Ioi (t : ℝ)) t :=
        hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior ht_int
      have h3 : derivWithin g (Set.Ioi (t : ℝ)) t ≤ derivWithin g (Set.Ioi (q : ℝ)) q :=
        hg_cvx.monotoneOn_rightDeriv ht_int hq_int htq.le
      rw [slope_def_field, hg1, sub_zero] at h1
      rw [fDivRightSlope_def]
      exact (h1.trans h2).trans h3
    exact le_iSup_of_le ⟨q, hq0⟩
      (ENNReal.ofReal_le_ofReal (hsl.trans (le_max_right 0 _)))
  · refine iSup_le fun q ↦ ?_
    set b := fDivRightSlope f a q
    rcases le_or_gt b 0 with hb0 | hb_pos
    · rw [max_eq_left hb0, ENNReal.ofReal_zero]
      exact bot_le
    · rw [max_eq_right hb_pos.le]
      have htend : Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (b * (((n : ℝ) + 2 - q) / ((n : ℝ) + 1))))
          atTop (𝓝 (ENNReal.ofReal b)) := by
        have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2 - q) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have heq : (fun n : ℕ ↦ ((n : ℝ) + 2 - q) / ((n : ℝ) + 1)) =
              fun n : ℕ ↦ 1 + (1 - (q : ℝ)) / ((n : ℝ) + 1) := by
            ext n
            have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn]; ring
          rw [heq]
          have hdiv0 : Tendsto (fun n : ℕ ↦ (1 - (q : ℝ)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_const_nhds (x := 1 - (q : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
        have hmul : Tendsto (fun n : ℕ ↦ b * (((n : ℝ) + 2 - q) / ((n : ℝ) + 1)))
            atTop (𝓝 b) := by
          simpa using (tendsto_const_nhds (x := b)).mul hrat
        exact (ENNReal.continuous_ofReal.tendsto b).comp hmul
      refine le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
      let tn : ℝ := (n : ℝ) + 2
      have htn1 : 1 < tn := by dsimp [tn]; linarith
      have htn0 : 0 < tn := zero_lt_one.trans htn1
      have hsup := rightSlope_support_aux hf a q.property htn0
      have hgq : 0 ≤ g q := hg_nn q q.property
      have hnum : b * (tn - q) ≤ g tn := by dsimp [g, b] at hsup ⊢; linarith
      have hdiv : b * ((tn - q) / (tn - 1)) ≤ g tn / (tn - 1) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hnum (sub_pos.mpr htn1).le
      rw [show (n : ℝ) + 1 = tn - 1 by dsimp [tn]; ring]
      rw [fDivRecession_def]
      exact le_iSup_of_le ⟨tn, htn1⟩ (ENNReal.ofReal_le_ofReal hdiv)

/-- **Duality between recession slope and boundary value at `0`**: for `f` convex on `(0, ∞)`
with `f 1 = 0`, `fDivRecession f` equals `fDivShifted (fDivDual f) (-fDivSubgrad f) 0`. -/
theorem fDivRecession_eq_fDivShifted_dual {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) :
    fDivRecession f = fDivShifted (fDivDual f) (-fDivSubgrad f) 0 := by
  set a := fDivSubgrad f; set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_subgrad_aux hf a
  have hg1 : g 1 = 0 := by simp [g, hf1]
  have hg_nn : ∀ s > 0, 0 ≤ g s := fun s hs ↦ sub_nonneg.mpr (fDivSubgrad_spec hf hf1 hs)
  rw [fDivShifted_of_nonpos _ _ le_rfl]
  refine le_antisymm ?_ (iSup_le fun s ↦ ?_)
  · rw [fDivRecession_def]; refine iSup_le fun t₀ ↦ ?_
    have ht₀1 : (1 : ℝ) < t₀ := t₀.property; have ht₀0 : (0 : ℝ) < t₀ := zero_lt_one.trans ht₀1
    set c : ℝ := g t₀ / ((t₀ : ℝ) - 1)
    have hc0 : 0 ≤ c := div_nonneg (hg_nn t₀ ht₀0) (sub_pos.mpr ht₀1).le
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c * (1 - ((n : ℝ) + 2)⁻¹)))
        atTop (𝓝 (ENNReal.ofReal c)) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      exact (ENNReal.continuous_ofReal.tendsto c).comp <| by
        simpa using (tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    let tn : ℝ := max (t₀ : ℝ) ((n : ℝ) + 2)
    have htn1 : 1 < tn := lt_of_lt_of_le ht₀1 (le_max_left _ _)
    have htn0 : 0 < tn := zero_lt_one.trans htn1
    have hsec := hg_cvx.secant_mono zero_lt_one ht₀0 htn0 ht₀1.ne' htn1.ne' (le_max_left _ _)
    rw [hg1, sub_zero, sub_zero] at hsec
    have hs_mem : tn⁻¹ ∈ Set.Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr htn0, inv_lt_one_of_one_lt₀ htn1⟩
    have hval : fDivDual f tn⁻¹ - (-a) * (tn⁻¹ - 1) = (g tn / (tn - 1)) * (1 - tn⁻¹) := by
      dsimp [fDivDual, g]; rw [inv_inv]; field_simp [htn0.ne', (sub_pos.mpr htn1).ne']; ring
    have hle_n : tn⁻¹ ≤ ((n : ℝ) + 2)⁻¹ := inv_anti₀ (by positivity) (le_max_right _ _)
    have hle : c * (1 - ((n : ℝ) + 2)⁻¹) ≤ fDivDual f tn⁻¹ - (-a) * (tn⁻¹ - 1) := by
      rw [hval]
      exact (mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (mul_le_mul_of_nonneg_right hsec (sub_nonneg.mpr hs_mem.2.le))
    exact (ENNReal.ofReal_le_ofReal hle).trans (le_iSup (fun s : Set.Ioo (0 : ℝ) 1 ↦
      ENNReal.ofReal (fDivDual f s - (-a) * ((s : ℝ) - 1))) ⟨tn⁻¹, hs_mem⟩)
  · have hs0 : (0 : ℝ) < s := s.property.1; have ht1 : 1 < (s : ℝ)⁻¹ :=
      one_lt_inv₀ hs0 |>.mpr s.property.2
    have hval : fDivDual f s - (-a) * ((s : ℝ) - 1) = g (s : ℝ)⁻¹ / (s : ℝ)⁻¹ := by
      dsimp [fDivDual, g]; field_simp [hs0.ne']; ring
    have hle : g (s : ℝ)⁻¹ / (s : ℝ)⁻¹ ≤ g (s : ℝ)⁻¹ / ((s : ℝ)⁻¹ - 1) :=
      div_le_div_of_nonneg_left (hg_nn _ (inv_pos.mpr hs0)) (sub_pos.mpr ht1) (by linarith)
    rw [hval, fDivRecession_def]
    exact (ENNReal.ofReal_le_ofReal hle).trans (le_iSup
      (fun t : Set.Ioi (1 : ℝ) ↦ ENNReal.ofReal (g t / ((t : ℝ) - 1))) ⟨(s : ℝ)⁻¹, ht1⟩)

end Recession

/-! ### Perspective integrand and countable affine envelope -/

section Perspective

/-- Homogeneous perspective integrand `csiszarPerspective f u v` in `ℝ≥0∞`: equal to
`ENNReal.ofReal v * fDivIntegrand f (u / v)` when `v > 0`, and to
`ENNReal.ofReal u * fDivRecession f` when `v ≤ 0`. -/
noncomputable def csiszarPerspective (f : ℝ → ℝ) (u v : ℝ) : ℝ≥0∞ :=
  if 0 < v then ENNReal.ofReal v * fDivIntegrand f (u / v)
  else ENNReal.ofReal u * fDivRecession f

/-- Definitional unfolding of `csiszarPerspective`. -/
theorem csiszarPerspective_def (f : ℝ → ℝ) (u v : ℝ) :
    csiszarPerspective f u v =
      if 0 < v then ENNReal.ofReal v * fDivIntegrand f (u / v)
      else ENNReal.ofReal u * fDivRecession f := by rfl

/-- Evaluation of `csiszarPerspective` when `v > 0`. -/
theorem csiszarPerspective_of_pos (f : ℝ → ℝ) (u : ℝ) {v : ℝ} (hv : 0 < v) :
    csiszarPerspective f u v = ENNReal.ofReal v * fDivIntegrand f (u / v) := by
  rw [csiszarPerspective_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]

/-- Evaluation of `csiszarPerspective` when `v ≤ 0`. -/
theorem csiszarPerspective_of_nonpos (f : ℝ → ℝ) (u : ℝ) {v : ℝ} (hv : v ≤ 0) :
    csiszarPerspective f u v = ENNReal.ofReal u * fDivRecession f := by
  rw [csiszarPerspective_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)]

@[simp, grind =]
theorem csiszarPerspective_zero_zero (f : ℝ → ℝ) : csiszarPerspective f 0 0 = 0 := by
  rw [csiszarPerspective_of_nonpos f 0 le_rfl, ENNReal.ofReal_zero, zero_mul]

/-- Diagonal vanishing of `csiszarPerspective` when `f 1 = 0` and `0 ≤ u`. -/
@[simp, grind =]
theorem csiszarPerspective_same {f : ℝ → ℝ} (hf1 : f 1 = 0) {u : ℝ} (hu : 0 ≤ u) :
    csiszarPerspective f u u = 0 := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · exact csiszarPerspective_zero_zero f
  · rw [csiszarPerspective_of_pos f u hpos, div_self hpos.ne', fDivIntegrand_one hf1, mul_zero]

/-- **Positive 1-homogeneity of the perspective integrand**: for every `r ≥ 0`,
`csiszarPerspective f (r * u) (r * v) = ENNReal.ofReal r * csiszarPerspective f u v`. -/
theorem csiszarPerspective_smul (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (u v : ℝ) :
    csiszarPerspective f (r * u) (r * v) = ENNReal.ofReal r * csiszarPerspective f u v := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rcases lt_or_ge 0 v with hv_pos | hv_np
    · rw [csiszarPerspective_of_pos f _ (mul_pos hr_pos hv_pos),
        csiszarPerspective_of_pos f u hv_pos, mul_div_mul_left u v hr_pos.ne',
        ENNReal.ofReal_mul hr, mul_assoc]
    · rw [csiszarPerspective_of_nonpos f _ (mul_nonpos_of_nonneg_of_nonpos hr hv_np),
        csiszarPerspective_of_nonpos f u hv_np, ENNReal.ofReal_mul hr, mul_assoc]

/-- Joint Borel measurability of `csiszarPerspective f` on `ℝ × ℝ` for `f` convex on `(0, ∞)`. -/
@[fun_prop]
theorem measurable_csiszarPerspective {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    Measurable (Function.uncurry (csiszarPerspective f)) := by
  have hm_set : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_Ioi.preimage measurable_snd
  have hm_pos : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 * fDivIntegrand f (p.1 / p.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_snd).mul
      ((measurable_fDivIntegrand hf).comp (measurable_fst.div measurable_snd))
  have hm_np : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * fDivRecession f) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul_const _
  exact Measurable.ite hm_set hm_pos hm_np

/-- **Countable affine envelope of the perspective integrand**: for `f` convex on `(0, ∞)` with
`f 1 = 0` and all `u ≥ 0`, `v ≥ 0`, `csiszarPerspective f u v` is the supremum over positive
rationals `q > 0` of nonnegative truncated linear forms in `(u, v)`. -/
theorem csiszarPerspective_eq_iSup_affine {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    csiszarPerspective f u v = ⨆ q : {q : ℚ // (0 : ℝ) < q},
      ENNReal.ofReal (max 0 (fDivRightSlope f (fDivSubgrad f) q * u +
        (f q - fDivSubgrad f * ((q : ℝ) - 1) -
          fDivRightSlope f (fDivSubgrad f) q * q) * v)) := by
  set a := fDivSubgrad f
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · rw [csiszarPerspective_of_nonpos f u le_rfl, fDivRecession_eq_iSup_rat hf hf1,
      ENNReal.mul_iSup]
    refine iSup_congr fun q ↦ ?_
    rw [← ENNReal.ofReal_mul hu, mul_max_of_nonneg _ _ hu, mul_zero, mul_comm u _, mul_zero,
      add_zero]
  · rw [csiszarPerspective_of_pos f u hv_pos, fDivIntegrand_def,
      fDivShifted_eq_iSup_affine hf hf1 (fun t ht ↦ fDivSubgrad_spec hf hf1 ht)
        (div_nonneg hu hv_pos.le),
      ENNReal.mul_iSup]
    refine iSup_congr fun q ↦ ?_
    rw [← ENNReal.ofReal_mul hv_pos.le, mul_max_of_nonneg _ _ hv_pos.le, mul_zero]
    congr 2
    have hmul : v * (u / v) = u := mul_div_cancel₀ u hv_pos.ne'
    linear_combination fDivRightSlope f a q * hmul

end Perspective

/-! ### Csiszár's general $f$-divergence and dominating-measure invariance -/

section Divergence

variable {α : Type*} [MeasurableSpace α]

/-- Csiszár's general measure-theoretic $f$-divergence `csiszarFDiv f μ ν` valued in `ℝ≥0∞`,
combining the Radon–Nikodym integral against `ν` with the `fDivRecession f`-weighted mass of the
singular part `μ.singularPart ν`. -/
noncomputable def csiszarFDiv (f : ℝ → ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  (∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν) +
    fDivRecession f * (μ.singularPart ν) Set.univ

/-- Definitional formula for `csiszarFDiv`. -/
theorem csiszarFDiv_def (f : ℝ → ℝ) (μ ν : Measure α) :
    csiszarFDiv f μ ν =
      (∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν) +
        fDivRecession f * (μ.singularPart ν) Set.univ := by rfl

/-- When `μ ≪ ν`, Csiszár's $f$-divergence coincides with `fDiv f μ ν`. -/
theorem csiszarFDiv_of_ac (f : ℝ → ℝ) {μ ν : Measure α} (h : μ ≪ ν) :
    csiszarFDiv f μ ν = fDiv f μ ν := by
  simp [csiszarFDiv_def, Measure.singularPart_eq_zero_of_ac h, fDiv_of_ac f h]

/-- Self-divergence vanishes for any `σ`-finite measure when `f 1 = 0`. -/
@[simp, grind =]
theorem csiszarFDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (μ : Measure α) [SigmaFinite μ] :
    csiszarFDiv f μ μ = 0 := by
  rw [csiszarFDiv_of_ac f Measure.AbsolutelyContinuous.rfl, fDiv_self hf1 μ]

/-- Against the zero measure, `csiszarFDiv f μ 0` equals `fDivRecession f * μ Set.univ`. -/
@[simp, grind =]
theorem csiszarFDiv_zero_right (f : ℝ → ℝ) (μ : Measure α) :
    csiszarFDiv f μ 0 = fDivRecession f * μ Set.univ := by
  simp [csiszarFDiv_def]

/-- **Dominating-measure representation and invariance**: for `σ`-finite measures `μ, ν, ξ` with
`μ ≪ ξ` and `ν ≪ ξ` and any `f` convex on `(0, ∞)`, `csiszarFDiv f μ ν` equals the `ξ`-integral of
`csiszarPerspective f (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal`. -/
theorem csiszarFDiv_eq_lintegral_of_ac {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {μ ν ξ : Measure α} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    csiszarFDiv f μ ν =
      ∫⁻ x, csiszarPerspective f (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal ∂ξ := by
  set p : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  set q : α → ℝ := fun x ↦ (ν.rnDeriv ξ x).toReal
  have hp_meas : Measurable p := (μ.measurable_rnDeriv ξ).ennreal_toReal
  have hq_meas : Measurable q := (ν.measurable_rnDeriv ξ).ennreal_toReal
  set S : Set α := {x | q x ≤ 0}
  have hS : MeasurableSet S := measurableSet_Iic.preimage hq_meas
  have hν_rn_eq : (fun x ↦ ENNReal.ofReal (q x)) =ᵐ[ξ] ν.rnDeriv ξ :=
    (ν.rnDeriv_ne_top ξ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
  have hμ_rn_eq : (fun x ↦ ENNReal.ofReal (p x)) =ᵐ[ξ] μ.rnDeriv ξ :=
    (μ.rnDeriv_ne_top ξ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
  have hνS : ν S = 0 := by
    rw [← Measure.setLIntegral_rnDeriv hν S,
      setLIntegral_congr_fun_ae hS (hν_rn_eq.symm.mono fun x hx _ ↦ hx)]
    exact (setLIntegral_congr_fun hS fun _ hx ↦ ENNReal.ofReal_eq_zero.mpr hx).trans lintegral_zero
  have hac_compl : μ.restrict Sᶜ ≪ ν := Measure.AbsolutelyContinuous.mk fun E hEm hνE ↦ by
    have hξE0 : ν.rnDeriv ξ =ᵐ[ξ.restrict E] 0 :=
      (lintegral_eq_zero_iff (ν.measurable_rnDeriv ξ)).mp
        (by rwa [Measure.setLIntegral_rnDeriv hν E])
    have hae_inter : ∀ᵐ x ∂(ξ.restrict (E ∩ Sᶜ)), False := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hξE0,
        ae_restrict_mem (hEm.inter hS.compl)] with x hx0 hxmem
      have hqpos : 0 < q x := not_le.mp hxmem.2
      simp [q, hx0] at hqpos
    rw [Measure.restrict_apply hEm]
    exact hμ (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_inter)
  have hμ_decomp : μ = μ.restrict S + ν.withDensity ((μ.restrict Sᶜ).rnDeriv ν) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hS]
    rw [Measure.withDensity_rnDeriv_eq (μ.restrict Sᶜ) ν hac_compl]
  have hsing_eq : μ.singularPart ν = μ.restrict S := (Measure.eq_singularPart
    ((μ.restrict Sᶜ).measurable_rnDeriv ν)
    ⟨Sᶜ, hS.compl, by simp [Measure.restrict_apply hS.compl], by simpa using hνS⟩
    hμ_decomp).symm
  have hrn_div : (fun x ↦ (μ.rnDeriv ν x).toReal) =ᵐ[ν] fun x ↦ p x / q x := by
    filter_upwards [Measure.rnDeriv_eq_div hμ hν] with x hx
    rw [hx, ENNReal.toReal_div]
  have hint_ac : ∫⁻ x, fDivIntegrand f (μ.rnDeriv ν x).toReal ∂ν =
      ∫⁻ x in Sᶜ, csiszarPerspective f (p x) (q x) ∂ξ := by
    have hm_int : Measurable (fun x ↦ fDivIntegrand f (p x / q x)) :=
      (measurable_fDivIntegrand hf).comp (hp_meas.div hq_meas)
    rw [lintegral_congr_ae (hrn_div.mono fun x hx ↦ congrArg (fDivIntegrand f) hx)]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν ξ hν]
    rw [lintegral_withDensity_eq_lintegral_mul _ (ν.measurable_rnDeriv ξ) hm_int,
      ← lintegral_add_compl _ hS]
    simp only [Pi.mul_apply]
    have hS0 : ∫⁻ x in S, ν.rnDeriv ξ x * fDivIntegrand f (p x / q x) ∂ξ = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ae_restrict_of_ae hν_rn_eq.symm, ae_restrict_mem hS] with x hx hxS
      rw [hx, ENNReal.ofReal_eq_zero.mpr hxS, zero_mul]
    rw [hS0, zero_add]
    refine setLIntegral_congr_fun_ae hS.compl ?_
    filter_upwards [hν_rn_eq] with x hx hxS
    rw [csiszarPerspective_of_pos f (p x) (not_le.mp hxS), hx]
  have hint_sing : fDivRecession f * (μ.singularPart ν) Set.univ =
      ∫⁻ x in S, csiszarPerspective f (p x) (q x) ∂ξ := by
    have hpt : ∫⁻ x in S, csiszarPerspective f (p x) (q x) ∂ξ =
        ∫⁻ x in S, fDivRecession f * ENNReal.ofReal (p x) ∂ξ :=
      setLIntegral_congr_fun hS fun x hx ↦ by rw [csiszarPerspective_of_nonpos f (p x) hx, mul_comm]
    rw [hpt, lintegral_const_mul (f := fun x ↦ ENNReal.ofReal (p x)) _
        (ENNReal.measurable_ofReal.comp hp_meas),
      setLIntegral_congr_fun_ae hS (hμ_rn_eq.mono fun x hx _ ↦ hx),
      Measure.setLIntegral_rnDeriv hμ S, hsing_eq, Measure.restrict_apply_univ]
  rw [csiszarFDiv_def, hint_ac, hint_sing, add_comm, lintegral_add_compl _ hS]

/-- **Canonical `(μ + ν)`-integral representation**: for any `σ`-finite measures `μ` and `ν` and
`f` convex on `(0, ∞)`, `csiszarFDiv f μ ν` equals the `(μ + ν)`-integral of `csiszarPerspective f`
evaluated at the Radon–Nikodym densities of `μ` and `ν` with respect to `μ + ν`. -/
theorem csiszarFDiv_eq_lintegral_add {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    csiszarFDiv f μ ν = ∫⁻ x,
      csiszarPerspective f (μ.rnDeriv (μ + ν) x).toReal (ν.rnDeriv (μ + ν) x).toReal ∂(μ + ν) :=
  csiszarFDiv_eq_lintegral_of_ac hf
    (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le))
    (Measure.absolutelyContinuous_of_le (le_add_of_nonneg_left bot_le))

/-- **Pointwise subgradient exchange identity** for `fDivShifted` at `t ≥ 0`. -/
theorem fDivShifted_add_subgrad_exchange {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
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
  rcases ht.eq_or_lt with rfl | ht_pos
  · have htend (d : ℝ) (hd : ∀ u > 0, d * (u - 1) ≤ f u) (c₁ c₂ : ℝ) :
        Tendsto (fun s : ℝ ↦
          fDivShifted f d s + ENNReal.ofReal c₁ * ENNReal.ofReal s + ENNReal.ofReal c₂)
          (𝓝[>] 0) (𝓝 (fDivShifted f d 0 + ENNReal.ofReal c₁ * ENNReal.ofReal 0 +
            ENNReal.ofReal c₂)) :=
      Tendsto.add (Tendsto.add ((continuousOn_fDivShifted hf hf1 hd 0
        (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
        ((((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
          ENNReal.continuous_ofReal).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds))
        tendsto_const_nhds
    have hev : (fun s : ℝ ↦
          fDivShifted f a s + ENNReal.ofReal cp * ENNReal.ofReal s + ENNReal.ofReal cm) =ᶠ[𝓝[>] 0]
        fun s : ℝ ↦
          fDivShifted f b s + ENNReal.ofReal cm * ENNReal.ofReal s + ENNReal.ofReal cp :=
      eventually_nhdsWithin_of_forall fun s hs ↦ hpos_eq s hs
    exact tendsto_nhds_unique ((htend a ha cp cm).congr' hev) (htend b hb cm cp)
  · exact hpos_eq t ht_pos

private lemma lintegral_exchange_of_eq_mass {μ ν ξ : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [SigmaFinite ξ] (hmass : μ Set.univ = ν Set.univ) (hμξ : μ ≪ ξ)
    (hνξ : ν ≪ ξ) {F G : α → ℝ≥0∞} (hFm : Measurable F) (hGm : Measurable G) (cp cm : ℝ)
    (hpt : ∀ x,
      F x + ENNReal.ofReal cp * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) +
          ENNReal.ofReal cm * ENNReal.ofReal ((ν.rnDeriv ξ x).toReal) =
        G x + ENNReal.ofReal cm * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) +
          ENNReal.ofReal cp * ENNReal.ofReal ((ν.rnDeriv ξ x).toReal)) :
    ∫⁻ x, F x ∂ξ = ∫⁻ x, G x ∂ξ := by
  have hm_of_p : Measurable fun x ↦ ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) :=
    ENNReal.measurable_ofReal.comp (μ.measurable_rnDeriv ξ).ennreal_toReal
  have hm_of_q : Measurable fun x ↦ ENNReal.ofReal ((ν.rnDeriv ξ x).toReal) :=
    ENNReal.measurable_ofReal.comp (ν.measurable_rnDeriv ξ).ennreal_toReal
  have hp_int : ∫⁻ x, ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) ∂ξ = μ Set.univ := by
    have hae : (fun x ↦ ENNReal.ofReal ((μ.rnDeriv ξ x).toReal)) =ᵐ[ξ] μ.rnDeriv ξ :=
      (μ.rnDeriv_ne_top ξ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hμξ]
  have hq_int : ∫⁻ x, ENNReal.ofReal ((ν.rnDeriv ξ x).toReal) ∂ξ = ν Set.univ := by
    have hae : (fun x ↦ ENNReal.ofReal ((ν.rnDeriv ξ x).toReal)) =ᵐ[ξ] ν.rnDeriv ξ :=
      (ν.rnDeriv_ne_top ξ).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hνξ]
  have hint := lintegral_congr hpt (μ := ξ)
  have hl : ∫⁻ x, (F x + ENNReal.ofReal cp * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) +
      ENNReal.ofReal cm * ENNReal.ofReal ((ν.rnDeriv ξ x).toReal)) ∂ξ =
      (∫⁻ x, F x ∂ξ) + (ENNReal.ofReal cp * ν Set.univ + ENNReal.ofReal cm * ν Set.univ) := by
    rw [lintegral_add_left (f := fun x ↦ F x +
        ENNReal.ofReal cp * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal))
        (hFm.add (measurable_const.mul hm_of_p)),
      lintegral_add_left (f := F) hFm, lintegral_const_mul _ hm_of_p,
      lintegral_const_mul _ hm_of_q, hp_int, hq_int, hmass, add_assoc]
  have hr : ∫⁻ x, (G x + ENNReal.ofReal cm * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal) +
      ENNReal.ofReal cp * ENNReal.ofReal ((ν.rnDeriv ξ x).toReal)) ∂ξ =
      (∫⁻ x, G x ∂ξ) + (ENNReal.ofReal cp * ν Set.univ + ENNReal.ofReal cm * ν Set.univ) := by
    rw [lintegral_add_left (f := fun x ↦ G x +
        ENNReal.ofReal cm * ENNReal.ofReal ((μ.rnDeriv ξ x).toReal))
        (hGm.add (measurable_const.mul hm_of_p)),
      lintegral_add_left (f := G) hGm, lintegral_const_mul _ hm_of_p,
      lintegral_const_mul _ hm_of_q, hp_int, hq_int, hmass, add_assoc,
      add_comm (ENNReal.ofReal cm * ν Set.univ) (ENNReal.ofReal cp * ν Set.univ)]
  rw [hl, hr] at hint
  have hfin : ENNReal.ofReal cp * ν Set.univ + ENNReal.ofReal cm * ν Set.univ ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν Set.univ),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν Set.univ)⟩
  exact (ENNReal.add_left_inj hfin).mp hint

/-- **Dual swap symmetry**: for equal-mass finite measures `μ, ν` and `f` convex on `(0, ∞)` with
`f 1 = 0`, `csiszarFDiv (fDivDual f) μ ν = csiszarFDiv f ν μ`. -/
theorem csiszarFDiv_dual {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ) :
    csiszarFDiv (fDivDual f) μ ν = csiszarFDiv f ν μ := by
  have hcvx_dual := convexOn_fDivDual hf; have h1_dual := fDivDual_one hf1
  rw [csiszarFDiv_eq_lintegral_add hcvx_dual μ ν, csiszarFDiv_eq_lintegral_add hf ν μ, add_comm ν μ]
  set ξ := μ + ν; set a := fDivSubgrad f; set b := fDivSubgrad (fDivDual f)
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun _ ht ↦ fDivSubgrad_spec hf hf1 ht
  have hb : ∀ t > 0, b * (t - 1) ≤ fDivDual f t := fun _ ht ↦ fDivSubgrad_spec hcvx_dual h1_dual ht
  have hna : ∀ t > 0, (-a) * (t - 1) ≤ fDivDual f t := fun _ ht ↦ fDivDual_subgrad_le ha ht
  have hnb : ∀ t > 0, (-b) * (t - 1) ≤ f t := fun t ht ↦
    (fDivDual_subgrad_le hb ht).trans_eq (fDivDual_dual f ht)
  set cp := max (b - -a) 0; set cm := max (-a - b) 0
  have hFm : Measurable fun x ↦
      csiszarPerspective (fDivDual f) (μ.rnDeriv ξ x).toReal (ν.rnDeriv ξ x).toReal :=
    (measurable_csiszarPerspective hcvx_dual).comp
      ((μ.measurable_rnDeriv ξ).ennreal_toReal.prodMk (ν.measurable_rnDeriv ξ).ennreal_toReal)
  have hGm : Measurable fun x ↦
      csiszarPerspective f (ν.rnDeriv ξ x).toReal (μ.rnDeriv ξ x).toReal :=
    (measurable_csiszarPerspective hf).comp
      ((ν.measurable_rnDeriv ξ).ennreal_toReal.prodMk (μ.measurable_rnDeriv ξ).ennreal_toReal)
  refine lintegral_exchange_of_eq_mass hmass (Measure.AbsolutelyContinuous.rfl.add_right ν)
    (Measure.AbsolutelyContinuous.rfl.add_right' μ) hFm hGm cp cm fun x ↦ ?_
  set p := (μ.rnDeriv ξ x).toReal; set q := (ν.rnDeriv ξ x).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg; have hq : 0 ≤ q := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hq with hq0 | hq_pos
  · rw [← hq0, ENNReal.ofReal_zero, mul_zero, mul_zero, add_zero, add_zero]
    rcases eq_or_lt_of_le hp with hp0 | hp_pos
    · simp [← hp0]
    · rw [csiszarPerspective_of_nonpos _ p le_rfl,
        fDivRecession_eq_fDivShifted_dual hcvx_dual h1_dual,
        csiszarPerspective_of_pos _ 0 hp_pos, zero_div, fDivIntegrand_def]
      have h0 : fDivShifted (fDivDual (fDivDual f)) (-b) 0 = fDivShifted f (-b) 0 := by
        rw [fDivShifted_of_nonpos _ _ le_rfl, fDivShifted_of_nonpos _ _ le_rfl]
        exact iSup_congr fun s ↦ by rw [fDivDual_dual f s.property.1]
      rw [h0]
      have hex := congrArg (ENNReal.ofReal p * ·)
        (fDivShifted_add_subgrad_exchange hf hf1 hnb ha le_rfl)
      have hcm' : max (-b - a) 0 = cm := by dsimp [cm]; congr 1; ring
      have hcp' : max (a - -b) 0 = cp := by dsimp [cp]; congr 1; ring
      simp only [hcm', hcp', mul_add, ENNReal.ofReal_zero, mul_zero, add_zero] at hex
      rw [mul_comm (ENNReal.ofReal cm), mul_comm (ENNReal.ofReal cp)]; exact hex
  · rw [csiszarPerspective_of_pos _ p hq_pos, fDivIntegrand_def]
    rcases eq_or_lt_of_le hp with hp0 | hp_pos
    · rw [← hp0, zero_div, ENNReal.ofReal_zero, mul_zero, mul_zero, add_zero, add_zero,
        csiszarPerspective_of_nonpos _ q le_rfl, fDivRecession_eq_fDivShifted_dual hf hf1]
      have hex := congrArg (ENNReal.ofReal q * ·)
        (fDivShifted_add_subgrad_exchange hcvx_dual h1_dual hb hna le_rfl)
      simp only [mul_add, ENNReal.ofReal_zero, mul_zero, add_zero] at hex
      rw [mul_comm (ENNReal.ofReal cm), mul_comm (ENNReal.ofReal cp)]; exact hex
    · rw [csiszarPerspective_of_pos _ q hp_pos, fDivIntegrand_def]
      have hdual_eq : ENNReal.ofReal p * fDivShifted f a (q / p) =
          ENNReal.ofReal q * fDivShifted (fDivDual f) (-a) (p / q) := by
        rw [fDivShifted_of_pos _ _ (div_pos hq_pos hp_pos),
          fDivShifted_of_pos _ _ (div_pos hp_pos hq_pos),
          ← ENNReal.ofReal_mul hp_pos.le, ← ENNReal.ofReal_mul hq_pos.le]
        congr 1; rw [fDivDual_def, inv_div]; field_simp [hp_pos.ne', hq_pos.ne']; ring
      rw [hdual_eq]
      have hex := congrArg (ENNReal.ofReal q * ·)
        (fDivShifted_add_subgrad_exchange hcvx_dual h1_dual hb hna (div_nonneg hp hq_pos.le))
      have hp_eq : ∀ d : ℝ, ENNReal.ofReal q * (ENNReal.ofReal d * ENNReal.ofReal (p / q)) =
          ENNReal.ofReal d * ENNReal.ofReal p := fun d ↦ by
        rw [mul_left_comm, ← ENNReal.ofReal_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne', mul_comm]
      simp only [mul_add, hp_eq] at hex
      dsimp only [cp, cm]
      rw [mul_comm (ENNReal.ofReal q) (ENNReal.ofReal (max (-a - b) 0)),
        mul_comm (ENNReal.ofReal q) (ENNReal.ofReal (max (b - -a) 0))] at hex
      exact hex

/-- **Unshifted integral formula for bounded nonnegative generators**: when `f ≥ 0` on `(0, ∞)`
with `f 1 = 0`, finite right-hand limit `f 0` at `0`, and finite asymptotic slope `c`,
`csiszarFDiv f μ ν` for equal-mass finite measures equals the unshifted `ENNReal.ofReal` integral
against any `σ`-finite dominating measure `ξ`. -/
theorem csiszarFDiv_eq_lintegral_of_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hnonneg : ∀ t > 0, 0 ≤ f t) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {c : ℝ} (hc : Tendsto (fun u : ℝ ↦ f u / u) atTop (𝓝 c))
    {μ ν ξ : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ]
    (hmass : μ Set.univ = ν Set.univ) (hμξ : μ ≪ ξ) (hνξ : ν ≪ ξ) :
    csiszarFDiv f μ ν = ∫⁻ x, ENNReal.ofReal (
      let p := (μ.rnDeriv ξ x).toReal
      let q := (ν.rnDeriv ξ x).toReal
      if 0 < q then (if 0 < p then q * f (p / q) else q * f 0)
      else p * c) ∂ξ := by
  have ha0 : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ f t := fun t ht ↦ by simpa using hnonneg t ht
  have ha : ∀ t > 0, fDivSubgrad f * (t - 1) ≤ f t := fun _ ht ↦ fDivSubgrad_spec hf hf1 ht
  have h0_f : fDivShifted f 0 0 = ENNReal.ofReal (f 0) := by
    have hev : fDivShifted f 0 =ᶠ[𝓝[>] 0] fun t ↦ ENNReal.ofReal (f t) :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by
        rw [fDivShifted_of_pos f 0 ht, zero_mul, sub_zero]
    exact tendsto_nhds_unique ((continuousOn_fDivShifted hf hf1 ha0 0
      (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self) |>.congr' hev)
      ((ENNReal.continuous_ofReal.tendsto (f 0)).comp hcont0)
  have h0_dual : fDivShifted (fDivDual f) 0 0 = ENNReal.ofReal c := by
    have hdual_cont : Tendsto (fDivDual f) (𝓝[>] 0) (𝓝 c) :=
      (hc.comp tendsto_inv_nhdsGT_zero).congr' (eventually_nhdsWithin_of_forall fun t _ ↦ by
        dsimp only [Function.comp_apply, fDivDual]; rw [div_eq_inv_mul, inv_inv])
    have hev : fDivShifted (fDivDual f) 0 =ᶠ[𝓝[>] 0] fun t ↦ ENNReal.ofReal (fDivDual f t) :=
      eventually_nhdsWithin_of_forall fun t ht ↦ by
        rw [fDivShifted_of_pos _ _ ht, zero_mul, sub_zero]
    have hdual0 : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ fDivDual f t := fun t ht ↦ by
      simpa using fDivDual_subgrad_le ha0 ht
    exact tendsto_nhds_unique ((continuousOn_fDivShifted (convexOn_fDivDual hf) (fDivDual_one hf1)
      hdual0 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      |>.congr' hev) ((ENNReal.continuous_ofReal.tendsto c).comp hdual_cont)
  rw [csiszarFDiv_eq_lintegral_of_ac hf hμξ hνξ]
  set p : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  set q : α → ℝ := fun x ↦ (ν.rnDeriv ξ x).toReal
  set H : α → ℝ≥0∞ := fun x ↦
    if 0 < q x then ENNReal.ofReal (q x) * fDivShifted f 0 (p x / q x)
    else ENNReal.ofReal (p x) * fDivShifted (fDivDual f) 0 0
  have hp_m : Measurable p := (μ.measurable_rnDeriv ξ).ennreal_toReal
  have hq_m : Measurable q := (ν.measurable_rnDeriv ξ).ennreal_toReal
  have hFm : Measurable fun x ↦ csiszarPerspective f (p x) (q x) :=
    (measurable_csiszarPerspective hf).comp (hp_m.prodMk hq_m)
  have hHm : Measurable H := Measurable.ite (measurableSet_lt measurable_const hq_m)
    ((ENNReal.measurable_ofReal.comp hq_m).mul
      ((measurable_fDivShifted hf 0).comp (hp_m.div hq_m)))
    ((ENNReal.measurable_ofReal.comp hp_m).mul measurable_const)
  set a := fDivSubgrad f; set cp := max a 0; set cm := max (-a) 0
  have hpersp_H : ∫⁻ x, csiszarPerspective f (p x) (q x) ∂ξ = ∫⁻ x, H x ∂ξ := by
    refine lintegral_exchange_of_eq_mass hmass hμξ hνξ hFm hHm cp cm fun x ↦ ?_
    have hp : 0 ≤ p x := ENNReal.toReal_nonneg; have hq : 0 ≤ q x := ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hq with hq0 | hq_pos
    · have hqx0 : q x = 0 := hq0.symm
      change csiszarPerspective f (p x) (q x) + ENNReal.ofReal cp * ENNReal.ofReal (p x) +
          ENNReal.ofReal cm * ENNReal.ofReal (q x) =
        H x + ENNReal.ofReal cm * ENNReal.ofReal (p x) +
          ENNReal.ofReal cp * ENNReal.ofReal (q x)
      rw [hqx0, ENNReal.ofReal_zero, mul_zero, mul_zero, add_zero, add_zero,
        csiszarPerspective_of_nonpos f (p x) le_rfl, fDivRecession_eq_fDivShifted_dual hf hf1]
      dsimp only [H]; rw [hqx0, ite_eq_right (lt_irrefl (0 : ℝ))]
      have hna : ∀ t > 0, (-a) * (t - 1) ≤ fDivDual f t := fun _ ht ↦ fDivDual_subgrad_le ha ht
      have h0d : ∀ t > 0, (0 : ℝ) * (t - 1) ≤ fDivDual f t := fun _ ht ↦ by
        simpa using fDivDual_subgrad_le ha0 ht
      have hex := congrArg (ENNReal.ofReal (p x) * ·) (fDivShifted_add_subgrad_exchange
        (convexOn_fDivDual hf) (fDivDual_one hf1) hna h0d le_rfl)
      have hcm' : max (-a - 0) 0 = cm := by dsimp [cm]; ring_nf
      have hcp' : max (0 - -a) 0 = cp := by dsimp [cp]; ring_nf
      simp only [hcm', hcp', mul_add, ENNReal.ofReal_zero, mul_zero, add_zero] at hex
      rw [mul_comm (ENNReal.ofReal cm), mul_comm (ENNReal.ofReal cp)]; exact hex
    · rw [csiszarPerspective_of_pos f (p x) hq_pos, fDivIntegrand_def]
      dsimp only [H]; rw [ite_eq_left hq_pos]
      have hex := congrArg (ENNReal.ofReal (q x) * ·)
        (fDivShifted_add_subgrad_exchange hf hf1 ha ha0 (div_nonneg hp hq_pos.le))
      have hp_eq : ∀ d : ℝ,
          ENNReal.ofReal (q x) * (ENNReal.ofReal d * ENNReal.ofReal (p x / q x)) =
            ENNReal.ofReal d * ENNReal.ofReal (p x) := fun d ↦ by
        rw [mul_left_comm, ← ENNReal.ofReal_mul hq_pos.le, mul_div_cancel₀ _ hq_pos.ne', mul_comm]
      have hcp' : max (a - 0) 0 = cp := by dsimp [cp]; ring_nf
      have hcm' : max (0 - a) 0 = cm := by dsimp [cm]; ring_nf
      simp only [hcp', hcm', mul_add, hp_eq] at hex
      rw [mul_comm (ENNReal.ofReal (q x)) (ENNReal.ofReal cm),
        mul_comm (ENNReal.ofReal (q x)) (ENNReal.ofReal cp)] at hex
      exact hex
  rw [hpersp_H]; refine lintegral_congr fun x ↦ ?_
  have hp : 0 ≤ p x := ENNReal.toReal_nonneg; dsimp only [H]
  by_cases hq_pos : 0 < q x
  · rw [ite_eq_left hq_pos]; change ENNReal.ofReal (q x) * fDivShifted f 0 (p x / q x) =
      ENNReal.ofReal (if 0 < q x then (if 0 < p x then q x * f (p x / q x) else q x * f 0)
      else p x * c)
    rw [ite_eq_left hq_pos]
    rcases hp.eq_or_lt with hp0 | hp_pos
    · rw [← hp0, zero_div, h0_f, ite_eq_right (lt_irrefl (0 : ℝ)), ENNReal.ofReal_mul hq_pos.le]
    · rw [ite_eq_left hp_pos, fDivShifted_of_pos f 0 (div_pos hp_pos hq_pos), zero_mul, sub_zero,
        ← ENNReal.ofReal_mul hq_pos.le]
  · rw [ite_eq_right hq_pos]; change ENNReal.ofReal (p x) * fDivShifted (fDivDual f) 0 0 =
      ENNReal.ofReal (if 0 < q x then (if 0 < p x then q x * f (p x / q x) else q x * f 0)
      else p x * c)
    rw [ite_eq_right hq_pos, h0_dual, ← ENNReal.ofReal_mul hp]

end Divergence

/-! ### Unconditional bridges to canonical divergences -/

section Bridges

variable {α : Type*} [MeasurableSpace α]

private lemma fDivSubgrad_mul_log : fDivSubgrad (fun t : ℝ ↦ t * Real.log t) = 1 := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.log t) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).fun_mul (Real.hasDerivAt_log one_ne_zero)
  exact fDivSubgrad_eq_of_hasDerivAt hcvx hd

private lemma fDivRecession_mul_log : fDivRecession (fun t : ℝ ↦ t * Real.log t) = ⊤ := by
  rw [fDivRecession_def, fDivSubgrad_mul_log]
  by_contra hne_top
  set M := (⨆ t : Set.Ioi (1 : ℝ),
    ENNReal.ofReal ((t * Real.log t - 1 * (t - 1)) / (t - 1))).toReal
  let t₀ : ℝ := Real.exp (max 0 M + 2)
  have ht₀ : 1 < t₀ := Real.one_lt_exp_iff.mpr (by positivity)
  have hle : ENNReal.ofReal ((t₀ * Real.log t₀ - 1 * (t₀ - 1)) / (t₀ - 1)) ≤
      ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal ((t * Real.log t - 1 * (t - 1)) / (t - 1)) :=
    le_iSup (fun t : Set.Ioi (1 : ℝ) ↦
      ENNReal.ofReal ((t * Real.log t - 1 * (t - 1)) / (t - 1))) ⟨t₀, ht₀⟩
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
  have hlog : Real.log t₀ = max 0 M + 2 := Real.log_exp _
  have hgt : max 0 M + 1 ≤ (t₀ * Real.log t₀ - 1 * (t₀ - 1)) / (t₀ - 1) := by
    rw [le_div_iff₀ (sub_pos.mpr ht₀), hlog]
    nlinarith [le_max_left (0 : ℝ) M]
  linarith [le_max_right (0 : ℝ) M]

/-- **Forward Kullback–Leibler bridge**: for any probability measures `μ` and `ν`,
`csiszarFDiv (fun t ↦ t * Real.log t) μ ν = klDiv μ ν` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_mul_log (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ t * Real.log t) μ ν = klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  · rw [csiszarFDiv_of_ac _ hμν, fDiv_mul_log μ ν]
  · have hsing_ne : (μ.singularPart ν) Set.univ ≠ 0 := by
      simp only [ne_eq, Measure.measure_univ_eq_zero]
      exact mt (Measure.singularPart_eq_zero μ ν).mp hμν
    rw [csiszarFDiv_def, fDivRecession_mul_log, ENNReal.top_mul hsing_ne, add_top,
      klDiv_of_not_ac hμν]

/-- **Reverse Kullback–Leibler bridge**: for any probability measures `μ` and `ν`, Csiszár's
$f$-divergence generated by `t ↦ -Real.log t` coincides unconditionally with `klDiv ν μ` (without
requiring `μ ≪ ν`). -/
theorem csiszarFDiv_neg_log (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ -Real.log t) μ ν = klDiv ν μ := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hdual : fDivDual (fun t : ℝ ↦ t * Real.log t) = fun t : ℝ ↦ -Real.log t := by
    ext t; by_cases ht : t = 0 <;> simp [fDivDual, ht, Real.log_inv]
  rw [← hdual, csiszarFDiv_dual hcvx (by simp) (by simp), csiszarFDiv_mul_log]

private lemma fDivSubgrad_abs_sub_one_div_two :
    fDivSubgrad (fun t : ℝ ↦ |t - 1| / 2) = -1 / 2 := by
  rw [fDivSubgrad_def]
  have himg : ((fun t : ℝ ↦ (|(1 : ℝ) - 1| / 2 - |t - 1| / 2) / (1 - t)) '' Set.Ioo 0 1) =
      {-1 / 2} := by
    ext y; simp only [mem_image, mem_Ioo, mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [h]; norm_num⟩⟩
    rintro ⟨t, ⟨_, ht1⟩, rfl⟩
    rw [sub_self, abs_zero, zero_div, zero_sub, abs_of_neg (sub_neg.mpr ht1)]
    field_simp [(sub_pos.mpr ht1).ne']; ring
  rw [himg, csSup_singleton]

private lemma fDivRecession_abs_sub_one_div_two :
    fDivRecession (fun t : ℝ ↦ |t - 1| / 2) = 1 := by
  rw [fDivRecession_def, fDivSubgrad_abs_sub_one_div_two]
  have hconst : ∀ t : Set.Ioi (1 : ℝ),
      ENNReal.ofReal ((|(t : ℝ) - 1| / 2 - (-1 / 2) * ((t : ℝ) - 1)) / ((t : ℝ) - 1)) = 1 := by
    intro t; have ht1 : 0 < (t : ℝ) - 1 := sub_pos.mpr t.property; rw [abs_of_pos ht1]
    rw [show (((t : ℝ) - 1) / 2 - (-1 / 2) * ((t : ℝ) - 1)) / ((t : ℝ) - 1) = 1 by
      field_simp [ht1.ne']; ring, ENNReal.ofReal_one]
  simp_rw [hconst]; have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, by norm_num⟩⟩; exact ciSup_const

private lemma fDivIntegrand_abs_sub_one_div_two {t : ℝ} (ht : 0 ≤ t) :
    fDivIntegrand (fun s : ℝ ↦ |s - 1| / 2) t = ENNReal.ofReal (max 0 (t - 1)) := by
  rw [fDivIntegrand_def, fDivSubgrad_abs_sub_one_div_two]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [fDivShifted_of_nonpos _ (-1 / 2) le_rfl,
      max_eq_left (by norm_num : (0 : ℝ) - 1 ≤ 0), ENNReal.ofReal_zero]
    refine le_antisymm (iSup_le fun s ↦ ?_) bot_le
    rw [abs_of_neg (sub_neg.mpr s.property.2)]
    rw [show -((s : ℝ) - 1) / 2 - (-1 / 2) * ((s : ℝ) - 1) = 0 by ring, ENNReal.ofReal_zero]
  · rw [fDivShifted_of_pos _ (-1 / 2) ht_pos]; congr 1
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [abs_of_nonpos (sub_nonpos.mpr ht1), max_eq_left (sub_nonpos.mpr ht1)]; ring
    · rw [abs_of_pos (sub_pos.mpr ht1), max_eq_right (sub_pos.mpr ht1).le]; ring

/-- **Total-variation bridge**: for any probability measures `μ` and `ν`, Csiszár's $f$-divergence
generated by `t ↦ |t - 1| / 2` equals `etvDist μ ν / 2` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_abs_sub_one_div_two (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ |t - 1| / 2) μ ν = etvDist μ ν / 2 := by
  set r : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hr_int : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have hmax_int : Integrable (fun x ↦ max 0 (r x - 1)) ν :=
    (integrable_const (0 : ℝ)).sup (hr_int.sub (integrable_const 1))
  have habs_int : Integrable (fun x ↦ |1 - r x|) ν := ((integrable_const (1 : ℝ)).sub hr_int).abs
  have hlint : ∫⁻ x, fDivIntegrand (fun s : ℝ ↦ |s - 1| / 2) (r x) ∂ν =
      ENNReal.ofReal (∫ x, max 0 (r x - 1) ∂ν) := by
    rw [lintegral_congr fun _ ↦ fDivIntegrand_abs_sub_one_div_two ENNReal.toReal_nonneg,
      ofReal_integral_eq_lintegral_ofReal hmax_int (ae_of_all _ fun _ ↦ le_max_left 0 _)]
  have hpt : ∀ x, 2 * max 0 (r x - 1) = (|1 - r x| + r x) - 1 := fun x ↦ by
    rcases le_or_gt (r x) 1 with hle | hgt
    · rw [max_eq_left (sub_nonpos.mpr hle), abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_right (sub_pos.mpr hgt).le, abs_of_neg (sub_neg.mpr hgt)]; ring
  have hint_eq : 2 * ∫ x, max 0 (r x - 1) ∂ν =
      ∫ x, |1 - r x| ∂ν - (μ.singularPart ν).real Set.univ := by
    have h1 := integral_congr_ae (ae_of_all ν hpt); rw [integral_const_mul] at h1
    have hsub := integral_sub (μ := ν) (habs_int.add hr_int) (integrable_const (1 : ℝ))
    have hadd := integral_add habs_int hr_int
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [h1, hsub, hadd, integral_const, smul_eq_mul, mul_one,
      Measure.integral_toReal_rnDeriv', probReal_univ (μ := μ), probReal_univ (μ := ν)]; ring
  have htv_eq : ∫ x, max 0 (r x - 1) ∂ν + (μ.singularPart ν).real Set.univ = tvDist μ ν / 2 := by
    rw [tvDist_eq_integral_abs_rnDeriv_add_singularPart]; linarith
  rw [csiszarFDiv_def, hlint, fDivRecession_abs_sub_one_div_two, one_mul,
    ← ofReal_measureReal (μ := μ.singularPart ν) (s := Set.univ),
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ le_max_left 0 _) measureReal_nonneg,
    htv_eq, ENNReal.ofReal_div_of_pos zero_lt_two, ofReal_tvDist, ENNReal.ofReal_ofNat]

private lemma convexOn_sqrt_sub_one_sq :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (√t - 1) ^ 2) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hx0 : 0 ≤ x := hx.le; have hy0 : 0 ≤ y := hy.le
  have hconc := strictConcaveOn_sqrt.concaveOn.2 hx0 hy0 hu hv huv
  simp only [smul_eq_mul] at hconc ⊢
  have hexp {z : ℝ} (hz : 0 ≤ z) : (√z - 1) ^ 2 = z - 2 * √z + 1 := by
    rw [sub_sq, Real.sq_sqrt hz]; ring
  rw [hexp (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)), hexp hx0, hexp hy0]; linarith

private lemma fDivSubgrad_sqrt_sub_one_sq :
    fDivSubgrad (fun t : ℝ ↦ (√t - 1) ^ 2) = 0 :=
  fDivSubgrad_eq_of_hasDerivAt convexOn_sqrt_sub_one_sq <| by
    simpa using ((Real.hasDerivAt_sqrt one_ne_zero).sub_const 1).fun_pow 2

private lemma fDivRecession_sqrt_sub_one_sq :
    fDivRecession (fun t : ℝ ↦ (√t - 1) ^ 2) = 1 := by
  rw [fDivRecession_def, fDivSubgrad_sqrt_sub_one_sq]
  refine le_antisymm (iSup_le fun t ↦ ?_) (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  · have ht1 : (1 : ℝ) < t := t.property
    have hsqrt_gt : 1 < √(t : ℝ) := by rw [Real.lt_sqrt zero_le_one]; linarith
    have hdenom : (t : ℝ) - 1 = (√(t : ℝ) - 1) * (√(t : ℝ) + 1) := by
      nlinarith [Real.sq_sqrt (zero_le_one.trans ht1.le)]
    have hle : (((√(t : ℝ) - 1) ^ 2 - 0 * ((t : ℝ) - 1)) / ((t : ℝ) - 1)) ≤ 1 := by
      rw [zero_mul, sub_zero, hdenom, sq, mul_div_mul_left _ _ (sub_pos.mpr hsqrt_gt).ne',
        div_le_one (by linarith)]
      linarith
    simpa using ENNReal.ofReal_le_ofReal hle
  · let m : ℝ := max 2 (2 / (ε : ℝ) + 1)
    have hm2 : 2 ≤ m := le_max_left _ _; have hm_pos : 0 < m := by linarith
    have hm_add_pos : 0 < m + 1 := by linarith
    have hval : ((√(m ^ 2) - 1) ^ 2 - 0 * (m ^ 2 - 1)) / (m ^ 2 - 1) = (m - 1) / (m + 1) := by
      rw [Real.sqrt_sq hm_pos.le, zero_mul, sub_zero, show m ^ 2 - 1 = (m - 1) * (m + 1) by ring]
      field_simp [show m - 1 ≠ 0 by linarith, hm_add_pos.ne']
    have hε_bound : 2 / (m + 1) ≤ (ε : ℝ) := by
      have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
      rw [div_le_iff₀ hm_add_pos]
      have hmul : 2 + (ε : ℝ) ≤ (ε : ℝ) * m := by
        calc 2 + (ε : ℝ) = (ε : ℝ) * (2 / (ε : ℝ) + 1) := by field_simp [hε_pos.ne']
          _ ≤ (ε : ℝ) * m := mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le
      nlinarith
    have hstep : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((m - 1) / (m + 1)) + ↑ε := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (div_nonneg (by linarith) hm_add_pos.le) (NNReal.coe_nonneg ε),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : 1 - 2 / (m + 1) = (m - 1) / (m + 1) := by field_simp [hm_add_pos.ne']; ring
      linarith
    have ht1 : (1 : ℝ) < m ^ 2 := by nlinarith
    exact hstep.trans (add_le_add_left (hval ▸ le_iSup (fun t : Set.Ioi (1 : ℝ) ↦
      ENNReal.ofReal (((√(t : ℝ) - 1) ^ 2 - 0 * ((t : ℝ) - 1)) / ((t : ℝ) - 1)))
      ⟨m ^ 2, ht1⟩) ↑ε)

/-- **Squared Hellinger bridge**: for any finite measures `μ` and `ν`, Csiszár's $f$-divergence
generated by `t ↦ (√t - 1) ^ 2` equals `ENNReal.ofReal (hellingerSq μ ν)` without assuming
`μ ≪ ν`. -/
theorem csiszarFDiv_sqrt_sub_one_sq (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ (√t - 1) ^ 2) μ ν = ENNReal.ofReal (hellingerSq μ ν) := by
  have hsh0 : fDivIntegrand (fun t : ℝ ↦ (√t - 1) ^ 2) 0 = 1 := by
    rw [fDivIntegrand_def, fDivSubgrad_sqrt_sub_one_sq, fDivShifted_of_nonpos _ 0 le_rfl]
    refine le_antisymm (iSup_le fun s ↦ ?_) ?_
    · have h0 : 0 < √(s : ℝ) := Real.sqrt_pos.mpr s.property.1
      have h1 : √(s : ℝ) < 1 := by simpa using Real.sqrt_lt_sqrt s.property.1.le s.property.2
      simpa using ENNReal.ofReal_le_ofReal (show (√(s : ℝ) - 1) ^ 2 - 0 * ((s : ℝ) - 1) ≤ 1 by
        nlinarith)
    · have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal ((√s - 1) ^ 2 - 0 * (s - 1)))
          (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous fun s : ℝ ↦ ENNReal.ofReal ((√s - 1) ^ 2 - 0 * (s - 1)) :=
          ENNReal.continuous_ofReal.comp (by fun_prop)
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦
        ENNReal.ofReal ((√(u : ℝ) - 1) ^ 2 - 0 * ((u : ℝ) - 1))) ⟨s, hs⟩
  have hpersp : ∀ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v),
      csiszarPerspective (fun t : ℝ ↦ (√t - 1) ^ 2) u v = ENNReal.ofReal ((√u - √v) ^ 2) := by
    intro u v hu hv
    rcases eq_or_lt_of_le hv with rfl | hv_pos
    · rw [csiszarPerspective_of_nonpos _ u le_rfl, fDivRecession_sqrt_sub_one_sq, mul_one,
        Real.sqrt_zero, sub_zero, Real.sq_sqrt hu]
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [csiszarPerspective_of_pos _ 0 hv_pos, zero_div, hsh0, mul_one, Real.sqrt_zero,
          zero_sub, neg_sq, Real.sq_sqrt hv_pos.le]
      · rw [csiszarPerspective_of_pos _ u hv_pos, fDivIntegrand_def, fDivSubgrad_sqrt_sub_one_sq,
          fDivShifted_of_pos _ 0 (div_pos hu_pos hv_pos), zero_mul, sub_zero,
          ← ENNReal.ofReal_mul hv_pos.le]
        congr 1; rw [Real.sqrt_div hu, sub_sq, sub_sq, div_pow]
        simp only [Real.sq_sqrt hu, Real.sq_sqrt hv_pos.le]
        field_simp [hv_pos.ne', (Real.sqrt_pos.mpr hv_pos).ne']
        linear_combination 2 * √u * Real.sq_sqrt hv_pos.le
  set ξ := μ + ν; set p : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  set q : α → ℝ := fun x ↦ (ν.rnDeriv ξ x).toReal
  have hint : Integrable (fun x ↦ (√(p x) - √(q x)) ^ 2) ξ := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ξ)).add
      (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ξ))).const_mul 2).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (√(p x) - √(q x)) ^ 2 ≤ 2 * (p x + q x)
    have hsum : (√(p x) - √(q x)) ^ 2 + (√(p x) + √(q x)) ^ 2 = 2 * (p x + q x) := by
      rw [sub_sq, add_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
        Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    linarith [sq_nonneg (√(p x) + √(q x))]
  rw [csiszarFDiv_eq_lintegral_add convexOn_sqrt_sub_one_sq μ ν, hellingerSq_def,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun x ↦ hpersp ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma fDivSubgrad_sub_one_sq : fDivSubgrad (fun t : ℝ ↦ (t - 1) ^ 2) = 0 := by
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
    have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
      (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
    simp only [smul_eq_mul] at h ⊢
    rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h
  have hd : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) 0 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).sub_const 1).fun_pow 2
  exact fDivSubgrad_eq_of_hasDerivAt hcvx hd

private lemma fDivRecession_sub_one_sq : fDivRecession (fun t : ℝ ↦ (t - 1) ^ 2) = ⊤ := by
  rw [fDivRecession_def, fDivSubgrad_sub_one_sq]
  by_contra hne_top
  set M := (⨆ t : Set.Ioi (1 : ℝ),
    ENNReal.ofReal (((t - 1) ^ 2 - 0 * (t - 1)) / (t - 1))).toReal
  let t₀ : ℝ := max 0 M + 2
  have ht₀ : 1 < t₀ := by dsimp [t₀]; linarith [le_max_left (0 : ℝ) M]
  have hle : ENNReal.ofReal (((t₀ - 1) ^ 2 - 0 * (t₀ - 1)) / (t₀ - 1)) ≤
      ⨆ t : Set.Ioi (1 : ℝ), ENNReal.ofReal (((t - 1) ^ 2 - 0 * (t - 1)) / (t - 1)) :=
    le_iSup (fun t : Set.Ioi (1 : ℝ) ↦
      ENNReal.ofReal (((t - 1) ^ 2 - 0 * (t - 1)) / (t - 1))) ⟨t₀, ht₀⟩
  have hreal := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
  rw [zero_mul, sub_zero, sq, mul_div_cancel_right₀ _ (sub_pos.mpr ht₀).ne'] at hreal
  dsimp [t₀] at hreal
  linarith [le_max_right (0 : ℝ) M]

/-- **Pearson `χ²` bridge**: for any probability measures `μ` and `ν`, Csiszár's $f$-divergence
generated by `t ↦ (t - 1) ^ 2` coincides unconditionally with `chiSqDiv μ ν`. -/
theorem csiszarFDiv_sub_one_sq (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    csiszarFDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ ν = chiSqDiv μ ν := by
  by_cases hμν : μ ≪ ν
  · rw [csiszarFDiv_of_ac _ hμν, fDiv_sub_one_sq μ ν]
  · have hsing_ne : (μ.singularPart ν) Set.univ ≠ 0 := by
      simp only [ne_eq, Measure.measure_univ_eq_zero]
      exact mt (Measure.singularPart_eq_zero μ ν).mp hμν
    rw [csiszarFDiv_def, fDivRecession_sub_one_sq, ENNReal.top_mul hsing_ne, add_top,
      chiSqDiv_of_not_ac hμν]

end Bridges

/-! ### Unconditional data-processing inequalities and kernel decomposition -/

section DataProcessing

private lemma lintegral_finset_sup_affine_condExp_le {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {ξ : @Measure α m₀} [IsFiniteMeasure ξ]
    {R : α → ℝ} (hR : Integrable R ξ) {ι : Type*} :
    ∀ (S : Finset ι) (d e : ι → ℝ),
      ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (d i * (ξ[R | m] x) + e i))) ∂ξ ≤
        ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (d i * R x + e i))) ∂ξ := by
  intro S d e; classical
  have hreal_props : ∀ T : Finset ι,
      ∃ φ : ℝ → ℝ,
        (∀ t, ENNReal.ofReal (φ t) = T.sup fun i ↦ ENNReal.ofReal (max 0 (d i * t + e i))) ∧
        (∀ t, 0 ≤ φ t) ∧ ConvexOn ℝ Set.univ φ ∧ Continuous φ ∧ Integrable (φ ∘ R) ξ := by
    intro T; induction T using Finset.induction with
    | empty =>
        exact ⟨fun _ ↦ 0, by simp, fun _ ↦ le_rfl, convexOn_const 0 convex_univ,
          continuous_const, integrable_const 0⟩
    | @insert j U _ ih =>
        obtain ⟨ψ, hψ_eq, hψ_nn, hψ_cvx, hψ_cont, hψ_int⟩ := ih
        let g : ℝ → ℝ := fun t ↦ max 0 (d j * t + e j)
        have hg_cvx : ConvexOn ℝ Set.univ g := (convexOn_const 0 convex_univ).sup
          ⟨convex_univ, fun x _ y _ u v _ _ huv ↦ by
            simp only [smul_eq_mul]; exact le_of_eq (by linear_combination -e j * huv)⟩
        have hg_cont : Continuous g := by fun_prop
        have hg_int : Integrable (g ∘ R) ξ := by
          refine ((hR.abs.const_mul |d j|).add (integrable_const |e j|)).mono'
            (hg_cont.comp_aestronglyMeasurable hR.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
          rw [Function.comp_apply, Real.norm_of_nonneg (le_max_left 0 _)]
          change max 0 (d j * R x + e j) ≤ |d j| * |R x| + |e j|
          refine max_le (by positivity) ?_
          have h1 := le_abs_self (d j * R x); rw [abs_mul] at h1
          linarith [le_abs_self (e j)]
        refine ⟨fun t ↦ max (g t) (ψ t),
          fun t ↦ by rw [Finset.sup_insert, ENNReal.ofReal_max, hψ_eq t],
          fun t ↦ le_max_of_le_right (hψ_nn t), hg_cvx.sup hψ_cvx, hg_cont.max hψ_cont, ?_⟩
        refine (hg_int.add hψ_int).mono'
          ((hg_cont.max hψ_cont).comp_aestronglyMeasurable hR.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Function.comp_apply, Real.norm_of_nonneg (le_max_of_le_right (hψ_nn (R x)))]
        exact max_le (le_add_of_nonneg_right (hψ_nn (R x)))
          (le_add_of_nonneg_left (le_max_left 0 _))
  obtain ⟨φ, hφ_eq, hφ_nn, hφ_cvx, hφ_cont, hφ_int⟩ := hreal_props S
  have : SigmaFinite (ξ.trim hm) := by infer_instance
  have hjensen := ConvexOn.map_condExp_le_univ hm hφ_cvx hφ_cont.lowerSemicontinuous hR hφ_int
  have hφ_cond_int : Integrable (fun x ↦ φ (ξ[R | m] x)) ξ := by
    refine (integrable_condExp (μ := ξ) (m := m) (f := φ ∘ R)).mono
      (hφ_cont.comp_aestronglyMeasurable
        ((stronglyMeasurable_condExp (m := m) (μ := ξ) (f := R)).mono hm).aestronglyMeasurable) ?_
    filter_upwards [hjensen] with x hx
    rw [Real.norm_of_nonneg (hφ_nn _), Real.norm_eq_abs]; exact hx.trans (le_abs_self _)
  have hint_le : ∫ x, φ (ξ[R | m] x) ∂ξ ≤ ∫ x, (φ ∘ R) x ∂ξ :=
    (integral_mono_ae hφ_cond_int integrable_condExp hjensen).trans_eq (integral_condExp hm)
  have hconv {Y : α → ℝ} (hY : Integrable (fun x ↦ φ (Y x)) ξ) :
      ∫⁻ x, (S.sup fun i ↦ ENNReal.ofReal (max 0 (d i * Y x + e i))) ∂ξ =
        ENNReal.ofReal (∫ x, φ (Y x) ∂ξ) := by
    simp_rw [← hφ_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hY (ae_of_all _ fun _ ↦ hφ_nn _)).symm
  rw [hconv hφ_cond_int, hconv hφ_int]; exact ENNReal.ofReal_le_ofReal hint_le

private lemma aemeasurable_finset_sup_ennreal {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ S, AEMeasurable (g i) μ) :
    AEMeasurable (fun x ↦ S.sup fun i ↦ g i x) μ := by
  classical
  induction S using Finset.induction with
  | empty => simp [aemeasurable_const]
  | @insert j U _ ih =>
      rw [show (fun x ↦ (insert j U).sup fun i ↦ g i x) =
        fun x ↦ max (g j x) (U.sup fun i ↦ g i x) from funext fun _ ↦ Finset.sup_insert]
      exact (hg j (Finset.mem_insert_self j U)).max
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma lintegral_csiszarPerspective_condExp_le {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {ξ : @Measure α m₀} [IsFiniteMeasure ξ] {R : α → ℝ} (hR : Integrable R ξ)
    (hR_nn : ∀ᵐ x ∂ξ, 0 ≤ R x) (hR_le1 : ∀ᵐ x ∂ξ, R x ≤ 1) :
    ∫⁻ x, csiszarPerspective f (ξ[R | m] x) (1 - ξ[R | m] x) ∂ξ ≤
      ∫⁻ x, csiszarPerspective f (R x) (1 - R x) ∂ξ := by
  let Qpos := {q : ℚ // (0 : ℝ) < q}
  let b : Qpos → ℝ := fun q ↦ fDivRightSlope f (fDivSubgrad f) q
  let c : Qpos → ℝ := fun q ↦
    f q - fDivSubgrad f * ((q : ℝ) - 1) - fDivRightSlope f (fDivSubgrad f) q * q
  let d : Qpos → ℝ := fun q ↦ b q - c q
  have haff_eq : ∀ (q : Qpos) (t : ℝ), fDivRightSlope f (fDivSubgrad f) q * t +
      (f q - fDivSubgrad f * ((q : ℝ) - 1) - fDivRightSlope f (fDivSubgrad f) q * q) * (1 - t) =
      d q * t + c q :=
    fun q t ↦ by dsimp [d, b, c]; ring
  have hiSup_eq {Y : α → ℝ} (hY0 : ∀ᵐ x ∂ξ, 0 ≤ Y x) (hY1 : ∀ᵐ x ∂ξ, Y x ≤ 1) :
      (fun x ↦ csiszarPerspective f (Y x) (1 - Y x)) =ᵐ[ξ]
        fun x ↦ ⨆ S : Finset Qpos, S.sup fun q ↦ ENNReal.ofReal (max 0 (d q * Y x + c q)) := by
    filter_upwards [hY0, hY1] with x hx0 hx1
    rw [csiszarPerspective_eq_iSup_affine hf hf1 hx0 (sub_nonneg.mpr hx1)]
    simp_rw [haff_eq]; rw [iSup_eq_iSup_finset]
    exact iSup_congr fun S ↦ (Finset.sup_eq_iSup S _).symm
  have hce_le1 : ∀ᵐ x ∂ξ, ξ[R | m] x ≤ 1 := by
    have : SigmaFinite (ξ.trim hm) := by infer_instance
    filter_upwards [condExp_mono hR (integrable_const (1 : ℝ)) hR_le1] with x hx
    exact (congrFun (condExp_const (μ := ξ) hm (1 : ℝ)) x) ▸ hx
  rw [lintegral_congr_ae (hiSup_eq (condExp_nonneg hR_nn) hce_le1),
    lintegral_congr_ae (hiSup_eq hR_nn hR_le1)]
  have hdir : Directed (· ≤ ·) (fun S : Finset Qpos ↦ fun x ↦ S.sup fun q ↦
      ENNReal.ofReal (max 0 (d q * (ξ[R | m] x) + c q))) := by
    classical
    exact fun S₁ S₂ ↦ ⟨S₁ ∪ S₂, fun _ ↦ Finset.sup_mono Finset.subset_union_left,
      fun _ ↦ Finset.sup_mono Finset.subset_union_right⟩
  have hmeas : ∀ S : Finset Qpos, AEMeasurable
      (fun x ↦ S.sup fun q ↦ ENNReal.ofReal (max 0 (d q * (ξ[R | m] x) + c q))) ξ := fun S ↦
    aemeasurable_finset_sup_ennreal S fun q _ ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_const.max (((integrable_condExp (μ := ξ) (m := m) (f := R)).aemeasurable
        |>.const_mul (d q)).add_const (c q)))
  rw [lintegral_iSup_directed hmeas hdir]
  refine iSup_le fun S ↦ (lintegral_finset_sup_affine_condExp_le hm hR S d c).trans ?_
  exact lintegral_mono fun x ↦ le_iSup
    (fun T : Finset Qpos ↦ T.sup fun q ↦ ENNReal.ofReal (max 0 (d q * R x + c q))) S

private lemma rnDeriv_add_toReal_sum_eq_one {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∀ᵐ x ∂(μ + ν), (μ.rnDeriv (μ + ν) x).toReal + (ν.rnDeriv (μ + ν) x).toReal = 1 := by
  set ξ := μ + ν
  filter_upwards [Measure.rnDeriv_add' μ ν ξ, ξ.rnDeriv_self,
    μ.rnDeriv_ne_top ξ, ν.rnDeriv_ne_top ξ] with x hadd hself hμ_fin hν_fin
  rw [Pi.add_apply] at hadd
  rw [← ENNReal.toReal_add hμ_fin hν_fin, hadd.symm.trans hself, ENNReal.toReal_one]

/-- **Unconditional data-processing inequality for sub-`σ`-algebras**: for `f` convex on `(0, ∞)`
with `f 1 = 0`, finite measures `μ, ν` on `(α, m₀)`, and `hm : m ≤ m₀`,
`csiszarFDiv f (μ.trim hm) (ν.trim hm) ≤ csiszarFDiv f μ ν` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_trim_le {α : Type*} {m m₀ : MeasurableSpace α}
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : @Measure α m₀) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hm : m ≤ m₀) :
    @csiszarFDiv α m f (μ.trim hm) (ν.trim hm) ≤ csiszarFDiv f μ ν := by
  set ξ : @Measure α m₀ := μ + ν
  have hμξ : μ ≪ ξ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have htrim_add : @HAdd.hAdd (@Measure α m) (@Measure α m) (@Measure α m) _
      (μ.trim hm) (ν.trim hm) = ξ.trim hm := by
    refine @Measure.ext α m _ _ fun s hs ↦ ?_
    rw [FunLike.coe_add, Pi.add_apply, trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
      trim_measurableSet_eq hm hs, FunLike.coe_add, Pi.add_apply]
  have : @IsFiniteMeasure α m (μ.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ α m)]; exact measure_lt_top μ _⟩
  have : @IsFiniteMeasure α m (ν.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ α m)]; exact measure_lt_top ν _⟩
  have : @SigmaFinite α m (ξ.trim hm) := by infer_instance
  set R : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  have hsum : ∀ᵐ x ∂ξ, R x + (ν.rnDeriv ξ x).toReal = 1 := rnDeriv_add_toReal_sum_eq_one μ ν
  have hR_le1 : ∀ᵐ x ∂ξ, R x ≤ 1 :=
    hsum.mono fun x hx ↦ by linarith [ENNReal.toReal_nonneg (a := ν.rnDeriv ξ x)]
  have hsum_trim : ∀ᵐ x ∂(ξ.trim hm),
      (@Measure.rnDeriv α m (μ.trim hm) (ξ.trim hm) x).toReal +
        (@Measure.rnDeriv α m (ν.trim hm) (ξ.trim hm) x).toReal = 1 := by
    simpa [htrim_add] using @rnDeriv_add_toReal_sum_eq_one α m (μ.trim hm) (ν.trim hm) _ _
  have hcongr_trim : (fun x ↦ csiszarPerspective f
        ((@Measure.rnDeriv α m (μ.trim hm) (ξ.trim hm) x).toReal)
        ((@Measure.rnDeriv α m (ν.trim hm) (ξ.trim hm) x).toReal)) =ᵐ[ξ.trim hm]
      fun x ↦ csiszarPerspective f (ξ[R | m] x) (1 - ξ[R | m] x) := by
    filter_upwards [toReal_rnDeriv_trim hm hμξ, hsum_trim] with x hx hxs
    have hq : (@Measure.rnDeriv α m (ν.trim hm) (ξ.trim hm) x).toReal = 1 - ξ[R | m] x := by
      linarith
    rw [hx, hq]
  have hmeas_m : Measurable[m] (fun x ↦ csiszarPerspective f (ξ[R | m] x) (1 - ξ[R | m] x)) :=
    (measurable_csiszarPerspective hf).comp (stronglyMeasurable_condExp.measurable.prodMk
      (measurable_const.sub stronglyMeasurable_condExp.measurable))
  have hcongr_full : (fun x ↦ csiszarPerspective f (R x) ((ν.rnDeriv ξ x).toReal)) =ᵐ[ξ]
      fun x ↦ csiszarPerspective f (R x) (1 - R x) :=
    hsum.mono fun x hx ↦ by dsimp only; rw [show (ν.rnDeriv ξ x).toReal = 1 - R x by linarith]
  rw [@csiszarFDiv_eq_lintegral_add α m f hf (μ.trim hm) (ν.trim hm), htrim_add,
    lintegral_congr_ae hcongr_trim, lintegral_trim hm hmeas_m,
    csiszarFDiv_eq_lintegral_add hf μ ν, lintegral_congr_ae hcongr_full]
  exact lintegral_csiszarPerspective_condExp_le hm hf hf1 Measure.integrable_toReal_rnDeriv
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hR_le1

/-- **Unconditional data-processing inequality for measurable maps**: for `f` convex on `(0, ∞)`
with `f 1 = 0`, finite measures `μ, ν`, and measurable `g : α → β`,
`csiszarFDiv f (μ.map g) (ν.map g) ≤ csiszarFDiv f μ ν` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : α → β} (hg : Measurable g) :
    csiszarFDiv f (μ.map g) (ν.map g) ≤ csiszarFDiv f μ ν := by
  set ξ := μ + ν
  have hμξ : μ ≪ ξ := Measure.absolutelyContinuous_of_le (le_add_of_nonneg_right bot_le)
  have hmap_add : μ.map g + ν.map g = ξ.map g := (Measure.map_add μ ν hg).symm
  set R : α → ℝ := fun x ↦ (μ.rnDeriv ξ x).toReal
  have hsum : ∀ᵐ x ∂ξ, R x + (ν.rnDeriv ξ x).toReal = 1 := rnDeriv_add_toReal_sum_eq_one μ ν
  have hR_le1 : ∀ᵐ x ∂ξ, R x ≤ 1 :=
    hsum.mono fun x hx ↦ by linarith [ENNReal.toReal_nonneg (a := ν.rnDeriv ξ x)]
  have hmeas_map : Measurable (fun y ↦ csiszarPerspective f
      (((μ.map g).rnDeriv (ξ.map g) y).toReal) (((ν.map g).rnDeriv (ξ.map g) y).toReal)) :=
    (measurable_csiszarPerspective hf).comp
      ((((μ.map g).measurable_rnDeriv (ξ.map g)).ennreal_toReal).prodMk
        (((ν.map g).measurable_rnDeriv (ξ.map g)).ennreal_toReal))
  have hsum_map : ∀ᵐ x ∂ξ, ((μ.map g).rnDeriv (ξ.map g) (g x)).toReal +
      ((ν.map g).rnDeriv (ξ.map g) (g x)).toReal = 1 := ae_of_ae_map hg.aemeasurable <| by
    simpa [hmap_add] using rnDeriv_add_toReal_sum_eq_one (μ.map g) (ν.map g)
  have hcongr_map : (fun x ↦ csiszarPerspective f
        (((μ.map g).rnDeriv (ξ.map g) (g x)).toReal) (((ν.map g).rnDeriv (ξ.map g) (g x)).toReal))
      =ᵐ[ξ] fun x ↦ csiszarPerspective f
        (ξ[R | MeasurableSpace.comap g ‹MeasurableSpace β›] x)
        (1 - ξ[R | MeasurableSpace.comap g ‹MeasurableSpace β›] x) := by
    filter_upwards [toReal_rnDeriv_map hμξ hg, hsum_map] with x hx hxs
    have hq : ((ν.map g).rnDeriv (ξ.map g) (g x)).toReal =
        1 - ξ[R | MeasurableSpace.comap g ‹MeasurableSpace β›] x := by dsimp only [R]; linarith
    dsimp only [R] at hx ⊢; rw [hx, hq]
  have hcongr_full : (fun x ↦ csiszarPerspective f (R x) ((ν.rnDeriv ξ x).toReal)) =ᵐ[ξ]
      fun x ↦ csiszarPerspective f (R x) (1 - R x) :=
    hsum.mono fun x hx ↦ by dsimp only; rw [show (ν.rnDeriv ξ x).toReal = 1 - R x by linarith]
  rw [csiszarFDiv_eq_lintegral_add hf (μ.map g) (ν.map g), hmap_add,
    lintegral_map hmeas_map hg, lintegral_congr_ae hcongr_map,
    csiszarFDiv_eq_lintegral_add hf μ ν, lintegral_congr_ae hcongr_full]
  exact lintegral_csiszarPerspective_condExp_le hg.comap_le hf hf1
    Measure.integrable_toReal_rnDeriv (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hR_le1

/-- **Markov-kernel isometric dilation**: for `f` convex on `(0, ∞)`, finite measures `μ, ν`, and
Markov kernel `κ`, `csiszarFDiv f (μ ⊗ₘ κ) (ν ⊗ₘ κ) = csiszarFDiv f μ ν`. -/
theorem csiszarFDiv_compProd_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (κ : Kernel α β) [IsMarkovKernel κ] :
    csiszarFDiv f (μ ⊗ₘ κ) (ν ⊗ₘ κ) = csiszarFDiv f μ ν := by
  set ξ := μ + ν; set Ξ := ξ ⊗ₘ κ
  have hΞ_eq : (μ ⊗ₘ κ) + (ν ⊗ₘ κ) = Ξ := (Measure.compProd_add_left μ ν κ).symm
  have hmeas : Measurable (fun a ↦
      csiszarPerspective f ((μ.rnDeriv ξ a).toReal) ((ν.rnDeriv ξ a).toReal)) :=
    (measurable_csiszarPerspective hf).comp
      (((μ.measurable_rnDeriv ξ).ennreal_toReal).prodMk ((ν.measurable_rnDeriv ξ).ennreal_toReal))
  have hcongr : (fun z : α × β ↦ csiszarPerspective f
      (((μ ⊗ₘ κ).rnDeriv Ξ z).toReal) (((ν ⊗ₘ κ).rnDeriv Ξ z).toReal)) =ᵐ[Ξ]
      fun z : α × β ↦
        csiszarPerspective f ((μ.rnDeriv ξ z.1).toReal) ((ν.rnDeriv ξ z.1).toReal) := by
    filter_upwards [rnDeriv_measure_compProd_left μ ξ κ, rnDeriv_measure_compProd_left ν ξ κ]
      with z hzμ hzν; rw [hzμ, hzν]
  rw [csiszarFDiv_eq_lintegral_add hf (μ ⊗ₘ κ) (ν ⊗ₘ κ), hΞ_eq, lintegral_congr_ae hcongr,
    ← lintegral_map hmeas measurable_fst, show Ξ.map Prod.fst = ξ from Measure.fst_compProd ξ κ,
    ← csiszarFDiv_eq_lintegral_add hf μ ν]

/-- **Product-measure right invariance**: for `f` convex on `(0, ∞)`, finite measures `μ, ν`, and
any probability measure `ρ`, `csiszarFDiv f (μ.prod ρ) (ν.prod ρ) = csiszarFDiv f μ ν`. -/
theorem csiszarFDiv_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (ρ : Measure β) [IsProbabilityMeasure ρ] :
    csiszarFDiv f (μ.prod ρ) (ν.prod ρ) = csiszarFDiv f μ ν := by
  rw [← Measure.compProd_const, ← Measure.compProd_const,
    csiszarFDiv_compProd_left hf μ ν (Kernel.const α ρ)]

/-- **Unconditional data-processing inequality for Markov kernels**: for `f` convex on `(0, ∞)`
with `f 1 = 0`, finite measures `μ, ν`, and Markov kernel `κ`,
`csiszarFDiv f (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ csiszarFDiv f μ ν` without assuming `μ ≪ ν`. -/
theorem csiszarFDiv_comp_right_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    csiszarFDiv f (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ csiszarFDiv f μ ν := by
  rw [← Measure.snd_compProd μ κ, ← Measure.snd_compProd ν κ, Measure.snd, Measure.snd]
  exact (csiszarFDiv_map_le hf hf1 (μ ⊗ₘ κ) (ν ⊗ₘ κ) measurable_snd).trans_eq
    (csiszarFDiv_compProd_left hf μ ν κ)

/-- **Blackwell mutual-kernel invariance**: if Markov kernels `κ₁` and `κ₂` map `(μ, ν)` to
`(μ', ν')` and `(μ', ν')` back to `(μ, ν)`, then `csiszarFDiv f μ' ν' = csiszarFDiv f μ ν`. -/
theorem csiszarFDiv_eq_of_mutual_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {μ' ν' : Measure β} [IsFiniteMeasure μ'] [IsFiniteMeasure ν']
    {κ₁ : Kernel α β} [IsMarkovKernel κ₁] {κ₂ : Kernel β α} [IsMarkovKernel κ₂]
    (hμ₁ : κ₁ ∘ₘ μ = μ') (hν₁ : κ₁ ∘ₘ ν = ν')
    (hμ₂ : κ₂ ∘ₘ μ' = μ) (hν₂ : κ₂ ∘ₘ ν' = ν) :
    csiszarFDiv f μ' ν' = csiszarFDiv f μ ν :=
  le_antisymm (hμ₁ ▸ hν₁ ▸ csiszarFDiv_comp_right_le hf hf1 μ ν κ₁)
    (hμ₂ ▸ hν₂ ▸ csiszarFDiv_comp_right_le hf hf1 μ' ν' κ₂)

/-- **Measurability of fiberwise Csiszár $f$-divergences**: when `(α, β)` satisfies
`CountableOrCountablyGenerated α β` and `f` is convex on `(0, ∞)`, `a ↦ csiszarFDiv f (κ a) (η a)`
is measurable for any finite kernels `κ, η : Kernel α β`. -/
@[fun_prop]
theorem measurable_csiszarFDiv_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Measurable (fun a ↦ csiszarFDiv f (κ a) (η a)) := by
  have h1 : Measurable (fun a ↦ ∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) := by
    have heq : (fun a ↦ ∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) =
        fun a ↦ ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂(η a) := by
      ext a; refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      rw [hb]
    rw [heq]; exact (((measurable_fDivIntegrand hf).comp
      (Kernel.measurable_rnDeriv κ η).ennreal_toReal).lintegral_kernel_prod_right')
  have h2 : Measurable (fun a ↦ fDivRecession f * ((κ a).singularPart (η a)) Set.univ) := by
    simp_rw [← Kernel.singularPart_eq_singularPart_measure]
    exact ((Kernel.singularPart κ η).measurable_coe MeasurableSet.univ).const_mul _
  simp_rw [csiszarFDiv_def]; exact h1.add h2

/-- **Conditional / prior-mixture decomposition of Csiszár $f$-divergence**: for finite measure
`μ` on `α` and finite kernels `κ, η : Kernel α β` under `CountableOrCountablyGenerated α β`,
`csiszarFDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, csiszarFDiv f (κ a) (η a) ∂μ`. -/
theorem csiszarFDiv_compProd_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β) [IsFiniteKernel κ] [IsFiniteKernel η] :
    csiszarFDiv f (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, csiszarFDiv f (κ a) (η a) ∂μ := by
  have hm_int : Measurable (fun p : α × β ↦ fDivIntegrand f (κ.rnDeriv η p.1 p.2).toReal) :=
    (measurable_fDivIntegrand hf).comp (Kernel.measurable_rnDeriv κ η).ennreal_toReal
  have hint_ac : ∫⁻ p, fDivIntegrand f (((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η) =
      ∫⁻ a, (∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) ∂μ := by
    rw [lintegral_congr_ae ((rnDeriv_measure_compProd_right μ κ η).mono fun p hp ↦ by rw [hp]),
      Measure.lintegral_compProd hm_int]
    refine lintegral_congr fun a ↦ lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
    rw [hb]
  have hsing_decomp : μ ⊗ₘ κ =
      μ ⊗ₘ κ.singularPart η + (μ ⊗ₘ η).withDensity (fun p ↦ κ.rnDeriv η p.1 p.2) := by
    conv_lhs => rw [← Kernel.rnDeriv_add_singularPart κ η]
    rw [Measure.compProd_add_right, add_comm,
      Measure.compProd_withDensity (Kernel.measurable_rnDeriv κ η)]
  have hsing_perp : μ ⊗ₘ κ.singularPart η ⟂ₘ μ ⊗ₘ η :=
    Measure.MutuallySingular.compProd_of_right μ μ
      (.of_forall <| Kernel.mutuallySingular_singularPart κ η)
  have hsing_eq : (μ ⊗ₘ κ).singularPart (μ ⊗ₘ η) = μ ⊗ₘ κ.singularPart η :=
    (Measure.eq_singularPart (Kernel.measurable_rnDeriv κ η) hsing_perp hsing_decomp).symm
  have hint_sing : fDivRecession f * ((μ ⊗ₘ κ).singularPart (μ ⊗ₘ η)) Set.univ =
      ∫⁻ a, fDivRecession f * ((κ a).singularPart (η a)) Set.univ ∂μ := by
    rw [hsing_eq, Measure.compProd_apply MeasurableSet.univ]; simp only [preimage_univ]
    rw [← lintegral_const_mul _ ((Kernel.singularPart κ η).measurable_coe MeasurableSet.univ)]
    refine lintegral_congr fun a ↦ by simp [Kernel.singularPart_eq_singularPart_measure]
  have hm_a1 :
      Measurable (fun a ↦ ∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) := by
    have heq : (fun a ↦ ∫⁻ b, fDivIntegrand f ((κ a).rnDeriv (η a) b).toReal ∂(η a)) =
        fun a ↦ ∫⁻ b, fDivIntegrand f (κ.rnDeriv η a b).toReal ∂(η a) := by
      ext a; refine lintegral_congr_ae ?_
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b hb
      rw [hb]
    rw [heq]; exact hm_int.lintegral_kernel_prod_right'
  rw [csiszarFDiv_def, hint_ac, hint_sing, ← lintegral_add_left hm_a1]
  exact lintegral_congr fun _ ↦ (csiszarFDiv_def _ _ _).symm

/-- **Prior-mixture decomposition against a constant reference measure**: for finite measure `μ` on
`α`, finite kernel `κ : Kernel α β`, and finite measure `Q` on `β` under
`CountableOrCountablyGenerated α β`,
`csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, csiszarFDiv f (κ a) Q ∂μ`. -/
theorem csiszarFDiv_compProd_const_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (μ : Measure α) [IsFiniteMeasure μ] (κ : Kernel α β) [IsFiniteKernel κ]
    (Q : Measure β) [IsFiniteMeasure Q] :
    csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) = ∫⁻ a, csiszarFDiv f (κ a) Q ∂μ := by
  rw [← Measure.compProd_const, csiszarFDiv_compProd_right hf μ κ (Kernel.const α Q)]; simp

end DataProcessing

/-! ### Non-absolutely-continuous Bernoulli witnesses on `Bool` -/

section Witnesses

/-- **Finite Csiszár reverse-KL witness without absolute continuity on `Bool`**: for
`P = Ber(true, false, 1 / 2)` and `Q = Ber(true, false, 1) = Measure.dirac true`, one has
`¬ P ≪ Q`, `fDiv (fun t ↦ -Real.log t) P Q = ⊤`, whereas
`csiszarFDiv (fun t ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2)` is strictly positive and
finite. -/
theorem csiszarFDiv_neg_log_bernoulli_half_one :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false 1
    Q = Measure.dirac true ∧
      ¬ P ≪ Q ∧
      fDiv (fun t : ℝ ↦ -Real.log t) P Q = ⊤ ∧
      csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2) ∧
      0 < csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q ∧
      csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q < ⊤ := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false 1
  have hQ_dirac : Q = Measure.dirac true := bernoulliMeasure_one true false
  have hP_false : P {false} ≠ 0 := by
    have hreal : P.real {false} = 1 / 2 := by
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
        (by simp) rfl]
      norm_num [p]
    rw [← ofReal_measureReal (μ := P) (s := {false}), hreal]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hnot_ac : ¬ P ≪ Q := fun hac ↦
    hP_false (hac (by rw [hQ_dirac, Measure.dirac_apply' _ (measurableSet_singleton false)]; simp))
  have hkl : csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2) := by
    rw [csiszarFDiv_neg_log P Q, ← binaryKL_def 1 p, binaryKL_one_left (by norm_num [p])]
    congr 1; change -Real.log (1 / 2 : ℝ) = Real.log 2; rw [one_div, Real.log_inv, neg_neg]
  exact ⟨hQ_dirac, hnot_ac, fDiv_of_not_ac _ hnot_ac, hkl,
    hkl ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two), hkl ▸ ENNReal.ofReal_lt_top⟩

/-- **Existential non-vacuity witness on `Bool`**: there exist Bernoulli probability measures
`P` and `Q` on `Bool` with `¬ P ≪ Q` such that `fDiv (fun t ↦ -Real.log t) P Q = ⊤` while
`0 < csiszarFDiv (fun t ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2) < ⊤`. -/
theorem exists_bool_not_ac_csiszarFDiv_pos_lt_top :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      ¬ P ≪ Q ∧
      fDiv (fun t : ℝ ↦ -Real.log t) P Q = ⊤ ∧
      csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q = ENNReal.ofReal (Real.log 2) ∧
      0 < csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q ∧
      csiszarFDiv (fun t : ℝ ↦ -Real.log t) P Q < ⊤ := by
  obtain ⟨_, hnot_ac, hfDiv, hcs, hpos, hlt⟩ := csiszarFDiv_neg_log_bernoulli_half_one
  exact ⟨_, _, inferInstance, inferInstance, hnot_ac, hfDiv, hcs, hpos, hlt⟩

end Witnesses

end InformationTheory
