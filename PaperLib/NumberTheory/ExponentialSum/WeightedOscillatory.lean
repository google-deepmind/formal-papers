module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Basic
import PaperLib.NumberTheory.ExponentialSum.OscillatoryIntegrals

/-!
# Monotone-Weighted Oscillatory Integrals and the Landau–Gamma Phase

This module establishes monotone-$C^1$-weighted first- and second-derivative oscillatory integral
bounds on compact intervals and improper half-lines $[a, \infty)$, and applies them to the
Landau–Gamma stationary-phase integral $\int e(\pm \phi_{d, A, y}(t))\, t^p\,\mathrm{d}t$,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ExponentialSum.landauGammaPhase`: the Landau–Gamma phase function
  $\phi_{d, A, y}(t) = (t \log(y / A) - d t \log(t / (2\pi e))) / (2\pi)$.
* `PaperLib.ExponentialSum.landauSaddlePoint`: the stationary point
  $t_0(d, A, y) = 2\pi (y / A)^{1/d}$.

## Main results

* `PaperLib.ExponentialSum.norm_intervalIntegral_ofReal_mul_le_of_monotone`: integration-by-parts
  bound for nonnegative monotone $C^1$ weights against continuous integrands with bounded
  antiderivative.
* `PaperLib.ExponentialSum.norm_intervalIntegral_mul_stdExp_le_of_first_deriv`,
  `PaperLib.ExponentialSum.norm_intervalIntegral_mul_stdExp_le_of_second_deriv`,
  `PaperLib.ExponentialSum.norm_integral_Ioi_mul_stdExp_le_of_first_deriv`: weighted first- and
  second-derivative oscillatory integral bounds on $[a, b]$ and $[a, \infty)$.
* `PaperLib.ExponentialSum.norm_integral_rpow_mul_stdExp_landauGammaPhase_left`,
  `PaperLib.ExponentialSum.norm_integral_rpow_mul_stdExp_landauGammaPhase_saddle`,
  `PaperLib.ExponentialSum.norm_integral_rpow_mul_stdExp_landauGammaPhase_right`: power-weighted
  oscillatory bounds in the left, saddle, and right regimes of the Landau–Gamma phase.

## References

* S. W. Graham and G. Kolesnik, *van der Corput's Method of Exponential Sums*, London Math. Soc.
  Lecture Note Ser. 126, Cambridge Univ. Press, 1991.
* E. Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918), 52–154.
* E. Landau, *Einführung in die elementare und analytische Theorie der algebraischen Zahlen und
  der Ideale*, 2nd ed., Chelsea Publishing Co., New York, 1949.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford Univ. Press, 1986.
* Adrian Barquero-Sanchez, Jack Heimrath, Bernd Sing, Nicolás Sirolli, Caylee Spivey, et al.,
  *The distribution of $k$-free ideals in ray class groups*, arXiv:2608.13509 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Real Topology

namespace PaperLib.ExponentialSum

open CircleMethod Filter MeasureTheory Set

section MonotoneWeighted

private lemma ae_mem_Ioo_of_restrict_Ioc {a b : ℝ} :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), t ∈ Set.Ioo a b := by
  have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), t ≠ b := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton b)
    simpa using ht.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with t ht htb
  exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩

private lemma intervalIntegral_abs_deriv_eq_of_monotoneOn {a b : ℝ} {w w' : ℝ → ℝ}
    (hab : a ≤ b) (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt w (w' t) t)
    (hw'_int : IntervalIntegrable w' volume a b)
    (hw_mono : MonotoneOn w (Set.Icc a b)) :
    ∫ t in a..b, |w' t| = w b - w a := by
  have hnonneg : ∀ t ∈ Set.Ioo a b, 0 ≤ w' t := fun t ht ↦ by
    have ht_cc : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
    have ht_s : ∀ᶠ y in 𝓝[>] t, 0 ≤ slope w t y := by
      filter_upwards [Ioo_mem_nhdsGT ht.2] with y hy
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hw_mono ht_cc ⟨ht.1.le.trans hy.1.le, hy.2.le⟩ hy.1.le))
        (sub_pos.mpr hy.1).le
    have ht_lim : Tendsto (slope w t) (𝓝[>] t) (𝓝 (w' t)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hw_deriv t ht)).mono_left (nhdsGT_le_nhdsNE t)
    exact ge_of_tendsto ht_lim ht_s
  have hcongr : ∫ t in a..b, |w' t| = ∫ t in a..b, w' t := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hab]
    exact (ae_restrict_iff' measurableSet_Ioc).mp (by
      filter_upwards [ae_mem_Ioo_of_restrict_Ioc] with t ht
      exact abs_of_nonneg (hnonneg t ht))
  rw [hcongr]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hw_cont hw_deriv hw'_int

private lemma intervalIntegral_abs_deriv_eq_of_antitoneOn {a b : ℝ} {w w' : ℝ → ℝ}
    (hab : a ≤ b) (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt w (w' t) t)
    (hw'_int : IntervalIntegrable w' volume a b)
    (hw_anti : AntitoneOn w (Set.Icc a b)) :
    ∫ t in a..b, |w' t| = w a - w b := by
  have hneg := intervalIntegral_abs_deriv_eq_of_monotoneOn hab hw_cont.neg
    (fun t ht ↦ (hw_deriv t ht).neg) hw'_int.neg
    (fun x hx y hy hxy ↦ neg_le_neg (hw_anti hx hy hxy))
  simp only [abs_neg, Pi.neg_apply] at hneg
  rw [hneg]
  ring

/-- **Integration by parts with nonnegative monotone $C^1$ weights**: if $w$ is continuous,
nonnegative, monotone (or antitone) on $[a, b]$ with integrable derivative $w'$ on $(a, b)$,
and $g : \mathbb{R} \to \mathbb{C}$ is continuous on $[a, b]$ with
$\lVert \int_a^t g(s)\,\mathrm{d}s \rVert \le M$ for all $t \in [a, b]$, then
$\lVert \int_a^b (w(t) : \mathbb{C}) g(t)\,\mathrm{d}t \rVert \le 2 \max(w(a), w(b)) M$. -/
theorem norm_intervalIntegral_ofReal_mul_le_of_monotone {a b M : ℝ} {w w' : ℝ → ℝ}
    {g : ℝ → ℂ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt w (w' t) t)
    (hw'_int : IntervalIntegrable w' volume a b)
    (hw_nn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_mono : MonotoneOn w (Set.Icc a b) ∨ AntitoneOn w (Set.Icc a b))
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hG_bd : ∀ t ∈ Set.Icc a b, ‖∫ s in a..t, g s‖ ≤ M) :
    ‖∫ t in a..b, (w t : ℂ) * g t‖ ≤ 2 * max (w a) (w b) * M := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, norm_zero, max_self]
    exact mul_nonneg (mul_nonneg two_pos.le (hw_nn a ⟨le_rfl, le_rfl⟩)) hM
  let G : ℝ → ℂ := fun t ↦ ∫ s in a..t, g s
  have hg_int : IntervalIntegrable g volume a b :=
    (hg_cont.mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have hG_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt G (g t) t := fun t ht ↦ by
    have hsub : Set.uIcc a t ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le ht.1.le]
      exact Set.Icc_subset_Icc_right ht.2.le
    have hg_at : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hg_sm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      (hg_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right (hg_cont.mono hsub).intervalIntegrable
      hg_sm hg_at
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    have hcont_at : ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Set.uIcc a b) :=
      intervalIntegral.continuousOn_primitive_interval' hg_int Set.left_mem_uIcc
    rwa [Set.uIcc_of_le hab] at hcont_at
  have hwC_cont : ContinuousOn (fun t ↦ (w t : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hw_cont
  have hwC_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ (w s : ℂ)) (w' t : ℂ) t :=
    fun t ht ↦ (hw_deriv t ht).ofReal_comp
  have hwC'_int : IntervalIntegrable (fun t ↦ (w' t : ℂ)) volume a b :=
    ⟨Complex.ofRealCLM.integrableOn_comp hw'_int.1, Complex.ofRealCLM.integrableOn_comp hw'_int.2⟩
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := fun t ↦ (w t : ℂ)) (v := G) (u' := fun t ↦ (w' t : ℂ)) (v' := g)
    (by rwa [Set.uIcc_of_le hab]) (by rwa [Set.uIcc_of_le hab])
    (by simpa [min_eq_left hab, max_eq_right hab] using hwC_deriv)
    (by simpa [min_eq_left hab, max_eq_right hab] using hG_deriv)
    hwC'_int hg_int
  have hGa : G a = 0 := intervalIntegral.integral_same
  rw [hibp, hGa, mul_zero, sub_zero]
  have htail_int : IntervalIntegrable (fun t ↦ (w' t : ℂ) * G t) volume a b := by
    refine hwC'_int.mul_continuousOn ?_
    rwa [Set.uIcc_of_le hab]
  have htail_le : ‖∫ t in a..b, (w' t : ℂ) * G t‖ ≤ (∫ t in a..b, |w' t|) * M := by
    calc ‖∫ t in a..b, (w' t : ℂ) * G t‖
        ≤ ∫ t in a..b, ‖(w' t : ℂ) * G t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, |w' t| * M := by
          refine intervalIntegral.integral_mono_on hab htail_int.norm
            (hw'_int.abs.mul_const M) fun t ht ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hG_bd t ht) (abs_nonneg _)
      _ = (∫ t in a..b, |w' t|) * M := intervalIntegral.integral_mul_const M _
  have hwb_norm : ‖(w b : ℂ) * G b‖ ≤ w b * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn b ⟨hab, le_rfl⟩)]
    exact mul_le_mul_of_nonneg_left (hG_bd b ⟨hab, le_rfl⟩) (hw_nn b ⟨hab, le_rfl⟩)
  have hwa_nn : 0 ≤ w a := hw_nn a ⟨le_rfl, hab⟩
  have hwb_nn : 0 ≤ w b := hw_nn b ⟨hab, le_rfl⟩
  refine (norm_sub_le _ _).trans ((add_le_add hwb_norm htail_le).trans ?_)
  rcases hw_mono with hm | ha
  · rw [intervalIntegral_abs_deriv_eq_of_monotoneOn hab hw_cont hw_deriv hw'_int hm]
    nlinarith [le_max_left (w a) (w b), le_max_right (w a) (w b)]
  · rw [intervalIntegral_abs_deriv_eq_of_antitoneOn hab hw_cont hw_deriv hw'_int ha]
    nlinarith [le_max_left (w a) (w b), le_max_right (w a) (w b)]

/-- **Weighted first-derivative oscillatory integral bound** on a compact interval $[a, b]$:
for a nonnegative monotone (or antitone) $C^1$ weight $w$ and $f$ satisfying $|f'| \ge \lambda > 0$
with continuous monotone/antitone derivative $f'$,
$\lVert \int_a^b w(t) e(f(t))\,\mathrm{d}t \rVert \le 2 \max(w(a), w(b)) / (\pi \lambda)$. -/
theorem norm_intervalIntegral_mul_stdExp_le_of_first_deriv {a b lam : ℝ} {w w' f f' : ℝ → ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt w (w' t) t)
    (hw'_int : IntervalIntegrable w' volume a b)
    (hw_nn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_mono : MonotoneOn w (Set.Icc a b) ∨ AntitoneOn w (Set.Icc a b))
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hbd : ∀ t ∈ Set.Icc a b, lam ≤ |f' t|) :
    ‖∫ t in a..b, (w t : ℂ) * stdExp (f t)‖ ≤ 2 * max (w a) (w b) * (1 / (Real.pi * lam)) := by
  refine norm_intervalIntegral_ofReal_mul_le_of_monotone hab (by positivity) hw_cont hw_deriv
    hw'_int hw_nn hw_mono (continuous_stdExp.comp_continuousOn hf_cont) fun t ht ↦ ?_
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
  exact norm_intervalIntegral_stdExp_le_of_first_deriv ht.1 hlam (hf_cont.mono hsub)
    (fun s hs ↦ hf_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) (hf'_cont.mono hsub)
    (hf'_mono.elim (fun hm ↦ Or.inl (hm.mono hsub)) (fun ha ↦ Or.inr (ha.mono hsub)))
    (fun s hs ↦ hbd s (hsub hs))

/-- **Weighted second-derivative oscillatory integral bound** on a compact interval $[a, b]$:
for a nonnegative monotone (or antitone) $C^1$ weight $w$ and $f$ with $|f''| \ge \lambda > 0$ on
$(a, b)$,
$\lVert \int_a^b w(t) e(f(t))\,\mathrm{d}t \rVert \le 8 \max(w(a), w(b)) \lambda^{-1/2}$. -/
theorem norm_intervalIntegral_mul_stdExp_le_of_second_deriv {a b lam : ℝ}
    {w w' f f' f'' : ℝ → ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hw_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt w (w' t) t)
    (hw'_int : IntervalIntegrable w' volume a b)
    (hw_nn : ∀ t ∈ Set.Icc a b, 0 ≤ w t)
    (hw_mono : MonotoneOn w (Set.Icc a b) ∨ AntitoneOn w (Set.Icc a b))
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt f' (f'' t) t)
    (hbd : ∀ t ∈ Set.Ioo a b, lam ≤ |f'' t|) :
    ‖∫ t in a..b, (w t : ℂ) * stdExp (f t)‖ ≤
      2 * max (w a) (w b) * (4 * lam ^ (-(1 / 2 : ℝ))) := by
  refine norm_intervalIntegral_ofReal_mul_le_of_monotone hab (by positivity) hw_cont hw_deriv
    hw'_int hw_nn hw_mono (continuous_stdExp.comp_continuousOn hf_cont) fun t ht ↦ ?_
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
  exact norm_intervalIntegral_stdExp_le_of_second_deriv ht.1 hlam (hf_cont.mono hsub)
    (fun s hs ↦ hf_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩) (hf'_cont.mono hsub)
    (fun s hs ↦ hf'_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    (fun s hs ↦ hbd s ⟨hs.1, hs.2.trans_le ht.2⟩)

/-- **Weighted first-derivative oscillatory tail bound** on $(a, \infty)$: for a nonnegative,
nonincreasing, integrable $C^1$ weight $w$ (with $w'$ continuous on $[a, \infty)$) and $f$
satisfying $|f'| \ge \lambda > 0$ with monotone or antitone derivative on $[a, \infty)$,
$\lVert \int_{t \in (a, \infty)} w(t) e(f(t))\,\mathrm{d}t \rVert \le 2 w(a) / (\pi \lambda)$. -/
theorem norm_integral_Ioi_mul_stdExp_le_of_first_deriv {a lam : ℝ} {w w' f f' : ℝ → ℝ}
    (hlam : 0 < lam)
    (hw_cont : ContinuousOn w (Set.Ici a))
    (hw_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt w (w' t) t)
    (hw'_cont : ContinuousOn w' (Set.Ici a))
    (hw_nn : ∀ t ∈ Set.Ici a, 0 ≤ w t)
    (hw_anti : AntitoneOn w (Set.Ici a))
    (hw_int : IntegrableOn w (Set.Ioi a) volume)
    (hf_cont : ContinuousOn f (Set.Ici a))
    (hf_deriv : ∀ t ∈ Set.Ioi a, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Ici a))
    (hf'_mono : MonotoneOn f' (Set.Ici a) ∨ AntitoneOn f' (Set.Ici a))
    (hbd : ∀ t ∈ Set.Ici a, lam ≤ |f' t|) :
    IntegrableOn (fun t ↦ (w t : ℂ) * stdExp (f t)) (Set.Ioi a) volume ∧
      ‖∫ t in Set.Ioi a, (w t : ℂ) * stdExp (f t)‖ ≤ 2 * w a * (1 / (Real.pi * lam)) := by
  have hf_meas : AEStronglyMeasurable (fun t ↦ (w t : ℂ) * stdExp (f t))
      (volume.restrict (Set.Ioi a)) := by
    have hcont : ContinuousOn (fun t ↦ (w t : ℂ) * stdExp (f t)) (Set.Ioi a) :=
      (Complex.continuous_ofReal.comp_continuousOn (hw_cont.mono Set.Ioi_subset_Ici_self)).mul
        (continuous_stdExp.comp_continuousOn (hf_cont.mono Set.Ioi_subset_Ici_self))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t ↦ (w t : ℂ) * stdExp (f t)) (Set.Ioi a) volume := by
    refine hw_int.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, norm_stdExp, mul_one, Real.norm_of_nonneg (hw_nn t ht.le)]
  refine ⟨hint, ?_⟩
  have htend : Tendsto (fun T : ℝ ↦ ‖∫ t in a..T, (w t : ℂ) * stdExp (f t)‖) atTop
      (𝓝 ‖∫ t in Set.Ioi a, (w t : ℂ) * stdExp (f t)‖) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).norm
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop a] with T hT
  have hsub_cc : Set.Icc a T ⊆ Set.Ici a := fun _ ht ↦ ht.1
  have hsub_oo : Set.Ioo a T ⊆ Set.Ioi a := fun _ ht ↦ ht.1
  have hw'_int : IntervalIntegrable w' volume a T :=
    (hw'_cont.mono (by rw [Set.uIcc_of_le hT]; exact hsub_cc)).intervalIntegrable
  have hmax : max (w a) (w T) = w a :=
    max_eq_left (hw_anti le_rfl hT hT)
  have hbd_T := norm_intervalIntegral_mul_stdExp_le_of_first_deriv hT hlam
    (hw_cont.mono hsub_cc) (fun t ht ↦ hw_deriv t (hsub_oo ht)) hw'_int
    (fun t ht ↦ hw_nn t (hsub_cc ht)) (Or.inr (hw_anti.mono hsub_cc))
    (hf_cont.mono hsub_cc) (fun t ht ↦ hf_deriv t (hsub_oo ht))
    (hf'_cont.mono hsub_cc)
    (hf'_mono.elim (fun hm ↦ Or.inl (hm.mono hsub_cc)) (fun ha ↦ Or.inr (ha.mono hsub_cc)))
    (fun t ht ↦ hbd t (hsub_cc ht))
  rwa [hmax] at hbd_T

end MonotoneWeighted

section LandauGammaPhase

/-- The **Landau–Gamma phase function**
$\phi_{d, A, y}(t) = (t \log(y / A) - d t \log(t / (2\pi e))) / (2\pi)$ appearing in the
Stirling expansion of the functional-equation factor against $y^{\sigma + it}$. -/
@[expose] noncomputable def landauGammaPhase (d : ℕ) (A y t : ℝ) : ℝ :=
  (t * Real.log (y / A) - (d : ℝ) * t * Real.log (t / (2 * π * Real.exp 1))) / (2 * π)

/-- Definitional expansion of `PaperLib.ExponentialSum.landauGammaPhase`. -/
theorem landauGammaPhase_def (d : ℕ) (A y t : ℝ) :
    landauGammaPhase d A y t =
      (t * Real.log (y / A) - (d : ℝ) * t * Real.log (t / (2 * π * Real.exp 1))) / (2 * π) :=
  rfl

/-- The **Landau stationary-phase saddle point** $t_0(d, A, y) = 2\pi (y / A)^{1/d}$. -/
@[expose] noncomputable def landauSaddlePoint (d : ℕ) (A y : ℝ) : ℝ :=
  2 * π * (y / A) ^ ((d : ℝ)⁻¹)

/-- Definitional expansion of `PaperLib.ExponentialSum.landauSaddlePoint`. -/
theorem landauSaddlePoint_def (d : ℕ) (A y : ℝ) :
    landauSaddlePoint d A y = 2 * π * (y / A) ^ ((d : ℝ)⁻¹) :=
  rfl

private lemma landauSaddlePoint_pos {d : ℕ} (hd : 1 ≤ d) {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    0 < landauSaddlePoint d A y := by
  have _ := hd
  rw [landauSaddlePoint_def]
  positivity

private lemma hasDerivAt_landauGammaPhase_raw {d : ℕ} (hd : 1 ≤ d) {A y t : ℝ}
    (hA : 0 < A) (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (landauGammaPhase d A y)
      (-(d : ℝ) / (2 * π) * Real.log (t / landauSaddlePoint d A y)) t := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht0_pos : 0 < landauSaddlePoint d A y := landauSaddlePoint_pos hd hA hy
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log (y / A)) (Real.log (y / A)) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log (y / A))
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (2 * π * Real.exp 1))
      (1 / (2 * π * Real.exp 1)) t := by
    simpa [one_div] using (hasDerivAt_id t).div_const (2 * π * Real.exp 1)
  have hlog_div : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * π * Real.exp 1))) t⁻¹ t := by
    have hpi_exp_pos : 0 < 2 * π * Real.exp 1 := by positivity
    have hcomp := (Real.hasDerivAt_log (div_pos ht hpi_exp_pos).ne').comp t hdiv
    refine hcomp.congr_deriv ?_
    field_simp [ht.ne', Real.pi_ne_zero]
  have h2 : HasDerivAt (fun x : ℝ ↦ (d : ℝ) * x * Real.log (x / (2 * π * Real.exp 1)))
      ((d : ℝ) * Real.log (t / (2 * π * Real.exp 1)) + (d : ℝ) * t * t⁻¹) t := by
    have hmul := ((hasDerivAt_id t).const_mul (d : ℝ)).mul hlog_div
    refine hmul.congr_deriv ?_
    change (d : ℝ) * 1 * Real.log (t / (2 * π * Real.exp 1)) + (d : ℝ) * t * t⁻¹ = _
    ring
  have hsub := (h1.sub h2).div_const (2 * π)
  refine hsub.congr_deriv ?_
  have hlog_t0 : Real.log (y / A) = (d : ℝ) * Real.log (landauSaddlePoint d A y / (2 * π)) := by
    rw [landauSaddlePoint_def, mul_div_cancel_left₀ _ (by positivity),
      Real.log_rpow (div_pos hy hA)]
    field_simp [hd_pos.ne']
  have hlog_split1 : Real.log (t / (2 * π * Real.exp 1)) =
      Real.log t - Real.log (2 * π) - 1 := by
    rw [Real.log_div ht.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hlog_split2 : Real.log (landauSaddlePoint d A y / (2 * π)) =
      Real.log (landauSaddlePoint d A y) - Real.log (2 * π) :=
    Real.log_div ht0_pos.ne' (by positivity)
  have hlog_split3 : Real.log (t / landauSaddlePoint d A y) =
      Real.log t - Real.log (landauSaddlePoint d A y) :=
    Real.log_div ht.ne' ht0_pos.ne'
  rw [hlog_t0, hlog_split1, hlog_split2, hlog_split3]
  have htt : (d : ℝ) * t * t⁻¹ = (d : ℝ) := by
    rw [mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  rw [htt]
  ring

/-- First derivative of `PaperLib.ExponentialSum.landauGammaPhase` at any $t > 0$. -/
theorem hasDerivAt_landauGammaPhase {d : ℕ} (hd : 1 ≤ d) {A y t : ℝ}
    (hA : 0 < A) (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (landauGammaPhase d A y)
      (-(d : ℝ) / (2 * π) * Real.log (t / landauSaddlePoint d A y)) t :=
  hasDerivAt_landauGammaPhase_raw hd hA hy ht

/-- Second derivative of `PaperLib.ExponentialSum.landauGammaPhase` at any $t > 0$. -/
theorem hasDerivAt_landauGammaPhase_deriv {d : ℕ} (hd : 1 ≤ d) {A y t : ℝ}
    (hA : 0 < A) (hy : 0 < y) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ -(d : ℝ) / (2 * π) * Real.log (x / landauSaddlePoint d A y))
      (-(d : ℝ) / (2 * π * t)) t := by
  have ht0_pos : 0 < landauSaddlePoint d A y := landauSaddlePoint_pos hd hA hy
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / landauSaddlePoint d A y)
      (landauSaddlePoint d A y)⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const (landauSaddlePoint d A y)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / landauSaddlePoint d A y))
      ((t / landauSaddlePoint d A y)⁻¹ * (landauSaddlePoint d A y)⁻¹) t :=
    HasDerivAt.comp t (Real.hasDerivAt_log (div_pos ht ht0_pos).ne') hdiv
  refine (hlog.const_mul (-(d : ℝ) / (2 * π))).congr_deriv ?_
  field_simp [ht.ne', ht0_pos.ne', Real.pi_ne_zero]

/-- The derivative of `landauGammaPhase d A y` is antitone on $(0, \infty)$. -/
theorem landauGammaPhase_deriv_antitoneOn (d : ℕ) {A y : ℝ} (hA : 0 < A) (hy : 0 < y) :
    AntitoneOn (fun t : ℝ ↦ -(d : ℝ) / (2 * π) * Real.log (t / landauSaddlePoint d A y))
      (Set.Ioi 0) := by
  intro x hx y' hy' hxy
  have ht0_pos : 0 < landauSaddlePoint d A y := by
    rw [landauSaddlePoint_def]; positivity
  have hlog : Real.log (x / landauSaddlePoint d A y) ≤ Real.log (y' / landauSaddlePoint d A y) :=
    Real.log_le_log (div_pos hx ht0_pos) (div_le_div_of_nonneg_right hxy ht0_pos.le)
  have hc : -(d : ℝ) / (2 * π) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by positivity)
  exact mul_le_mul_of_nonpos_left hlog hc

/-- In the left non-stationary region $0 < t \le t_0 / 2$, the derivative of `landauGammaPhase`
satisfies $\phi'_{d, A, y}(t) \ge (d \log 2) / (2\pi) > 0$. -/
theorem landauGammaPhase_deriv_ge_left (d : ℕ) {A y t : ℝ} (hA : 0 < A) (hy : 0 < y)
    (ht : 0 < t) (ht_le : t ≤ landauSaddlePoint d A y / 2) :
    (d : ℝ) * Real.log 2 / (2 * π) ≤
      -(d : ℝ) / (2 * π) * Real.log (t / landauSaddlePoint d A y) := by
  have ht0_pos : 0 < landauSaddlePoint d A y := by rw [landauSaddlePoint_def]; positivity
  have hdiv : t / landauSaddlePoint d A y ≤ 1 / 2 := (div_le_iff₀ ht0_pos).mpr (by linarith)
  have hlog : Real.log (t / landauSaddlePoint d A y) ≤ -Real.log 2 := by
    rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.log_le_log (div_pos ht ht0_pos) hdiv
  have hc : (0 : ℝ) ≤ (d : ℝ) / (2 * π) := by positivity
  calc (d : ℝ) * Real.log 2 / (2 * π)
      = ((d : ℝ) / (2 * π)) * Real.log 2 := by ring
    _ ≤ ((d : ℝ) / (2 * π)) * (-Real.log (t / landauSaddlePoint d A y)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
    _ = -(d : ℝ) / (2 * π) * Real.log (t / landauSaddlePoint d A y) := by ring

/-- In the right non-stationary region $t \ge 2 t_0$, the derivative of `landauGammaPhase`
satisfies $-\phi'_{d, A, y}(t) \ge (d \log 2) / (2\pi) > 0$. -/
theorem landauGammaPhase_deriv_le_right (d : ℕ) {A y t : ℝ} (hA : 0 < A) (hy : 0 < y)
    (ht_ge : 2 * landauSaddlePoint d A y ≤ t) :
    (d : ℝ) * Real.log 2 / (2 * π) ≤
      -(-(d : ℝ) / (2 * π) * Real.log (t / landauSaddlePoint d A y)) := by
  have ht0_pos : 0 < landauSaddlePoint d A y := by rw [landauSaddlePoint_def]; positivity
  have hdiv : 2 ≤ t / landauSaddlePoint d A y := (le_div_iff₀ ht0_pos).mpr (by linarith)
  have hlog : Real.log 2 ≤ Real.log (t / landauSaddlePoint d A y) :=
    Real.log_le_log zero_lt_two hdiv
  have hc : (0 : ℝ) ≤ (d : ℝ) / (2 * π) := by positivity
  calc (d : ℝ) * Real.log 2 / (2 * π)
      = ((d : ℝ) / (2 * π)) * Real.log 2 := by ring
    _ ≤ ((d : ℝ) / (2 * π)) * Real.log (t / landauSaddlePoint d A y) :=
        mul_le_mul_of_nonneg_left hlog hc
    _ = -(-(d : ℝ) / (2 * π) * Real.log (t / landauSaddlePoint d A y)) := by ring

private lemma rpow_continuousOn_pos (a p : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ici a) :=
  ContinuousOn.rpow continuousOn_id continuousOn_const fun _ ht ↦ Or.inl (lt_of_lt_of_le ha ht).ne'

private lemma rpow_hasDerivAt_pos {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ x ^ p) (p * t ^ (p - 1)) t := by
  simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')

private lemma integrableOn_Ioi_rpow_of_lt_neg_one {a p : ℝ} (hp : p < -1) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Set.Ioi a) volume := by
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (-(a ^ (p + 1)) / (p + 1)) a (fun b : ℝ ↦ ?_) tendsto_id ?_
  · change IntegrableOn (fun t : ℝ ↦ t ^ p) (Set.Ioc a b) volume
    by_cases hab : a ≤ b
    · have hsub : Set.Icc a b ⊆ Set.Ici a := fun _ h ↦ h.1
      exact ((rpow_continuousOn_pos a p ha).mono hsub).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    · rw [Set.Ioc_eq_empty (by linarith)]
      exact integrableOn_empty
  · filter_upwards [eventually_ge_atTop a] with b hb
    change ∫ t in a..b, ‖t ^ p‖ ≤ _
    have hcongr : ∫ t in a..b, ‖t ^ p‖ = ∫ t in a..b, t ^ p := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hb] at ht
      exact Real.norm_of_nonneg (Real.rpow_nonneg (ha.le.trans ht.1) p)
    rw [hcongr, integral_rpow (Or.inr ⟨hp.ne, fun h0 ↦ by
      rw [Set.uIcc_of_le hb] at h0; linarith [h0.1]⟩)]
    have hp1 : p + 1 < 0 := by linarith
    have hb_pos : 0 < b := lt_of_lt_of_le ha hb
    have hb_nn : 0 ≤ b ^ (p + 1) := (Real.rpow_pos_of_pos hb_pos (p + 1)).le
    rw [← neg_div_neg_eq (b ^ (p + 1) - a ^ (p + 1)) (p + 1),
      ← neg_div_neg_eq (-(a ^ (p + 1))) (p + 1)]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma continuousOn_mul_landauGammaPhase {d : ℕ} {A y s₀ : ℝ} {s : Set ℝ}
    (hs : ∀ t ∈ s, 0 < t) :
    ContinuousOn (fun t : ℝ ↦ s₀ * landauGammaPhase d A y t) s := by
  refine continuousOn_const.mul (ContinuousOn.div_const ?_ (2 * π))
  refine (continuousOn_id.mul continuousOn_const).sub ?_
  refine (continuousOn_const.mul continuousOn_id).mul ?_
  exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
    div_ne_zero (hs t ht).ne'
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Real.exp_pos 1).ne')

/-- **Left non-stationary regime bound for the Landau–Gamma phase**: for $d \ge 1$, $p \ge 0$,
$1 \le a \le T_1 \le t_0 / 2$, and $s_0 \in \{+1, -1\}$,
$\lVert \int_a^{T_1} t^p\, e(s_0 \phi_{d, A, y}(t))\,\mathrm{d}t \rVert \le
\frac{4}{d \log 2} T_1^p$. -/
theorem norm_integral_rpow_mul_stdExp_landauGammaPhase_left {d : ℕ} (hd : 1 ≤ d) {A y a T₁ p : ℝ}
    (hA : 0 < A) (hy : 0 < y) (ha : 1 ≤ a) (haT : a ≤ T₁)
    (hT₁ : T₁ ≤ landauSaddlePoint d A y / 2) (hp : 0 ≤ p) {s₀ : ℝ} (hs₀ : |s₀| = 1) :
    ‖∫ t in a..T₁, ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d A y t)‖ ≤
      4 / ((d : ℝ) * Real.log 2) * T₁ ^ p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlam : 0 < (d : ℝ) * Real.log 2 / (2 * π) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let f : ℝ → ℝ := fun t ↦ s₀ * landauGammaPhase d A y t
  let f' : ℝ → ℝ := fun t ↦
    s₀ * (-(d : ℝ) / (2 * π) * Real.log (t / landauSaddlePoint d A y))
  have hsub_pos : ∀ t ∈ Set.Icc a T₁, 0 < t := fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
  have hw_cont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc a T₁) :=
    (rpow_continuousOn_pos a p ha_pos).mono fun _ ht ↦ ht.1
  have hw'_int : IntervalIntegrable (fun t : ℝ ↦ p * t ^ (p - 1)) volume a T₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le haT]
    exact continuousOn_const.mul ((rpow_continuousOn_pos a (p - 1) ha_pos).mono fun _ ht ↦ ht.1)
  have hw_mono : MonotoneOn (fun t : ℝ ↦ t ^ p) (Set.Icc a T₁) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow (hsub_pos x hx).le hxy hp
  have hf_deriv : ∀ t ∈ Set.Ioo a T₁, HasDerivAt f (f' t) t := fun t ht ↦
    (hasDerivAt_landauGammaPhase hd hA hy (lt_of_lt_of_le ha_pos ht.1.le)).const_mul s₀
  have hf_cont : ContinuousOn f (Set.Icc a T₁) := continuousOn_mul_landauGammaPhase hsub_pos
  have hf'_cont : ContinuousOn f' (Set.Icc a T₁) := by
    have ht0_pos : 0 < landauSaddlePoint d A y := landauSaddlePoint_pos hd hA hy
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
      (div_pos (hsub_pos t ht) ht0_pos).ne'
  have hf'_mono : MonotoneOn f' (Set.Icc a T₁) ∨ AntitoneOn f' (Set.Icc a T₁) := by
    have hanti := (landauGammaPhase_deriv_antitoneOn d hA hy).mono
      (fun t ht ↦ hsub_pos t ht : Set.Icc a T₁ ⊆ Set.Ioi 0)
    rcases abs_eq zero_le_one |>.mp hs₀ with rfl | rfl
    · exact Or.inr fun x hx y' hy' hxy ↦ by simpa [f'] using hanti hx hy' hxy
    · exact Or.inl fun x hx y' hy' hxy ↦ by simpa [f'] using neg_le_neg (hanti hx hy' hxy)
  have hbd : ∀ t ∈ Set.Icc a T₁, (d : ℝ) * Real.log 2 / (2 * π) ≤ |f' t| := fun t ht ↦ by
    have hle := landauGammaPhase_deriv_ge_left d hA hy (hsub_pos t ht) (ht.2.trans hT₁)
    dsimp [f']
    rw [abs_mul, hs₀, one_mul, abs_of_nonneg (hlam.le.trans hle)]
    exact hle
  have hmax : max (a ^ p) (T₁ ^ p) = T₁ ^ p :=
    max_eq_right (Real.rpow_le_rpow ha_pos.le haT hp)
  have hres := norm_intervalIntegral_mul_stdExp_le_of_first_deriv haT hlam hw_cont
    (fun t ht ↦ rpow_hasDerivAt_pos (lt_of_lt_of_le ha_pos ht.1.le)) hw'_int
    (fun t ht ↦ Real.rpow_nonneg (hsub_pos t ht).le p) (Or.inl hw_mono) hf_cont hf_deriv hf'_cont
    hf'_mono hbd
  rw [hmax] at hres
  refine hres.trans_eq ?_
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hd_pos.ne', hpi, hlog2]
  ring

/-- **Saddle regime bound for the Landau–Gamma phase**: for $d \ge 1$, $p \le 0$,
$1 \le t_0 / 2$, and $s_0 \in \{+1, -1\}$,
$\lVert \int_{t_0 / 2}^{2 t_0} t^p\, e(s_0 \phi_{d, A, y}(t))\,\mathrm{d}t \rVert \le
16 \sqrt{\pi / d}\, (t_0 / 2)^p t_0^{1/2}$. -/
theorem norm_integral_rpow_mul_stdExp_landauGammaPhase_saddle {d : ℕ} (hd : 1 ≤ d) {A y p : ℝ}
    (hA : 0 < A) (hy : 0 < y) (ht0 : 1 ≤ landauSaddlePoint d A y / 2) (hp : p ≤ 0)
    {s₀ : ℝ} (hs₀ : |s₀| = 1) :
    ‖∫ t in (landauSaddlePoint d A y / 2)..(2 * landauSaddlePoint d A y),
        ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d A y t)‖ ≤
      16 * Real.sqrt (π / (d : ℝ)) *
        (landauSaddlePoint d A y / 2) ^ p * (landauSaddlePoint d A y) ^ (1 / 2 : ℝ) := by
  set t₀ := landauSaddlePoint d A y
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht0_pos : 0 < t₀ := landauSaddlePoint_pos hd hA hy
  have ha_pos : 0 < t₀ / 2 := by linarith
  have hab : t₀ / 2 ≤ 2 * t₀ := by linarith
  have hlam : 0 < (d : ℝ) / (4 * π * t₀) := by positivity
  let f : ℝ → ℝ := fun t ↦ s₀ * landauGammaPhase d A y t
  let f' : ℝ → ℝ := fun t ↦ s₀ * (-(d : ℝ) / (2 * π) * Real.log (t / t₀))
  let f'' : ℝ → ℝ := fun t ↦ s₀ * (-(d : ℝ) / (2 * π * t))
  have hsub_pos : ∀ t ∈ Set.Icc (t₀ / 2) (2 * t₀), 0 < t := fun t ht ↦ lt_of_lt_of_le ha_pos ht.1
  have hw_cont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc (t₀ / 2) (2 * t₀)) :=
    (rpow_continuousOn_pos (t₀ / 2) p ha_pos).mono fun _ ht ↦ ht.1
  have hw'_int : IntervalIntegrable (fun t : ℝ ↦ p * t ^ (p - 1)) volume (t₀ / 2) (2 * t₀) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul
      ((rpow_continuousOn_pos (t₀ / 2) (p - 1) ha_pos).mono fun _ ht ↦ ht.1)
  have hw_anti : AntitoneOn (fun t : ℝ ↦ t ^ p) (Set.Icc (t₀ / 2) (2 * t₀)) :=
    fun x hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos (hsub_pos x hx) hxy hp
  have hf_cont : ContinuousOn f (Set.Icc (t₀ / 2) (2 * t₀)) :=
    continuousOn_mul_landauGammaPhase hsub_pos
  have hf_deriv : ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀), HasDerivAt f (f' t) t := fun t ht ↦
    (hasDerivAt_landauGammaPhase hd hA hy (lt_of_lt_of_le ha_pos ht.1.le)).const_mul s₀
  have hf'_cont : ContinuousOn f' (Set.Icc (t₀ / 2) (2 * t₀)) := by
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
      (div_pos (hsub_pos t ht) ht0_pos).ne'
  have hf'_deriv : ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀), HasDerivAt f' (f'' t) t := fun t ht ↦
    (hasDerivAt_landauGammaPhase_deriv hd hA hy (lt_of_lt_of_le ha_pos ht.1.le)).const_mul s₀
  have hbd : ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀), (d : ℝ) / (4 * π * t₀) ≤ |f'' t| := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1.le
    dsimp [f'']
    rw [abs_mul, hs₀, one_mul, abs_div, abs_neg, abs_of_pos hd_pos,
      abs_of_pos (by positivity : 0 < 2 * π * t)]
    exact div_le_div_of_nonneg_left hd_pos.le (by positivity) (by nlinarith [ht.2, Real.pi_pos])
  have hmax : max ((t₀ / 2) ^ p) ((2 * t₀) ^ p) = (t₀ / 2) ^ p :=
    max_eq_left (Real.rpow_le_rpow_of_nonpos ha_pos hab hp)
  have hres := norm_intervalIntegral_mul_stdExp_le_of_second_deriv hab hlam hw_cont
    (fun t ht ↦ rpow_hasDerivAt_pos (lt_of_lt_of_le ha_pos ht.1.le)) hw'_int
    (fun t ht ↦ Real.rpow_nonneg (hsub_pos t ht).le p) (Or.inr hw_anti) hf_cont hf_deriv hf'_cont
    hf'_deriv hbd
  rw [hmax] at hres
  have hsqrt_eq : ((d : ℝ) / (4 * π * t₀)) ^ (-(1 / 2 : ℝ)) =
      2 * Real.sqrt (π / (d : ℝ)) * t₀ ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div hd_pos.le,
      inv_div, Real.sqrt_mul (by positivity : 0 ≤ 4 * π), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
      Real.sqrt_div Real.pi_pos.le]
    ring
  refine hres.trans_eq ?_
  rw [hsqrt_eq]
  ring

/-- **Right tail regime bound for the Landau–Gamma phase**: for $d \ge 1$, $p < -1$,
and $s_0 \in \{+1, -1\}$, $t \mapsto t^p e(s_0 \phi_{d, A, y}(t))$ is integrable
on $(2 t_0, \infty)$ and
$\lVert \int_{t \in (2 t_0, \infty)} t^p\, e(s_0 \phi_{d, A, y}(t))\,\mathrm{d}t \rVert \le
\frac{4}{d \log 2} (2 t_0)^p$. -/
theorem norm_integral_rpow_mul_stdExp_landauGammaPhase_right {d : ℕ} (hd : 1 ≤ d) {A y p : ℝ}
    (hA : 0 < A) (hy : 0 < y) (hp : p < -1)
    {s₀ : ℝ} (hs₀ : |s₀| = 1) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d A y t))
        (Set.Ioi (2 * landauSaddlePoint d A y)) volume ∧
      ‖∫ t in Set.Ioi (2 * landauSaddlePoint d A y),
          ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d A y t)‖ ≤
        4 / ((d : ℝ) * Real.log 2) * (2 * landauSaddlePoint d A y) ^ p := by
  set t₀ := landauSaddlePoint d A y
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht0_pos : 0 < t₀ := landauSaddlePoint_pos hd hA hy
  have ha_pos : 0 < 2 * t₀ := by linarith
  have hlam : 0 < (d : ℝ) * Real.log 2 / (2 * π) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let f : ℝ → ℝ := fun t ↦ s₀ * landauGammaPhase d A y t
  let f' : ℝ → ℝ := fun t ↦ s₀ * (-(d : ℝ) / (2 * π) * Real.log (t / t₀))
  have hsub_pos : ∀ t ∈ Set.Ici (2 * t₀), 0 < t := fun t ht ↦ lt_of_lt_of_le ha_pos ht
  have hw_cont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ici (2 * t₀)) :=
    rpow_continuousOn_pos (2 * t₀) p ha_pos
  have hw'_cont : ContinuousOn (fun t : ℝ ↦ p * t ^ (p - 1)) (Set.Ici (2 * t₀)) :=
    continuousOn_const.mul (rpow_continuousOn_pos (2 * t₀) (p - 1) ha_pos)
  have hw_anti : AntitoneOn (fun t : ℝ ↦ t ^ p) (Set.Ici (2 * t₀)) := fun x hx _ _ hxy ↦
    Real.rpow_le_rpow_of_nonpos (hsub_pos x hx) hxy (hp.le.trans (by norm_num))
  have hw_int : IntegrableOn (fun t : ℝ ↦ t ^ p) (Set.Ioi (2 * t₀)) volume :=
    integrableOn_Ioi_rpow_of_lt_neg_one hp ha_pos
  have hf_cont : ContinuousOn f (Set.Ici (2 * t₀)) :=
    continuousOn_mul_landauGammaPhase hsub_pos
  have hf_deriv : ∀ t ∈ Set.Ioi (2 * t₀), HasDerivAt f (f' t) t := fun t ht ↦
    (hasDerivAt_landauGammaPhase hd hA hy (lt_trans ha_pos ht)).const_mul s₀
  have hf'_cont : ContinuousOn f' (Set.Ici (2 * t₀)) := by
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht ↦
      (div_pos (hsub_pos t ht) ht0_pos).ne'
  have hf'_mono : MonotoneOn f' (Set.Ici (2 * t₀)) ∨ AntitoneOn f' (Set.Ici (2 * t₀)) := by
    have hanti := (landauGammaPhase_deriv_antitoneOn d hA hy).mono
      (fun t ht ↦ hsub_pos t ht : Set.Ici (2 * t₀) ⊆ Set.Ioi 0)
    rcases abs_eq zero_le_one |>.mp hs₀ with rfl | rfl
    · exact Or.inr fun x hx y' hy' hxy ↦ by simpa [f'] using hanti hx hy' hxy
    · exact Or.inl fun x hx y' hy' hxy ↦ by simpa [f'] using neg_le_neg (hanti hx hy' hxy)
  have hbd : ∀ t ∈ Set.Ici (2 * t₀), (d : ℝ) * Real.log 2 / (2 * π) ≤ |f' t| := fun t ht ↦ by
    have hle := landauGammaPhase_deriv_le_right d hA hy ht
    dsimp [f']
    rw [abs_mul, hs₀, one_mul, ← abs_neg, abs_of_nonneg (hlam.le.trans hle)]
    exact hle
  obtain ⟨hint, hbound⟩ := norm_integral_Ioi_mul_stdExp_le_of_first_deriv hlam hw_cont
    (fun t ht ↦ rpow_hasDerivAt_pos (lt_trans ha_pos ht)) hw'_cont
    (fun t ht ↦ Real.rpow_nonneg (hsub_pos t ht).le p) hw_anti hw_int hf_cont hf_deriv hf'_cont
    hf'_mono hbd
  refine ⟨by simpa [f] using hint, ?_⟩
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  calc ‖∫ t in Set.Ioi (2 * t₀),
          ((t ^ p : ℝ) : ℂ) * stdExp (s₀ * landauGammaPhase d A y t)‖
      ≤ 2 * (2 * t₀) ^ p * (1 / (π * ((d : ℝ) * Real.log 2 / (2 * π)))) := by
        simpa [f] using hbound
    _ = 4 / ((d : ℝ) * Real.log 2) * (2 * t₀) ^ p := by
        field_simp [hd_pos.ne', hpi, hlog2]
        ring

end LandauGammaPhase

end PaperLib.ExponentialSum
