module

public import PaperLib.Analysis.Asymptotics.Karamata

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Zero-Side Landau–Karamata Monotone Density Theorem

This module proves the zero-side Landau–Karamata Monotone Density Theorem for finite-endpoint
tail integrals $\int_x^{x_0} g(y)\,\mathrm{d}y$ and infinite-endpoint tail integrals
$\int_x^\infty g(y)\,\mathrm{d}y$ with arbitrary real index $\rho \in \mathbb{R}$, including the
critical boundary $\rho = 0$.

## Main declarations

- `Asymptotics.IsSlowlyVaryingAtZero.tendsto_mul_rpow_div_of_integral_tail_isEquivalent`,
  `Asymptotics.IsSlowlyVaryingAtZero.tendsto_mul_div_of_integral_tail_isEquivalent`:
  zero-side Landau–Karamata monotone density theorems for finite-endpoint tail integrals
  $\int_x^{x_0} g(y)\,\mathrm{d}y$, covering arbitrary $\rho \in \mathbb{R}$ and $\rho = 0$.
- `Asymptotics.IsSlowlyVaryingAtZero.tendsto_mul_rpow_div_of_integral_Ioi_isEquivalent`,
  `Asymptotics.IsSlowlyVaryingAtZero.tendsto_mul_div_of_integral_Ioi_isEquivalent`:
  zero-side Landau–Karamata monotone density theorems for infinite-endpoint tail integrals
  $\int_x^\infty g(y)\,\mathrm{d}y$, covering arbitrary $\rho \in \mathbb{R}$ and $\rho = 0$.

## Source correspondence

- Bingham, Goldie, and Teugels (1987), *Regular Variation*, Cambridge University Press,
  Theorem 1.7.2.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

private lemma exists_neg_rpow_slope_pair (ρ c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ s > (1 : ℝ),
      |c * ((r ^ (-ρ) - 1) / (1 - r)) - c * ρ| < ε ∧
        |c * ((1 - s ^ (-ρ)) / (s - 1)) - c * ρ| < ε := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (-ρ)) (-ρ) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -ρ) (Or.inl one_ne_zero)
  have hslope : Tendsto (fun t : ℝ ↦ (t ^ (-ρ) - 1) / (t - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 (-ρ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ by simp [slope_def_field]
  have hlim :
      Tendsto (fun t : ℝ ↦ c * (-((t ^ (-ρ) - 1) / (t - 1)))) (𝓝[≠] (1 : ℝ)) (𝓝 (c * ρ)) := by
    simpa only [neg_neg] using hslope.neg.const_mul c
  have hlt := ((hlim.mono_left (nhdsWithin_mono 1 (s := Iio 1) fun _ ht ↦ ht.ne)).eventually
    (Metric.ball_mem_nhds _ hε) |>.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hgt := ((hlim.mono_left (nhdsWithin_mono 1 (s := Ioi 1) fun _ ht ↦ ht.ne')).eventually
    (Metric.ball_mem_nhds _ hε) |>.and self_mem_nhdsWithin).exists
  obtain ⟨r, hr_ball, hr_Ioo⟩ := hlt
  obtain ⟨s, hs_ball, hs_gt⟩ := hgt
  refine ⟨r, hr_Ioo, s, hs_gt, ?_, ?_⟩
  · have hrew : -((r ^ (-ρ) - 1) / (r - 1)) = (r ^ (-ρ) - 1) / (1 - r) := by
      rw [← div_neg, neg_sub]
    simpa only [Real.dist_eq, hrew] using hr_ball
  · have hrew : -((s ^ (-ρ) - 1) / (s - 1)) = (1 - s ^ (-ρ)) / (s - 1) := by
      rw [← neg_div, neg_sub]
    simpa only [Real.dist_eq, hrew] using hs_ball

private lemma tendsto_tail_sub_div_nhdsGT {ℓ G : ℝ → ℝ} {c ρ s : ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hc : c ≠ 0) (hs : 0 < s)
    (heq : G ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-ρ) * ℓ x)) :
    Tendsto (fun x ↦ (G x - G (s * x)) / (x ^ (-ρ) * ℓ x)) (𝓝[>] (0 : ℝ))
      (𝓝 (c * (1 - s ^ (-ρ)))) := by
  have hmap : Tendsto (fun x : ℝ ↦ s * x) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (continuous_const_mul s).tendsto (0 : ℝ)),
      eventually_mem_nhdsWithin.mono fun x hx ↦ mul_pos hs hx⟩
  have hG : Tendsto (fun x ↦ G x / (x ^ (-ρ) * ℓ x)) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    have h1 := ((isEquivalent_iff_tendsto_one (by
      filter_upwards [self_mem_nhdsWithin, hℓ.eventually_ne_zero] with x (hx : 0 < x) hLx
      exact mul_ne_zero (mul_ne_zero hc (Real.rpow_pos_of_pos hx (-ρ)).ne') hLx)).mp
      heq).const_mul c
    rw [mul_one] at h1
    exact h1.congr fun x ↦ by dsimp only [Pi.div_apply]; field_simp [hc]
  have hGs : Tendsto (fun x ↦ G (s * x) / (x ^ (-ρ) * ℓ x)) (𝓝[>] (0 : ℝ)) (𝓝 (c * s ^ (-ρ))) := by
    have hmul := (((hG.comp hmap).mul_const (s ^ (-ρ))).mul (hℓ.tendsto_div hs))
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hℓ.eventually_ne_zero,
      hmap.eventually hℓ.eventually_ne_zero] with x (hx : 0 < x) hLx hLsx
    dsimp only [Function.comp_apply] at hLsx ⊢
    rw [Real.mul_rpow hs.le hx.le]
    field_simp [(Real.rpow_pos_of_pos hs (-ρ)).ne', (Real.rpow_pos_of_pos hx (-ρ)).ne', hLx, hLsx]
  simpa only [mul_sub, mul_one, sub_div] using hG.sub hGs

private lemma tendsto_mul_rpow_div_of_tail_squeeze {ℓ g G : ℝ → ℝ} {c ρ : ℝ}
    (hℓ : IsSlowlyVaryingAtZero ℓ) (hc : c ≠ 0)
    (heq : G ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-ρ) * ℓ x))
    (h1 : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ x in 𝓝[>] (0 : ℝ), G (r * x) - G x ≤ (1 - r) * x * g x)
    (h2 : ∀ s > (1 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), (s - 1) * x * g x ≤ G x - G (s * x)) :
    Tendsto (fun x ↦ x ^ (ρ + 1) * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * ρ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨r, hr, s, hs, hre, hse⟩ := exists_neg_rpow_slope_pair ρ c hε
  let Br : ℝ → ℝ := fun x ↦ (G (r * x) - G x) / ((1 - r) * (x ^ (-ρ) * ℓ x))
  let As : ℝ → ℝ := fun x ↦ (G x - G (s * x)) / ((s - 1) * (x ^ (-ρ) * ℓ x))
  have hBr : Tendsto Br (𝓝[>] (0 : ℝ)) (𝓝 (c * ((r ^ (-ρ) - 1) / (1 - r)))) := by
    have hp := ((tendsto_tail_sub_div_nhdsGT hℓ hc hr.1 heq).neg).div_const (1 - r)
    rw [← mul_neg, neg_sub, mul_div_assoc] at hp
    exact hp.congr fun x ↦ by dsimp only [Br]; rw [← neg_div, neg_sub, div_div, mul_comm (1 - r)]
  have hAs : Tendsto As (𝓝[>] (0 : ℝ)) (𝓝 (c * ((1 - s ^ (-ρ)) / (s - 1)))) := by
    have hp := (tendsto_tail_sub_div_nhdsGT hℓ hc (zero_lt_one.trans hs) heq).div_const (s - 1)
    rw [mul_div_assoc] at hp
    exact hp.congr fun x ↦ by dsimp only [As]; rw [div_div, mul_comm (s - 1)]
  have hident : ∀ {x : ℝ}, 0 < x → 0 < ℓ x → ∀ {k : ℝ}, k ≠ 0 →
      (k * x * g x) / (k * (x ^ (-ρ) * ℓ x)) = x ^ (ρ + 1) * g x / ℓ x :=
    fun {x} hx hLx {k} hk ↦ by
    have hpow : x / x ^ (-ρ) = x ^ (ρ + 1) := by
      rw [Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm, Real.rpow_add_one hx.ne']
    have hxp : x ^ (-ρ) ≠ 0 := (Real.rpow_pos_of_pos hx (-ρ)).ne'
    calc (k * x * g x) / (k * (x ^ (-ρ) * ℓ x))
        = (x / x ^ (-ρ)) * g x / ℓ x := by field_simp [hk, hxp, hLx.ne']
      _ = x ^ (ρ + 1) * g x / ℓ x := by rw [hpow]
  filter_upwards [self_mem_nhdsWithin, hℓ.eventually_pos, h1 r hr, h2 s hs,
    hBr.eventually (Ioi_mem_nhds (by linarith [(abs_lt.mp hre).1] :
      c * ρ - ε < c * ((r ^ (-ρ) - 1) / (1 - r)))),
    hAs.eventually (Iio_mem_nhds (by linarith [(abs_lt.mp hse).2] :
      c * ((1 - s ^ (-ρ)) / (s - 1)) < c * ρ + ε))] with x (hx : 0 < x) hLx hle1 hle2 hBx hAx
  have hden_r : 0 < (1 - r) * (x ^ (-ρ) * ℓ x) :=
    mul_pos (sub_pos.mpr hr.2) (mul_pos (Real.rpow_pos_of_pos hx (-ρ)) hLx)
  have hden_s : 0 < (s - 1) * (x ^ (-ρ) * ℓ x) :=
    mul_pos (sub_pos.mpr hs) (mul_pos (Real.rpow_pos_of_pos hx (-ρ)) hLx)
  have hlow : Br x ≤ x ^ (ρ + 1) * g x / ℓ x := by
    rw [← hident hx hLx (sub_pos.mpr hr.2).ne']
    exact div_le_div_of_nonneg_right hle1 hden_r.le
  have hhigh : x ^ (ρ + 1) * g x / ℓ x ≤ As x := by
    rw [← hident hx hLx (sub_pos.mpr hs).ne']
    exact div_le_div_of_nonneg_right hle2 hden_s.le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma integral_Ioo_sub_integral_Ioo {g : ℝ → ℝ} {a b x₀ : ℝ}
    (hab : a < b) (hbx₀ : b < x₀) (hint : IntegrableOn g (Ioo a x₀) volume) :
    (∫ y in Ioo a x₀, g y) - (∫ y in Ioo b x₀, g y) = ∫ y in Ioo a b, g y := by
  have hunion : Ioo a x₀ = Ioo a b ∪ Ico b x₀ := (Ioo_union_Ico_eq_Ioo hab hbx₀.le).symm
  have hdisj : Disjoint (Ioo a b) (Ico b x₀) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hadd : ∫ y in Ioo a x₀, g y = (∫ y in Ioo a b, g y) + ∫ y in Ico b x₀, g y := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ico
      (hint.mono_set (Ioo_subset_Ioo_right hbx₀.le))
      (hint.mono_set (Ico_subset_Ioo_left hab))]
  rw [integral_Ico_eq_integral_Ioo] at hadd; linarith

private lemma integral_Ioi_sub_integral_Ioi {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hint : IntegrableOn g (Ioi a) volume) :
    (∫ y in Ioi a, g y) - (∫ y in Ioi b, g y) = ∫ y in Ioo a b, g y := by
  have hunion : Ioi a = Ioo a b ∪ Ici b := (Ioo_union_Ici_eq_Ioi hab).symm
  have hdisj : Disjoint (Ioo a b) (Ici b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hadd : ∫ y in Ioi a, g y = (∫ y in Ioo a b, g y) + ∫ y in Ici b, g y := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ici
      (hint.mono_set Ioo_subset_Ioi_self)
      (hint.mono_set (Ici_subset_Ioi.mpr hab))]
  rw [integral_Ici_eq_integral_Ioi] at hadd; linarith

private lemma integral_Ioo_bounds_of_monotoneOn {g : ℝ → ℝ} {a b δ : ℝ}
    (hmono : MonotoneOn g (Ioo 0 δ)) (ha0 : 0 < a) (hab : a < b) (hbδ : b < δ)
    (hint : IntegrableOn g (Ioo a b) volume) :
    (b - a) * g a ≤ (∫ y in Ioo a b, g y) ∧ (∫ y in Ioo a b, g y) ≤ (b - a) * g b := by
  have hvol : (volume (Ioo a b)).toReal = b - a := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hconst_int : ∀ k : ℝ, IntegrableOn (fun _ : ℝ ↦ k) (Ioo a b) volume := fun _ ↦
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  constructor
  · have h := setIntegral_mono_on (hconst_int (g a)) hint measurableSet_Ioo
      fun y hy ↦ hmono ⟨ha0, hab.trans hbδ⟩ ⟨ha0.trans hy.1, hy.2.trans hbδ⟩ hy.1.le
    simpa only [setIntegral_const, smul_eq_mul, Measure.real_def, hvol] using h
  · have h := setIntegral_mono_on hint (hconst_int (g b)) measurableSet_Ioo
      fun y hy ↦ hmono ⟨ha0.trans hy.1, hy.2.trans hbδ⟩ ⟨ha0.trans hab, hbδ⟩ hy.2.le
    simpa only [setIntegral_const, smul_eq_mul, Measure.real_def, hvol] using h

private lemma tendsto_mul_rpow_div_of_integral_tail_monotone
    {ℓ g : ℝ → ℝ} {x₀ δ c ρ : ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (hx₀ : 0 < x₀) (hδ : 0 < δ)
    (hc : c ≠ 0) (hmon : MonotoneOn g (Ioo 0 δ))
    (hint : ∀ x ∈ Ioo 0 x₀, IntegrableOn g (Ioo x x₀) volume)
    (heq : (fun x ↦ ∫ y in Ioo x x₀, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-ρ) * ℓ x)) :
    Tendsto (fun x ↦ x ^ (ρ + 1) * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * ρ)) := by
  let m : ℝ := min δ x₀
  have hm : 0 < m := lt_min hδ hx₀
  refine tendsto_mul_rpow_div_of_tail_squeeze hℓ hc heq (fun r hr ↦ ?_) (fun s hs ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT hm] with x hx
    have hrx0 : 0 < r * x := mul_pos hr.1 hx.1
    have hrx_lt : r * x < x := mul_lt_of_lt_one_left hx.1 hr.2
    have hxx₀ : x < x₀ := hx.2.trans_le (min_le_right δ x₀)
    have hsub := integral_Ioo_sub_integral_Ioo hrx_lt hxx₀ (hint (r * x) ⟨hrx0, hrx_lt.trans hxx₀⟩)
    have hb := (integral_Ioo_bounds_of_monotoneOn hmon hrx0 hrx_lt
      (hx.2.trans_le (min_le_left δ x₀))
      ((hint (r * x) ⟨hrx0, hrx_lt.trans hxx₀⟩).mono_set (Ioo_subset_Ioo_right hxx₀.le))).2
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hm (zero_lt_one.trans hs))] with x hx
    have hsx_m : s * x < m := by
      rw [mul_comm]; exact (lt_div_iff₀ (zero_lt_one.trans hs)).mp hx.2
    have hx_lt : x < s * x := lt_mul_of_one_lt_left hx.1 hs
    have hsxx₀ : s * x < x₀ := hsx_m.trans_le (min_le_right δ x₀)
    have hsub := integral_Ioo_sub_integral_Ioo hx_lt hsxx₀ (hint x ⟨hx.1, hx_lt.trans hsxx₀⟩)
    have hb := (integral_Ioo_bounds_of_monotoneOn hmon hx.1 hx_lt
      (hsx_m.trans_le (min_le_left δ x₀))
      ((hint x ⟨hx.1, hx_lt.trans hsxx₀⟩).mono_set (Ioo_subset_Ioo_right hsxx₀.le))).1
    linarith

/-- Zero-side Landau–Karamata Monotone Density Theorem for finite-endpoint tail integrals
(including the critical boundary $\rho = 0$): if $\ell$ is slowly varying at $0^+$, $g$ is
integrable on $(x, x_0)$ for all $x \in (0, x_0)$, $g$ is monotone or antitone on $(0, \delta)$
for some $\delta > 0$, $c \ne 0$, and
$\int_x^{x_0} g(y)\,\mathrm{d}y \sim c x^{-\rho} \ell(x)$ as $x \to 0^+$, then
$x^{\rho + 1} g(x) / \ell(x) \to c \rho$ as $x \to 0^+$. -/
public theorem IsSlowlyVaryingAtZero.tendsto_mul_rpow_div_of_integral_tail_isEquivalent
    {ℓ g : ℝ → ℝ} {x₀ δ c ρ : ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (hx₀ : 0 < x₀) (hδ : 0 < δ)
    (hc : c ≠ 0) (hmono : MonotoneOn g (Ioo 0 δ) ∨ AntitoneOn g (Ioo 0 δ))
    (hint : ∀ x ∈ Ioo 0 x₀, IntegrableOn g (Ioo x x₀) volume)
    (heq : (fun x ↦ ∫ y in Ioo x x₀, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-ρ) * ℓ x)) :
    Tendsto (fun x ↦ x ^ (ρ + 1) * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * ρ)) := by
  rcases hmono with hmon | hanti
  · exact tendsto_mul_rpow_div_of_integral_tail_monotone hℓ hx₀ hδ hc hmon hint heq
  · have hneg : (fun x ↦ ∫ y in Ioo x x₀, -g y) ~[𝓝[>] (0 : ℝ)]
        (fun x ↦ (-c) * x ^ (-ρ) * ℓ x) :=
      (heq.neg.congr_left (Eventually.of_forall fun x ↦ (integral_neg _).symm)).congr_right
        (Eventually.of_forall fun x ↦ by ring)
    have h := tendsto_mul_rpow_div_of_integral_tail_monotone hℓ hx₀ hδ (neg_ne_zero.mpr hc)
      hanti.neg (fun x hx ↦ (hint x hx).neg) hneg
    simpa only [neg_mul, mul_neg, neg_div, neg_neg] using h.neg

/-- Critical-boundary ($\rho = 0$) zero-side Landau–Karamata Monotone Density Theorem for
finite-endpoint tail integrals: if $\int_x^{x_0} g(y)\,\mathrm{d}y \sim c \ell(x)$ as
$x \to 0^+$ with $c \ne 0$ and $g$ monotone or antitone near $0^+$, then
$x g(x) / \ell(x) \to 0$ as $x \to 0^+$. -/
public theorem IsSlowlyVaryingAtZero.tendsto_mul_div_of_integral_tail_isEquivalent
    {ℓ g : ℝ → ℝ} {x₀ δ c : ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (hx₀ : 0 < x₀) (hδ : 0 < δ)
    (hc : c ≠ 0) (hmono : MonotoneOn g (Ioo 0 δ) ∨ AntitoneOn g (Ioo 0 δ))
    (hint : ∀ x ∈ Ioo 0 x₀, IntegrableOn g (Ioo x x₀) volume)
    (heq : (fun x ↦ ∫ y in Ioo x x₀, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * ℓ x)) :
    Tendsto (fun x ↦ x * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have heq' :
      (fun x ↦ ∫ y in Ioo x x₀, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-(0 : ℝ)) * ℓ x) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using heq
  simpa only [zero_add, Real.rpow_one, mul_zero] using
    hℓ.tendsto_mul_rpow_div_of_integral_tail_isEquivalent hx₀ hδ hc hmono hint heq'

private lemma tendsto_mul_rpow_div_of_integral_Ioi_monotone
    {ℓ g : ℝ → ℝ} {δ c ρ : ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (hδ : 0 < δ)
    (hc : c ≠ 0) (hmon : MonotoneOn g (Ioo 0 δ))
    (hint : ∀ x > (0 : ℝ), IntegrableOn g (Ioi x) volume)
    (heq : (fun x ↦ ∫ y in Ioi x, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-ρ) * ℓ x)) :
    Tendsto (fun x ↦ x ^ (ρ + 1) * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * ρ)) := by
  refine tendsto_mul_rpow_div_of_tail_squeeze hℓ hc heq (fun r hr ↦ ?_) (fun s hs ↦ ?_)
  · filter_upwards [Ioo_mem_nhdsGT hδ] with x hx
    have hrx0 : 0 < r * x := mul_pos hr.1 hx.1
    have hrx_lt : r * x < x := mul_lt_of_lt_one_left hx.1 hr.2
    have hsub := integral_Ioi_sub_integral_Ioi hrx_lt (hint (r * x) hrx0)
    have hb := (integral_Ioo_bounds_of_monotoneOn hmon hrx0 hrx_lt hx.2
      ((hint (r * x) hrx0).mono_set Ioo_subset_Ioi_self)).2
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (zero_lt_one.trans hs))] with x hx
    have hsxδ : s * x < δ := by
      rw [mul_comm]; exact (lt_div_iff₀ (zero_lt_one.trans hs)).mp hx.2
    have hx_lt : x < s * x := lt_mul_of_one_lt_left hx.1 hs
    have hsub := integral_Ioi_sub_integral_Ioi hx_lt (hint x hx.1)
    have hb := (integral_Ioo_bounds_of_monotoneOn hmon hx.1 hx_lt hsxδ
      ((hint x hx.1).mono_set Ioo_subset_Ioi_self)).1
    linarith

/-- Zero-side Landau–Karamata Monotone Density Theorem for infinite-endpoint tail integrals
(including the critical boundary $\rho = 0$): if $\ell$ is slowly varying at $0^+$, $g$ is
integrable on $(x, \infty)$ for all $x > 0$, $g$ is monotone or antitone on $(0, \delta)$ for
some $\delta > 0$, $c \ne 0$, and $\int_x^\infty g(y)\,\mathrm{d}y \sim c x^{-\rho} \ell(x)$
as $x \to 0^+$, then $x^{\rho + 1} g(x) / \ell(x) \to c \rho$ as $x \to 0^+$. -/
public theorem IsSlowlyVaryingAtZero.tendsto_mul_rpow_div_of_integral_Ioi_isEquivalent
    {ℓ g : ℝ → ℝ} {δ c ρ : ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (hδ : 0 < δ)
    (hc : c ≠ 0) (hmono : MonotoneOn g (Ioo 0 δ) ∨ AntitoneOn g (Ioo 0 δ))
    (hint : ∀ x > (0 : ℝ), IntegrableOn g (Ioi x) volume)
    (heq : (fun x ↦ ∫ y in Ioi x, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-ρ) * ℓ x)) :
    Tendsto (fun x ↦ x ^ (ρ + 1) * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 (c * ρ)) := by
  rcases hmono with hmon | hanti
  · exact tendsto_mul_rpow_div_of_integral_Ioi_monotone hℓ hδ hc hmon hint heq
  · have hneg : (fun x ↦ ∫ y in Ioi x, -g y) ~[𝓝[>] (0 : ℝ)]
        (fun x ↦ (-c) * x ^ (-ρ) * ℓ x) :=
      (heq.neg.congr_left (Eventually.of_forall fun x ↦ (integral_neg _).symm)).congr_right
        (Eventually.of_forall fun x ↦ by ring)
    have h := tendsto_mul_rpow_div_of_integral_Ioi_monotone hℓ hδ (neg_ne_zero.mpr hc)
      hanti.neg (fun x hx ↦ (hint x hx).neg) hneg
    simpa only [neg_mul, mul_neg, neg_div, neg_neg] using h.neg

/-- Critical-boundary ($\rho = 0$) zero-side Landau–Karamata Monotone Density Theorem for
infinite-endpoint tail integrals: if $\int_x^\infty g(y)\,\mathrm{d}y \sim c \ell(x)$ as
$x \to 0^+$ with $c \ne 0$ and $g$ monotone or antitone near $0^+$, then
$x g(x) / \ell(x) \to 0$ as $x \to 0^+$. -/
public theorem IsSlowlyVaryingAtZero.tendsto_mul_div_of_integral_Ioi_isEquivalent
    {ℓ g : ℝ → ℝ} {δ c : ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ) (hδ : 0 < δ)
    (hc : c ≠ 0) (hmono : MonotoneOn g (Ioo 0 δ) ∨ AntitoneOn g (Ioo 0 δ))
    (hint : ∀ x > (0 : ℝ), IntegrableOn g (Ioi x) volume)
    (heq : (fun x ↦ ∫ y in Ioi x, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * ℓ x)) :
    Tendsto (fun x ↦ x * g x / ℓ x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have heq' : (fun x ↦ ∫ y in Ioi x, g y) ~[𝓝[>] (0 : ℝ)] (fun x ↦ c * x ^ (-(0 : ℝ)) * ℓ x) := by
    simpa only [neg_zero, Real.rpow_zero, mul_one] using heq
  simpa only [zero_add, Real.rpow_one, mul_zero] using
    hℓ.tendsto_mul_rpow_div_of_integral_Ioi_isEquivalent hδ hc hmono hint heq'

end Asymptotics
