module

public import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Basic

import PaperLib.Analysis.FractionalCalculus.BernsteinConvolution.Bridge
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Unilateral Laplace Transforms and Lerch Uniqueness for Bernstein Derivatives

Establishes exponential integrability and exact unilateral Laplace transform formulas for the
generalized Caputo–Bernstein and Riemann–Liouville–Bernstein derivatives $\mathcal{D}_t^f u$ and
$\mathbb{D}_t^f u$, together with uniqueness of solutions to linear Caputo–Bernstein problems via
Lerch's theorem (`eq_of_laplace_eq_of_continuousOn`).

## Main declarations

- `MeasureTheory.integrableOn_exp_neg_mul_bernsteinCaputoDeriv`: $t \mapsto \mathrm{e}^{-x t}
  (\mathcal{D}_t^f u)(t)$ is integrable on $(0, \infty)$ whenever $x > 0$ and
  $t \mapsto \mathrm{e}^{-x t} u'(t) \in L^1(0, \infty)$.
- `MeasureTheory.laplace_bernsteinCaputoDeriv`:
  $\int_0^\infty \mathrm{e}^{-x t} (\mathcal{D}_t^f u)(t)\,\mathrm{d}t =
  f(x) \int_0^\infty \mathrm{e}^{-x t} u(t)\,\mathrm{d}t - \frac{f(x)}{x} u(0)$.
- `MeasureTheory.laplace_bernsteinRLDeriv`:
  $\int_0^\infty \mathrm{e}^{-x t} (\mathbb{D}_t^f u)(t)\,\mathrm{d}t =
  f(x) \int_0^\infty \mathrm{e}^{-x t} u(t)\,\mathrm{d}t - b\,u(0)$.
- `MeasureTheory.eqOn_of_bernsteinCaputoDeriv_eqOn`: uniqueness of continuous solutions to
  $\mathcal{D}_t^f u = \mathcal{D}_t^f v$ with $u(0) = v(0)$ for nontrivial Bernstein triplets.

## References

* Fabrizio Cinque, Enzo Orsingher, *Interacting point processes*, arXiv:2510.12531 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TauCeti
open scoped NNReal Topology

namespace MeasureTheory

section Laplace

private lemma integrableOn_and_integral_Ioi_conv {F₁ F₂ : ℝ → ℝ}
    (h₁ : IntegrableOn F₁ (Ioi 0)) (h₂ : IntegrableOn F₂ (Ioi 0)) :
    IntegrableOn (fun t ↦ ∫ s in Ioo 0 t, F₁ (t - s) * F₂ s) (Ioi 0) ∧
      (∫ t in Ioi 0, ∫ s in Ioo 0 t, F₁ (t - s) * F₂ s) =
        (∫ r in Ioi 0, F₁ r) * ∫ s in Ioi 0, F₂ s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g₁ : ℝ → ℝ := h₁.aestronglyMeasurable.mk F₁
  let g₂ : ℝ → ℝ := h₂.aestronglyMeasurable.mk F₂
  have hg₁_meas : Measurable g₁ := h₁.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₂_meas : Measurable g₂ := h₂.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hF₁_ae : F₁ =ᵐ[μ] g₁ := h₁.aestronglyMeasurable.ae_eq_mk
  have hF₂_ae : F₂ =ᵐ[μ] g₂ := h₂.aestronglyMeasurable.ae_eq_mk
  have hg₁_int : Integrable g₁ μ := h₁.congr hF₁_ae
  have hg₂_int : Integrable g₂ μ := h₂.congr hF₂_ae
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then g₁ (p.1 - p.2) * g₂ p.2 else 0
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hK_meas : Measurable K :=
    Measurable.ite hS ((hg₁_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hg₂_meas.comp measurable_snd)) measurable_const
  have hshift : ∀ s : ℝ, (IntegrableOn (fun t ↦ g₁ (t - s)) (Ioi s)) ∧
      (∫ t in Ioi s, g₁ (t - s) = ∫ r in Ioi 0, g₁ r) ∧
      (∫ t in Ioi s, ‖g₁ (t - s)‖ = ∫ r in Ioi 0, ‖g₁ r‖) := by
    intro s
    have hmp : MeasurePreserving (fun t : ℝ ↦ t - s) volume volume :=
      measurePreserving_sub_right volume s
    have hemb : MeasurableEmbedding (fun t : ℝ ↦ t - s) :=
      (Homeomorph.subRight s).measurableEmbedding
    have hpre : (fun t : ℝ ↦ t - s) ⁻¹' Ioi 0 = Ioi s := by
      ext t; simp
    refine ⟨?_, ?_, ?_⟩
    · have hi := (hmp.integrableOn_comp_preimage hemb).mpr hg₁_int
      rwa [hpre] at hi
    · have hi := hmp.setIntegral_preimage_emb hemb g₁ (Ioi 0)
      rwa [hpre] at hi
    · have hi := hmp.setIntegral_preimage_emb hemb (fun r ↦ ‖g₁ r‖) (Ioi 0)
      rwa [hpre] at hi
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
      have hint_s : Integrable ((Ioi s).indicator fun t ↦ g₁ (t - s) * g₂ s) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (hshift s).1.mul_const (g₂ s)
      refine hint_s.congr (ae_restrict_of_ae (Eventually.of_forall fun t ↦ ?_))
      dsimp only [K]
      split_ifs with hst
      · rw [indicator_of_mem hst]
      · rw [indicator_of_notMem hst]
    · have hdom : Integrable (fun s ↦ (∫ r in Ioi 0, ‖g₁ r‖) * ‖g₂ s‖) μ :=
        hg₂_int.norm.const_mul _
      refine hdom.mono'
        (hK_meas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
      have hslice : (fun t ↦ ‖K (t, s)‖) =
          (Ioi s).indicator (fun t ↦ ‖g₁ (t - s)‖ * ‖g₂ s‖) := by
        ext t
        dsimp only [K]
        split_ifs with hst
        · rw [indicator_of_mem hst, norm_mul]
        · rw [indicator_of_notMem hst, norm_zero]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show (∫ t, ‖K (t, s)‖ ∂μ) = ∫ t in Ioi s, ‖g₁ (t - s)‖ * ‖g₂ s‖ by
          rw [show (fun t ↦ ‖K (t, s)‖) = (Ioi s).indicator (fun t ↦ ‖g₁ (t - s)‖ * ‖g₂ s‖)
            from hslice, integral_indicator measurableSet_Ioi,
            Measure.restrict_restrict_of_subset hsub],
        integral_mul_const, (hshift s).2.2]
  have hslice_eq : ∀ t ∈ Ioi (0 : ℝ),
      (∫ s in Ioo 0 t, F₁ (t - s) * F₂ s) = ∫ s, K (t, s) ∂μ := by
    intro t _
    have hsub : Ioo 0 t ⊆ Ioi 0 := Ioo_subset_Ioi_self
    have hmp_t : MeasurePreserving (fun s : ℝ ↦ t - s) volume volume :=
      Measure.measurePreserving_sub_left volume t
    have hF₁_t : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), F₁ (t - s) = g₁ (t - s) := by
      let N : Set ℝ := {r | F₁ r ≠ g₁ r} ∩ Ioi 0
      have hN_zero : volume N = 0 := by
        have hae : μ {r | F₁ r ≠ g₁ r} = 0 := ae_iff.mp hF₁_ae
        rwa [Measure.restrict_apply' measurableSet_Ioi] at hae
      have hpre_zero : volume ((fun s : ℝ ↦ t - s) ⁻¹' N) = 0 := by
        rw [hmp_t.measure_preimage (NullMeasurableSet.of_null hN_zero), hN_zero]
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      refine measure_mono_null (fun s ⟨hne, hs⟩ ↦ ?_) hpre_zero
      exact ⟨hne, sub_pos.mpr hs.2⟩
    have hF₂_t : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), F₂ s = g₂ s :=
      ae_restrict_of_ae_restrict_of_subset hsub hF₂_ae
    have hae : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), F₁ (t - s) * F₂ s = g₁ (t - s) * g₂ s :=
      hF₁_t.mp (hF₂_t.mono fun s hs₂ hs₁ ↦ by rw [hs₁, hs₂])
    have hcongr : ∫ s in Ioo 0 t, F₁ (t - s) * F₂ s = ∫ s in Ioo 0 t, g₁ (t - s) * g₂ s :=
      integral_congr_ae hae
    have hind : ∫ s, K (t, s) ∂μ = ∫ s in Ioo 0 t, g₁ (t - s) * g₂ s := by
      have hK_ind : (fun s ↦ K (t, s)) =ᵐ[μ]
          (Ioo 0 t).indicator (fun s ↦ g₁ (t - s) * g₂ s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        dsimp only [K]
        split_ifs with hst
        · rw [indicator_of_mem (mem_Ioo.mpr ⟨hs, hst⟩)]
        · rw [indicator_of_notMem (fun h : s ∈ Ioo 0 t ↦ hst h.2)]
      rw [integral_congr_ae hK_ind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub]
    rw [hcongr, hind]
  refine ⟨?_, ?_⟩
  · exact hK_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hslice_eq t ht).symm)
  · have hswap : ∫ t, (∫ s, K (t, s) ∂μ) ∂μ = ∫ s, (∫ t, K (t, s) ∂μ) ∂μ :=
      integral_integral_swap (f := fun t s ↦ K (t, s)) hK_int
    have hcongr_t : ∫ t in Ioi 0, (∫ s in Ioo 0 t, F₁ (t - s) * F₂ s) =
        ∫ t, (∫ s, K (t, s) ∂μ) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioi hslice_eq
    have hrhs_s : ∀ᵐ s ∂μ, (∫ t, K (t, s) ∂μ) = (∫ r in Ioi 0, F₁ r) * F₂ s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hF₂_ae] with s (hs : 0 < s) hs₂
      have hsub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs.le
      have hK_ind : (fun t ↦ K (t, s)) = (Ioi s).indicator (fun t ↦ g₁ (t - s) * g₂ s) := by
        ext t
        dsimp only [K]
        split_ifs with hst
        · rw [indicator_of_mem hst]
        · rw [indicator_of_notMem hst]
      rw [hK_ind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub,
        integral_mul_const, (hshift s).2.1, ← integral_congr_ae hF₁_ae, ← hs₂, mul_comm]
    rw [hcongr_t, hswap, integral_congr_ae hrhs_s, integral_const_mul]

/-- If $x > 0$, $\nu$ is a Bernstein Lévy measure, and $u' \in L^1((0, \infty); \mathrm{e}^{-x t}
\mathrm{d}t)$, then $t \mapsto \mathrm{e}^{-x t}(\mathcal{D}_t^f u)(t)$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_exp_neg_mul_bernsteinCaputoDeriv (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hu' : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * deriv u t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) * bernsteinCaputoDeriv a b ν u t) (Ioi 0) := by
  have hconv := (integrableOn_and_integral_Ioi_conv hu'
    (integrableOn_exp_neg_mul_bernsteinTail a hν hx)).1
  have hterm1 : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * (b * deriv u t)) (Ioi 0) :=
    (hu'.const_mul b).congr (Eventually.of_forall fun t ↦ by dsimp only; ring)
  refine (hterm1.add hconv).congr_fun (fun t (_ : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [Pi.add_apply, bernsteinCaputoDeriv_def, mul_add, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  have hexp : -(x * (t - s)) + -(x * s) = -(x * t) := by ring
  calc Real.exp (-(x * (t - s))) * deriv u (t - s) *
        (Real.exp (-(x * s)) * bernsteinTail a ν s)
      = Real.exp (-(x * (t - s)) + -(x * s)) * (deriv u (t - s) * bernsteinTail a ν s) := by
        rw [Real.exp_add]; ring
    _ = Real.exp (-(x * t)) * (deriv u (t - s) * bernsteinTail a ν s) := by
        rw [hexp]

private lemma integral_Ioi_exp_neg_mul_deriv_eq {u : ℝ → ℝ} {x : ℝ}
    (hu_cont : ContinuousWithinAt u (Ici 0) 0)
    (hu_diff : ∀ t > 0, DifferentiableAt ℝ u t)
    (hu : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * u t) (Ioi 0))
    (hu' : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * deriv u t) (Ioi 0)) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * deriv u t =
      x * (∫ t in Ioi 0, Real.exp (-(x * t)) * u t) - u 0 := by
  let e : ℝ → ℝ := fun t ↦ Real.exp (-(x * t))
  let e' : ℝ → ℝ := fun t ↦ -x * Real.exp (-(x * t))
  have he_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt e (e' t) t := fun t _ ↦ by
    have hd := ((hasDerivAt_id' t).const_mul (-x)).exp
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · dsimp only [e]; ring_nf
    · dsimp only [e']; rw [neg_mul]; ring
  have hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (deriv u t) t := fun t ht ↦
    (hu_diff t (mem_Ioi.mp ht)).hasDerivAt
  have heu_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun r ↦ e r * u r) (e' t * u t + e t * deriv u t) t :=
    fun t ht ↦ (he_deriv t ht).mul (hu_deriv t ht)
  have he'u_int : IntegrableOn (fun t ↦ e' t * u t) (Ioi 0) :=
    (hu.const_mul (-x)).congr (Eventually.of_forall fun t ↦ by dsimp only [e']; ring)
  have htop : Tendsto (fun t ↦ e t * u t) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi heu_deriv (he'u_int.add hu') hu
  have hzero : Tendsto (fun t ↦ e t * u t) (𝓝[>] 0) (𝓝 (u 0)) := by
    have he0 : Tendsto e (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
      simpa [e] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
      hu_cont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa only [one_mul] using he0.mul hu0
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul he_deriv hu_deriv hu' he'u_int hzero htop
  rw [hibp, zero_sub]
  have heq : ∫ t in Ioi 0, e' t * u t = -x * ∫ t in Ioi 0, Real.exp (-(x * t)) * u t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [e']; ring
  rw [heq]
  ring

/-- **Unilateral Laplace transform of the Caputo–Bernstein derivative**: for $x > 0$, a Bernstein
Lévy measure $\nu$, and $u$ continuous at $0^+$, differentiable on $(0, \infty)$ with
$u, u' \in L^1((0, \infty); \mathrm{e}^{-x t}\,\mathrm{d}t)$,
$\int_0^\infty \mathrm{e}^{-x t} (\mathcal{D}_t^f u)(t)\,\mathrm{d}t =
f(x) \int_0^\infty \mathrm{e}^{-x t} u(t)\,\mathrm{d}t - \frac{f(x)}{x} u(0)$. -/
theorem laplace_bernsteinCaputoDeriv (a b : ℝ) {ν : Measure ℝ≥0}
    (hν : IsBernsteinLevyMeasure ν) {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hu_cont : ContinuousWithinAt u (Ici 0) 0)
    (hu_diff : ∀ t > 0, DifferentiableAt ℝ u t)
    (hu : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * u t) (Ioi 0))
    (hu' : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * deriv u t) (Ioi 0)) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * bernsteinCaputoDeriv a b ν u t =
      bernsteinLevyKhintchineExponent a b ν x * (∫ t in Ioi 0, Real.exp (-(x * t)) * u t) -
        (bernsteinLevyKhintchineExponent a b ν x / x) * u 0 := by
  have hconv := integrableOn_and_integral_Ioi_conv hu'
    (integrableOn_exp_neg_mul_bernsteinTail a hν hx)
  have hterm1 : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * (b * deriv u t)) (Ioi 0) :=
    (hu'.const_mul b).congr (Eventually.of_forall fun t ↦ by dsimp only; ring)
  have hsplit : ∫ t in Ioi 0, Real.exp (-(x * t)) * bernsteinCaputoDeriv a b ν u t =
      (∫ t in Ioi 0, Real.exp (-(x * t)) * (b * deriv u t)) +
        ∫ t in Ioi 0, ∫ s in Ioo 0 t,
          (Real.exp (-(x * (t - s))) * deriv u (t - s)) *
            (Real.exp (-(x * s)) * bernsteinTail a ν s) := by
    rw [← integral_add hterm1 hconv.1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [bernsteinCaputoDeriv_def, mul_add, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [show Real.exp (-(x * t)) = Real.exp (-(x * (t - s)) + -(x * s)) by congr 1; ring,
      Real.exp_add]
    ring
  have hb_term : ∫ t in Ioi 0, Real.exp (-(x * t)) * (b * deriv u t) =
      b * ∫ t in Ioi 0, Real.exp (-(x * t)) * deriv u t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [hsplit, hb_term, hconv.2,
    show b * (∫ t in Ioi 0, Real.exp (-(x * t)) * deriv u t) +
        (∫ r in Ioi 0, Real.exp (-(x * r)) * deriv u r) *
          (∫ s in Ioi 0, Real.exp (-(x * s)) * bernsteinTail a ν s) =
      (b + ∫ s in Ioi 0, Real.exp (-(x * s)) * bernsteinTail a ν s) *
        (∫ r in Ioi 0, Real.exp (-(x * r)) * deriv u r) by ring,
    integral_Ioi_exp_neg_mul_deriv_eq hu_cont hu_diff hu hu',
    ← laplace_bernsteinTail_eq a b hν hx]
  field_simp [hx.ne']

/-- **Unilateral Laplace transform of the Riemann–Liouville–Bernstein derivative**: for $x > 0$,
a Bernstein Lévy measure $\nu$, and $u \in C^1([0, T])$ for all $T > 0$ with
$u, u' \in L^1((0, \infty); \mathrm{e}^{-x t}\,\mathrm{d}t)$,
$\int_0^\infty \mathrm{e}^{-x t} (\mathbb{D}_t^f u)(t)\,\mathrm{d}t =
f(x) \int_0^\infty \mathrm{e}^{-x t} u(t)\,\mathrm{d}t - b\,u(0)$. -/
theorem laplace_bernsteinRLDeriv (a b : ℝ) {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    {u : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hu_c1 : ∀ T > 0, ContDiffOn ℝ 1 u (Icc 0 T))
    (hu : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * u t) (Ioi 0))
    (hu' : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * deriv u t) (Ioi 0)) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * bernsteinRLDeriv a b ν u t =
      bernsteinLevyKhintchineExponent a b ν x * (∫ t in Ioi 0, Real.exp (-(x * t)) * u t) -
        b * u 0 := by
  have hae : (fun t ↦ Real.exp (-(x * t)) * bernsteinRLDeriv a b ν u t) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ Real.exp (-(x * t)) *
        (bernsteinCaputoDeriv a b ν u t + bernsteinTail a ν t * u 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      eventually_continuousAt_bernsteinTail a hν] with t (ht : 0 < t) hcont
    rw [bernsteinRLDeriv_eq_bernsteinCaputoDeriv_add a b hν (hu_c1 (t + 1) (by linarith))
      ⟨ht, by linarith⟩ hcont]
  have hu_cont : ContinuousWithinAt u (Ici 0) 0 := by
    have hc := (hu_c1 1 one_pos).continuousOn.continuousWithinAt ⟨le_rfl, zero_le_one⟩
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      refine mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, mem_Iio.mpr one_pos, ?_⟩
      intro y hy
      exact ⟨hy.2, hy.1.le⟩
    exact hc.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnhds))
  have hu_diff : ∀ t > 0, DifferentiableAt ℝ u t := fun t ht ↦
    ((hu_c1 (t + 1) (by linarith)).differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht (by linarith))
  have hint1 := integrableOn_exp_neg_mul_bernsteinCaputoDeriv a b hν hx hu'
  have hint2 : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * (bernsteinTail a ν t * u 0))
      (Ioi 0) :=
    ((integrableOn_exp_neg_mul_bernsteinTail a hν hx).mul_const (u 0)).congr
      (Eventually.of_forall fun t ↦ by dsimp only; ring)
  rw [integral_congr_ae hae,
    show (fun t ↦ Real.exp (-(x * t)) * (bernsteinCaputoDeriv a b ν u t +
        bernsteinTail a ν t * u 0)) =
      fun t ↦ Real.exp (-(x * t)) * bernsteinCaputoDeriv a b ν u t +
        Real.exp (-(x * t)) * (bernsteinTail a ν t * u 0) from funext fun _ ↦ by ring,
    integral_add hint1 hint2, laplace_bernsteinCaputoDeriv a b hν hx hu_cont hu_diff hu hu',
    show ∫ t in Ioi 0, Real.exp (-(x * t)) * (bernsteinTail a ν t * u 0) =
      (∫ t in Ioi 0, Real.exp (-(x * t)) * bernsteinTail a ν t) * u 0 by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring]
  have htail := laplace_bernsteinTail_eq a b hν hx
  have hdiv : ∫ s in Ioi 0, Real.exp (-(x * s)) * bernsteinTail a ν s =
      bernsteinLevyKhintchineExponent a b ν x / x - b := by
    rw [← htail]
    field_simp [hx.ne']
    ring
  rw [hdiv]
  ring

private lemma bernsteinLevyKhintchineExponent_pos_of_nontrivial {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    (hne : 0 < a ∨ 0 < b ∨ ν (Ioi 0) ≠ 0) {x : ℝ} (hx : 0 < x) :
    0 < bernsteinLevyKhintchineExponent a b ν x := by
  rw [bernsteinLevyKhintchineExponent_apply]
  rcases hne with ha_pos | hb_pos | hν_ne
  · linarith [mul_nonneg hb hx.le, bernsteinLevyJumpExponent_nonneg ν hx.le]
  · linarith [mul_pos hb_pos hx, bernsteinLevyJumpExponent_nonneg ν hx.le]
  · have hjump_pos : 0 < bernsteinLevyJumpExponent ν x := by
      rw [bernsteinLevyJumpExponent_apply]
      have hint := integrable_one_sub_exp_neg_mul_of_integrable_min_one hν.integrable_min_one hx.le
      rw [integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun w ↦ sub_nonneg.mpr (exp_neg_mul_le_one hx.le w)) hint]
      have hsupp : Function.support (fun w : ℝ≥0 ↦ 1 - Real.exp (-(x * (w : ℝ)))) = Ioi 0 := by
        ext w
        rw [Function.mem_support, mem_Ioi]
        constructor
        · intro hne0
          by_contra hw0
          have hwz : w = 0 := le_antisymm (not_lt.mp hw0) bot_le
          simp [hwz] at hne0
        · intro hw
          have hlt : Real.exp (-(x * (w : ℝ))) < 1 :=
            Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hx (NNReal.coe_pos.mpr hw)))
          linarith
      rw [hsupp]
      exact pos_iff_ne_zero.mpr hν_ne
    linarith [mul_nonneg hb hx.le]

/-- **Uniqueness for Caputo–Bernstein linear equations via Lerch's theorem**: if
$(a, b, \nu)$ is a nontrivial Bernstein triplet ($a > 0$, $b > 0$, or $\nu((0, \infty)) \neq 0$)
and two functions $u, v$ continuous on $[0, \infty)$ and differentiable on $(0, \infty)$ agree at
$0$, have exponentially integrable values and derivatives at some rate $s_0 > 0$, and satisfy
$\mathcal{D}_t^f u = \mathcal{D}_t^f v$ on $(0, \infty)$, then $u = v$ on $[0, \infty)$. -/
theorem eqOn_of_bernsteinCaputoDeriv_eqOn {a b s₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ν : Measure ℝ≥0} (hν : IsBernsteinLevyMeasure ν)
    (hne : 0 < a ∨ 0 < b ∨ ν (Ioi 0) ≠ 0) (hs₀ : 0 < s₀)
    {u v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    (hu_diff : ∀ t > 0, DifferentiableAt ℝ u t) (hv_diff : ∀ t > 0, DifferentiableAt ℝ v t)
    (huv0 : u 0 = v 0)
    (hD : EqOn (bernsteinCaputoDeriv a b ν u) (bernsteinCaputoDeriv a b ν v) (Ioi 0))
    (hu : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * u t) (Ioi 0))
    (hv : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * v t) (Ioi 0))
    (hu' : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * deriv u t) (Ioi 0))
    (hv' : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * deriv v t) (Ioi 0)) :
    EqOn u v (Ici 0) := by
  have hint_ge : ∀ {w : ℝ → ℝ} {x : ℝ}, s₀ ≤ x →
      IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * w t) (Ioi 0) →
      IntegrableOn (fun t ↦ Real.exp (-(x * t)) * w t) (Ioi 0) := by
    intro w x hx hw
    have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-(x * t)) * w t)
        (volume.restrict (Ioi 0)) := by
      have heq : (fun t ↦ Real.exp (-(x * t)) * w t) =
          fun t ↦ Real.exp (-((x - s₀) * t)) * (Real.exp (-(s₀ * t)) * w t) := by
        ext t
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [heq]
      exact (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul hw.aestronglyMeasurable
    refine Integrable.mono hw hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hx ht.le))) (abs_nonneg _)
  have hlap_eq : ∀ x : ℝ, s₀ ≤ x →
      ∫ t in Ioi 0, Real.exp (-(x * t)) * u t = ∫ t in Ioi 0, Real.exp (-(x * t)) * v t := by
    intro x hx
    have hx_pos : 0 < x := hs₀.trans_le hx
    have hfx_pos : 0 < bernsteinLevyKhintchineExponent a b ν x :=
      bernsteinLevyKhintchineExponent_pos_of_nontrivial ha hb hν hne hx_pos
    have hLu := laplace_bernsteinCaputoDeriv a b hν hx_pos
      (hu_cont.continuousWithinAt (mem_Ici.mpr le_rfl)) hu_diff (hint_ge hx hu) (hint_ge hx hu')
    have hLv := laplace_bernsteinCaputoDeriv a b hν hx_pos
      (hv_cont.continuousWithinAt (mem_Ici.mpr le_rfl)) hv_diff (hint_ge hx hv) (hint_ge hx hv')
    have hD_int : ∫ t in Ioi 0, Real.exp (-(x * t)) * bernsteinCaputoDeriv a b ν u t =
        ∫ t in Ioi 0, Real.exp (-(x * t)) * bernsteinCaputoDeriv a b ν v t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hD ht]
    have heq : bernsteinLevyKhintchineExponent a b ν x *
          (∫ t in Ioi 0, Real.exp (-(x * t)) * u t) -
        (bernsteinLevyKhintchineExponent a b ν x / x) * u 0 =
        bernsteinLevyKhintchineExponent a b ν x *
          (∫ t in Ioi 0, Real.exp (-(x * t)) * v t) -
        (bernsteinLevyKhintchineExponent a b ν x / x) * v 0 := by
      rw [← hLu, ← hLv, hD_int]
    rw [huv0] at heq
    have hmul : bernsteinLevyKhintchineExponent a b ν x *
        (∫ t in Ioi 0, Real.exp (-(x * t)) * u t) =
        bernsteinLevyKhintchineExponent a b ν x *
          (∫ t in Ioi 0, Real.exp (-(x * t)) * v t) := by linarith
    exact mul_left_cancel₀ hfx_pos.ne' hmul
  have hIoi := eq_of_laplace_eq_of_continuousOn
    (hu_cont.mono Ioi_subset_Ici_self) (hv_cont.mono Ioi_subset_Ici_self) hu hv hlap_eq
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · exact huv0
  · exact hIoi ht_pos

end Laplace

end MeasureTheory
