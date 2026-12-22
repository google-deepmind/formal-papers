module

public import PaperLib.Analysis.MetricGraph.SecularStripBounds
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Poisson Representation of the Logarithmic Secular Function

Establishes the upper half-plane Poisson representation of `MetricGraph.logSecular` on connected
compact rayless metric multigraphs `G : MetricGraph V BEdge Empty`:

1. **Poisson kernel summability**: `MetricGraph.poissonKernel_summable_of_connected` shows that
   the multiplicity-weighted symmetric Poisson kernel series over positive real zeros of
   `G.secularDet` is summable for every `k₀ : ℝ` and `ε > 0`.
2. **Upper half-plane Poisson representation**: `MetricGraph.logSecular_re_eq_poissonSum` proves
   by rectangular contour integration against the difference of upper/lower Cauchy kernels that
   `(G.logSecular (k₀ + ε * I)).re` equals the Poisson kernel sum over all real zeros of
   `G.secularDet`, weighted by analytic vanishing order.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main declarations

- `MetricGraph.poissonKernel_summable_of_connected`
- `MetricGraph.logSecular_re_eq_poissonSum`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Topology

section PoissonRepresentation

variable {V BEdge : Type*}

/-- Summability of the multiplicity-weighted symmetric Poisson kernel series over all positive
real zeros `r > 0` of `G.secularDet`, for any `k₀ : ℝ` and `ε > 0`. -/
theorem poissonKernel_summable_of_connected [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    (k₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } ↦
      (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) *
        (ε / ((k₀ - r.val) ^ 2 + ε ^ 2) + ε / ((k₀ + r.val) ^ 2 + ε ^ 2))) := by
  let C : ℝ := 2 * (2 * ε + (1 + 2 * k₀ ^ 2) / ε)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_)
    ((summable_analyticOrderNatAt_secularDet_inv_sq hG).mul_left C)
  have hbd : ∀ a : ℝ, (a = k₀ - r.val ∨ a = k₀ + r.val) →
      ε / (a ^ 2 + ε ^ 2) ≤ (2 * ε + (1 + 2 * k₀ ^ 2) / ε) * (1 + r.val ^ 2)⁻¹ := by
    intro a ha
    have ha_sq : r.val ^ 2 ≤ 2 * a ^ 2 + 2 * k₀ ^ 2 := by
      rcases ha with rfl | rfl <;> nlinarith [sq_nonneg (r.val - 2 * k₀), sq_nonneg (r.val +
          2 * k₀)]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hε_ne : ε ≠ 0 := hε.ne'
    have hineq : ε * (1 + r.val ^ 2) ≤
        (2 * ε + (1 + 2 * k₀ ^ 2) / ε) * (a ^ 2 + ε ^ 2) := by
      have h1 : ε * (1 + r.val ^ 2) ≤ ε * (1 + 2 * k₀ ^ 2 + 2 * a ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hε.le
      have h2 : ε * (1 + 2 * k₀ ^ 2 + 2 * a ^ 2) =
          (1 + 2 * k₀ ^ 2) * ε + 2 * ε * a ^ 2 := by ring
      have h3 : (2 * ε + (1 + 2 * k₀ ^ 2) / ε) * (a ^ 2 + ε ^ 2) =
          2 * ε * a ^ 2 + 2 * ε ^ 3 + (1 + 2 * k₀ ^ 2) / ε * a ^ 2 +
            (1 + 2 * k₀ ^ 2) * ε := by field_simp; ring
      have h4 : 0 ≤ 2 * ε ^ 3 + (1 + 2 * k₀ ^ 2) / ε * a ^ 2 := by positivity
      linarith
    linarith
  have h1 := hbd (k₀ - r.val) (Or.inl rfl)
  have h2 := hbd (k₀ + r.val) (Or.inr rfl)
  have hsum : ε / ((k₀ - r.val) ^ 2 + ε ^ 2) + ε / ((k₀ + r.val) ^ 2 + ε ^ 2) ≤
      C * (1 + r.val ^ 2)⁻¹ := by
    dsimp [C]
    linarith
  calc (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) *
        (ε / ((k₀ - r.val) ^ 2 + ε ^ 2) + ε / ((k₀ + r.val) ^ 2 + ε ^ 2))
      ≤ (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) * (C * (1 + r.val ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = C * ((analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) * (1 + r.val ^ 2)⁻¹) := by ring

private lemma integrable_inv_sub_sq_add_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun x : ℝ ↦ ((x - c) ^ 2 + a ^ 2)⁻¹) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have h1 : Integrable (fun y : ℝ ↦ (1 + (a⁻¹ * y) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha_ne)
  have h2 : Integrable (fun x : ℝ ↦ a⁻¹ ^ 2 * (1 + (a⁻¹ * (x - c)) ^ 2)⁻¹) :=
    (h1.const_mul (a⁻¹ ^ 2)).comp_sub_right c
  refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  field_simp; ring

private lemma integral_inv_sub_sq_add_sq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ x : ℝ, ((x - c) ^ 2 + a ^ 2)⁻¹ = Real.pi / a := by
  have ha_ne : a ≠ 0 := ha.ne'
  calc ∫ x : ℝ, ((x - c) ^ 2 + a ^ 2)⁻¹
      = ∫ x : ℝ, a⁻¹ ^ 2 * (1 + (a⁻¹ * (x - c)) ^ 2)⁻¹ := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        field_simp; ring
    _ = ∫ y : ℝ, a⁻¹ ^ 2 * (1 + (a⁻¹ * y) ^ 2)⁻¹ :=
        MeasureTheory.integral_sub_right_eq_self (fun y : ℝ ↦ a⁻¹ ^ 2 * (1 + (a⁻¹ * y) ^ 2)⁻¹) c
    _ = a⁻¹ ^ 2 * ∫ y : ℝ, (1 + (a⁻¹ * y) ^ 2)⁻¹ := MeasureTheory.integral_const_mul _ _
    _ = a⁻¹ ^ 2 * (|(a⁻¹)⁻¹| • ∫ u : ℝ, (1 + u ^ 2)⁻¹) := by
        rw [MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) a⁻¹]
    _ = Real.pi / a := by
        rw [integral_univ_inv_one_add_sq, inv_inv, abs_of_pos ha, smul_eq_mul]
        field_simp

private lemma intervalIntegral_inv_sub_sq_add_sq_le {a : ℝ} (ha : 0 < a) (c u v : ℝ)
    (huv : u ≤ v) :
    ∫ x in u..v, ((x - c) ^ 2 + a ^ 2)⁻¹ ≤ Real.pi / a := by
  rw [intervalIntegral.integral_of_le huv, ← integral_inv_sub_sq_add_sq ha c]
  exact MeasureTheory.setIntegral_le_integral (integrable_inv_sub_sq_add_sq ha c)
    (Filter.Eventually.of_forall fun _ ↦ by positivity)

private lemma meromorphicAt_sub_inv_univ (w z : ℂ) :
    MeromorphicAt (fun x : ℂ ↦ (x - w)⁻¹) z := by
  by_cases hz : z = w
  · subst hz
    exact TauCeti.Contour.meromorphicAt_sub_inv z
  · exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz)).meromorphicAt

private lemma norm_sub_inv_sub_conj_le {k₀ ε : ℝ} (hε : 0 < ε) (z : ℂ)
    (hfar : 4 * ε ^ 2 ≤ (z.re - k₀) ^ 2 + z.im ^ 2) :
    ‖(z - ((k₀ : ℂ) + ε * Complex.I))⁻¹ -
        (z - starRingEnd ℂ ((k₀ : ℂ) + ε * Complex.I))⁻¹‖ ≤
      8 / 3 * ε / ((z.re - k₀) ^ 2 + z.im ^ 2) := by
  let z₀ : ℂ := (k₀ : ℂ) + ε * Complex.I
  have hconj : starRingEnd ℂ z₀ = (k₀ : ℂ) - ε * Complex.I := by
    simp [z₀, sub_eq_add_neg]
  have hprod : (z - z₀) * (z - starRingEnd ℂ z₀) = (z - (k₀ : ℂ)) ^ 2 + (ε : ℂ) ^ 2 := by
    calc (z - z₀) * (z - starRingEnd ℂ z₀)
        = (z - (k₀ : ℂ)) ^ 2 - ((ε : ℂ) * Complex.I) ^ 2 := by
          rw [hconj]; dsimp [z₀]; ring
      _ = (z - (k₀ : ℂ)) ^ 2 + (ε : ℂ) ^ 2 := by
          rw [mul_pow, Complex.I_sq]; ring
  have hnorm_sub : ‖z - (k₀ : ℂ)‖ ^ 2 = (z.re - k₀) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    ring
  have hnorm_prod : 3 / 4 * ((z.re - k₀) ^ 2 + z.im ^ 2) ≤
      ‖(z - z₀) * (z - starRingEnd ℂ z₀)‖ := by
    rw [hprod]
    have htri := norm_add_le ((z - (k₀ : ℂ)) ^ 2 + (ε : ℂ) ^ 2) (-((ε : ℂ) ^ 2))
    have heq : (z - (k₀ : ℂ)) ^ 2 + (ε : ℂ) ^ 2 + -((ε : ℂ) ^ 2) = (z - (k₀ : ℂ)) ^ 2 := by ring
    rw [heq, norm_neg, norm_pow, norm_pow, hnorm_sub, Complex.norm_real,
      Real.norm_of_nonneg hε.le] at htri
    linarith
  have hpos_den : 0 < (z.re - k₀) ^ 2 + z.im ^ 2 := by nlinarith [sq_pos_of_pos hε]
  have hprod_pos : 0 < ‖(z - z₀) * (z - starRingEnd ℂ z₀)‖ := by linarith
  have hz1 : z - z₀ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  have hz2 : z - starRingEnd ℂ z₀ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  have hdiff : (z - z₀)⁻¹ - (z - starRingEnd ℂ z₀)⁻¹ =
      (2 * (ε : ℂ) * Complex.I) / ((z - z₀) * (z - starRingEnd ℂ z₀)) := by
    rw [hconj]
    have h1 : z - ((k₀ : ℂ) + ε * Complex.I) ≠ 0 := by simpa [z₀] using hz1
    have h2 : z - ((k₀ : ℂ) - ε * Complex.I) ≠ 0 := by simpa [hconj] using hz2
    field_simp [h1, h2]
    ring
  rw [hdiff, norm_div]
  have hnum : ‖2 * (ε : ℂ) * Complex.I‖ = 2 * ε := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hε.le]
  rw [hnum]
  calc 2 * ε / ‖(z - z₀) * (z - starRingEnd ℂ z₀)‖
      ≤ 2 * ε / (3 / 4 * ((z.re - k₀) ^ 2 + z.im ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hnorm_prod
    _ = 8 / 3 * ε / ((z.re - k₀) ^ 2 + z.im ^ 2) := by
      field_simp [hpos_den.ne']
      ring

private lemma residue_logSecular_mul_kernel_real [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (k₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    TauCeti.Contour.residue
        (fun z ↦ G.logSecular z *
          ((z - ((k₀ : ℂ) + ε * Complex.I))⁻¹ -
            (z - starRingEnd ℂ ((k₀ : ℂ) + ε * Complex.I))⁻¹)) (s : ℂ) =
      ((-2 * (analyticOrderNatAt G.secularDet (s : ℂ) : ℝ) *
        (ε / ((k₀ - s) ^ 2 + ε ^ 2)) : ℝ) : ℂ) := by
  let z₀ : ℂ := (k₀ : ℂ) + ε * Complex.I
  let K : ℂ → ℂ := fun z ↦ (z - z₀)⁻¹ - (z - starRingEnd ℂ z₀)⁻¹
  have hK_mero : MeromorphicAt K (s : ℂ) :=
    (meromorphicAt_sub_inv_univ z₀ (s : ℂ)).sub
      (meromorphicAt_sub_inv_univ (starRingEnd ℂ z₀) (s : ℂ))
  have hF_mero : MeromorphicAt (fun z ↦ G.logSecular z * K z) (s : ℂ) :=
    (G.meromorphicAt_logSecular (s : ℂ)).mul hK_mero
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hF_mero ?_
  have hord : meromorphicOrderAt G.secularDet (s : ℂ) =
      ((analyticOrderNatAt G.secularDet (s : ℂ) : ℤ) : WithTop ℤ) := by
    rw [(G.analyticAt_secularDet (s : ℂ)).meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (analyticOrderAt_secularDet_ne_top hG (s : ℂ))]
    rfl
  obtain ⟨g, hg_an, hg_ne, hpp⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (G.analyticAt_secularDet (s : ℂ)).meromorphicAt hord
  have hg_cont : ContinuousAt (logDeriv g) (s : ℂ) := by
    have hdg_cont : ContinuousAt (deriv g) (s : ℂ) := hg_an.deriv.continuousAt
    exact (hdg_cont.div hg_an.continuousAt hg_ne).congr
      (Filter.Eventually.of_forall fun z ↦ (logDeriv_apply g z).symm)
  have hlog_tend : Tendsto (fun z ↦ (z - (s : ℂ)) * G.logSecular z) (𝓝[≠] (s : ℂ))
      (𝓝 (Complex.I * (analyticOrderNatAt G.secularDet (s : ℂ) : ℂ))) := by
    have hev : (fun z ↦ (z - (s : ℂ)) * G.logSecular z) =ᶠ[𝓝[≠] (s : ℂ)]
        fun z ↦ (z - (s : ℂ)) * (G.totalLen : ℂ) +
          Complex.I * ((analyticOrderNatAt G.secularDet (s : ℂ) : ℂ) +
            (z - (s : ℂ)) * logDeriv g z) := by
      filter_upwards [hpp, self_mem_nhdsWithin] with z hz hzne
      have hsub_ne : z - (s : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
      rw [G.logSecular_def z, hz]
      field_simp [hsub_ne]
      push_cast
      ring
    refine Tendsto.congr' hev.symm ?_
    have hsub0 : Tendsto (fun z ↦ z - (s : ℂ)) (𝓝[≠] (s : ℂ)) (𝓝 0) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by simp)
    have ht1 : Tendsto (fun z ↦ (z - (s : ℂ)) * (G.totalLen : ℂ)) (𝓝[≠] (s : ℂ)) (𝓝 0) := by
      simpa using hsub0.mul_const (G.totalLen : ℂ)
    have ht2 : Tendsto (fun z ↦ (z - (s : ℂ)) * logDeriv g z) (𝓝[≠] (s : ℂ)) (𝓝 0) := by
      simpa using hsub0.mul (hg_cont.mono_left nhdsWithin_le_nhds)
    have ht3 : Tendsto (fun z ↦ (z - (s : ℂ)) * (G.totalLen : ℂ) +
        Complex.I * ((analyticOrderNatAt G.secularDet (s : ℂ) : ℂ) +
          (z - (s : ℂ)) * logDeriv g z)) (𝓝[≠] (s : ℂ))
        (𝓝 (0 + Complex.I * ((analyticOrderNatAt G.secularDet (s : ℂ) : ℂ) + 0))) :=
      ht1.add (tendsto_const_nhds.mul (tendsto_const_nhds.add ht2))
    simpa using ht3
  have hs1 : (s : ℂ) - z₀ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [z₀] at him
    linarith
  have hs2 : (s : ℂ) - starRingEnd ℂ z₀ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [z₀] at him
    linarith
  have hK_cont : ContinuousAt K (s : ℂ) :=
    ((continuousAt_id.sub continuousAt_const).inv₀ hs1).sub
      ((continuousAt_id.sub continuousAt_const).inv₀ hs2)
  have hprod_tend : Tendsto (fun z ↦ (z - (s : ℂ)) * (G.logSecular z * K z))
      (𝓝[≠] (s : ℂ))
      (𝓝 (Complex.I * (analyticOrderNatAt G.secularDet (s : ℂ) : ℂ) * K (s : ℂ))) := by
    have heq : (fun z ↦ (z - (s : ℂ)) * (G.logSecular z * K z)) =
        fun z ↦ ((z - (s : ℂ)) * G.logSecular z) * K z := by
      funext z; ring
    rw [heq]
    exact hlog_tend.mul (hK_cont.mono_left nhdsWithin_le_nhds)
  have hval : Complex.I * (analyticOrderNatAt G.secularDet (s : ℂ) : ℂ) * K (s : ℂ) =
      ((-2 * (analyticOrderNatAt G.secularDet (s : ℂ) : ℝ) *
        (ε / ((k₀ - s) ^ 2 + ε ^ 2)) : ℝ) : ℂ) := by
    have hden_pos : (k₀ - s) ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hK_val : K (s : ℂ) = (2 * (ε : ℂ) * Complex.I) / (((k₀ - s) ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      dsimp [K, z₀]
      have hc1 : (s : ℂ) - ((k₀ : ℂ) + ε * Complex.I) ≠ 0 := hs1
      have hconj : starRingEnd ℂ ((k₀ : ℂ) + ε * Complex.I) = (k₀ : ℂ) - ε * Complex.I := by
        simp [sub_eq_add_neg]
      have hc2' : (s : ℂ) - ((k₀ : ℂ) - ε * Complex.I) ≠ 0 := by
        rw [← hconj]
        exact hs2
      have hden_c : (((k₀ - s) ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos
      rw [hconj]
      field_simp [hc1, hc2', hden_c]
      push_cast
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      linear_combination 2 * (ε : ℂ) ^ 3 * hI3
    rw [hK_val]
    push_cast
    have hden_c : ((k₀ : ℂ) - s) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast hden_pos
    field_simp [hden_c]
    rw [Complex.I_sq]
    ring
  rwa [hval] at hprod_tend

/-- **Poisson representation of `Re (G.logSecular)` in the upper half-plane**: for every
`k₀ ∈ ℝ` and `ε > 0`, `(G.logSecular (k₀ + ε * I)).re` equals the absolutely convergent
sum of Poisson kernels at all real zeros of `G.secularDet` weighted by multiplicity. -/
theorem logSecular_re_eq_poissonSum [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {k₀ ε : ℝ} (hε : 0 < ε) :
    (G.logSecular ((k₀ : ℂ) + (ε : ℂ) * Complex.I)).re =
      (analyticOrderNatAt G.secularDet 0 : ℝ) * (ε / (k₀ ^ 2 + ε ^ 2)) +
        ∑' r : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 },
          (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) *
            (ε / ((k₀ - r.val) ^ 2 + ε ^ 2) + ε / ((k₀ + r.val) ^ 2 + ε ^ 2)) := by
  classical
  let z₀ : ℂ := (k₀ : ℂ) + (ε : ℂ) * Complex.I
  let K : ℂ → ℂ := fun z ↦ (z - z₀)⁻¹ - (z - starRingEnd ℂ z₀)⁻¹
  let F : ℂ → ℂ := fun z ↦ G.logSecular z * K z
  have hz₀_im : z₀.im = ε := by simp [z₀]
  have hcz₀_im : (starRingEnd ℂ z₀).im = -ε := by simp [z₀]
  have hz₀_ne_cz₀ : z₀ ≠ starRingEnd ℂ z₀ := fun h ↦ by
    have := congrArg Complex.im h
    rw [hz₀_im, hcz₀_im] at this
    linarith
  have hdet_z₀ : G.secularDet z₀ ≠ 0 := G.secularDet_ne_zero_of_im_pos hG (hz₀_im ▸ hε)
  have hdet_cz₀ : G.secularDet (starRingEnd ℂ z₀) ≠ 0 :=
    G.secularDet_ne_zero_of_im_ne_zero hG (by rw [hcz₀_im]; linarith)
  have hres_z₀ : TauCeti.Contour.residue F z₀ = G.logSecular z₀ := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      ((G.meromorphicAt_logSecular z₀).mul ((meromorphicAt_sub_inv_univ z₀ z₀).sub
        (meromorphicAt_sub_inv_univ (starRingEnd ℂ z₀) z₀))) ?_
    have hev : (fun z ↦ (z - z₀) * F z) =ᶠ[𝓝[≠] z₀]
        fun z ↦ G.logSecular z - (z - z₀) * G.logSecular z * (z - starRingEnd ℂ z₀)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
      dsimp [F, K]
      field_simp [hne]
    refine Tendsto.congr' hev.symm ?_
    have hlog_c : ContinuousAt G.logSecular z₀ :=
      (G.analyticAt_logSecular_of_secularDet_ne_zero hdet_z₀).continuousAt
    have hinv_c : ContinuousAt (fun z ↦ (z - starRingEnd ℂ z₀)⁻¹) z₀ :=
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz₀_ne_cz₀)
    have h0 : Tendsto (fun z ↦ z - z₀) (𝓝[≠] z₀) (𝓝 0) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by simp [z₀])
    have hsub := hlog_c.tendsto.mono_left nhdsWithin_le_nhds |>.sub
      ((h0.mul (hlog_c.tendsto.mono_left nhdsWithin_le_nhds)).mul
        (hinv_c.tendsto.mono_left nhdsWithin_le_nhds))
    simpa using hsub
  have hres_cz₀ :
      TauCeti.Contour.residue F (starRingEnd ℂ z₀) = starRingEnd ℂ (G.logSecular z₀) := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      ((G.meromorphicAt_logSecular (starRingEnd ℂ z₀)).mul
        ((meromorphicAt_sub_inv_univ z₀ (starRingEnd ℂ z₀)).sub
          (meromorphicAt_sub_inv_univ (starRingEnd ℂ z₀) (starRingEnd ℂ z₀)))) ?_
    have hev : (fun z ↦ (z - starRingEnd ℂ z₀) * F z) =ᶠ[𝓝[≠] (starRingEnd ℂ z₀)]
        fun z ↦ (z - starRingEnd ℂ z₀) * G.logSecular z * (z - z₀)⁻¹ - G.logSecular z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : z - starRingEnd ℂ z₀ ≠ 0 := sub_ne_zero.mpr hz
      dsimp [F, K]
      field_simp [hne]
    refine Tendsto.congr' hev.symm ?_
    have hlog_c : ContinuousAt G.logSecular (starRingEnd ℂ z₀) :=
      (G.analyticAt_logSecular_of_secularDet_ne_zero hdet_cz₀).continuousAt
    have hinv_c : ContinuousAt (fun z ↦ (z - z₀)⁻¹) (starRingEnd ℂ z₀) :=
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz₀_ne_cz₀.symm)
    have h0 : Tendsto (fun z ↦ z - starRingEnd ℂ z₀) (𝓝[≠] (starRingEnd ℂ z₀)) (𝓝 0) :=
      (continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds |>.trans
        (by simp [z₀])
    have hlim := ((h0.mul (hlog_c.tendsto.mono_left nhdsWithin_le_nhds)).mul
      (hinv_c.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hlog_c.tendsto.mono_left nhdsWithin_le_nhds)
    have hconj := G.logSecular_conj_of_im_ne_zero hG (by rw [hz₀_im]; exact hε.ne')
    simpa [hconj] using hlim
  obtain ⟨C_strip, hC_strip, hstrip⟩ := norm_logSecular_strip_bound_exists hG
  obtain ⟨C_im, hC_im, him⟩ := G.norm_logSecular_le_of_im_ge hG zero_lt_one
  let C_bd : ℝ := max C_strip C_im
  have hC_bd_nn : 0 ≤ C_bd := le_max_of_le_left hC_strip
  let N_start : ℕ := ⌈2 * |k₀| + 4 * ε + 2⌉₊
  let g : { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } → ℝ := fun r ↦
    (analyticOrderNatAt G.secularDet (r.val : ℂ) : ℝ) *
      (ε / ((k₀ - r.val) ^ 2 + ε ^ 2) + ε / ((k₀ + r.val) ^ 2 + ε ^ 2))
  have hg_sum : Summable g := poissonKernel_summable_of_connected hG k₀ hε
  let lhs : ℝ := (G.logSecular z₀).re
  let a₀ : ℝ := (analyticOrderNatAt G.secularDet 0 : ℝ) * (ε / (k₀ ^ 2 + ε ^ 2))
  have happrox : ∀ n : ℕ, N_start ≤ n →
      ∃ P : Finset { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 },
        (∀ r, r.val < (n : ℝ) → r ∈ P) ∧
          |lhs - (a₀ + ∑ r ∈ P, g r)| ≤ (4 * C_bd * ε) / (n : ℝ) := by
    intro n hn
    obtain ⟨R_n, hRn_mem, hRn_ne, hRn_bd⟩ := hstrip (n : ℝ)
    have hn_real : 2 * |k₀| + 4 * ε + 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hn_ge2 : (2 : ℝ) ≤ n := by linarith [abs_nonneg k₀, hε]
    have hRn_ge : (n : ℝ) ≤ R_n := hRn_mem.1
    have hRn_pos : 0 < R_n := by linarith
    have hn_pos : (0 : ℝ) < n := by linarith
    let z_n : ℂ := (-R_n : ℂ) - (n : ℂ) * Complex.I
    let w_n : ℂ := (R_n : ℂ) + (n : ℂ) * Complex.I
    have hzn_re : z_n.re = -R_n := by simp [z_n]
    have hzn_im : z_n.im = -(n : ℝ) := by simp [z_n]
    have hwn_re : w_n.re = R_n := by simp [w_n]
    have hwn_im : w_n.im = (n : ℝ) := by simp [w_n]
    have hre_le : z_n.re ≤ w_n.re := by linarith
    have him_le : z_n.im ≤ w_n.im := by linarith
    let rad : ℝ := R_n + n + 2
    let U_n : Set ℂ := Metric.ball 0 rad
    have hrad_pos : 0 < rad := by dsimp [rad]; linarith
    have hrect_sub : z_n.Rectangle w_n ⊆ U_n := by
      intro p hp
      rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hre_le,
        Set.uIcc_of_le him_le, hzn_re, hwn_re, hzn_im, hwn_im] at hp
      have hpre : |p.re| ≤ R_n := abs_le.mpr hp.1
      have hpim : |p.im| ≤ n := abs_le.mpr hp.2
      rw [Metric.mem_ball, dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im p).trans_lt (by dsimp [rad]; linarith)
    have hfront : ∀ p ∈ frontier (z_n.Rectangle w_n),
        G.secularDet p ≠ 0 ∧ p ≠ z₀ ∧ p ≠ starRingEnd ℂ z₀ ∧ ‖G.logSecular p‖ ≤ C_bd := by
      intro p hp
      rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm, Complex.mem_reProdIm,
        Set.uIcc_of_le hre_le, Set.uIcc_of_le him_le, hzn_re, hwn_re, hzn_im, hwn_im] at hp
      rcases hp with ⟨_, hpim⟩ | ⟨hpre, _⟩
      · have hpim_abs : |p.im| = n := by
          rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hpim
          rcases hpim with h | h <;> rw [h] <;> simp
        have him1 : 1 ≤ |p.im| := by linarith
        have hp_ne0 : p.im ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at him1
          linarith
        have hdet : G.secularDet p ≠ 0 := G.secularDet_ne_zero_of_im_ne_zero hG hp_ne0
        have hp_z₀ : p ≠ z₀ := fun h ↦ by
          rw [h, hz₀_im, abs_of_pos hε] at hpim_abs
          linarith [abs_nonneg k₀]
        have hp_cz₀ : p ≠ starRingEnd ℂ z₀ := fun h ↦ by
          rw [h, hcz₀_im, abs_neg, abs_of_pos hε] at hpim_abs
          linarith [abs_nonneg k₀]
        have hbd : ‖G.logSecular p‖ ≤ C_bd := by
          rcases le_abs.mp him1 with h | h
          · exact (him p h).trans (le_max_right _ _)
          · have h1 : 1 ≤ (-p).im := by simp; linarith
            rw [← norm_neg, ← G.logSecular_neg_of_im_ne_zero hG hp_ne0]
            exact (him (-p) h1).trans (le_max_right _ _)
        exact ⟨hdet, hp_z₀, hp_cz₀, hbd⟩
      · have hpre_cases : p.re = -R_n ∨ p.re = R_n := by simpa using hpre
        have hpre_abs : |p.re| = R_n := by
          rcases hpre_cases with h | h <;> simp [h, abs_of_pos hRn_pos]
        have hp_z₀ : p ≠ z₀ := fun h ↦ by
          have : z₀.re = k₀ := by simp [z₀]
          rw [h, this] at hpre_abs
          linarith [abs_nonneg k₀]
        have hp_cz₀ : p ≠ starRingEnd ℂ z₀ := fun h ↦ by
          have : (starRingEnd ℂ z₀).re = k₀ := by simp [z₀]
          rw [h, this] at hpre_abs
          linarith [abs_nonneg k₀]
        rcases hpre_cases with hre_neg | hre_pos
        · have hneg_eq : -p = (R_n : ℂ) + ((-p.im : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [hre_neg]
          have hdet_neg : G.secularDet (-p) ≠ 0 := hneg_eq ▸ hRn_ne (-p.im)
          have hdet : G.secularDet p ≠ 0 := by
            intro h0
            have h1 := G.secularDet_neg hG p
            rw [h0, mul_zero] at h1
            exact hdet_neg h1
          have hbd : ‖G.logSecular p‖ ≤ C_bd := by
            have hneg_log := G.logSecular_neg hG hdet
            have hbd1 : ‖G.logSecular (-p)‖ ≤ C_strip := hneg_eq ▸ hRn_bd (-p.im)
            rw [hneg_log, norm_neg] at hbd1
            exact hbd1.trans (le_max_left _ _)
          exact ⟨hdet, hp_z₀, hp_cz₀, hbd⟩
        · have hp_eq : p = (R_n : ℂ) + (p.im : ℂ) * Complex.I := by
            apply Complex.ext <;> simp [hre_pos]
          have hdet : G.secularDet p ≠ 0 := hp_eq ▸ hRn_ne p.im
          have hbd : ‖G.logSecular p‖ ≤ C_bd := by
            have h1 := hRn_bd p.im
            have h2 : (R_n : ℂ) + (p.im : ℂ) * Complex.I = p := hp_eq.symm
            rw [h2] at h1
            exact h1.trans (le_max_left _ _)
          exact ⟨hdet, hp_z₀, hp_cz₀, hbd⟩
    have hI_cb : Complex.I ∈ Metric.closedBall (0 : ℂ) rad := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_I]
      dsimp [rad]; linarith
    have hI_ne : G.secularDet Complex.I ≠ 0 := G.secularDet_ne_zero_of_im_pos hG (by simp)
    obtain ⟨Z_n, hZ_n, _⟩ :=
      (G.analyticOnNhd_secularDet.mono (Set.subset_univ (Metric.closedBall (0 : ℂ) rad)))
        |>.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hI_cb hI_ne
    let S_n : Finset ℂ := insert z₀ (insert (starRingEnd ℂ z₀) Z_n)
    have hF_diff : DifferentiableOn ℂ F (U_n \ (S_n : Set ℂ)) := by
      intro z hz
      have hzS : z ∉ S_n := hz.2
      have hzz₀ : z ≠ z₀ := fun h ↦ hzS (by simp [S_n, h])
      have hzcz₀ : z ≠ starRingEnd ℂ z₀ := fun h ↦ hzS (by simp [S_n, h])
      have hdet : G.secularDet z ≠ 0 := fun h0 ↦ by
        have hzU : z ∈ Metric.ball (0 : ℂ) rad := hz.1
        exact hzS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hZ_n z).mpr ⟨hzU, h0⟩)))
      have hlog : AnalyticAt ℂ G.logSecular z := G.analyticAt_logSecular_of_secularDet_ne_zero hdet
      have hK : DifferentiableAt ℂ (fun w ↦ (w - z₀)⁻¹ - (w - starRingEnd ℂ z₀)⁻¹) z :=
        ((differentiableAt_id.sub (differentiableAt_const z₀)).inv (sub_ne_zero.mpr hzz₀)).sub
          ((differentiableAt_id.sub (differentiableAt_const (starRingEnd ℂ z₀))).inv
            (sub_ne_zero.mpr hzcz₀))
      exact (hlog.differentiableAt.mul hK).differentiableWithinAt
    have hγU : ∀ t ∈ Set.uIcc (0 : ℝ) 4, z_n.rectBoundary w_n t ∈ U_n := fun t _ ↦
      hrect_sub (Complex.rectBoundary_mem_rectangle t)
    have hoff : ∀ t ∈ Set.uIcc (0 : ℝ) 4, z_n.rectBoundary w_n t ∉ (S_n : Set ℂ) := by
      intro t _ htS
      have hfr := Complex.rectBoundary_mem_frontier t (z := z_n) (w := w_n)
      obtain ⟨hdet, hz1, hz2, _⟩ := hfront _ hfr
      simp only [Finset.mem_coe, S_n, Finset.mem_insert] at htS
      rcases htS with h | h | htZ
      · exact hz1 h
      · exact hz2 h
      · exact hdet ((hZ_n _).mp htZ).2
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous isOpen_ball
      hF_diff (Complex.isPiecewiseC1On_rectBoundary z_n w_n).absolutelyContinuousOnInterval hγU
      ((Complex.rectBoundary_zero z_n w_n).trans (Complex.rectBoundary_four z_n w_n).symm)
      hoff (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    have hz₀_ioo : z₀ ∈ Set.Ioo z_n.re w_n.re ×ℂ Set.Ioo z_n.im w_n.im := by
      rw [Complex.mem_reProdIm, hzn_re, hwn_re, hzn_im, hwn_im, hz₀_im]
      have hz₀_re : z₀.re = k₀ := by simp [z₀]
      rw [hz₀_re]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_nonneg k₀, le_abs_self k₀, neg_abs_le k₀]
    have hcz₀_ioo :
        starRingEnd ℂ z₀ ∈ Set.Ioo z_n.re w_n.re ×ℂ Set.Ioo z_n.im w_n.im := by
      rw [Complex.mem_reProdIm, hzn_re, hwn_re, hzn_im, hwn_im, hcz₀_im]
      have hcz₀_re : (starRingEnd ℂ z₀).re = k₀ := by simp [z₀]
      rw [hcz₀_re]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_nonneg k₀, le_abs_self k₀, neg_abs_le k₀]
    have hw_z₀ : TauCeti.Contour.windingNumber (z_n.rectBoundary w_n) 0 4 z₀ = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one hz₀_ioo
    have hw_cz₀ :
        TauCeti.Contour.windingNumber (z_n.rectBoundary w_n) 0 4 (starRingEnd ℂ z₀) = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one hcz₀_ioo
    have hz₀_notZ : z₀ ∉ Z_n := fun h ↦ hdet_z₀ ((hZ_n z₀).mp h).2
    have hcz₀_notZ : starRingEnd ℂ z₀ ∉ Z_n := fun h ↦ hdet_cz₀ ((hZ_n _).mp h).2
    have hsum_split :
        (∑ s ∈ S_n, (TauCeti.Contour.windingNumber (z_n.rectBoundary w_n) 0 4 s : ℂ) *
            TauCeti.Contour.residue F s) =
          G.logSecular z₀ + starRingEnd ℂ (G.logSecular z₀) +
            ∑ s ∈ Z_n.filter (fun s ↦ s ∈ z_n.Rectangle w_n), TauCeti.Contour.residue F s := by
      have hmem1 : z₀ ∉ insert (starRingEnd ℂ z₀) Z_n := by
        simp [hz₀_ne_cz₀, hz₀_notZ]
      have hmem2 : starRingEnd ℂ z₀ ∉ Z_n := hcz₀_notZ
      rw [show S_n = insert z₀ (insert (starRingEnd ℂ z₀) Z_n) from rfl,
        Finset.sum_insert hmem1, Finset.sum_insert hmem2, hw_z₀, hw_cz₀, hres_z₀, hres_cz₀]
      simp only [one_mul, add_assoc]
      congr 2
      rw [← Finset.sum_filter_add_sum_filter_not Z_n (fun s ↦ s ∈ z_n.Rectangle w_n)]
      have hsum_in :
          ∑ s ∈ Z_n.filter (fun s ↦ s ∈ z_n.Rectangle w_n),
              (TauCeti.Contour.windingNumber (z_n.rectBoundary w_n) 0 4 s : ℂ) *
                TauCeti.Contour.residue F s =
            ∑ s ∈ Z_n.filter (fun s ↦ s ∈ z_n.Rectangle w_n), TauCeti.Contour.residue F s := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsZ : s ∈ Z_n := (Finset.mem_filter.mp hs).1
        have hsR : s ∈ z_n.Rectangle w_n := (Finset.mem_filter.mp hs).2
        have hs_nfr : s ∉ frontier (z_n.Rectangle w_n) := fun hfr ↦
          (hfront s hfr).1 ((hZ_n s).mp hsZ).2
        have hs_ioo := Complex.mem_Ioo_reProdIm_of_mem_rectangle hre_le him_le hsR hs_nfr
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hs_ioo, one_mul]
      have hsum_out :
          ∑ s ∈ Z_n.filter (fun s ↦ ¬s ∈ z_n.Rectangle w_n),
              (TauCeti.Contour.windingNumber (z_n.rectBoundary w_n) 0 4 s : ℂ) *
                TauCeti.Contour.residue F s = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs_out : s ∉ z_n.Rectangle w_n := (Finset.mem_filter.mp hs).2
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hs_out, zero_mul]
      rw [hsum_in, hsum_out, add_zero]
    let Z_rect := Z_n.filter (fun s ↦ s ∈ z_n.Rectangle w_n)
    have hZ_rect_real : ∀ s ∈ Z_rect, s.im = 0 ∧ G.secularDet s = 0 ∧ |s.re| < R_n := by
      intro s hs
      have hsZ : s ∈ Z_n := (Finset.mem_filter.mp hs).1
      have hsR : s ∈ z_n.Rectangle w_n := (Finset.mem_filter.mp hs).2
      have hdet0 : G.secularDet s = 0 := ((hZ_n s).mp hsZ).2
      have him0 : s.im = 0 := by
        by_contra him
        exact G.secularDet_ne_zero_of_im_ne_zero hG him hdet0
      have hs_nfr : s ∉ frontier (z_n.Rectangle w_n) := fun hfr ↦ (hfront s hfr).1 hdet0
      have hs_ioo := Complex.mem_Ioo_reProdIm_of_mem_rectangle hre_le him_le hsR hs_nfr
      rw [Complex.mem_reProdIm, hzn_re, hwn_re] at hs_ioo
      exact ⟨him0, hdet0, abs_lt.mpr hs_ioo.1⟩
    have hZ_zero_sum :
        ∑ s ∈ Z_rect.filter (fun s ↦ s.re = 0), TauCeti.Contour.residue F s =
          ((-2 * a₀ : ℝ) : ℂ) := by
      by_cases h0 : (0 : ℂ) ∈ Z_rect
      · have heq : Z_rect.filter (fun s ↦ s.re = 0) = {0} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hs, hre⟩ ↦ ?_, fun h ↦ ?_⟩
          · exact Complex.ext hre (hZ_rect_real s hs).1
          · subst h; exact ⟨h0, rfl⟩
        rw [heq, Finset.sum_singleton]
        have hres0 := residue_logSecular_mul_kernel_real hG k₀ hε 0
        simpa [F, K, z₀, a₀, mul_assoc] using hres0
      · have heq : Z_rect.filter (fun s ↦ s.re = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hs hre
          have hzero : s = 0 := Complex.ext hre (hZ_rect_real s hs).1
          exact h0 (hzero ▸ hs)
        have h0_rect : (0 : ℂ) ∈ z_n.Rectangle w_n := by
          rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hre_le,
            Set.uIcc_of_le him_le, hzn_re, hwn_re, hzn_im, hwn_im]
          simp only [zero_re, zero_im, Set.mem_Icc]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have h0_notZ : (0 : ℂ) ∉ Z_n := fun h ↦ h0 (Finset.mem_filter.mpr ⟨h, h0_rect⟩)
        have hdet0 : G.secularDet 0 ≠ 0 := fun h ↦ h0_notZ ((hZ_n 0).mpr ⟨hrect_sub h0_rect, h⟩)
        have hord0 : analyticOrderNatAt G.secularDet 0 = 0 := by
          have hat := (G.analyticAt_secularDet 0).analyticOrderAt_eq_zero.mpr hdet0
          simp [analyticOrderNatAt, hat]
        rw [heq, Finset.sum_empty]
        simp [a₀, hord0]
    let Z_pos := Z_rect.filter (fun s ↦ 0 < s.re)
    let Z_neg := Z_rect.filter (fun s ↦ s.re < 0)
    have hZ_neg_eq : Z_neg = Z_pos.image Neg.neg := by
      ext s
      simp only [Z_neg, Z_pos, Finset.mem_filter, Finset.mem_image]
      refine ⟨fun ⟨hs, hlt⟩ ↦ ⟨-s, ⟨?_, by simp; linarith⟩, neg_neg s⟩, ?_⟩
      · obtain ⟨him, hdet, hre⟩ := hZ_rect_real s hs
        have hnegU : -s ∈ U_n := by simpa [U_n, Metric.mem_ball, dist_zero_right] using
          ((hZ_n s).mp (Finset.mem_filter.mp hs).1).1
        have hneg_det : G.secularDet (-s) = 0 := by
          rw [G.secularDet_neg hG s, hdet, mul_zero]
        have hneg_rect : -s ∈ z_n.Rectangle w_n := by
          rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hre_le,
            Set.uIcc_of_le him_le, hzn_re, hwn_re, hzn_im, hwn_im]
          have h1 := abs_lt.mp hre
          simp only [neg_re, neg_im, him, neg_zero]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        exact Finset.mem_filter.mpr ⟨(hZ_n (-s)).mpr ⟨hnegU, hneg_det⟩, hneg_rect⟩
      · rintro ⟨t, ⟨ht, hgt⟩, rfl⟩
        obtain ⟨him, hdet, hre⟩ := hZ_rect_real t ht
        have hnegU : -t ∈ U_n := by simpa [U_n, Metric.mem_ball, dist_zero_right] using
          ((hZ_n t).mp (Finset.mem_filter.mp ht).1).1
        have hneg_det : G.secularDet (-t) = 0 := by
          rw [G.secularDet_neg hG t, hdet, mul_zero]
        have hneg_rect : -t ∈ z_n.Rectangle w_n := by
          rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hre_le,
            Set.uIcc_of_le him_le, hzn_re, hwn_re, hzn_im, hwn_im]
          have h1 := abs_lt.mp hre
          simp only [neg_re, neg_im, him, neg_zero]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        exact ⟨Finset.mem_filter.mpr ⟨(hZ_n (-t)).mpr ⟨hnegU, hneg_det⟩, hneg_rect⟩,
          by simp; linarith⟩
    have hZ_part :
        ∑ s ∈ Z_rect, TauCeti.Contour.residue F s =
          ((-2 * a₀ : ℝ) : ℂ) +
            ∑ s ∈ Z_pos, (TauCeti.Contour.residue F s + TauCeti.Contour.residue F (-s)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Z_rect (fun s ↦ s.re = 0)]
      have hne0_split : Z_rect.filter (fun s ↦ ¬s.re = 0) = Z_pos ∪ Z_neg := by
        ext s
        simp only [Z_pos, Z_neg, Finset.mem_filter, Finset.mem_union]
        grind
      have hdisj : Disjoint Z_pos Z_neg := Finset.disjoint_left.mpr fun s hp hn_mem ↦ by
        linarith [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hn_mem).2]
      rw [hne0_split, Finset.sum_union hdisj, hZ_neg_eq,
        Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h), ← Finset.sum_add_distrib, hZ_zero_sum]
    let mkPos : ∀ s ∈ Z_pos, { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } := fun s hs ↦
      ⟨s.re, (Finset.mem_filter.mp hs).2, by
        obtain ⟨him, hdet, _⟩ := hZ_rect_real s (Finset.mem_filter.mp hs).1
        have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him])
        rwa [← hs_eq]⟩
    let P : Finset { r : ℝ // 0 < r ∧ G.secularDet (r : ℂ) = 0 } := Z_pos.attach.image
      fun x ↦ mkPos x.val x.property
    have hP_cov : ∀ r, r.val < (n : ℝ) → r ∈ P := by
      intro r hr
      have hrU : (r.val : ℂ) ∈ U_n := by
        dsimp only [U_n]
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg r.property.1.le]
        dsimp [rad]; linarith
      have hr_rect : (r.val : ℂ) ∈ z_n.Rectangle w_n := by
        rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le hre_le,
          Set.uIcc_of_le him_le, hzn_re, hwn_re, hzn_im, hwn_im]
        simp only [ofReal_re, ofReal_im, Set.mem_Icc]
        exact ⟨⟨by linarith [r.property.1], by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hr_Zpos : (r.val : ℂ) ∈ Z_pos :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨(hZ_n _).mpr ⟨hrU, r.property.2⟩, hr_rect⟩, r.property.1⟩
      refine Finset.mem_image.mpr ⟨⟨(r.val : ℂ), hr_Zpos⟩, Finset.mem_attach _ _, ?_⟩
      ext
      simp [mkPos]
    have hP_sum :
        ∑ s ∈ Z_pos, (TauCeti.Contour.residue F s + TauCeti.Contour.residue F (-s)) =
          ((-2 * ∑ r ∈ P, g r : ℝ) : ℂ) := by
      have hterm : ∀ s (hs : s ∈ Z_pos),
          TauCeti.Contour.residue F s + TauCeti.Contour.residue F (-s) =
            ((-2 * g (mkPos s hs) : ℝ) : ℂ) := by
        intro s hs
        obtain ⟨him, _, _⟩ := hZ_rect_real s (Finset.mem_filter.mp hs).1
        have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him])
        have hns_eq : -s = ((-s.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
        have hr1 := residue_logSecular_mul_kernel_real hG k₀ hε s.re
        have hr2 := residue_logSecular_mul_kernel_real hG k₀ hε (-s.re)
        rw [← hs_eq] at hr1
        rw [← hns_eq] at hr2
        have hord_neg : analyticOrderNatAt G.secularDet (-s) = analyticOrderNatAt G.secularDet s :=
          analyticOrderNatAt_secularDet_neg hG s
        dsimp only [F, K, z₀]
        rw [hr1, hr2, hord_neg]
        dsimp [g, mkPos]
        rw [← hs_eq]
        push_cast
        ring
      have h1 : ∑ s ∈ Z_pos, (TauCeti.Contour.residue F s + TauCeti.Contour.residue F (-s)) =
          ∑ x ∈ Z_pos.attach, ((-2 * g (mkPos x.val x.property) : ℝ) : ℂ) := by
        rw [← Finset.sum_attach Z_pos fun s ↦
          TauCeti.Contour.residue F s + TauCeti.Contour.residue F (-s)]
        exact Finset.sum_congr rfl fun x _ ↦ hterm x.val x.property
      have hinj : ∀ a ∈ Z_pos.attach, ∀ b ∈ Z_pos.attach,
          mkPos a.val a.property = mkPos b.val b.property → a = b := by
        intro a _ b _ hab
        have hre : a.val.re = b.val.re := congrArg (fun r ↦ r.val) hab
        have hima := (hZ_rect_real a.val (Finset.mem_filter.mp a.property).1).1
        have himb := (hZ_rect_real b.val (Finset.mem_filter.mp b.property).1).1
        exact Subtype.ext (Complex.ext hre (hima.trans himb.symm))
      rw [h1, ← Finset.sum_image (f := fun r ↦ ((-2 * g r : ℝ) : ℂ)) hinj]
      change ∑ r ∈ P, ((-2 * g r : ℝ) : ℂ) = ((-2 * ∑ r ∈ P, g r : ℝ) : ℂ)
      push_cast
      rw [Finset.mul_sum]
    have hconj_re : G.logSecular z₀ + starRingEnd ℂ (G.logSecular z₀) = ((2 * lhs : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [lhs]; ring
      · simp
    have hcontour_eq :
        ∫ t in (0 : ℝ)..4, deriv (z_n.rectBoundary w_n) t • F (z_n.rectBoundary w_n t) =
          2 * (Real.pi : ℂ) * Complex.I * (((2 * lhs - 2 * (a₀ + ∑ r ∈ P, g r) : ℝ) : ℂ)) := by
      rw [hres_thm]
      simp only [smul_eq_mul]
      rw [hsum_split, hZ_part, hP_sum, hconj_re]
      push_cast
      ring
    have hF_cont : ContinuousOn F (frontier (z_n.Rectangle w_n)) := by
      intro p hp
      obtain ⟨hdet, hp1, hp2, _⟩ := hfront p hp
      have hlog : ContinuousAt G.logSecular p :=
        (G.analyticAt_logSecular_of_secularDet_ne_zero hdet).continuousAt
      have hK : ContinuousAt K p :=
        ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hp1)).sub
          ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hp2))
      exact (hlog.mul hK).continuousWithinAt
    have hrect_int := Complex.integral_rectBoundary hF_cont
    have hside_horiz : ∀ y : ℝ, |y| = n →
        ‖∫ x in z_n.re..w_n.re, F (x + y * Complex.I)‖ ≤
          C_bd * (8 / 3 * ε) * (Real.pi / n) := by
      intro y hy
      rw [hzn_re, hwn_re]
      have h_le : ∀ x ∈ Set.Icc (-R_n) R_n,
          ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            C_bd * (8 / 3 * ε) * ((x - k₀) ^ 2 + (n : ℝ) ^ 2)⁻¹ := by
        intro x hx_mem
        have hfr : (x : ℂ) + (y : ℂ) * Complex.I ∈ frontier (z_n.Rectangle w_n) := by
          rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
            Set.uIcc_of_le (by linarith), hzn_re, hwn_re, hzn_im, hwn_im]
          refine Or.inl ⟨by simpa using hx_mem, ?_⟩
          rcases abs_eq hn_pos.le |>.mp hy with rfl | rfl <;> simp
        have hbd_p := (hfront _ hfr).2.2.2
        have hfar : 4 * ε ^ 2 ≤ (((x : ℂ) + (y : ℂ) * Complex.I).re - k₀) ^ 2 +
            ((x : ℂ) + (y : ℂ) * Complex.I).im ^ 2 := by
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero, add_im, mul_im, zero_add]
          have hy_sq : y ^ 2 = (n : ℝ) ^ 2 := by rw [← sq_abs, hy]
          rw [hy_sq]
          have h4ε : 4 * ε ≤ (n : ℝ) := by linarith [abs_nonneg k₀]
          have h16ε : 16 * ε ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (x - k₀)]
        have hK_le := norm_sub_inv_sub_conj_le hε ((x : ℂ) + (y : ℂ) * Complex.I) hfar
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, add_im, mul_im, zero_add] at hK_le
        have hy_sq : y ^ 2 = (n : ℝ) ^ 2 := by rw [← sq_abs, hy]
        rw [hy_sq] at hK_le
        calc ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖
            = ‖G.logSecular ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
                ‖K ((x : ℂ) + (y : ℂ) * Complex.I)‖ := norm_mul _ _
          _ ≤ C_bd * (8 / 3 * ε / ((x - k₀) ^ 2 + (n : ℝ) ^ 2)) :=
              mul_le_mul hbd_p hK_le (norm_nonneg _) hC_bd_nn
          _ = C_bd * (8 / 3 * ε) * ((x - k₀) ^ 2 + (n : ℝ) ^ 2)⁻¹ := by ring
      have h_int_F : IntervalIntegrable (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I))
          MeasureTheory.volume (-R_n) R_n := by
        refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
        have hfr : (x : ℂ) + (y : ℂ) * Complex.I ∈ frontier (z_n.Rectangle w_n) := by
          rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
            Set.uIcc_of_le (by linarith), hzn_re, hwn_re, hzn_im, hwn_im]
          refine Or.inl ⟨by simpa [Set.uIcc_of_le (by linarith : -R_n ≤ R_n)] using hx, ?_⟩
          rcases abs_eq hn_pos.le |>.mp hy with rfl | rfl <;> simp
        have hcont : ContinuousAt F ((x : ℂ) + (y : ℂ) * Complex.I) := by
          obtain ⟨hdet, hp1, hp2, _⟩ := hfront _ hfr
          exact ((G.analyticAt_logSecular_of_secularDet_ne_zero hdet).continuousAt.mul
            (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hp1)).sub
              ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hp2))))
        have hpath : Continuous (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
        exact (hcont.comp (f := fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)
          hpath.continuousAt).continuousWithinAt
      have h_int_bd : IntervalIntegrable
          (fun x : ℝ ↦ C_bd * (8 / 3 * ε) * ((x - k₀) ^ 2 + (n : ℝ) ^ 2)⁻¹)
          MeasureTheory.volume (-R_n) R_n :=
        ((integrable_inv_sub_sq_add_sq hn_pos k₀).const_mul _).intervalIntegrable
      calc ‖∫ x in (-R_n)..R_n, F ((x : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ∫ x in (-R_n)..R_n, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ x in (-R_n)..R_n, C_bd * (8 / 3 * ε) * ((x - k₀) ^ 2 + (n : ℝ) ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith) h_int_F.norm h_int_bd h_le
        _ = C_bd * (8 / 3 * ε) * ∫ x in (-R_n)..R_n, ((x - k₀) ^ 2 + (n : ℝ) ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C_bd * (8 / 3 * ε) * (Real.pi / n) :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral_inv_sub_sq_add_sq_le hn_pos k₀ (-R_n) R_n (by linarith))
              (by positivity)
    have hside_vert : ∀ x : ℝ, |x| = R_n →
        ‖∫ y in z_n.im..w_n.im, F (x + y * Complex.I)‖ ≤
          C_bd * (8 / 3 * ε) * (2 * Real.pi / n) := by
      intro x hx
      rw [hzn_im, hwn_im]
      have hx_dist : (n : ℝ) / 2 ≤ |x - k₀| := by
        have h1 : |x| - |k₀| ≤ |x - k₀| := abs_sub_abs_le_abs_sub x k₀
        linarith
      have h_le : ∀ y ∈ Set.Icc (-(n : ℝ)) n,
          ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            C_bd * (8 / 3 * ε) * ((y - 0) ^ 2 + ((n : ℝ) / 2) ^ 2)⁻¹ := by
        intro y hy_mem
        have hfr : (x : ℂ) + (y : ℂ) * Complex.I ∈ frontier (z_n.Rectangle w_n) := by
          rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
            Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), hzn_re, hwn_re, hzn_im, hwn_im]
          refine Or.inr ⟨?_, by simpa using hy_mem⟩
          rcases abs_eq hRn_pos.le |>.mp hx with rfl | rfl <;> simp
        have hbd_p := (hfront _ hfr).2.2.2
        have hxk_sq : ((n : ℝ) / 2) ^ 2 ≤ (x - k₀) ^ 2 := by
          have := sq_le_sq.mpr (show |(n : ℝ) / 2| ≤ |x - k₀| by
            rw [abs_of_pos (by positivity)]; exact hx_dist)
          exact this
        have hfar : 4 * ε ^ 2 ≤ (((x : ℂ) + (y : ℂ) * Complex.I).re - k₀) ^ 2 +
            ((x : ℂ) + (y : ℂ) * Complex.I).im ^ 2 := by
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero, add_im, mul_im, zero_add]
          have h2ε : 2 * ε ≤ (n : ℝ) / 2 := by linarith [abs_nonneg k₀]
          have h4ε : 4 * ε ^ 2 ≤ ((n : ℝ) / 2) ^ 2 := by nlinarith
          linarith [sq_nonneg y]
        have hK_le := norm_sub_inv_sub_conj_le hε ((x : ℂ) + (y : ℂ) * Complex.I) hfar
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero, add_im, mul_im, zero_add] at hK_le
        have hden_le : (y - 0) ^ 2 + ((n : ℝ) / 2) ^ 2 ≤ (x - k₀) ^ 2 + y ^ 2 := by linarith
        have hinv_le : ((x - k₀) ^ 2 + y ^ 2)⁻¹ ≤ ((y - 0) ^ 2 + ((n : ℝ) / 2) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) hden_le
        calc ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖
            = ‖G.logSecular ((x : ℂ) + (y : ℂ) * Complex.I)‖ *
                ‖K ((x : ℂ) + (y : ℂ) * Complex.I)‖ := norm_mul _ _
          _ ≤ C_bd * (8 / 3 * ε / ((x - k₀) ^ 2 + y ^ 2)) :=
              mul_le_mul hbd_p hK_le (norm_nonneg _) hC_bd_nn
          _ = C_bd * (8 / 3 * ε) * ((x - k₀) ^ 2 + y ^ 2)⁻¹ := by ring
          _ ≤ C_bd * (8 / 3 * ε) * ((y - 0) ^ 2 + ((n : ℝ) / 2) ^ 2)⁻¹ := by gcongr
      have h_int_F : IntervalIntegrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I))
          MeasureTheory.volume (-(n : ℝ)) n := by
        refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
        have hfr : (x : ℂ) + (y : ℂ) * Complex.I ∈ frontier (z_n.Rectangle w_n) := by
          rw [Complex.frontier_rectangle, Set.mem_union, Complex.mem_reProdIm,
            Complex.mem_reProdIm, Set.uIcc_of_le (by linarith), hzn_re, hwn_re, hzn_im, hwn_im]
          refine Or.inr ⟨?_, by simpa [Set.uIcc_of_le (by linarith : -(n : ℝ) ≤ n)] using hy⟩
          rcases abs_eq hRn_pos.le |>.mp hx with rfl | rfl <;> simp
        have hcont : ContinuousAt F ((x : ℂ) + (y : ℂ) * Complex.I) := by
          obtain ⟨hdet, hp1, hp2, _⟩ := hfront _ hfr
          exact ((G.analyticAt_logSecular_of_secularDet_ne_zero hdet).continuousAt.mul
            (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hp1)).sub
              ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hp2))))
        have hpath : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
        exact (hcont.comp (f := fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I)
          hpath.continuousAt).continuousWithinAt
      have h_int_bd : IntervalIntegrable
          (fun y : ℝ ↦ C_bd * (8 / 3 * ε) * ((y - 0) ^ 2 + ((n : ℝ) / 2) ^ 2)⁻¹)
          MeasureTheory.volume (-(n : ℝ)) n :=
        Integrable.intervalIntegrable
          ((integrable_inv_sub_sq_add_sq (by positivity : (0 : ℝ) < (n : ℝ) / 2) 0).const_mul _)
      calc ‖∫ y in (-(n : ℝ))..n, F ((x : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ ∫ y in (-(n : ℝ))..n, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ y in (-(n : ℝ))..n, C_bd * (8 / 3 * ε) * ((y - 0) ^ 2 + ((n : ℝ) / 2) ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith) h_int_F.norm h_int_bd h_le
        _ = C_bd * (8 / 3 * ε) * ∫ y in (-(n : ℝ))..n, ((y - 0) ^ 2 + ((n : ℝ) / 2) ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ C_bd * (8 / 3 * ε) * (Real.pi / ((n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (intervalIntegral_inv_sub_sq_add_sq_le
              (by positivity : (0 : ℝ) < (n : ℝ) / 2) 0 (-(n : ℝ)) n (by linarith))
              (by positivity)
        _ = C_bd * (8 / 3 * ε) * (2 * Real.pi / n) := by ring
    have hbd_bot := hside_horiz z_n.im (by rw [hzn_im, abs_neg, abs_of_pos hn_pos])
    have hbd_top := hside_horiz w_n.im (by rw [hwn_im, abs_of_pos hn_pos])
    have hbd_right := hside_vert w_n.re (by rw [hwn_re, abs_of_pos hRn_pos])
    have hbd_left := hside_vert z_n.re (by rw [hzn_re, abs_neg, abs_of_pos hRn_pos])
    have hnorm_int :
        ‖∫ t in (0 : ℝ)..4, deriv (z_n.rectBoundary w_n) t • F (z_n.rectBoundary w_n t)‖ ≤
          16 * C_bd * ε * Real.pi / n := by
      rw [hrect_int]
      have hnorm_I_smul : ∀ v : ℂ, ‖Complex.I • v‖ = ‖v‖ := fun v ↦ by
        rw [norm_smul, Complex.norm_I, one_mul]
      calc ‖(((∫ x in z_n.re..w_n.re, F (x + z_n.im * Complex.I)) -
                ∫ x in z_n.re..w_n.re, F (x + w_n.im * Complex.I)) +
              Complex.I • ∫ y in z_n.im..w_n.im, F (w_n.re + y * Complex.I)) -
            Complex.I • ∫ y in z_n.im..w_n.im, F (z_n.re + y * Complex.I)‖
          ≤ ‖((∫ x in z_n.re..w_n.re, F (x + z_n.im * Complex.I)) -
                ∫ x in z_n.re..w_n.re, F (x + w_n.im * Complex.I)) +
              Complex.I • ∫ y in z_n.im..w_n.im, F (w_n.re + y * Complex.I)‖ +
            ‖Complex.I • ∫ y in z_n.im..w_n.im, F (z_n.re + y * Complex.I)‖ :=
            norm_sub_le _ _
        _ ≤ (‖(∫ x in z_n.re..w_n.re, F (x + z_n.im * Complex.I)) -
                ∫ x in z_n.re..w_n.re, F (x + w_n.im * Complex.I)‖ +
              ‖Complex.I • ∫ y in z_n.im..w_n.im, F (w_n.re + y * Complex.I)‖) +
            ‖Complex.I • ∫ y in z_n.im..w_n.im, F (z_n.re + y * Complex.I)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ (‖∫ x in z_n.re..w_n.re, F (x + z_n.im * Complex.I)‖ +
              ‖∫ x in z_n.re..w_n.re, F (x + w_n.im * Complex.I)‖) +
            ‖∫ y in z_n.im..w_n.im, F (w_n.re + y * Complex.I)‖ +
            ‖∫ y in z_n.im..w_n.im, F (z_n.re + y * Complex.I)‖ := by
            rw [hnorm_I_smul, hnorm_I_smul]
            gcongr; exact norm_sub_le _ _
        _ ≤ C_bd * (8 / 3 * ε) * (Real.pi / n) + C_bd * (8 / 3 * ε) * (Real.pi / n) +
            C_bd * (8 / 3 * ε) * (2 * Real.pi / n) +
            C_bd * (8 / 3 * ε) * (2 * Real.pi / n) := by linarith
        _ = 16 * C_bd * ε * Real.pi / n := by ring
    have hnorm_lhs :
        ‖2 * (Real.pi : ℂ) * Complex.I * (((2 * lhs - 2 * (a₀ + ∑ r ∈ P, g r) : ℝ) : ℂ))‖ =
          4 * Real.pi * |lhs - (a₀ + ∑ r ∈ P, g r)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, show 2 * lhs - 2 * (a₀ + ∑ r ∈ P, g r) =
          2 * (lhs - (a₀ + ∑ r ∈ P, g r)) by ring, abs_mul, abs_of_pos (by norm_num)]
      ring
    rw [hcontour_eq, hnorm_lhs] at hnorm_int
    have h4pi : 0 < 4 * Real.pi := by positivity
    refine ⟨P, hP_cov, ?_⟩
    calc |lhs - (a₀ + ∑ r ∈ P, g r)|
        = (4 * Real.pi * |lhs - (a₀ + ∑ r ∈ P, g r)|) / (4 * Real.pi) := by
          field_simp [h4pi.ne']
      _ ≤ (16 * C_bd * ε * Real.pi / n) / (4 * Real.pi) :=
          div_le_div_of_nonneg_right hnorm_int h4pi.le
      _ = (4 * C_bd * ε) / (n : ℝ) := by field_simp [Real.pi_ne_zero]; ring
  change lhs = a₀ + ∑' r, g r
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  rw [Real.dist_eq]
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp hg_sum.hasSum (η / 2) hη2)
  let N : ℕ := max N_start (max (⌈8 * C_bd * ε / η⌉₊ + 1) (F₀.sup (fun r ↦ ⌈r.val⌉₊) + 1))
  obtain ⟨P, hP_cov, hP_err⟩ := happrox N (le_max_left _ _)
  have hF₀_sub : F₀ ⊆ P := by
    intro r hr
    refine hP_cov r ?_
    have hr_le : r.val ≤ (⌈r.val⌉₊ : ℝ) := Nat.le_ceil r.val
    have hsup : ⌈r.val⌉₊ ≤ F₀.sup (fun r ↦ ⌈r.val⌉₊) := Finset.le_sup (f := fun r ↦ ⌈r.val⌉₊) hr
    have hlt : F₀.sup (fun r ↦ ⌈r.val⌉₊) + 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    have hlt_r : (⌈r.val⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast (hsup.trans_lt hlt)
    linarith
  have hP_tail : |∑ r ∈ P, g r - ∑' r, g r| < η / 2 := by
    simpa only [Real.dist_eq] using hF₀ P hF₀_sub
  have hN_err : (4 * C_bd * ε) / (N : ℝ) ≤ η / 2 := by
    have h1 : 8 * C_bd * ε / η < (N : ℝ) := by
      have hceil : 8 * C_bd * ε / η ≤ (⌈8 * C_bd * ε / η⌉₊ : ℝ) := Nat.le_ceil _
      have hle : ⌈8 * C_bd * ε / η⌉₊ + 1 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
      have hle_r : (⌈8 * C_bd * ε / η⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
    have hN_pos : (0 : ℝ) < N := by
      have : 0 ≤ 8 * C_bd * ε / η := by positivity
      linarith
    rw [div_le_iff₀ hN_pos]
    have h2 : 8 * C_bd * ε < (N : ℝ) * η := (div_lt_iff₀ hη).mp h1
    linarith
  calc |lhs - (a₀ + ∑' r, g r)|
      = |(lhs - (a₀ + ∑ r ∈ P, g r)) + (∑ r ∈ P, g r - ∑' r, g r)| := by ring_nf
    _ ≤ |lhs - (a₀ + ∑ r ∈ P, g r)| + |∑ r ∈ P, g r - ∑' r, g r| := abs_add_le _ _
    _ ≤ (4 * C_bd * ε) / (N : ℝ) + η / 2 := add_le_add hP_err hP_tail.le
    _ ≤ η / 2 + η / 2 := add_le_add hN_err le_rfl
    _ = η := add_halves η

end PoissonRepresentation

end MetricGraph
