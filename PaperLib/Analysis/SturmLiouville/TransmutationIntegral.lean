module

public import PaperLib.Analysis.SturmLiouville.Transmutation

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Povzner–Levitan Transmutation Integral Representations

Exact Povzner–Levitan transmutation integral representations for the Carathéodory fundamental
solutions $\varphi(\rho, x)$ and $S(\rho, x)$ and their spatial derivatives $\varphi'(\rho, x)$
and $S'(\rho, x)$ of regular Sturm–Liouville equations $-y'' + q(x) y = \rho^2 y$ with
real-valued $q \in L^2(0, L)$, proved under standard Lean axioms via Picard–d'Alembert Fubini
iteration and the integrated Goursat kernel identity.

## Main declarations

* `SturmLiouville.continuousOn_cauchySolDeriv`,
  `SturmLiouville.cauchySol_eq_add_integral_cauchySolDeriv`.
* `SturmLiouville.phiSol_eq_transmutation`, `SturmLiouville.sinSol_eq_transmutation`.
* `SturmLiouville.phiDeriv_eq_transmutation`, `SturmLiouville.sinDeriv_eq_transmutation`.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SturmLiouville

/-! ### Private integrability, Fubini, and parametric continuity helpers -/

private abbrev charTri (L : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ L}

private lemma measurableSet_charTri (L : ℝ) : MeasurableSet (charTri L) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

private lemma stronglyMeasurable_charTri_ind {L : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (charTri L)) : StronglyMeasurable ((charTri L).indicator f) := by
  classical
  have h : (charTri L).piecewise f 0 = (charTri L).indicator f := by
    ext p; by_cases hp : p ∈ charTri L <;> simp [Set.piecewise, hp]
  exact h ▸
    (hf.measurable_piecewise continuousOn_const (measurableSet_charTri L)).stronglyMeasurable

private lemma integrableOn_Icc_q {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) : IntegrableOn q (Icc 0 L) volume := by
  have : Fact (volume (Ioo 0 L) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  exact (integrableOn_Icc_iff_integrableOn_Ioo).mpr (hq.integrable one_le_two)

private lemma intervalIntegrable_q {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable q volume a b :=
  intervalIntegrable_iff.mpr ((integrableOn_Icc_q hq).mono_set
    (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)))

private lemma intervalIntegrable_q_shift {q : ℝ → ℝ} {L α a b : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ha : α + a ∈ Icc 0 L) (hb : α + b ∈ Icc 0 L) :
    IntervalIntegrable (fun β : ℝ ↦ q (α + β)) volume a b := by
  have h0 := (intervalIntegrable_q hq (by simpa [add_comm] using ha)
    (by simpa [add_comm] using hb)).comp_add_right α
  have h1 : IntervalIntegrable (fun u : ℝ ↦ q (u + α)) volume a b := by
    simpa only [add_sub_cancel_left] using h0
  exact h1.congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [add_comm])

private lemma integral_abs_q_shift_le {q : ℝ → ℝ} {L α a b : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L)))
    (hab : a ≤ b) (ha : α + a ∈ Icc 0 L) (hb : α + b ∈ Icc 0 L) :
    (∫ β in a..b, |q (α + β)|) ≤ ∫ u in (0 : ℝ)..L, |q u| := by
  have h1 := intervalIntegral.integral_comp_add_right (fun u ↦ |q u|) (a := a) (b := b) α
  have hs : (∫ β in a..b, |q (α + β)|) = ∫ u in (α + a)..(α + b), |q u| := by
    rw [add_comm α a, add_comm α b, ← h1]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [add_comm]
  rw [hs]
  exact intervalIntegral.integral_mono_interval ha.1 (by linarith) hb.2
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (intervalIntegrable_q hq ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩).norm

private lemma hasSum_pow_div_fact (R : ℝ) :
    HasSum (fun m : ℕ ↦ R ^ m / (m.factorial : ℝ)) (Real.exp R) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) R).congr_fun fun _ ↦ rfl

private lemma qmp_affine_snd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {φ : α → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : c ≠ 0) (s : Set ℝ) :
    QuasiMeasurePreserving (fun p : α × ℝ ↦ φ p.1 + c * p.2)
      (μ.prod (volume.restrict s)) volume := by
  have hm : Measurable (fun p : α × ℝ ↦ φ p.1 + c * p.2) :=
    (hφ.comp measurable_fst).add (measurable_const.mul measurable_snd)
  refine ⟨hm.aemeasurable, fun t ht0 ↦ ?_⟩
  set S := toMeasurable volume t
  have hSm : MeasurableSet S := measurableSet_toMeasurable volume t
  have hS0 : volume S = 0 := by rwa [measure_toMeasurable]
  refine measure_mono_null (subset_toMeasurable volume t) ?_
  rw [Measure.map_apply hm hSm, Measure.prod_apply (hm hSm)]
  have hsl : ∀ a : α, (volume.restrict s) (Prod.mk a ⁻¹'
      ((fun p : α × ℝ ↦ φ p.1 + c * p.2) ⁻¹' S)) = 0 := fun a ↦ by
    rw [show Prod.mk a ⁻¹' ((fun p : α × ℝ ↦ φ p.1 + c * p.2) ⁻¹' S) =
      (fun y : ℝ ↦ φ a + c • y) ⁻¹' S by ext y; simp [smul_eq_mul]]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
      ((Measure.quasiMeasurePreserving_add_smul volume (φ a) hc).preimage_null hS0))
  simp [hsl]

private lemma integral_triangle_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → ℝ → E} {R : ℝ} (hR : 0 ≤ R)
    (hG : Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ G p.1 p.2)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 R)))) :
    (∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..x, G x y) = ∫ y in (0 : ℝ)..R, ∫ x in y..R, G x y := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 R)
  let F : ℝ × ℝ → E := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ G p.1 p.2
  have hlhs : (∫ x, (∫ y, F (x, y) ∂μ) ∂μ) = ∫ x in (0 : ℝ)..R, ∫ y in (0 : ℝ)..x, G x y := by
    rw [intervalIntegral.integral_of_le hR]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Ioc 0 x
    · have hyR : y ∈ Ioc 0 R := ⟨hy.1, hy.2.trans hx.2⟩
      simp [F, hy, hyR, hy.2]
    · by_cases hyR : y ∈ Ioc 0 R
      · have hnot : ¬ y ≤ x := fun h ↦ hy ⟨hyR.1, h⟩
        simp [F, hy, hyR, hnot]
      · simp [F, hy, hyR]
  have hrhs : (∫ y, (∫ x, F (x, y) ∂μ) ∂μ) = ∫ y in (0 : ℝ)..R, ∫ x in y..R, G x y := by
    rw [intervalIntegral.integral_of_le hR]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [intervalIntegral.integral_of_le hy.2, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc y R
    · have hxR : x ∈ Ioc 0 R := ⟨hy.1.trans_le hx.1, hx.2⟩
      simp [F, hx, hxR, hx.1]
    · by_cases hxR : x ∈ Ioc 0 R
      · have hnot : ¬ y ≤ x := fun h ↦ hx ⟨h, hxR.2⟩
        simp [F, hx, hxR, hnot]
      · simp [F, hx, hxR]
  exact hlhs.symm.trans
    ((MeasureTheory.integral_integral_swap (f := fun x y ↦ F (x, y)) hG).trans hrhs)

private lemma integral_rect_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {R a b : ℝ} (ha : a ∈ Icc 0 R) (hb : b ∈ Icc 0 R)
    (hf : Integrable f ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 R)))) :
    (∫ r, (Ioc 0 a ×ˢ Ioc 0 b).indicator f r
      ∂((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 R)))) =
      ∫ α in (0 : ℝ)..a, ∫ β in (0 : ℝ)..b, f (α, β) := by
  rw [MeasureTheory.integral_prod _ (hf.indicator (measurableSet_Ioc.prod measurableSet_Ioc)),
    intervalIntegral.integral_of_le ha.1, ← integral_indicator measurableSet_Ioc,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  by_cases hα : α ∈ Ioc 0 a
  · have hαR : α ∈ Ioc 0 R := ⟨hα.1, hα.2.trans ha.2⟩
    simp only [indicator_of_mem hα, indicator_of_mem hαR,
      intervalIntegral.integral_of_le hb.1, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
    by_cases hβ : β ∈ Ioc 0 b
    · have hβR : β ∈ Ioc 0 R := ⟨hβ.1, hβ.2.trans hb.2⟩
      simp [hα, hβ, hβR]
    · simp [hα, hβ]
  · by_cases hαR : α ∈ Ioc 0 R <;> simp [hα, hαR]

private lemma integral_sum_le_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {X : ℝ} (hX : 0 ≤ X)
    (hf : Integrable ({r : ℝ × ℝ | r.1 + r.2 ≤ X}.indicator f)
      ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X)))) :
    (∫ r, {r : ℝ × ℝ | r.1 + r.2 ≤ X}.indicator f r
      ∂((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X)))) =
      ∫ α in (0 : ℝ)..X, ∫ β in (0 : ℝ)..(X - α), f (α, β) := by
  rw [MeasureTheory.integral_prod _ hf, intervalIntegral.integral_of_le hX]
  refine setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_
  rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hα.2),
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
  by_cases hβ : β ∈ Ioc 0 (X - α)
  · simp [hβ, show β ∈ Ioc 0 X from ⟨hβ.1, by linarith [hβ.2, hα.1]⟩,
      show (α, β) ∈ {r : ℝ × ℝ | r.1 + r.2 ≤ X} from by dsimp; linarith [hβ.2]]
  · by_cases hβX : β ∈ Ioc 0 X
    · simp [hβ, hβX, show (α, β) ∉ {r : ℝ × ℝ | r.1 + r.2 ≤ X} from
        fun h ↦ hβ ⟨hβX.1, by dsimp at h; linarith⟩]
    · simp [hβ, hβX]

private lemma integral_two_mul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b c : ℝ) :
    (∫ u in a..b, (2 : ℝ) • f (2 * u - c)) = ∫ t in (2 * a - c)..(2 * b - c), f t := by
  rw [intervalIntegral.integral_smul (2 : ℝ),
    intervalIntegral.smul_integral_comp_mul_left (fun v ↦ f (v - c)) 2]
  simpa only [sub_eq_add_neg] using intervalIntegral.integral_comp_add_right f (-c)

private lemma continuousOn_intervalIntegral_of_dominated {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ} {F : ℝ → ℝ → E} {bound : ℝ → ℝ}
    (hF_meas : ∀ x ∈ Icc 0 L, AEStronglyMeasurable (F x) (volume.restrict (Ioc 0 x)))
    (h_bound : ∀ x ∈ Icc 0 L, ∀ᵐ ξ ∂(volume.restrict (Ioc 0 x)), ‖F x ξ‖ ≤ bound ξ)
    (hbound_int : IntegrableOn bound (Ioc 0 L) volume)
    (h_cont : ∀ ξ ∈ Ioc 0 L, ContinuousOn (fun x ↦ F x ξ) (Icc ξ L)) :
    ContinuousOn (fun x ↦ ∫ ξ in (0 : ℝ)..x, F x ξ) (Icc 0 L) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 L)
  let G : ℝ → ℝ → E := fun x ξ ↦ (Ioc 0 x).indicator (F x) ξ
  have hres : ∀ {x : ℝ}, x ≤ L → μ.restrict (Ioc 0 x) = volume.restrict (Ioc 0 x) := fun hx ↦ by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc_right hx)]
  have heq : ∀ x ∈ Icc 0 L, (∫ ξ in (0 : ℝ)..x, F x ξ) = ∫ ξ, G x ξ ∂μ := fun x hx ↦ by
    rw [intervalIntegral.integral_of_le hx.1, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξL : ξ ∈ Ioc 0 L
    · simp [G, hξL]
    · simp [G, hξL, show ξ ∉ Ioc 0 x from fun h ↦ hξL ⟨h.1, h.2.trans hx.2⟩]
  refine ContinuousOn.congr (fun x₀ hx₀ ↦ ?_) heq
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun ξ ↦ ‖bound ξ‖) ?_ ?_
    hbound_int.norm ?_
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, hres hx.2]; exact hF_meas x hx
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    have hb_x : ∀ᵐ ξ ∂μ, ξ ∈ Ioc 0 x → ‖F x ξ‖ ≤ bound ξ := by
      rw [← ae_restrict_iff' measurableSet_Ioc, hres hx.2]; exact h_bound x hx
    filter_upwards [hb_x] with ξ hξ
    by_cases hmem : ξ ∈ Ioc 0 x
    · simp only [G, indicator_of_mem hmem, Real.norm_eq_abs]; exact (hξ hmem).trans (le_abs_self _)
    · simp [G, hmem]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_iff.mpr (by simp) : ∀ᵐ ξ ∂volume, ξ ≠ x₀)] with ξ hξ hξ_ne
    rcases lt_or_gt_of_ne hξ_ne with hlt | hgt
    · have hc' : ContinuousWithinAt (fun x ↦ F x ξ) (Icc 0 L) x₀ :=
        ((h_cont ξ hξ x₀ ⟨hlt.le, hx₀.2⟩).mono fun x (hx : x ∈ Icc 0 L ∩ Ioi ξ) ↦
          ⟨hx.2.le, hx.1.2⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (Ioi_mem_nhds hlt))
      refine hc'.congr_of_eventuallyEq ?_ (by simp [G, hξ.1, hlt.le])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with x (hx : ξ < x)
      simp [G, hξ.1, hx.le]
    · refine (continuousWithinAt_const (b := (0 : E))).congr_of_eventuallyEq ?_
        (by simp [G, not_le.mpr hgt])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with x (hx : x < ξ)
      simp [G, not_le.mpr hx]

private lemma integrable_q_ind_mul_bounded {q : ℝ → ℝ} {L C a₁ b₁ a₂ b₂ : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (hC_nn : 0 ≤ C) {H₀ : ℝ × ℝ → ℝ}
    (hH₀_meas : AEStronglyMeasurable H₀
      ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))))
    (hH₀_bound : ∀ r : ℝ × ℝ, |H₀ r| ≤ C) :
    Integrable (fun r : ℝ × ℝ ↦ (Icc 0 L).indicator q (r.1 + r.2) * H₀ r)
      ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc a₁ b₁)) := ⟨by simp [Real.volume_Ioc]⟩
  have : IsFiniteMeasure (volume.restrict (Ioc a₂ b₂)) := ⟨by simp [Real.volume_Ioc]⟩
  let q₀ : ℝ → ℝ := (Icc 0 L).indicator q
  have hq₀ : Integrable q₀ volume := (integrableOn_Icc_q hq).integrable_indicator measurableSet_Icc
  have hq₀_p : AEStronglyMeasurable (fun r : ℝ × ℝ ↦ q₀ (r.1 + r.2))
      ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) :=
    (hq₀.aestronglyMeasurable.comp_quasiMeasurePreserving
      (qmp_affine_snd (volume.restrict (Ioc a₁ b₁)) measurable_id one_ne_zero (Ioc a₂ b₂))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hdom : Integrable (fun r : ℝ × ℝ ↦ ‖q₀ (r.1 + r.2)‖ * C)
      ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
    rw [integrable_prod_iff (hq₀_p.norm.mul_const C)]
    refine ⟨Filter.Eventually.of_forall fun α ↦ ((hq₀.comp_add_left α).norm.mul_const C).restrict,
      Integrable.mono' (integrable_const ((∫ u, ‖q₀ u‖) * C))
        (hq₀_p.norm.mul_const C).norm.integral_prod_right' ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hC_nn)), integral_mul_const]
    refine mul_le_mul_of_nonneg_right ((setIntegral_le_integral (hq₀.comp_add_left α).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).trans_eq ?_) hC_nn
    simpa [add_comm] using integral_add_right_eq_self (fun u ↦ ‖q₀ u‖) α
  refine hdom.mono' (hq₀_p.mul hH₀_meas) (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hH₀_bound r) (norm_nonneg _)

private lemma aestronglyMeasurable_slice_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q : ℝ → ℝ} {L R : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L)))
    {K : ℝ → ℝ → ℝ} (hK_sm : StronglyMeasurable ((charTri L).indicator fun r ↦ K r.1 r.2))
    {S : Set α} (hS : MeasurableSet S) {φ ψ : α → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hbound : ∀ a ∈ S, 0 ≤ φ a ∧ 0 ≤ ψ a ∧ ψ a ≤ R ∧ φ a + ψ a ≤ L) :
    AEStronglyMeasurable
      (S.indicator fun a ↦ ∫ β in (0 : ℝ)..(ψ a), q (φ a + β) * K (φ a) β) μ := by
  let q₀ : ℝ → ℝ := (Icc 0 L).indicator q
  have hq₀ : Integrable q₀ volume := (integrableOn_Icc_q hq).integrable_indicator measurableSet_Icc
  let νR : Measure ℝ := volume.restrict (Ioc 0 R)
  have : IsFiniteMeasure νR := ⟨by simp [νR, Real.volume_Ioc]⟩
  have hq_sm : AEStronglyMeasurable (fun z : α × ℝ ↦ q₀ (φ z.1 + z.2)) (μ.prod νR) :=
    (hq₀.aestronglyMeasurable.comp_quasiMeasurePreserving
      (qmp_affine_snd μ hφ one_ne_zero (Ioc 0 R))).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hK_sm' : AEStronglyMeasurable
      (fun z : α × ℝ ↦ (charTri L).indicator (fun r ↦ K r.1 r.2) (φ z.1, z.2)) (μ.prod νR) :=
    (hK_sm.comp_measurable ((hφ.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
  refine ((((hq_sm.mul hK_sm').indicator
    (measurableSet_le measurable_snd (hψ.comp measurable_fst))).integral_prod_right').indicator
    hS).congr (Filter.Eventually.of_forall fun a ↦ ?_)
  by_cases ha : a ∈ S
  · obtain ⟨hφ0, hψ0, hψR, _⟩ := hbound a ha
    simp only [indicator_of_mem ha, intervalIntegral.integral_of_le hψ0,
      ← integral_indicator measurableSet_Ioc, νR]
    refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
    by_cases hβ : β ∈ Ioc 0 (ψ a)
    · have htri : (φ a, β) ∈ charTri L := ⟨hφ0, hβ.1.le, by linarith [hβ.2, (hbound a ha).2.2.2]⟩
      simp [hβ, show β ∈ Ioc 0 R from ⟨hβ.1, hβ.2.trans hψR⟩,
        show (a, β) ∈ {z : α × ℝ | z.2 ≤ ψ z.1} from hβ.2, q₀,
        show φ a + β ∈ Icc 0 L from ⟨by linarith [hβ.1], htri.2.2⟩, htri]
    · by_cases hβR : β ∈ Ioc 0 R
      · simp [hβ, hβR, show (a, β) ∉ {z : α × ℝ | z.2 ≤ ψ z.1} from fun h ↦ hβ ⟨hβR.1, h⟩]
      · simp [hβ, hβR]
  · simp [ha]

private lemma stronglyMeasurable_goursatPicard_ind {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (m : ℕ) :
    StronglyMeasurable ((charTri L).indicator fun p : ℝ × ℝ ↦ goursatPicard q m p.1 p.2) := by
  induction m with
  | zero =>
    have hq_p : ContinuousOn (fun ξ : ℝ ↦ ∫ u in (0 : ℝ)..ξ, q u) (Icc 0 L) := by
      rw [← uIcc_of_le hL.le]
      exact intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_q hq ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩) left_mem_uIcc
    exact stronglyMeasurable_charTri_ind (((continuousOn_const (c := (1 / 2 : ℝ))).mul
      (hq_p.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ charTri L) ↦
        ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩)).congr
      fun _ _ ↦ by simp [goursatPicard_zero])
  | succ m ih =>
    set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
    have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
    let C_m : ℝ := (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ))
    have hCm_nn : 0 ≤ C_m := by dsimp [C_m]; positivity
    let H₀ : ℝ × ℝ → ℝ := (charTri L).indicator fun p ↦ goursatPicard q m p.1 p.2
    have hH₀_b : ∀ r : ℝ × ℝ, |H₀ r| ≤ C_m := fun r ↦ by
      by_cases hr : r ∈ charTri L
      · simp only [H₀, indicator_of_mem hr]
        have hr1L : r.1 ≤ L := by linarith [hr.2.1, hr.2.2]
        have hM₁r : 0 ≤ M₁ * r.1 := mul_nonneg hM₁_nn hr.1
        exact (abs_goursatPicard_le hL hq m hr.1 hr.2.1 hr.2.2).trans (by dsimp [C_m]; gcongr)
      · simp [H₀, hr, hCm_nn]
    let g : ℝ × ℝ → ℝ := fun r ↦ (Icc 0 L).indicator q (r.1 + r.2) * H₀ r
    let νL : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L))
    have hg_int : Integrable g νL :=
      integrable_q_ind_mul_bounded hq hCm_nn ih.aestronglyMeasurable hH₀_b
    let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      {z | 0 < z.2.1 ∧ z.2.1 ≤ z.1.1 ∧ 0 < z.2.2 ∧ z.2.2 ≤ z.1.2}
    have hS_m : MeasurableSet S :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le (measurable_fst.comp measurable_snd)
          (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
            (measurableSet_le (measurable_snd.comp measurable_snd)
              (measurable_snd.comp measurable_fst))))
    have hF_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦
        ∫ r, S.indicator (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ hg_int.aestronglyMeasurable.mk g z.2)
          (p, r) ∂νL) :=
      ((hg_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
        measurable_snd).indicator hS_m).integral_prod_right'
    have heq : ((charTri L).indicator fun p : ℝ × ℝ ↦
        ∫ r, S.indicator (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ hg_int.aestronglyMeasurable.mk g z.2)
          (p, r) ∂νL) = (charTri L).indicator fun p : ℝ × ℝ ↦ goursatPicard q (m + 1) p.1 p.2 := by
      ext p; by_cases hp : p ∈ charTri L
      · simp only [indicator_of_mem hp]
        have hmk : (∫ r, S.indicator
            (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ hg_int.aestronglyMeasurable.mk g z.2) (p, r) ∂νL) =
            ∫ r, (Ioc 0 p.1 ×ˢ Ioc 0 p.2).indicator g r ∂νL := by
          refine integral_congr_ae ?_
          filter_upwards [hg_int.aestronglyMeasurable.ae_eq_mk] with r hr
          by_cases hm : r ∈ Ioc 0 p.1 ×ˢ Ioc 0 p.2
          · simp [hm, show (p, r) ∈ S from ⟨hm.1.1, hm.1.2, hm.2.1, hm.2.2⟩, hr]
          · simp [hm, show (p, r) ∉ S from fun h ↦ hm ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩]
        rw [hmk, integral_rect_eq_iterated ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩
          ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩ hg_int, goursatPicard_succ]
        refine intervalIntegral.integral_congr fun α hα ↦
          intervalIntegral.integral_congr fun β hβ ↦ ?_
        rw [uIcc_of_le hp.1] at hα; rw [uIcc_of_le hp.2.1] at hβ
        have htri : (α, β) ∈ charTri L := ⟨hα.1, hβ.1, by linarith [hα.2, hβ.2, hp.2.2]⟩
        simp [g, show α + β ∈ Icc 0 L from ⟨by linarith [hα.1, hβ.1], htri.2.2⟩, H₀, htri]
      · simp [hp]
    exact heq ▸ hF_sm.indicator (measurableSet_charTri L)

/-! ### Continuity and integral identity for `cauchySolDeriv` -/

private lemma continuous_cauchyBase (ρ a b : ℂ) : Continuous (cauchyBase ρ a b) := by
  have h1 : Continuous (fun x : ℝ ↦ a * cos (ρ * x)) := by fun_prop
  have h2 : Continuous (fun x : ℝ ↦ b * (x : ℂ) * sphericalBesselJ 0 (ρ * x)) :=
    (continuous_const.mul Complex.continuous_ofReal).mul
      ((Complex.continuous_sphericalBesselJ 0).comp (by fun_prop))
  exact (h1.add h2).congr fun x ↦ (cauchyBase_def ρ a b x).symm

private lemma hasDerivAt_cauchyBase (ρ a b : ℂ) (x : ℝ) :
    HasDerivAt (cauchyBase ρ a b) (-a * ρ * sin (ρ * x) + b * cos (ρ * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ρ * (t : ℂ)) (ρ * 1) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ρ
  have hcos := (Complex.hasDerivAt_cos (ρ * x)).comp x hlin
  have hd1 : HasDerivAt (fun t : ℝ ↦ a * cos (ρ * t)) (-a * ρ * sin (ρ * x)) x :=
    (hcos.const_mul a).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ ↦ b * (t : ℂ) * sphericalBesselJ 0 (ρ * t))
      (b * cos (ρ * x)) x := by
    by_cases hρ : ρ = 0
    · subst hρ
      rw [show (fun t : ℝ ↦ b * (t : ℂ) * sphericalBesselJ 0 ((0 : ℂ) * t)) =
        fun t : ℝ ↦ b * (t : ℂ) by ext t; simp]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul b
    · have hfun : (fun t : ℝ ↦ b * (t : ℂ) * sphericalBesselJ 0 (ρ * t)) =
          fun t : ℝ ↦ (b / ρ) * sin (ρ * t) := by
        ext t
        have hsin : (t : ℂ) * sphericalBesselJ 0 (ρ * t) = sin (ρ * t) / ρ :=
          eq_div_of_mul_eq hρ (by
            rw [show ((t : ℂ) * sphericalBesselJ 0 (ρ * t)) * ρ =
              (ρ * t) * sphericalBesselJ 0 (ρ * t) by ring]
            exact mul_sphericalBesselJ_zero_eq_sin (ρ * t))
        rw [mul_assoc, hsin]; ring
      rw [hfun]
      have hsin := (Complex.hasDerivAt_sin (ρ * x)).comp x hlin
      exact (hsin.const_mul (b / ρ)).congr_deriv (by field_simp [hρ])
  exact (hd1.add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ cauchyBase_def ρ a b t)

private lemma tendsto_integral_div_right {f : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hf : ContinuousOn f (Icc 0 L)) :
    Tendsto (fun x : ℝ ↦ (∫ t in (0 : ℝ)..x, f t) / (x : ℂ))
      (nhdsWithin 0 (Ioo 0 L)) (nhds (f 0)) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf 0 h0L) (ε / 2) (half_pos hε)
  refine ⟨min δ L, lt_min hδ0 hL, fun x hx hdist ↦ ?_⟩
  have hx0 : 0 < x := hx.1
  have hf_int : IntervalIntegrable f volume 0 x :=
    (hf.mono (uIcc_subset_Icc h0L ⟨hx0.le, hx.2.le⟩)).intervalIntegrable
  have hsub_eq : (∫ t in (0 : ℝ)..x, f t) / (x : ℂ) - f 0 =
      (∫ t in (0 : ℝ)..x, (f t - f 0)) / (x : ℂ) := by
    rw [intervalIntegral.integral_sub hf_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, sub_div,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
  have hbound : ‖∫ t in (0 : ℝ)..x, (f t - f 0)‖ ≤ (ε / 2) * |x - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hx0.le] at ht
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hdist
    have htdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_lt (hdist.trans_le (min_le_left _ _))
    rw [← dist_eq_norm]
    exact (hδ ⟨ht.1.le, ht.2.trans hx.2.le⟩ htdist).le
  rw [dist_eq_norm, hsub_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  rw [sub_zero, abs_of_pos hx0] at hbound
  exact ((div_le_iff₀ hx0).mpr (by simpa [mul_comm] using hbound)).trans_lt (half_lt_self hε)

private lemma tendsto_duhamelStep_div_right {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    Tendsto (fun x : ℝ ↦ duhamelStep q ρ (cauchySol q ρ a b) x / (x : ℂ))
      (nhdsWithin 0 (Ioo 0 L)) (nhds 0) := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  obtain ⟨M_y, hM_y⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_cauchySol hL hq ρ a b)
  obtain ⟨M_j, hM_j⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L)
    (((Complex.continuous_sphericalBesselJ 0).comp (by fun_prop : Continuous fun u : ℝ ↦ ρ * u)
      ).continuousOn)
  let C : ℝ := max M_j 0 * max M_y 0
  have hint_abs : IntervalIntegrable (fun s ↦ |q s|) volume 0 L :=
    (intervalIntegrable_q hq h0L ⟨hL.le, le_rfl⟩).norm
  let Q : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, |q s|
  have hQ_cont : ContinuousOn Q (Icc 0 L) := by
    rw [← uIcc_of_le hL.le]
    exact intervalIntegral.continuousOn_primitive_interval' hint_abs left_mem_uIcc
  have hQ_t : Tendsto Q (nhdsWithin 0 (Ioo 0 L)) (nhds 0) := by
    have h1 : ContinuousWithinAt Q (Ioo 0 L) 0 := (hQ_cont 0 h0L).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt, show Q 0 = 0 by simp [Q]] at h1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using tendsto_const_nhds.mul hQ_t :
      Tendsto (fun x ↦ C * Q x) (nhdsWithin 0 (Ioo 0 L)) (nhds 0))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : 0 < x := hx.1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le, duhamelStep_def]
  have hnorm_int : ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) *
      sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) * cauchySol q ρ a b s‖ ≤
      ∫ s in (0 : ℝ)..x, (x * C) * |q s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx0.le ?_
      ((hint_abs.mono_set (uIcc_subset_Icc left_mem_uIcc
        (mem_uIcc_of_le hx0.le hx.2.le))).const_mul _)
    filter_upwards with s hs
    have hsI : s ∈ Icc 0 x := Ioc_subset_Icc_self hs
    have hxsL : x - s ∈ Icc 0 L := ⟨by linarith [hsI.2], by linarith [hsI.1, hx.2.le]⟩
    calc ‖((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) *
          cauchySol q ρ a b s‖
        = |x - s| * ‖sphericalBesselJ 0 (ρ * (x - s : ℝ))‖ * |q s| * ‖cauchySol q ρ a b s‖ := by
          rw [← Complex.ofReal_sub x s]; simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ x * max M_j 0 * |q s| * max M_y 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
            (by rw [abs_of_nonneg hxsL.1]; linarith [hsI.1])
            ((hM_j (x - s) hxsL).trans (le_max_left _ _)) (norm_nonneg _) hx0.le)
            (abs_nonneg _)) ((hM_y s ⟨hsI.1, hsI.2.trans hx.2.le⟩).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity)
      _ = (x * C) * |q s| := by dsimp [C]; ring
  rw [intervalIntegral.integral_const_mul] at hnorm_int
  calc ‖∫ s in (0 : ℝ)..x, ((x - s : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - s)) *
          (q s : ℂ) * cauchySol q ρ a b s‖ / x
      ≤ (x * C * ∫ s in (0 : ℝ)..x, |q s|) / x := div_le_div_of_nonneg_right hnorm_int hx0.le
    _ = C * Q x := by dsimp [Q]; field_simp [hx0.ne']

private lemma cauchySolDeriv_caratheodory_pair {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    ContinuousOn (cauchySolDeriv q ρ a b) (Icc 0 L) ∧
      ∀ x ∈ Icc 0 L, cauchySol q ρ a b x = a + ∫ t in (0 : ℝ)..x, cauchySolDeriv q ρ a b t := by
  obtain ⟨y', hy'_cont, hy_int, hy'_int⟩ := isCaratheodorySol_cauchySol hL hq ρ a b
  have hy'0 : y' 0 = b := by
    have hlim1 : Tendsto (fun x : ℝ ↦ (cauchySol q ρ a b x - a) / (x : ℂ))
        (nhdsWithin 0 (Ioo 0 L)) (nhds (y' 0)) := by
      refine (tendsto_integral_div_right hL hy'_cont).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hy_int x ⟨hx.1.le, hx.2.le⟩, cauchySol_zero_point]; ring
    have hlim2 : Tendsto (fun x : ℝ ↦ (cauchySol q ρ a b x - a) / (x : ℂ))
        (nhdsWithin 0 (Ioo 0 L)) (nhds b) := by
      have hbase_deriv : HasDerivAt (cauchyBase ρ a b) b 0 := by
        simpa using hasDerivAt_cauchyBase ρ a b 0
      have hbase_lim : Tendsto (fun x : ℝ ↦ (cauchyBase ρ a b x - a) / (x : ℂ))
          (nhdsWithin 0 (Ioo 0 L)) (nhds b) := by
        refine (hbase_deriv.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioo 0 L) ↦ ne_of_gt hx.1)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _; simp [cauchyBase_def, div_eq_inv_mul]
      have hsum := hbase_lim.add (tendsto_duhamelStep_div_right hL hq ρ a b)
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [cauchySol_eq_duhamel hL hq ρ a b ⟨hx.1.le, hx.2.le⟩]; ring
    have : (nhdsWithin (0 : ℝ) (Ioo 0 L)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL.ne]; exact ⟨le_rfl, hL.le⟩)
    exact tendsto_nhds_unique hlim1 hlim2
  have hy'_eq : ∀ x ∈ Icc 0 L, y' x = cauchySolDeriv q ρ a b x := fun x hx ↦ by
    rw [hy'_int x hx, hy'0, cauchySolDeriv_def]
  refine ⟨hy'_cont.congr fun x hx ↦ (hy'_eq x hx).symm, fun x hx ↦ ?_⟩
  rw [hy_int x hx, cauchySol_zero_point]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx.1] at ht; exact hy'_eq t ⟨ht.1, ht.2.trans hx.2⟩

/-- Continuity of the Cauchy spatial derivative $y'(\rho, a, b; \cdot)$ on $[0, L]$. -/
theorem continuousOn_cauchySolDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    ContinuousOn (cauchySolDeriv q ρ a b) (Icc 0 L) :=
  (cauchySolDeriv_caratheodory_pair hL hq ρ a b).1

/-- Fundamental integral identity $y(\rho, a, b; x) = a + \int_0^x y'(\rho, a, b; t)\,dt$ on
$[0, L]$. -/
theorem cauchySol_eq_add_integral_cauchySolDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    cauchySol q ρ a b x = a + ∫ t in (0 : ℝ)..x, cauchySolDeriv q ρ a b t :=
  (cauchySolDeriv_caratheodory_pair hL hq ρ a b).2 x hx

private lemma eq_zero_of_continuousOn_of_integral_eq_zero {d : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hd : ContinuousOn d (Icc 0 L)) (hint : ∀ x ∈ Icc 0 L, ∫ t in (0 : ℝ)..x, d t = 0) :
    ∀ x ∈ Icc 0 L, d x = 0 := by
  have hIco : ∀ x₀ ∈ Ico 0 L, d x₀ = 0 := fun x₀ hx₀ ↦ by
    have hL' : 0 < L - x₀ := sub_pos.mpr hx₀.2
    let f : ℝ → ℂ := fun u ↦ d (u + x₀)
    have hf : ContinuousOn f (Icc 0 (L - x₀)) :=
      hd.comp ((continuous_id.add continuous_const).continuousOn)
        fun u (hu : u ∈ Icc 0 (L - x₀)) ↦ ⟨by linarith [hu.1, hx₀.1], by linarith [hu.2]⟩
    have hlim2 : Tendsto (fun u : ℝ ↦ (∫ t in (0 : ℝ)..u, f t) / (u : ℂ))
        (nhdsWithin 0 (Ioo 0 (L - x₀))) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hux₀ : u + x₀ ∈ Icc 0 L := ⟨by linarith [hu.1, hx₀.1], by linarith [hu.2]⟩
      have hsub := intervalIntegral.integral_interval_sub_left (a := 0) (b := u + x₀) (c := x₀)
        (μ := volume) ((hd.mono (uIcc_subset_Icc ⟨le_rfl, hL.le⟩ hux₀)).intervalIntegrable)
        ((hd.mono (uIcc_subset_Icc ⟨le_rfl, hL.le⟩ ⟨hx₀.1, hx₀.2.le⟩)).intervalIntegrable)
      rw [show (∫ t in (0 : ℝ)..u, f t) = ∫ s in x₀..(u + x₀), d s by simp [f, zero_add],
        ← hsub, hint (u + x₀) hux₀, hint x₀ ⟨hx₀.1, hx₀.2.le⟩, sub_self, zero_div]
    have : (nhdsWithin (0 : ℝ) (Ioo 0 (L - x₀))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact ⟨le_rfl, hL'.le⟩)
    simpa [f] using tendsto_nhds_unique (tendsto_integral_div_right hL' hf) hlim2
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hxL | hlt
  · rw [hxL]
    have hlim2 : Tendsto d (nhdsWithin L (Ioo 0 L)) (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu using (hIco u ⟨hu.1.le, hu.2⟩).symm
    have : (nhdsWithin L (Ioo 0 L)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL.ne]; exact ⟨hL.le, le_rfl⟩)
    exact tendsto_nhds_unique ((hd L ⟨hL.le, le_rfl⟩).mono Ioo_subset_Icc_self) hlim2
  · exact hIco x ⟨hx.1, hlt⟩

/-! ### Picard–d'Alembert iteration and Povzner–Levitan transmutation -/

private lemma dalembert_cauchyBase (ρ a b : ℂ) (u r : ℝ) :
    ((1 / 2 : ℝ) : ℂ) * (∫ t in (u - r)..(u + r), cauchyBase ρ a b t) =
      ((r : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * r) * cauchyBase ρ a b u := by
  by_cases hρ : ρ = 0
  · subst hρ
    let F : ℝ → ℂ := fun t ↦ a * (t : ℂ) + b * (t : ℂ) ^ 2 / 2
    have hderiv : ∀ t ∈ uIcc (u - r) (u + r), HasDerivAt F (cauchyBase 0 a b t) t := fun t _ ↦
      (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a).add
        ((((Complex.ofRealCLM.hasDerivAt (x := t)).pow 2).const_mul b).div_const 2)).congr_deriv
        (by simp [cauchyBase_def]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_cauchyBase 0 a b).intervalIntegrable _ _)]
    simp only [F, cauchyBase_def, zero_mul, cos_zero, Complex.sphericalBesselJ_zero_arg, mul_one]
    push_cast; ring
  · let F : ℝ → ℂ := fun t ↦ (a / ρ) * sin (ρ * t) - (b / ρ ^ 2) * cos (ρ * t)
    have hsin_j0 : ∀ t : ℝ, (t : ℂ) * sphericalBesselJ 0 (ρ * t) = sin (ρ * t) / ρ := fun t ↦
      eq_div_of_mul_eq hρ (by
        rw [show ((t : ℂ) * sphericalBesselJ 0 (ρ * t)) * ρ =
          (ρ * t) * sphericalBesselJ 0 (ρ * t) by ring]
        exact mul_sphericalBesselJ_zero_eq_sin (ρ * t))
    have hderiv : ∀ t ∈ uIcc (u - r) (u + r), HasDerivAt F (cauchyBase ρ a b t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ ρ * (s : ℂ)) (ρ * 1) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ρ
      refine ((((Complex.hasDerivAt_sin (ρ * t)).comp t hlin).const_mul (a / ρ)).sub
        (((Complex.hasDerivAt_cos (ρ * t)).comp t hlin).const_mul (b / ρ ^ 2))).congr_deriv ?_
      rw [cauchyBase_def, mul_assoc b, hsin_j0 t]; field_simp [hρ]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_cauchyBase ρ a b).intervalIntegrable _ _)]
    dsimp only [F]
    rw [show ρ * ((u + r : ℝ) : ℂ) = ρ * u + ρ * r by push_cast; ring,
      show ρ * ((u - r : ℝ) : ℂ) = ρ * u - ρ * r by push_cast; ring,
      Complex.sin_add, Complex.sin_sub, Complex.cos_add, Complex.cos_sub,
      cauchyBase_def, mul_assoc b, hsin_j0 u, hsin_j0 r]
    push_cast; field_simp [hρ]; ring

private lemma integral_goursat_swap {q : ℝ → ℝ} {L X C : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (hX : X ∈ Icc 0 L)
    {K : ℝ → ℝ → ℝ} (hC_nn : 0 ≤ C)
    (hK_sm : StronglyMeasurable ((charTri L).indicator fun p ↦ K p.1 p.2))
    (hK_b : ∀ p ∈ charTri L, |K p.1 p.2| ≤ C) {y₀ : ℝ → ℂ} (hy₀ : Continuous y₀) :
    (∫ t in (-X)..X,
      ((∫ α in (0 : ℝ)..((X + t) / 2), ∫ β in (0 : ℝ)..((X - t) / 2),
        q (α + β) * K α β : ℝ) : ℂ) * y₀ t) =
      ∫ α in (0 : ℝ)..X, ∫ β in (0 : ℝ)..(X - α),
        ((q (α + β) * K α β : ℝ) : ℂ) * ∫ t in (2 * α - X)..(X - 2 * β), y₀ t := by
  let K₀ : ℝ × ℝ → ℝ := (charTri L).indicator fun p ↦ K p.1 p.2
  have hK₀_b : ∀ r : ℝ × ℝ, |K₀ r| ≤ C := fun r ↦ by
    by_cases hr : r ∈ charTri L
    · simp only [K₀, indicator_of_mem hr]; exact hK_b r hr
    · simp [K₀, hr, hC_nn]
  let g : ℝ × ℝ → ℝ := fun r ↦ (Icc 0 L).indicator q (r.1 + r.2) * K₀ r
  let ν₂ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X))
  have hg_int : Integrable g ν₂ :=
    integrable_q_ind_mul_bounded hq hC_nn hK_sm.aestronglyMeasurable hK₀_b
  let S_tr : Set (ℝ × (ℝ × ℝ)) := {z | z.2.1 ≤ (X + z.1) / 2 ∧ z.2.2 ≤ (X - z.1) / 2}
  have hS_tr_m : MeasurableSet S_tr :=
    (measurableSet_le (measurable_fst.comp measurable_snd)
      ((measurable_const.add measurable_fst).div_const 2)).inter
      (measurableSet_le (measurable_snd.comp measurable_snd)
        ((measurable_const.sub measurable_fst).div_const 2))
  let μ_t : Measure ℝ := volume.restrict (Ioc (-X) X)
  let F_tr : ℝ × (ℝ × ℝ) → ℂ := S_tr.indicator fun z ↦ (g z.2 : ℂ) * y₀ z.1
  have hF_tr_int : Integrable F_tr (μ_t.prod ν₂) :=
    (((hy₀.intervalIntegrable (-X) X).1.mul_prod hg_int.ofReal).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).indicator hS_tr_m
  have hlhs : (∫ t in (-X)..X,
      ((∫ α in (0 : ℝ)..((X + t) / 2), ∫ β in (0 : ℝ)..((X - t) / 2),
        q (α + β) * K α β : ℝ) : ℂ) * y₀ t) = ∫ t, (∫ r, F_tr (t, r) ∂ν₂) ∂μ_t := by
    rw [intervalIntegral.integral_of_le (by linarith [hX.1] : -X ≤ X)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hξ : (X + t) / 2 ∈ Icc 0 X := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hη : (X - t) / 2 ∈ Icc 0 X := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hslice : (∫ r, F_tr (t, r) ∂ν₂) =
        ∫ r, (Ioc 0 ((X + t) / 2) ×ˢ Ioc 0 ((X - t) / 2)).indicator
          (fun r ↦ (g r : ℂ) * y₀ t) r ∂ν₂ := by
      dsimp [ν₂]; rw [Measure.prod_restrict]
      refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun r hr ↦ ?_
      by_cases hm : r.1 ≤ (X + t) / 2 ∧ r.2 ≤ (X - t) / 2
      · simp [F_tr, show (t, r) ∈ S_tr from hm,
          show r ∈ Ioc 0 ((X + t) / 2) ×ˢ Ioc 0 ((X - t) / 2) from ⟨⟨hr.1.1, hm.1⟩, ⟨hr.2.1, hm.2⟩⟩]
      · simp [F_tr, show (t, r) ∉ S_tr from hm,
          show r ∉ Ioc 0 ((X + t) / 2) ×ˢ Ioc 0 ((X - t) / 2) from fun h ↦ hm ⟨h.1.2, h.2.2⟩]
    rw [hslice]
    have hrect := integral_rect_eq_iterated hξ hη
      (f := fun r : ℝ × ℝ ↦ (g r : ℂ) * y₀ t) (hg_int.ofReal.mul_const (y₀ t))
    dsimp only [ν₂] at hrect ⊢; rw [hrect, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun α hα ↦ ?_
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [uIcc_of_le hξ.1] at hα; rw [uIcc_of_le hη.1] at hβ
    have htri : (α, β) ∈ charTri L := ⟨hα.1, hβ.1, by linarith [hα.2, hβ.2, hX.2]⟩
    simp [g, show α + β ∈ Icc 0 L from ⟨by linarith [hα.1, hβ.1], htri.2.2⟩, K₀, htri]
  have hrhs : (∫ r, (∫ t, F_tr (t, r) ∂μ_t) ∂ν₂) =
      ∫ α in (0 : ℝ)..X, ∫ β in (0 : ℝ)..(X - α),
        ((q (α + β) * K α β : ℝ) : ℂ) * ∫ t in (2 * α - X)..(X - 2 * β), y₀ t := by
    let G_r : ℝ × ℝ → ℂ := fun r ↦ (g r : ℂ) * ∫ t in (2 * r.1 - X)..(X - 2 * r.2), y₀ t
    have hae_eq : (fun r ↦ ∫ t, F_tr (t, r) ∂μ_t) =ᵐ[ν₂]
        {r : ℝ × ℝ | r.1 + r.2 ≤ X}.indicator G_r := by
      dsimp [ν₂]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with r hr
      by_cases hsumX : r.1 + r.2 ≤ X
      · simp only [indicator_of_mem (show r ∈ {r : ℝ × ℝ | r.1 + r.2 ≤ X} from hsumX), G_r, μ_t,
          ← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by linarith : 2 * r.1 - X ≤ X - 2 * r.2),
          Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := 2 * r.1 - X) (b := X - 2 * r.2)),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae ?_
        filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ -X)] with t ht_ne
        by_cases ht_in : t ∈ Icc (2 * r.1 - X) (X - 2 * r.2)
        · simp [F_tr, ht_in, show t ∈ Ioc (-X) X from
            ⟨lt_of_le_of_ne (by linarith [ht_in.1, hr.1.1]) ht_ne.symm,
              by linarith [ht_in.2, hr.2.1]⟩,
            show (t, r) ∈ S_tr from ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩]
        · by_cases ht_Ioc : t ∈ Ioc (-X) X
          · simp [F_tr, ht_in, ht_Ioc, show (t, r) ∉ S_tr from
              fun h ↦ ht_in ⟨by linarith [h.1], by linarith [h.2]⟩]
          · simp [ht_in, ht_Ioc]
      · simp only [indicator_of_notMem (show r ∉ {r : ℝ × ℝ | r.1 + r.2 ≤ X} from hsumX)]
        exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ by
          simp [F_tr, show (t, r) ∉ S_tr from fun h ↦ hsumX (by linarith [h.1, h.2])])
    rw [integral_congr_ae hae_eq]
    dsimp only [ν₂]
    rw [integral_sum_le_eq_iterated hX.1 (hF_tr_int.integral_prod_right.congr hae_eq)]
    refine intervalIntegral.integral_congr fun α hα ↦
      intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [uIcc_of_le hX.1] at hα; rw [uIcc_of_le (sub_nonneg.mpr hα.2)] at hβ
    have htri : (α, β) ∈ charTri L := ⟨hα.1, hβ.1, by linarith [hβ.2, hX.2]⟩
    simp [G_r, g, show α + β ∈ Icc 0 L from ⟨by linarith [hα.1, hβ.1], htri.2.2⟩, K₀, htri]
  exact hlhs.trans ((MeasureTheory.integral_integral_swap (f := fun t r ↦ F_tr (t, r))
    hF_tr_int).trans hrhs)

private lemma cauchyPicard_succ_eq_goursatPicard {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) (m : ℕ) :
    ∀ {x : ℝ}, x ∈ Icc 0 L →
      cauchyPicard q ρ a b (m + 1) x =
        ∫ t in (-x)..x,
          (goursatPicard q m ((x + t) / 2) ((x - t) / 2) : ℂ) * cauchyBase ρ a b t := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  induction m with
  | zero =>
    intro x hx
    have hrhs1 : (∫ t in (-x)..x,
        (goursatPicard q 0 ((x + t) / 2) ((x - t) / 2) : ℂ) * cauchyBase ρ a b t) =
        ∫ u in (0 : ℝ)..x, ∫ s in (0 : ℝ)..u, (q s : ℂ) * cauchyBase ρ a b (2 * u - x) := by
      have hsub := (integral_two_mul_sub
        (fun t ↦ (goursatPicard q 0 ((x + t) / 2) ((x - t) / 2) : ℂ) * cauchyBase ρ a b t)
        0 x x).symm
      rw [show 2 * (0 : ℝ) - x = -x by ring, show 2 * x - x = x by ring] at hsub
      rw [hsub]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [goursatPicard_zero, show (x + (2 * u - x)) / 2 = u by ring,
        show (2 : ℝ) • ((((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..u, q s : ℝ) : ℂ) *
          cauchyBase ρ a b (2 * u - x)) =
          ((∫ s in (0 : ℝ)..u, q s : ℝ) : ℂ) * cauchyBase ρ a b (2 * u - x) by
            rw [Complex.real_smul, Complex.ofReal_mul]; push_cast; ring,
        ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    have hint_prod : Integrable
        ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ (q p.2 : ℂ) * cauchyBase ρ a b (2 * p.1 - x))
        ((volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioc 0 x))) :=
      (((((continuous_cauchyBase ρ a b).comp
        ((continuous_const.mul continuous_id).sub continuous_const)
        ).intervalIntegrable 0 x).1.mul_prod
        (intervalIntegrable_q hq h0L hx).1.ofReal).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).indicator
        (measurableSet_le measurable_snd measurable_fst)
    rw [hrhs1, integral_triangle_swap hx.1 hint_prod, cauchyPicard_succ, cauchyPicard_zero,
      duhamelStep_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    have h2 : (∫ u in s..x, cauchyBase ρ a b (2 * u - x)) =
        ((1 / 2 : ℝ) : ℂ) * ∫ t in (s - (x - s))..(s + (x - s)), cauchyBase ρ a b t := by
      have hsub := integral_two_mul_sub (cauchyBase ρ a b) s x x
      rw [intervalIntegral.integral_smul (2 : ℝ), Complex.real_smul,
        show 2 * s - x = s - (x - s) by ring, show 2 * x - x = s + (x - s) by ring] at hsub
      push_cast at hsub ⊢; linear_combination (1 / 2 : ℂ) * hsub
    rw [h2, dalembert_cauchyBase ρ a b s (x - s), Complex.ofReal_sub x s]; ring
  | succ m ih =>
    intro x hx
    set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
    have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
    let C_m : ℝ := (1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ))
    have hCm_nn : 0 ≤ C_m := by dsimp [C_m]; positivity
    let H₀ : ℝ × ℝ → ℝ := (charTri L).indicator fun p ↦ goursatPicard q m p.1 p.2
    have hH₀_sm : StronglyMeasurable H₀ := stronglyMeasurable_goursatPicard_ind hL hq m
    have hH_b : ∀ p ∈ charTri L, |goursatPicard q m p.1 p.2| ≤ C_m := fun p hp ↦ by
      have hp1L : p.1 ≤ L := by linarith [hp.2.1, hp.2.2]
      have hM₁p : 0 ≤ M₁ * p.1 := mul_nonneg hM₁_nn hp.1
      exact (abs_goursatPicard_le hL hq m hp.1 hp.2.1 hp.2.2).trans (by dsimp [C_m]; gcongr)
    let ν₂ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 x)).prod (volume.restrict (Ioc 0 x))
    let G_L : ℝ → ℝ → ℂ := fun s α ↦ (2 : ℂ) * ((x - s : ℝ) : ℂ) *
      sphericalBesselJ 0 (ρ * (x - s)) * (q s : ℂ) * (goursatPicard q m α (s - α) : ℂ) *
      cauchyBase ρ a b (2 * α - s)
    have hlhs1 : cauchyPicard q ρ a b (m + 2) x =
        ∫ s in (0 : ℝ)..x, ∫ α in (0 : ℝ)..s, G_L s α := by
      rw [cauchyPicard_succ, duhamelStep_def]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.1] at hs
      have hsub := (integral_two_mul_sub
        (fun t ↦ (goursatPicard q m ((s + t) / 2) ((s - t) / 2) : ℂ) * cauchyBase ρ a b t)
        0 s s).symm
      rw [show 2 * (0 : ℝ) - s = -s by ring, show 2 * s - s = s by ring] at hsub
      rw [ih ⟨hs.1, hs.2.trans hx.2⟩, hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      rw [Complex.real_smul, show (s + (2 * α - s)) / 2 = α by ring,
        show (s - (2 * α - s)) / 2 = s - α by ring]
      dsimp [G_L]; push_cast; ring
    have hGL_int : Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ G_L p.1 p.2) ν₂ := by
      have hker_c : Continuous (fun p : ℝ × ℝ ↦ (2 : ℂ) * ((x - p.1 : ℝ) : ℂ) *
          sphericalBesselJ 0 (ρ * (x - p.1 : ℝ)) * cauchyBase ρ a b (2 * p.2 - p.1)) :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_fst))).mul
          ((Complex.continuous_sphericalBesselJ 0).comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst))))).mul
          ((continuous_cauchyBase ρ a b).comp
            ((continuous_const.mul continuous_snd).sub continuous_fst))
      obtain ⟨M_k, hM_k⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 x ×ˢ Icc 0 x) hker_c.continuousOn
      have hdom : Integrable (fun p : ℝ × ℝ ↦ (|q p.1| * (max M_k 0 * C_m)) * (1 : ℝ)) ν₂ :=
        ((intervalIntegrable_q hq h0L hx).norm.1.mul_const _).mul_prod (integrable_const 1)
      have hH_sm : StronglyMeasurable (fun p : ℝ × ℝ ↦ (H₀ (p.2, p.1 - p.2) : ℂ)) :=
        Complex.continuous_ofReal.comp_stronglyMeasurable
          (hH₀_sm.comp_measurable (measurable_snd.prodMk (measurable_fst.sub measurable_snd)))
      have hmeas_ind : AEStronglyMeasurable
          ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ G_L p.1 p.2) ν₂ := by
        refine (((hker_c.aestronglyMeasurable.mul
          (intervalIntegrable_q hq h0L hx).1.ofReal.aestronglyMeasurable.comp_fst).mul
          hH_sm.aestronglyMeasurable).indicator
          (measurableSet_le measurable_snd measurable_fst)).congr ?_
        dsimp [ν₂]; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        by_cases hle : p.2 ≤ p.1
        · have htri : (p.2, p.1 - p.2) ∈ charTri L :=
            ⟨hp.2.1.le, sub_nonneg.mpr hle, by linarith [hp.1.2, hx.2]⟩
          simp only [Pi.mul_apply, H₀, G_L,
            indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hle),
            indicator_of_mem htri, Complex.ofReal_sub]; ring
        · simp [show p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hle]
      refine hdom.mono' hmeas_ind ?_
      dsimp [ν₂]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      by_cases hle : p.2 ≤ p.1
      · have htri : (p.2, p.1 - p.2) ∈ charTri L :=
          ⟨hp.2.1.le, sub_nonneg.mpr hle, by linarith [hp.1.2, hx.2]⟩
        simp only [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hle), G_L, mul_one]
        rw [show (2 : ℂ) * ((x - p.1 : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - p.1)) *
            (q p.1 : ℂ) * (goursatPicard q m p.2 (p.1 - p.2) : ℂ) *
            cauchyBase ρ a b (2 * p.2 - p.1) = (q p.1 : ℂ) * (((2 : ℂ) * ((x - p.1 : ℝ) : ℂ) *
              sphericalBesselJ 0 (ρ * (x - p.1 : ℝ)) * cauchyBase ρ a b (2 * p.2 - p.1)) *
              (goursatPicard q m p.2 (p.1 - p.2) : ℂ)) by rw [← Complex.ofReal_sub x p.1]; ring,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          ((hM_k p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_max_left _ _))
          (by simpa [Complex.norm_real, Real.norm_eq_abs] using hH_b (p.2, p.1 - p.2) htri)
          (norm_nonneg _) (le_max_right _ _)) (abs_nonneg _)
      · simp only [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hle),
          norm_zero, mul_one]
        exact mul_nonneg (abs_nonneg _) (mul_nonneg (le_max_right _ _) hCm_nn)
    have hrhs_swap : (∫ t in (-x)..x,
        (goursatPicard q (m + 1) ((x + t) / 2) ((x - t) / 2) : ℂ) * cauchyBase ρ a b t) =
        ∫ α in (0 : ℝ)..x, ∫ β in (0 : ℝ)..(x - α),
          ((q (α + β) * goursatPicard q m α β : ℝ) : ℂ) *
            ∫ t in (2 * α - x)..(x - 2 * β), cauchyBase ρ a b t := by
      simp_rw [goursatPicard_succ]
      exact integral_goursat_swap hq hx hCm_nn hH₀_sm hH_b (continuous_cauchyBase ρ a b)
    rw [hlhs1, integral_triangle_swap hx.1 hGL_int, hrhs_swap]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have hshift := (intervalIntegral.integral_comp_add_right (fun s ↦ G_L s α) α
      (a := 0) (b := x - α)).symm
    rw [zero_add, sub_add_cancel] at hshift; rw [hshift]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    have hd := dalembert_cauchyBase ρ a b (α - β) (x - (α + β))
    have hd' : (∫ t in (2 * α - x)..(x - 2 * β), cauchyBase ρ a b t) =
        (2 : ℂ) * ((x - (α + β) : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * (x - (α + β))) *
          cauchyBase ρ a b (α - β) := by
      rw [show 2 * α - x = (α - β) - (x - (α + β)) by ring,
        show x - 2 * β = (α - β) + (x - (α + β)) by ring]
      push_cast at hd ⊢; linear_combination (2 : ℂ) * hd
    rw [hd']; dsimp [G_L]
    rw [add_comm β α, show α + β - α = β by ring, show 2 * α - (α + β) = α - β by ring]
    push_cast; ring

private lemma cauchySol_eq_transmutation {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    cauchySol q ρ a b x = cauchyBase ρ a b x +
      ∫ t in (-x)..x, (povznerLevitanKernel q x t : ℂ) * cauchyBase ρ a b t := by
  set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  obtain ⟨M_y0, hM_y0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-x) x) (continuous_cauchyBase ρ a b).continuousOn
  let B : ℕ → ℝ := fun m ↦ ((1 / 2 : ℝ) * M₁ * ((M₁ * L) ^ m / (m.factorial : ℝ))) * max M_y0 0
  have hB_sum : Summable B :=
    (((hasSum_pow_div_fact (M₁ * L)).mul_left ((1 / 2 : ℝ) * M₁)).mul_right (max M_y0 0)).summable
  have hhas_int : HasSum
      (fun m : ℕ ↦ ∫ t in (-x)..x,
        (goursatPicard q m ((x + t) / 2) ((x - t) / 2) : ℂ) * cauchyBase ρ a b t)
      (∫ t in (-x)..x, (povznerLevitanKernel q x t : ℂ) * cauchyBase ρ a b t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ B m) ?_ ?_ (by filter_upwards with _ _ using hB_sum) intervalIntegrable_const ?_
    · intro m
      have hcoord : Measurable (fun t : ℝ ↦ ((x + t) / 2, (x - t) / 2)) :=
        ((measurable_const.add measurable_id).div_const 2).prodMk
          ((measurable_const.sub measurable_id).div_const 2)
      have hsm : StronglyMeasurable (fun t : ℝ ↦
          (((charTri L).indicator (fun p : ℝ × ℝ ↦ goursatPicard q m p.1 p.2)
            ((x + t) / 2, (x - t) / 2) : ℝ) : ℂ) * cauchyBase ρ a b t) :=
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          ((stronglyMeasurable_goursatPicard_ind hL hq m).comp_measurable hcoord)).mul
          (continuous_cauchyBase ρ a b).stronglyMeasurable
      refine hsm.aestronglyMeasurable.congr ?_
      rw [uIoc_of_le (by linarith [hx.1] : -x ≤ x)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [show ((x + t) / 2, (x - t) / 2) ∈ charTri L from
        ⟨by linarith [ht.1], by linarith [ht.2], by linarith [hx.2]⟩]
    · intro m; filter_upwards with t ht
      rw [uIoc_of_le (by linarith [hx.1] : -x ≤ x)] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hξL : (x + t) / 2 ≤ L := by linarith [ht.2, hx.2]
      have hM₁ξ : 0 ≤ M₁ * ((x + t) / 2) := mul_nonneg hM₁_nn (by linarith [ht.1])
      exact mul_le_mul ((abs_goursatPicard_le hL hq m (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith [hx.2])).trans (by gcongr))
        ((hM_y0 t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    · filter_upwards with t ht
      rw [uIoc_of_le (by linarith [hx.1] : -x ≤ x)] at ht
      have hsum_real : Summable (fun m : ℕ ↦ goursatPicard q m ((x + t) / 2) ((x - t) / 2)) := by
        refine (((hasSum_pow_div_fact (M₁ * L)).mul_left
          ((1 / 2 : ℝ) * M₁)).summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ ?_).of_abs
        have hξL : (x + t) / 2 ≤ L := by linarith [ht.2, hx.2]
        have hM₁ξ : 0 ≤ M₁ * ((x + t) / 2) := mul_nonneg hM₁_nn (by linarith [ht.1])
        exact (abs_goursatPicard_le hL hq m (by linarith [ht.1]) (by linarith [ht.2])
          (by linarith [hx.2])).trans (by gcongr)
      rw [povznerLevitanKernel_def, goursatKernel_def]
      exact (Complex.hasSum_ofReal.mpr hsum_real.hasSum).mul_right (cauchyBase ρ a b t)
  have hhas_picard : HasSum (fun m : ℕ ↦ cauchyPicard q ρ a b (m + 1) x)
      (∫ t in (-x)..x, (povznerLevitanKernel q x t : ℂ) * cauchyBase ρ a b t) :=
    (funext fun m ↦ (cauchyPicard_succ_eq_goursatPicard hL hq ρ a b m hx).symm) ▸ hhas_int
  rw [cauchySol_def, ((summable_nat_add_iff 1).mp hhas_picard.summable).tsum_eq_zero_add,
    cauchyPicard_zero, hhas_picard.tsum_eq]

/-- Povzner–Levitan transmutation integral representation for the cosine-type fundamental
solution $\varphi(\rho, x)$ on $[0, L]$. -/
theorem phiSol_eq_transmutation {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    phiSol q ρ x =
      cos (ρ * x) + ∫ t in (-x)..x, (povznerLevitanKernel q x t : ℂ) * cos (ρ * t) := by
  rw [phiSol_def, cauchySol_eq_transmutation hL hq ρ 1 0 hx]; simp [cauchyBase_def]

/-- Povzner–Levitan transmutation integral representation for the sine-type fundamental
solution $S(\rho, x)$ on $[0, L]$. -/
theorem sinSol_eq_transmutation {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    sinSol q ρ x = (x : ℂ) * sphericalBesselJ 0 (ρ * x) +
      ∫ t in (-x)..x,
        (povznerLevitanKernel q x t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t)) := by
  rw [sinSol_def, cauchySol_eq_transmutation hL hq ρ 0 1 hx]; simp [cauchyBase_def]

/-! ### Integrated Goursat identity and transmutation of `cauchySolDeriv` -/

private def transDeriv (q : ℝ → ℝ) (ρ a b : ℂ) (x : ℝ) : ℂ :=
  (-a * ρ * sin (ρ * x) + b * cos (ρ * x)) +
    (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * cauchyBase ρ a b x +
    ∫ t in (-x)..x, (povznerLevitanDerivKernel q x t : ℂ) * cauchyBase ρ a b t

private lemma kernel_slice_integral_props {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L)))
    {K : ℝ → ℝ → ℝ} (hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (charTri L))
    {C : ℝ} (hC_nn : 0 ≤ C) (hK_b : ∀ p ∈ charTri L, |K p.1 p.2| ≤ C)
    {g : ℝ → ℂ} (hg : Continuous g) :
    (∀ x ∈ Icc 0 L, IntervalIntegrable
      (fun ξ ↦ ((∫ β in (0 : ℝ)..(x - ξ), q (ξ + β) * K ξ β : ℝ) : ℂ) * g (2 * ξ - x))
      volume 0 x) ∧
    ContinuousOn (fun x ↦ ∫ ξ in (0 : ℝ)..x,
      ((∫ β in (0 : ℝ)..(x - ξ), q (ξ + β) * K ξ β : ℝ) : ℂ) * g (2 * ξ - x)) (Icc 0 L) ∧
    (∀ X ∈ Icc 0 L,
      (∫ s in (0 : ℝ)..X, ∫ ξ in (0 : ℝ)..s,
        ((∫ β in (0 : ℝ)..(s - ξ), q (ξ + β) * K ξ β : ℝ) : ℂ) * g (2 * ξ - s)) =
        ∫ ξ in (0 : ℝ)..X, ∫ β in (0 : ℝ)..(X - ξ),
          ((q (ξ + β) * K ξ β : ℝ) : ℂ) * ∫ t in (2 * ξ - X)..(ξ - β), g t) := by
  set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  have hM₁_nn : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  obtain ⟨M_g, hM_g⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-L) L) hg.continuousOn
  let F : ℝ → ℝ → ℂ := fun x ξ ↦
    ((∫ β in (0 : ℝ)..(x - ξ), q (ξ + β) * K ξ β : ℝ) : ℂ) * g (2 * ξ - x)
  have hK₀_sm : StronglyMeasurable ((charTri L).indicator fun r ↦ K r.1 r.2) :=
    stronglyMeasurable_charTri_ind hK_cont
  have h_in : ∀ {ξ u : ℝ}, 0 ≤ ξ → 0 ≤ u → ξ + u ≤ L →
      IntervalIntegrable (fun β ↦ q (ξ + β) * K ξ β) volume 0 u ∧
        |∫ β in (0 : ℝ)..u, q (ξ + β) * K ξ β| ≤ M₁ * C := fun {ξ u} hξ hu hξu ↦ by
    have ha : ξ + 0 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
    have hb : ξ + u ∈ Icc 0 L := ⟨by linarith, hξu⟩
    have hq_β := intervalIntegrable_q_shift hq ha hb
    have hint := hq_β.mul_continuousOn ((hK_cont.comp
      (((continuous_const (y := ξ)).prodMk continuous_id).continuousOn)
      fun β (hβ : β ∈ Icc 0 u) ↦ ⟨hξ, hβ.1, by dsimp; linarith [hβ.2]⟩).mono
      (by rw [uIcc_of_le hu]))
    refine ⟨hint, (intervalIntegral.abs_integral_le_integral_abs hu).trans ?_⟩
    exact (intervalIntegral.integral_mono_on hu hint.abs (hq_β.norm.mul_const C) fun β hβ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (hK_b (ξ, β) ⟨hξ, hβ.1, by linarith [hβ.2]⟩) (abs_nonneg _)).trans
      ((intervalIntegral.integral_mul_const _ _).trans_le
        (mul_le_mul_of_nonneg_right (integral_abs_q_shift_le hL hq hu ha hb) hC_nn))
  have hF_meas : ∀ x ∈ Icc 0 L, AEStronglyMeasurable (F x) (volume.restrict (Ioc 0 x)) :=
    fun x hx ↦ by
      have hsm := aestronglyMeasurable_slice_integral (μ := volume.restrict (Ioc 0 x)) (R := x)
        hq hK₀_sm measurableSet_Ioc measurable_id (measurable_const.sub measurable_id)
        fun ξ (hξ : ξ ∈ Ioc 0 x) ↦
          ⟨hξ.1.le, sub_nonneg.mpr hξ.2, by dsimp; linarith [hξ.1], by dsimp; linarith [hx.2]⟩
      have hg_c : Continuous fun ξ : ℝ ↦ g (2 * ξ - x) :=
        hg.comp (((continuous_const (y := (2 : ℝ))).mul continuous_id).sub
          (continuous_const (y := x)))
      refine ((Complex.continuous_ofReal.comp_aestronglyMeasurable hsm).mul
        hg_c.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ; simp [F, hξ]
  have hF_b : ∀ x ∈ Icc 0 L, ∀ᵐ ξ ∂(volume.restrict (Ioc 0 x)),
      ‖F x ξ‖ ≤ M₁ * C * max M_g 0 := fun x hx ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (h_in hξ.1.le (sub_nonneg.mpr hξ.2) (by linarith [hx.2])).2
      ((hM_g (2 * ξ - x) ⟨by linarith [hξ.1, hx.2], by linarith [hξ.2, hx.2]⟩).trans
        (le_max_left _ _)) (norm_nonneg _) (mul_nonneg hM₁_nn hC_nn)
  refine ⟨fun x hx ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
    ((integrableOn_const (by simp [Real.volume_Ioc])).mono' (hF_meas x hx) (hF_b x hx)),
    continuousOn_intervalIntegral_of_dominated hF_meas hF_b
      (integrableOn_const (by simp [Real.volume_Ioc])) (fun ξ hξ ↦ ?_), fun X hX ↦ ?_⟩
  · have hprim : ContinuousOn (fun u : ℝ ↦ ∫ β in (0 : ℝ)..u, q (ξ + β) * K ξ β)
        (Icc 0 (L - ξ)) := by
      rw [← uIcc_of_le (sub_nonneg.mpr hξ.2)]
      exact intervalIntegral.continuousOn_primitive_interval'
        (h_in hξ.1.le (sub_nonneg.mpr hξ.2) (by linarith)).1 left_mem_uIcc
    exact (Complex.continuous_ofReal.comp_continuousOn
      (hprim.comp ((continuous_id.sub (continuous_const (y := ξ))).continuousOn)
        fun x (hx : x ∈ Icc ξ L) ↦ ⟨by dsimp; linarith [hx.1], by dsimp; linarith [hx.2]⟩)).mul
      ((hg.comp (continuous_const.sub continuous_id)).continuousOn)
  · let νX : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X))
    have : IsFiniteMeasure (volume.restrict (Ioc 0 X)) := ⟨by simp [Real.volume_Ioc]⟩
    have hF_int : Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ F p.1 p.2) νX := by
      let S₂ : Set (ℝ × ℝ) := (Ioc 0 X ×ˢ Ioc 0 X) ∩ {p | p.2 ≤ p.1}
      have hsm := aestronglyMeasurable_slice_integral (μ := νX) (R := X) hq hK₀_sm
        ((measurableSet_Ioc.prod measurableSet_Ioc).inter
          (measurableSet_le measurable_snd measurable_fst))
        measurable_snd (measurable_fst.sub measurable_snd)
        fun p (hp : p ∈ S₂) ↦ ⟨hp.1.2.1.le, sub_nonneg.mpr hp.2,
          by dsimp; linarith [hp.1.1.2, hp.1.2.1], by dsimp; linarith [hp.1.1.2, hX.2]⟩
      have hmeas : AEStronglyMeasurable
          ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ F p.1 p.2) νX := by
        refine (((Complex.continuous_ofReal.comp_aestronglyMeasurable hsm).mul
          (hg.comp (((continuous_const (y := (2 : ℝ))).mul continuous_snd).sub continuous_fst)
            ).aestronglyMeasurable).indicator
          (measurableSet_le measurable_snd measurable_fst)).congr ?_
        dsimp [νX]; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        by_cases hle : p.2 ≤ p.1
        · have hpS' : p ∈ Ioc 0 X ×ˢ Ioc 0 X ∩ {a | a.2 ≤ a.1} := ⟨hp, hle⟩
          have hpL : p ∈ {p : ℝ × ℝ | p.2 ≤ p.1} := hle
          simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply,
            indicator_of_mem hpS', indicator_of_mem hpL, F]
        · simp [show p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hle]
      refine (integrable_const (M₁ * C * max M_g 0)).mono' hmeas ?_
      dsimp [νX]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      by_cases hle : p.2 ≤ p.1
      · simp only [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hle), F, norm_mul,
          Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (h_in hp.2.1.le (sub_nonneg.mpr hle) (by linarith [hp.1.2, hX.2])).2
          ((hM_g (2 * p.2 - p.1)
            ⟨by linarith [hp.2.1, hp.1.2, hX.2], by linarith [hp.1.1, hp.2.2, hX.2]⟩).trans
            (le_max_left _ _)) (norm_nonneg _) (mul_nonneg hM₁_nn hC_nn)
      · simp only [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hle), norm_zero]
        exact mul_nonneg (mul_nonneg hM₁_nn hC_nn) (le_max_right _ _)
    rw [integral_triangle_swap hX.1 hF_int]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [uIcc_of_le hX.1] at hξ
    have hXξ : 0 ≤ X - ξ := sub_nonneg.mpr hξ.2
    have hshift := (intervalIntegral.integral_comp_add_right (fun s ↦ F s ξ) ξ
      (a := 0) (b := X - ξ)).symm
    rw [zero_add, sub_add_cancel] at hshift
    have hrew_u : (∫ u in (0 : ℝ)..(X - ξ), F (u + ξ) ξ) =
        ∫ u in (0 : ℝ)..(X - ξ), ∫ β in (0 : ℝ)..u,
          ((q (ξ + β) * K ξ β : ℝ) : ℂ) * g (ξ - u) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        dsimp [F]; rw [add_sub_cancel_right, show 2 * ξ - (u + ξ) = ξ - u by ring,
          ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    have hprod_uβ : Integrable ({r : ℝ × ℝ | r.2 ≤ r.1}.indicator fun r ↦
        ((q (ξ + r.2) * K ξ r.2 : ℝ) : ℂ) * g (ξ - r.1))
        ((volume.restrict (Ioc 0 (X - ξ))).prod (volume.restrict (Ioc 0 (X - ξ)))) :=
      (((((hg.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 (X - ξ)).1.mul_prod
        (h_in hξ.1 hXξ (by linarith [hX.2])).1.1.ofReal).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).indicator
        (measurableSet_le measurable_snd measurable_fst))
    rw [hshift, hrew_u, integral_triangle_swap hXξ hprod_uβ]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left g ξ,
      show ξ - (X - ξ) = 2 * ξ - X by ring]

private lemma continuous_intervalIntegral_endpoints {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, f t) := by
  have hprim : Continuous (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable (μ := volume) a b) 0
  exact ((hprim.comp continuous_snd).sub (hprim.comp continuous_fst)).congr fun p ↦
    intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable (μ := volume) 0 p.2)
      (hf.intervalIntegrable (μ := volume) 0 p.1)

private lemma continuousOn_and_integral_transDeriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) :
    ContinuousOn (transDeriv q ρ a b) (Icc 0 L) ∧
      ∀ X ∈ Icc 0 L, ∫ s in (0 : ℝ)..X, transDeriv q ρ a b s = cauchySol q ρ a b X - a := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLL : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  let y₀ : ℝ → ℂ := cauchyBase ρ a b
  have hy₀ : Continuous y₀ := continuous_cauchyBase ρ a b
  set M₁ : ℝ := ∫ u in (0 : ℝ)..L, |q u|
  let C_H : ℝ := (1 / 2 : ℝ) * M₁ * Real.exp (M₁ * L)
  have hCH_nn : 0 ≤ C_H := by
    have : 0 ≤ M₁ := intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
    dsimp [C_H]; positivity
  obtain ⟨M_y0, hM_y0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-L) L) hy₀.continuousOn
  let B' : ℝ → ℂ := fun s ↦ -a * ρ * sin (ρ * s) + b * cos (ρ * s)
  let D : ℝ → ℂ := fun s ↦ (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..s, q u : ℝ) : ℂ) * y₀ s
  let F₁ : ℝ → ℝ → ℂ := fun s ξ ↦ ((1 / 2 : ℝ) : ℂ) * (q ξ : ℂ) * y₀ (2 * ξ - s)
  let T₁ : ℝ → ℂ := fun s ↦ ∫ ξ in (0 : ℝ)..s, F₁ s ξ
  let T₂ : ℝ → ℂ := fun s ↦ ∫ α in (0 : ℝ)..s,
    ((∫ β in (0 : ℝ)..(s - α), q (α + β) * goursatKernel q α β : ℝ) : ℂ) * y₀ (2 * α - s)
  let T₃ : ℝ → ℂ := fun s ↦ ∫ β in (0 : ℝ)..s,
    ((∫ α in (0 : ℝ)..(s - β), q (β + α) * goursatKernel q α β : ℝ) : ℂ) *
      (fun t ↦ y₀ (-t)) (2 * β - s)
  have hF₁_meas : ∀ s ∈ Icc 0 L, AEStronglyMeasurable (F₁ s) (volume.restrict (Ioc 0 s)) :=
    fun s hs ↦ ((intervalIntegrable_q hq h0L hs).1.ofReal.aestronglyMeasurable.const_mul _).mul
      (hy₀.comp ((continuous_const.mul continuous_id).sub continuous_const)).aestronglyMeasurable
  have hF₁_b : ∀ s ∈ Icc 0 L, ∀ᵐ ξ ∂(volume.restrict (Ioc 0 s)),
      ‖F₁ s ξ‖ ≤ (1 / 2 : ℝ) * |q ξ| * max M_y0 0 := fun s hs ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
    simp only [F₁, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left
      ((hM_y0 (2 * ξ - s) ⟨by linarith [hξ.1, hs.2], by linarith [hξ.2, hs.2]⟩).trans
        (le_max_left _ _)) (by positivity)
  have hq_prim : ContinuousOn (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, q u) (Icc 0 L) := by
    rw [← uIcc_of_le hL.le]
    exact intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_q hq h0L hLL) left_mem_uIcc
  have hc_B' : ContinuousOn B' (Icc 0 L) := (by fun_prop : Continuous B').continuousOn
  have hc_D : ContinuousOn D (Icc 0 L) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hq_prim)).mul
      hy₀.continuousOn
  have hc_T₁ : ContinuousOn T₁ (Icc 0 L) :=
    continuousOn_intervalIntegral_of_dominated hF₁_meas hF₁_b
      (((intervalIntegrable_q hq h0L hLL).norm.1.const_mul _).mul_const _) fun _ _ ↦
      continuousOn_const.mul ((hy₀.comp (continuous_const.sub continuous_id)).continuousOn)
  obtain ⟨hi2, hc_T₂, hint_T₂⟩ := kernel_slice_integral_props hL hq
    (continuousOn_goursatKernel hL hq) hCH_nn
    (fun p hp ↦ abs_goursatKernel_le hL hq hp.1 hp.2.1 hp.2.2) hy₀
  obtain ⟨hi3, hc_T₃, hint_T₃⟩ := kernel_slice_integral_props
    (K := fun α β ↦ goursatKernel q β α) hL hq
    ((continuousOn_goursatKernel hL hq).comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun p (hp : p ∈ charTri L) ↦ ⟨hp.2.1, hp.1, by linarith [hp.2.2]⟩)
    hCH_nn (fun p hp ↦ abs_goursatKernel_le hL hq hp.2.1 hp.1 (by linarith [hp.2.2]))
    (hy₀.comp continuous_neg : Continuous fun t ↦ y₀ (-t))
  have hT₃_eq : ∀ s : ℝ, T₃ s = ∫ ξ in (0 : ℝ)..s,
      ((∫ β in (0 : ℝ)..(s - ξ), q (ξ + β) * goursatKernel q β ξ : ℝ) : ℂ) *
        (y₀ ∘ Neg.neg) (2 * ξ - s) := fun _ ↦ rfl
  have hdecomp : ∀ s ∈ Icc 0 L, transDeriv q ρ a b s = B' s + (D s + T₁ s) + (T₂ s + T₃ s) := by
    intro s hs
    have hi1_s : IntervalIntegrable (F₁ s) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
        ((((intervalIntegrable_q hq h0L hs).norm.1.const_mul (1 / 2 : ℝ)).mul_const
          (max M_y0 0)).mono' (hF₁_meas s hs) (hF₁_b s hs))
    let F₃' : ℝ → ℂ := fun η ↦ ((∫ α in (0 : ℝ)..(s - η),
      q (η + α) * goursatKernel q α η : ℝ) : ℂ) * (fun t ↦ y₀ (-t)) (2 * η - s)
    have hi3_sub : IntervalIntegrable (fun ξ ↦ F₃' (s - ξ)) volume 0 s := by
      have h0 := (hi3 s hs).comp_sub_left s; rw [sub_self, sub_zero] at h0; exact h0.symm
    have hsub := (integral_two_mul_sub
      (fun t ↦ (povznerLevitanDerivKernel q s t : ℂ) * y₀ t) 0 s s).symm
    rw [show 2 * (0 : ℝ) - s = -s by ring, show 2 * s - s = s by ring] at hsub
    have hcongr_sum : (∫ ξ in (0 : ℝ)..s,
        (2 : ℝ) • ((povznerLevitanDerivKernel q s (2 * ξ - s) : ℂ) * y₀ (2 * ξ - s))) =
        ∫ ξ in (0 : ℝ)..s, ((F₁ s ξ + ((∫ β in (0 : ℝ)..(s - ξ),
          q (ξ + β) * goursatKernel q ξ β : ℝ) : ℂ) * y₀ (2 * ξ - s)) + F₃' (s - ξ)) := by
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      dsimp [F₁, F₃']
      rw [povznerLevitanDerivKernel_def, show (s + (2 * ξ - s)) / 2 = ξ by ring,
        show (s - (2 * ξ - s)) / 2 = s - ξ by ring, show s - (s - ξ) = ξ by ring,
        show -(2 * (s - ξ) - s) = 2 * ξ - s by ring,
        show (∫ α in (0 : ℝ)..ξ, q (α + (s - ξ)) * goursatKernel q α (s - ξ)) =
          ∫ α in (0 : ℝ)..ξ, q (s - ξ + α) * goursatKernel q α (s - ξ) from
            intervalIntegral.integral_congr fun α _ ↦ by rw [add_comm α (s - ξ)]]
      push_cast; ring
    have hrefl := intervalIntegral.integral_comp_sub_left F₃' s (a := 0) (b := s)
    rw [sub_self, sub_zero] at hrefl
    dsimp [transDeriv, B', D, T₁, T₂, T₃, y₀]
    rw [hsub, hcongr_sum, intervalIntegral.integral_add (hi1_s.add (hi2 s hs)) hi3_sub,
      intervalIntegral.integral_add hi1_s (hi2 s hs), hrefl]; ring
  refine ⟨((hc_B'.add (hc_D.add hc_T₁)).add (hc_T₂.add hc_T₃)).congr fun s hs ↦ by
      change transDeriv q ρ a b s = B' s + (D s + T₁ s) + (T₂ s + T₃ s)
      exact hdecomp s hs, fun X hX ↦ ?_⟩
  have hsub_Icc : uIcc 0 X ⊆ Icc 0 L := uIcc_subset_Icc h0L hX
  have hi_B' : IntervalIntegrable B' volume 0 X := (hc_B'.mono hsub_Icc).intervalIntegrable
  have hi_D : IntervalIntegrable D volume 0 X := (hc_D.mono hsub_Icc).intervalIntegrable
  have hi_T₁ : IntervalIntegrable T₁ volume 0 X := (hc_T₁.mono hsub_Icc).intervalIntegrable
  have hi_T₂ : IntervalIntegrable T₂ volume 0 X := (hc_T₂.mono hsub_Icc).intervalIntegrable
  have hi_T₃ : IntervalIntegrable T₃ volume 0 X :=
    ((hc_T₃.mono hsub_Icc).intervalIntegrable).congr_ae
      (Filter.Eventually.of_forall fun s ↦ (hT₃_eq s).symm)
  have hsplit_all : (∫ s in (0 : ℝ)..X, transDeriv q ρ a b s) =
      (∫ s in (0 : ℝ)..X, B' s) + ((∫ s in (0 : ℝ)..X, D s) + (∫ s in (0 : ℝ)..X, T₁ s)) +
        ((∫ s in (0 : ℝ)..X, T₂ s) + (∫ s in (0 : ℝ)..X, T₃ s)) := by
    rw [intervalIntegral.integral_congr fun s hs ↦ hdecomp s (hsub_Icc hs),
      intervalIntegral.integral_add (hi_B'.add (hi_D.add hi_T₁)) (hi_T₂.add hi_T₃),
      intervalIntegral.integral_add hi_B' (hi_D.add hi_T₁),
      intervalIntegral.integral_add hi_D hi_T₁, intervalIntegral.integral_add hi_T₂ hi_T₃]
  have h_B' : (∫ s in (0 : ℝ)..X, B' s) = y₀ X - a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_cauchyBase ρ a b s)
      hi_B']
    dsimp [y₀]; rw [cauchyBase_def ρ a b 0]; simp
  have h_DT₁ : (∫ s in (0 : ℝ)..X, D s) + (∫ s in (0 : ℝ)..X, T₁ s) =
      ∫ t in (-X)..X, (((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..((X + t) / 2), q ξ : ℝ) : ℂ) * y₀ t := by
    have hq_c : IntervalIntegrable (fun ξ ↦ (q ξ : ℂ)) volume 0 X :=
      ⟨(intervalIntegrable_q hq h0L hX).1.ofReal, (intervalIntegrable_q hq h0L hX).2.ofReal⟩
    have hD_rew : (∫ s in (0 : ℝ)..X, D s) =
        ∫ ξ in (0 : ℝ)..X, ((1 / 2 : ℝ) : ℂ) * (q ξ : ℂ) * ∫ s in ξ..X, y₀ s := by
      have hprod : Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦
          ((1 / 2 : ℝ) : ℂ) * (q p.2 : ℂ) * y₀ p.1)
          ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X))) :=
        (((hy₀.intervalIntegrable 0 X).1.mul_prod (hq_c.1.const_mul _)).congr
          (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).indicator
          (measurableSet_le measurable_snd measurable_fst)
      rw [show (∫ s in (0 : ℝ)..X, D s) =
          ∫ s in (0 : ℝ)..X, ∫ ξ in (0 : ℝ)..s, ((1 / 2 : ℝ) : ℂ) * (q ξ : ℂ) * y₀ s from
            intervalIntegral.integral_congr fun s _ ↦ by
              dsimp [D]; rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal,
                ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const],
        integral_triangle_swap hX.1 hprod]
      exact intervalIntegral.integral_congr fun ξ _ ↦ intervalIntegral.integral_const_mul _ _
    have hT₁_rew : (∫ s in (0 : ℝ)..X, T₁ s) =
        ∫ ξ in (0 : ℝ)..X, ((1 / 2 : ℝ) : ℂ) * (q ξ : ℂ) * ∫ t in (2 * ξ - X)..ξ, y₀ t := by
      have hprod : Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ F₁ p.1 p.2)
          ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X))) := by
        have hdom : Integrable (fun p : ℝ × ℝ ↦ ((1 / 2 : ℝ) * |q p.2| * max M_y0 0) * (1 : ℝ))
            ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X))) :=
          ((integrable_const (1 : ℝ)).mul_prod
            (((intervalIntegrable_q hq h0L hX).norm.1.const_mul _).mul_const _)).congr
            (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
        refine hdom.mono' (((hq_c.1.aestronglyMeasurable.comp_snd.const_mul _).mul
          (hy₀.comp ((continuous_const.mul continuous_snd).sub continuous_fst)
            ).aestronglyMeasurable).indicator (measurableSet_le measurable_snd measurable_fst)) ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        by_cases hle : p.2 ≤ p.1
        · simp only [indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hle), F₁, norm_mul,
            Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one]
          exact mul_le_mul_of_nonneg_left
            ((hM_y0 (2 * p.2 - p.1) ⟨by linarith [hp.2.1, hp.1.2, hX.2],
              by linarith [hp.1.1, hp.2.2, hX.2]⟩).trans (le_max_left _ _)) (by positivity)
        · simp only [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hle),
            norm_zero, mul_one]
          exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _)) (le_max_right _ _)
      rw [integral_triangle_swap hX.1 hprod]
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      dsimp [F₁]; rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left y₀ (2 * ξ), show 2 * ξ - ξ = ξ by ring]
    have hi_q1 : IntervalIntegrable
        (fun ξ ↦ ((1 / 2 : ℝ) : ℂ) * (q ξ : ℂ) * ∫ s in ξ..X, y₀ s) volume 0 X :=
      (hq_c.const_mul _).mul_continuousOn (((continuous_intervalIntegral_endpoints hy₀).comp
        (continuous_id.prodMk continuous_const)).continuousOn)
    have hi_q2 : IntervalIntegrable
        (fun ξ ↦ ((1 / 2 : ℝ) : ℂ) * (q ξ : ℂ) * ∫ t in (2 * ξ - X)..ξ, y₀ t) volume 0 X :=
      (hq_c.const_mul _).mul_continuousOn (((continuous_intervalIntegral_endpoints hy₀).comp
        (((continuous_const.mul continuous_id).sub continuous_const).prodMk continuous_id)
        ).continuousOn)
    rw [hD_rew, hT₁_rew, ← intervalIntegral.integral_add hi_q1 hi_q2]
    have hcomb : (∫ ξ in (0 : ℝ)..X,
        (((1 / 2 : ℝ) : ℂ) * (q ξ : ℂ) * ∫ s in ξ..X, y₀ s) +
          ((1 / 2 : ℝ) : ℂ) * (q ξ : ℂ) * ∫ t in (2 * ξ - X)..ξ, y₀ t) =
        ∫ ξ in (0 : ℝ)..X, ∫ u in ξ..X, (q ξ : ℂ) * y₀ (2 * u - X) := by
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      rw [← mul_add, add_comm (∫ s in ξ..X, y₀ s),
        intervalIntegral.integral_add_adjacent_intervals (hy₀.intervalIntegrable _ _)
          (hy₀.intervalIntegrable _ _)]
      have hsub := (integral_two_mul_sub y₀ ξ X X).symm
      rw [show 2 * X - X = X by ring] at hsub
      rw [hsub, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by rw [Complex.real_smul]; push_cast; ring
    have hprod_uξ : Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦
        (q p.2 : ℂ) * y₀ (2 * p.1 - X))
        ((volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X))) :=
      (((((hy₀.comp ((continuous_const.mul continuous_id).sub continuous_const)
        ).intervalIntegrable 0 X).1).mul_prod hq_c.1).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).indicator
        (measurableSet_le measurable_snd measurable_fst)
    have hsub_t := (integral_two_mul_sub
      (fun t ↦ (((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..((X + t) / 2), q ξ : ℝ) : ℂ) * y₀ t) 0 X X).symm
    rw [show 2 * (0 : ℝ) - X = -X by ring, show 2 * X - X = X by ring] at hsub_t
    rw [hcomb, (integral_triangle_swap hX.1 hprod_uξ).symm, hsub_t]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show (X + (2 * u - X)) / 2 = u by ring, Complex.real_smul, Complex.ofReal_mul,
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by push_cast; ring
  have h_T₂T₃ : (∫ s in (0 : ℝ)..X, T₂ s) + (∫ s in (0 : ℝ)..X, T₃ s) =
      ∫ t in (-X)..X, ((∫ α in (0 : ℝ)..((X + t) / 2), ∫ β in (0 : ℝ)..((X - t) / 2),
        q (α + β) * goursatKernel q α β : ℝ) : ℂ) * y₀ t := by
    let H₀ : ℝ × ℝ → ℝ := (charTri L).indicator fun p ↦ goursatKernel q p.1 p.2
    have hH₀_sm : StronglyMeasurable H₀ :=
      stronglyMeasurable_charTri_ind (continuousOn_goursatKernel hL hq)
    have hH₀_b : ∀ r : ℝ × ℝ, |H₀ r| ≤ C_H := fun r ↦ by
      by_cases hr : r ∈ charTri L
      · simp only [H₀, indicator_of_mem hr]; exact abs_goursatKernel_le hL hq hr.1 hr.2.1 hr.2.2
      · simp [H₀, hr, hCH_nn]
    let g_H : ℝ × ℝ → ℝ := fun r ↦ (Icc 0 L).indicator q (r.1 + r.2) * H₀ r
    let ν₂ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 X)).prod (volume.restrict (Ioc 0 X))
    have hg_H_int : Integrable g_H ν₂ :=
      integrable_q_ind_mul_bounded hq hCH_nn hH₀_sm.aestronglyMeasurable hH₀_b
    let J₂ : ℝ × ℝ → ℂ := fun r ↦ ∫ t in (2 * r.1 - X)..(r.1 - r.2), y₀ t
    let J₃ : ℝ × ℝ → ℂ := fun r ↦ ∫ t in (r.1 - r.2)..(X - 2 * r.2), y₀ t
    have hJ₂_cont : Continuous J₂ := (continuous_intervalIntegral_endpoints hy₀).comp
      (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        (continuous_fst.sub continuous_snd))
    have hJ₃_cont : Continuous J₃ := (continuous_intervalIntegral_endpoints hy₀).comp
      ((continuous_fst.sub continuous_snd).prodMk
        (continuous_const.sub (continuous_const.mul continuous_snd)))
    let S_X : Set (ℝ × ℝ) := {r | r.1 + r.2 ≤ X}
    have hSX_m : MeasurableSet S_X :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    have h_int_J : ∀ {J : ℝ × ℝ → ℂ}, Continuous J →
        Integrable (S_X.indicator fun r ↦ (g_H r : ℂ) * J r) ν₂ := fun {J} hJ ↦ by
      obtain ⟨M_J, hM_J⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Icc 0 X ×ˢ Icc 0 X) hJ.continuousOn
      refine ((hg_H_int.norm.mul_const (max M_J 0)).mono'
        (hg_H_int.ofReal.aestronglyMeasurable.mul hJ.aestronglyMeasurable) ?_).indicator hSX_m
      dsimp [ν₂]; rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with r hr
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left
        ((hM_J r ⟨Ioc_subset_Icc_self hr.1, Ioc_subset_Icc_self hr.2⟩).trans (le_max_left _ _))
        (norm_nonneg _)
    have hI_J₂ := h_int_J hJ₂_cont
    have hI_J₃ := h_int_J hJ₃_cont
    have h2_eq : (∫ s in (0 : ℝ)..X, T₂ s) =
        ∫ r, S_X.indicator (fun r ↦ (g_H r : ℂ) * J₂ r) r ∂ν₂ := by
      rw [hint_T₂ X hX]; dsimp only [ν₂]; rw [integral_sum_le_eq_iterated hX.1 hI_J₂]
      refine intervalIntegral.integral_congr fun α hα ↦
        intervalIntegral.integral_congr fun β hβ ↦ ?_
      rw [uIcc_of_le hX.1] at hα; rw [uIcc_of_le (sub_nonneg.mpr hα.2)] at hβ
      have htri : (α, β) ∈ charTri L := ⟨hα.1, hβ.1, by linarith [hβ.2, hX.2]⟩
      simp [g_H, show α + β ∈ Icc 0 L from ⟨by linarith [hα.1, hβ.1], htri.2.2⟩, H₀, htri, J₂]
    have h3_eq : (∫ s in (0 : ℝ)..X, T₃ s) =
        ∫ r, S_X.indicator (fun r ↦ (g_H r : ℂ) * J₃ r) r ∂ν₂ := by
      have hI_J₃' : Integrable
          (S_X.indicator fun r : ℝ × ℝ ↦ (g_H (r.2, r.1) : ℂ) * J₃ (r.2, r.1)) ν₂ := by
        refine ((Measure.measurePreserving_swap (μ := volume.restrict (Ioc 0 X))
          (ν := volume.restrict (Ioc 0 X))).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mp ?_
        refine hI_J₃.congr (Filter.Eventually.of_forall fun r ↦ ?_)
        by_cases hm : r.1 + r.2 ≤ X <;> simp [S_X, Prod.swap, hm, add_comm]
      have hswap3 := MeasureTheory.integral_integral_swap
        (f := fun α β ↦ S_X.indicator (fun r ↦ (g_H r : ℂ) * J₃ r) (α, β)) hI_J₃
      have hprod_swap : (∫ r, S_X.indicator (fun r ↦ (g_H r : ℂ) * J₃ r) r ∂ν₂) =
          ∫ r, S_X.indicator (fun r : ℝ × ℝ ↦ (g_H (r.2, r.1) : ℂ) * J₃ (r.2, r.1)) r ∂ν₂ := by
        rw [MeasureTheory.integral_prod _ hI_J₃, hswap3, MeasureTheory.integral_prod _ hI_J₃']
        refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦
          integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_))
        by_cases hm : β + α ≤ X <;> simp [S_X, hm, add_comm]
      rw [show (∫ s in (0 : ℝ)..X, T₃ s) = ∫ s in (0 : ℝ)..X,
          ∫ ξ in (0 : ℝ)..s, ((∫ β in (0 : ℝ)..(s - ξ), q (ξ + β) * goursatKernel q β ξ : ℝ) : ℂ)
            * (y₀ ∘ Neg.neg) (2 * ξ - s) from rfl, hint_T₃ X hX, hprod_swap]
      dsimp only [ν₂]; rw [integral_sum_le_eq_iterated hX.1 hI_J₃']
      refine intervalIntegral.integral_congr fun β hβ ↦
        intervalIntegral.integral_congr fun α hα ↦ ?_
      rw [uIcc_of_le hX.1] at hβ; rw [uIcc_of_le (sub_nonneg.mpr hβ.2)] at hα
      have htri : (α, β) ∈ charTri L := ⟨hα.1, hβ.1, by linarith [hα.2, hX.2]⟩
      have hneg := (intervalIntegral.integral_comp_neg y₀ (a := 2 * β - X) (b := β - α)).symm
      rw [show -(β - α) = α - β by ring, show -(2 * β - X) = X - 2 * β by ring] at hneg
      simp only [g_H,
        indicator_of_mem (show α + β ∈ Icc 0 L from ⟨by linarith [hα.1, hβ.1], htri.2.2⟩),
        H₀, indicator_of_mem htri, J₃]
      rw [add_comm α β]
      exact congrArg (((q (β + α) * goursatKernel q α β : ℝ) : ℂ) * ·) hneg.symm
    have hsum_fn : (fun r ↦ S_X.indicator (fun r ↦ (g_H r : ℂ) * J₂ r) r +
        S_X.indicator (fun r ↦ (g_H r : ℂ) * J₃ r) r) =
        S_X.indicator fun r ↦ (g_H r : ℂ) * (J₂ r + J₃ r) := by
      ext r; by_cases hm : r ∈ S_X <;> simp [hm, mul_add]
    have hI_sum : Integrable (S_X.indicator fun r ↦ (g_H r : ℂ) * (J₂ r + J₃ r)) ν₂ :=
      hsum_fn ▸ (hI_J₂.add hI_J₃)
    rw [h2_eq, h3_eq, ← integral_add hI_J₂ hI_J₃,
      show (∫ r, S_X.indicator (fun r ↦ (g_H r : ℂ) * J₂ r) r +
        S_X.indicator (fun r ↦ (g_H r : ℂ) * J₃ r) r ∂ν₂) =
        ∫ r, S_X.indicator (fun r ↦ (g_H r : ℂ) * (J₂ r + J₃ r)) r ∂ν₂ from
          congrArg (fun f ↦ ∫ r, f r ∂ν₂) hsum_fn]
    dsimp only [ν₂]
    rw [integral_sum_le_eq_iterated hX.1 hI_sum, integral_goursat_swap hq hX hCH_nn hH₀_sm
      (fun p hp ↦ abs_goursatKernel_le hL hq hp.1 hp.2.1 hp.2.2) hy₀]
    refine intervalIntegral.integral_congr fun α hα ↦
      intervalIntegral.integral_congr fun β hβ ↦ ?_
    rw [uIcc_of_le hX.1] at hα; rw [uIcc_of_le (sub_nonneg.mpr hα.2)] at hβ
    have htri : (α, β) ∈ charTri L := ⟨hα.1, hβ.1, by linarith [hβ.2, hX.2]⟩
    simp only [g_H,
      indicator_of_mem (show α + β ∈ Icc 0 L from ⟨by linarith [hα.1, hβ.1], htri.2.2⟩),
      H₀, indicator_of_mem htri, J₂, J₃, intervalIntegral.integral_add_adjacent_intervals
        (hy₀.intervalIntegrable _ _) (hy₀.intervalIntegrable _ _)]
  have hi_K1 : IntervalIntegrable
      (fun t ↦ (((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..((X + t) / 2), q ξ : ℝ) : ℂ) * y₀ t)
      volume (-X) X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith [hX.1] : -X ≤ X)]
    exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hq_prim.comp
      (((continuous_const.add continuous_id).div_const 2).continuousOn)
      fun t (ht : t ∈ Icc (-X) X) ↦
        ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2, hX.2]⟩))).mul hy₀.continuousOn
  have hi_K : IntervalIntegrable
      (fun t ↦ (povznerLevitanKernel q X t : ℂ) * y₀ t) volume (-X) X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith [hX.1] : -X ≤ X)]
    exact (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_goursatKernel hL hq).comp
      ((((continuous_const.add continuous_id).div_const 2).prodMk
        ((continuous_const.sub continuous_id).div_const 2)).continuousOn)
      fun t (ht : t ∈ Icc (-X) X) ↦
        ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2], by dsimp; linarith [hX.2]⟩).congr
      fun t _ ↦ povznerLevitanKernel_def q X t)).mul hy₀.continuousOn
  have hi_K2 : IntervalIntegrable
      (fun t ↦ ((∫ α in (0 : ℝ)..((X + t) / 2), ∫ β in (0 : ℝ)..((X - t) / 2),
        q (α + β) * goursatKernel q α β : ℝ) : ℂ) * y₀ t) volume (-X) X := by
    refine (hi_K.sub hi_K1).congr_ae ?_
    rw [uIoc_of_le (by linarith [hX.1] : -X ≤ X)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [povznerLevitanKernel_def,
      goursatKernel_eq hL hq (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [hX.2])]
    push_cast; ring
  rw [hsplit_all, h_B', h_DT₁, h_T₂T₃, add_assoc, ← intervalIntegral.integral_add hi_K1 hi_K2]
  have hK_sum : (∫ t in (-X)..X,
      (((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..((X + t) / 2), q ξ : ℝ) : ℂ) * y₀ t +
        ((∫ α in (0 : ℝ)..((X + t) / 2), ∫ β in (0 : ℝ)..((X - t) / 2),
          q (α + β) * goursatKernel q α β : ℝ) : ℂ) * y₀ t) =
      ∫ t in (-X)..X, (povznerLevitanKernel q X t : ℂ) * y₀ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith [hX.1] : -X ≤ X)] at ht
    rw [povznerLevitanKernel_def,
      goursatKernel_eq hL hq (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [hX.2])]
    push_cast; ring
  rw [hK_sum, cauchySol_eq_transmutation hL hq ρ a b hX]; dsimp [y₀]; ring

private lemma cauchySolDeriv_eq_transmutation {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ a b : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    cauchySolDeriv q ρ a b x = transDeriv q ρ a b x := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  obtain ⟨hc_tr, hint_tr⟩ := continuousOn_and_integral_transDeriv hL hq ρ a b
  have hd_cont : ContinuousOn (fun s ↦ cauchySolDeriv q ρ a b s - transDeriv q ρ a b s)
      (Icc 0 L) := (continuousOn_cauchySolDeriv hL hq ρ a b).sub hc_tr
  have hd_int : ∀ X ∈ Icc 0 L,
      ∫ s in (0 : ℝ)..X, (cauchySolDeriv q ρ a b s - transDeriv q ρ a b s) = 0 := fun X hX ↦ by
    have hsub := uIcc_subset_Icc h0L hX
    rw [intervalIntegral.integral_sub
      (((continuousOn_cauchySolDeriv hL hq ρ a b).mono hsub).intervalIntegrable)
      ((hc_tr.mono hsub).intervalIntegrable),
      hint_tr X hX, cauchySol_eq_add_integral_cauchySolDeriv hL hq ρ a b hX]
    ring
  exact sub_eq_zero.mp (eq_zero_of_continuousOn_of_integral_eq_zero hL hd_cont hd_int x hx)

/-- Povzner–Levitan transmutation integral representation for the spatial derivative
$\varphi'(\rho, x)$ on $[0, L]$. -/
theorem phiDeriv_eq_transmutation {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    phiDeriv q ρ x = -ρ * sin (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * cos (ρ * x) +
      ∫ t in (-x)..x, (povznerLevitanDerivKernel q x t : ℂ) * cos (ρ * t) := by
  rw [phiDeriv_def, cauchySolDeriv_eq_transmutation hL hq ρ 1 0 hx]
  simp [transDeriv, cauchyBase_def]

/-- Povzner–Levitan transmutation integral representation for the spatial derivative
$S'(\rho, x)$ on $[0, L]$. -/
theorem sinDeriv_eq_transmutation {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    sinDeriv q ρ x = cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) *
        ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) +
      ∫ t in (-x)..x,
        (povznerLevitanDerivKernel q x t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t)) := by
  rw [sinDeriv_def, cauchySolDeriv_eq_transmutation hL hq ρ 0 1 hx]
  simp [transDeriv, cauchyBase_def]

end SturmLiouville

end
