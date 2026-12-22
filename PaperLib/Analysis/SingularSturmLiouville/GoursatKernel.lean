module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Goursat Transmutation Kernel and `W^{1,2}` Trace Regularity

This module constructs the classical Poulsen–Marchenko Goursat transmutation kernel `K(x, t)`
on the characteristic triangle `{(x, t) : 0 ≤ x ≤ l, -x ≤ t ≤ x}` for any complex-valued
square-integrable potential `q ∈ L²(0, l)` (`0 ≤ l`).

Using the characteristic coordinates `u = (x + t) / 2`, `v = (x - t) / 2` on `[0, l] × [0, l]`,
we solve the Goursat Volterra integral equation
`H(u, v) = (1 / 2) ∫₀ᵘ q(s) ds + ∫₀ᵘ ∫₀ᵛ q₀(α + β) H(α, β) dβ dα` (with `q₀ = 1_{(0, l]} q`)
by Picard iteration, establish joint continuity of each iterate, uniform factorial decay,
joint continuity of the series sum `transmutationGoursat`, boundary evaluations, complex
conjugation symmetry, and real-valuedness for real potentials.

Passing back to `(x, t)` defines `transmutationKernel l q x t`. By Fubini's theorem on the
characteristic triangle, `transmutationKernel l q x t` equals the indefinite integral over
`[-x, t]` of an explicit kernel `transmutationDerivKernel l q x ∈ L²(-x, x)`. Rescaling
`t = x (2 u - 1)` and `t = x (1 - 2 u)` to `(0, 1)` produces genuine `TauCeti.W1p` Sobolev
real and imaginary parts of the transmutation kernel on every horizontal slice `0 ≤ x ≤ l`.

## Main declarations

* `SingularSturmLiouville.goursatPicard`: Picard iterates for the characteristic Goursat
  integral equation.
* `SingularSturmLiouville.continuousOn_goursatPicard`,
  `SingularSturmLiouville.norm_goursatPicard_le`: joint continuity on `[0, l] × [0, l]` and
  uniform factorial bounds for `goursatPicard`.
* `SingularSturmLiouville.transmutationGoursat`,
  `SingularSturmLiouville.continuousOn_transmutationGoursat`,
  `SingularSturmLiouville.transmutationGoursat_eq`,
  `SingularSturmLiouville.transmutationGoursat_eq_of_add_le`: Goursat kernel in characteristic
  coordinates, joint continuity, and Volterra integral equation.
* `SingularSturmLiouville.transmutationKernel`,
  `SingularSturmLiouville.continuousOn_transmutationKernel`,
  `SingularSturmLiouville.transmutationKernel_diag_right`,
  `SingularSturmLiouville.transmutationKernel_diag_left`,
  `SingularSturmLiouville.transmutationKernel_ofReal`: Poulsen–Marchenko transmutation kernel on
  the characteristic triangle, boundary traces, and reality for real potentials.
* `SingularSturmLiouville.transmutationDerivKernel`,
  `SingularSturmLiouville.memLp_transmutationDerivKernel`,
  `SingularSturmLiouville.transmutationKernel_eq_integral`: explicit `L²(-x, x)` derivative kernel
  and triangle-Fubini integral representation.
* `SingularSturmLiouville.transmutationKernel_scaled_w1p_re`,
  `SingularSturmLiouville.transmutationKernel_scaled_w1p_im`,
  `SingularSturmLiouville.transmutationKernel_scaled_sub_w1p_re`,
  `SingularSturmLiouville.transmutationKernel_scaled_sub_w1p_im`: `TauCeti.W1p` Sobolev
  representatives on `(0, 1)` for both direct and reflected horizontal slices.

## References

* Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, Nikolaos Pallikarakis, *Neumann series of
  Bessel functions in direct and inverse spherically symmetric transmission eigenvalue
  problems*, arXiv:2507.16554 (2025) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace SingularSturmLiouville

public section

/-! ### Measure, Translation, and Fubini Helpers -/

private lemma integrable_indicator_Ioc_of_memLp {l : ℝ} {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    Integrable (Set.indicator (Ioc 0 l) q) volume :=
  (integrable_indicator_iff measurableSet_Ioc).2 (hq.integrable one_le_two)

private lemma memLp_indicator_Ioc_of_memLp {l : ℝ} {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    MemLp (Set.indicator (Ioc 0 l) q) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2 hq

private lemma integral_norm_indicator_Ioc {l : ℝ} (hl : 0 ≤ l) (q : ℝ → ℂ) :
    ∫ s, ‖Set.indicator (Ioc 0 l) q s‖ = ∫ s in (0 : ℝ)..l, ‖q s‖ := by
  have hnorm : (fun s ↦ ‖Set.indicator (Ioc 0 l) q s‖) =
      Set.indicator (Ioc 0 l) (fun s ↦ ‖q s‖) :=
    funext fun s ↦ norm_indicator_eq_indicator_norm q s
  rw [hnorm, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hl]

private lemma map_volume_mul_add {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Measure.map (fun t : ℝ ↦ a * t + b) volume = ENNReal.ofReal |a⁻¹| • volume := by
  rw [show (fun t : ℝ ↦ a * t + b) = (· + b) ∘ (a * ·) from rfl,
    ← Measure.map_map (by fun_prop : Continuous (· + b)).measurable
      (by fun_prop : Continuous (a * ·)).measurable,
    Real.map_volume_mul_left ha,
    Measure.map_smul _ (by fun_prop : Continuous (· + b)).aemeasurable, map_add_right_eq_self]

private lemma quasiMeasurePreserving_mul_add {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    QuasiMeasurePreserving (fun t : ℝ ↦ a * t + b) volume volume :=
  ⟨(by fun_prop : Continuous (fun t : ℝ ↦ a * t + b)).aemeasurable, by
    rw [map_volume_mul_add ha b]
    exact Measure.smul_absolutelyContinuous⟩

private lemma memLp_comp_mul_add {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {p : ℝ≥0∞}
    (hf : MemLp f p volume) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    MemLp (fun t ↦ f (a * t + b)) p volume := by
  have hsmul : MemLp f p (Measure.map (fun t : ℝ ↦ a * t + b) volume) := by
    rw [map_volume_mul_add ha b]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hsmul.comp_of_map (by fun_prop : Continuous (fun t : ℝ ↦ a * t + b)).aemeasurable

private lemma intervalIntegral_norm_comp_add_right_le {q₀ : ℝ → ℂ} (hq₀ : Integrable q₀ volume)
    {a b : ℝ} (hab : a ≤ b) (β : ℝ) :
    ∫ α in a..b, ‖q₀ (α + β)‖ ≤ ∫ s, ‖q₀ s‖ := by
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ α in Ioc a b, ‖q₀ (α + β)‖
      ≤ ∫ α, ‖q₀ (α + β)‖ :=
        setIntegral_le_integral (hq₀.norm.comp_add_right β)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ = ∫ s, ‖q₀ s‖ := integral_add_right_eq_self (fun s ↦ ‖q₀ s‖) β

private lemma intervalIntegral_norm_comp_add_left_le {q₀ : ℝ → ℂ} (hq₀ : Integrable q₀ volume)
    {a b : ℝ} (hab : a ≤ b) (α : ℝ) :
    ∫ β in a..b, ‖q₀ (α + β)‖ ≤ ∫ s, ‖q₀ s‖ := by
  simpa only [add_comm α] using intervalIntegral_norm_comp_add_right_le hq₀ hab α

private lemma integrableOn_add_mul_of_continuousOn {l : ℝ} (hl : 0 ≤ l) {q₀ : ℝ → ℂ}
    (hq₀ : Integrable q₀ volume) {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc 0 l ×ˢ Icc 0 l)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2) * H p) (Ioc 0 l ×ˢ Ioc 0 l)
      (volume.prod volume) := by
  have hq_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2)) (volume.prod volume) :=
    hq₀.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_add (μ := volume) (ν := volume))
  have hq_meas_res : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2))
      ((volume.restrict (Ioc 0 l)).prod (volume.restrict (Ioc 0 l))) := by
    rw [Measure.prod_restrict]
    exact hq_meas.mono_measure Measure.restrict_le_self
  have hq_int : Integrable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2))
      ((volume.restrict (Ioc 0 l)).prod (volume.restrict (Ioc 0 l))) := by
    refine (integrable_prod_iff' hq_meas_res).2 ⟨Eventually.of_forall fun β ↦ ?_, ?_⟩
    · exact (hq₀.comp_add_right β).restrict
    · refine Integrable.of_bound ?_ (∫ s, ‖q₀ s‖) (Eventually.of_forall fun β ↦ ?_)
      · exact hq_meas_res.norm.prod_swap.integral_prod_right'
      · rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _),
          ← intervalIntegral.integral_of_le hl]
        exact intervalIntegral_norm_comp_add_right_le hq₀ hl β
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  have hH_meas : AEStronglyMeasurable H
      ((volume.restrict (Ioc 0 l)).prod (volume.restrict (Ioc 0 l))) := by
    rw [Measure.prod_restrict]
    exact (hH.mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
      (measurableSet_Ioc.prod measurableSet_Ioc)
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine (hq_int.norm.const_mul (max M₀ 0)).mono' (hq_meas_res.mul hH_meas) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  have hp_icc : p ∈ Icc 0 l ×ˢ Icc 0 l := ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
  rw [norm_mul, mul_comm (max M₀ 0)]
  exact mul_le_mul_of_nonneg_left ((hM₀ p hp_icc).trans (le_max_left M₀ 0)) (norm_nonneg _)

private lemma intervalIntegrable_add_left_mul {l : ℝ} {q₀ : ℝ → ℂ} (hq₀ : Integrable q₀ volume)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc 0 l ×ˢ Icc 0 l)) {α v : ℝ}
    (hα : α ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    IntervalIntegrable (fun β ↦ q₀ (α + β) * H (α, β)) volume 0 v :=
  (hq₀.comp_add_left α).intervalIntegrable.mul_continuousOn
    (hH.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht ↦ ⟨hα, Icc_subset_Icc_right hv.2 (uIcc_of_le hv.1 ▸ ht)⟩)

private lemma intervalIntegrable_add_right_mul {l : ℝ} {q₀ : ℝ → ℂ} (hq₀ : Integrable q₀ volume)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc 0 l ×ˢ Icc 0 l)) {u β : ℝ}
    (hu : u ∈ Icc 0 l) (hβ : β ∈ Icc 0 l) :
    IntervalIntegrable (fun α ↦ q₀ (α + β) * H (α, β)) volume 0 u :=
  (hq₀.comp_add_right β).intervalIntegrable.mul_continuousOn
    (hH.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ ht ↦ ⟨Icc_subset_Icc_right hu.2 (uIcc_of_le hu.1 ▸ ht), hβ⟩)

private lemma intervalIntegrable_outer_add_left {l : ℝ} {q₀ : ℝ → ℂ} {H : ℝ × ℝ → ℂ}
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2) * H p) (Ioc 0 l ×ˢ Ioc 0 l)
      (volume.prod volume)) {u v : ℝ} (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    IntervalIntegrable (fun α ↦ ∫ β in (0 : ℝ)..v, q₀ (α + β) * H (α, β)) volume 0 u := by
  have hres : Integrable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2) * H p)
      ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 v))) := by
    rw [Measure.prod_restrict]
    exact hint.mono_set (Set.prod_mono (Ioc_subset_Ioc_right hu.2) (Ioc_subset_Ioc_right hv.2))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1, IntegrableOn]
  simpa only [intervalIntegral.integral_of_le hv.1] using hres.integral_prod_left

private lemma intervalIntegrable_outer_add_right {l : ℝ} {q₀ : ℝ → ℂ} {H : ℝ × ℝ → ℂ}
    (hint : IntegrableOn (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2) * H p) (Ioc 0 l ×ˢ Ioc 0 l)
      (volume.prod volume)) {u v : ℝ} (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    IntervalIntegrable (fun β ↦ ∫ α in (0 : ℝ)..u, q₀ (α + β) * H (α, β)) volume 0 v := by
  have hres : Integrable (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2) * H p)
      ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 v))) := by
    rw [Measure.prod_restrict]
    exact hint.mono_set (Set.prod_mono (Ioc_subset_Ioc_right hu.2) (Ioc_subset_Ioc_right hv.2))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hv.1, IntegrableOn]
  simpa only [intervalIntegral.integral_of_le hu.1] using hres.integral_prod_right

private lemma norm_integral_add_left_mul_le {l : ℝ} {q₀ : ℝ → ℂ} (hq₀ : Integrable q₀ volume)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc 0 l ×ˢ Icc 0 l)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p ∈ Icc 0 l ×ˢ Icc 0 l, ‖H p‖ ≤ M) {α v : ℝ}
    (hα : α ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    ‖∫ β in (0 : ℝ)..v, q₀ (α + β) * H (α, β)‖ ≤ M * ∫ s, ‖q₀ s‖ := by
  calc ‖∫ β in (0 : ℝ)..v, q₀ (α + β) * H (α, β)‖
      ≤ ∫ β in (0 : ℝ)..v, ‖q₀ (α + β) * H (α, β)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hv.1
    _ ≤ ∫ β in (0 : ℝ)..v, M * ‖q₀ (α + β)‖ := by
        refine intervalIntegral.integral_mono_on hv.1
          (intervalIntegrable_add_left_mul hq₀ hH hα hv).norm
          ((hq₀.norm.comp_add_left α).intervalIntegrable.const_mul M) fun β hβ ↦ ?_
        rw [norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left
          (hbound (α, β) ⟨hα, ⟨hβ.1, hβ.2.trans hv.2⟩⟩) (norm_nonneg _)
    _ = M * ∫ β in (0 : ℝ)..v, ‖q₀ (α + β)‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ M * ∫ s, ‖q₀ s‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral_norm_comp_add_left_le hq₀ hv.1 α) hM

private lemma norm_integral_add_right_mul_le {l : ℝ} {q₀ : ℝ → ℂ} (hq₀ : Integrable q₀ volume)
    {H : ℝ × ℝ → ℂ} (hH : ContinuousOn H (Icc 0 l ×ˢ Icc 0 l)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ p ∈ Icc 0 l ×ˢ Icc 0 l, ‖H p‖ ≤ M) {u β : ℝ}
    (hu : u ∈ Icc 0 l) (hβ : β ∈ Icc 0 l) :
    ‖∫ α in (0 : ℝ)..u, q₀ (α + β) * H (α, β)‖ ≤ M * ∫ s, ‖q₀ s‖ := by
  calc ‖∫ α in (0 : ℝ)..u, q₀ (α + β) * H (α, β)‖
      ≤ ∫ α in (0 : ℝ)..u, ‖q₀ (α + β) * H (α, β)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.1
    _ ≤ ∫ α in (0 : ℝ)..u, M * ‖q₀ (α + β)‖ := by
        refine intervalIntegral.integral_mono_on hu.1
          (intervalIntegrable_add_right_mul hq₀ hH hu hβ).norm
          ((hq₀.norm.comp_add_right β).intervalIntegrable.const_mul M) fun α hα ↦ ?_
        rw [norm_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left
          (hbound (α, β) ⟨⟨hα.1, hα.2.trans hu.2⟩, hβ⟩) (norm_nonneg _)
    _ = M * ∫ α in (0 : ℝ)..u, ‖q₀ (α + β)‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ M * ∫ s, ‖q₀ s‖ :=
        mul_le_mul_of_nonneg_left (intervalIntegral_norm_comp_add_right_le hq₀ hu.1 β) hM

/-! ### Goursat Picard Iteration on `[0, l] × [0, l]` -/

/-- The `n`-th Goursat Picard iterate for a potential `q₀ : ℝ → ℂ`, defined recursively in
characteristic coordinates `(u, v) ∈ ℝ × ℝ`. -/
noncomputable def goursatPicard (q₀ : ℝ → ℂ) : ℕ → ℝ × ℝ → ℂ
  | 0, (u, _) => (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u, q₀ s
  | n + 1, (u, v) =>
    ∫ α in (0 : ℝ)..u, ∫ β in (0 : ℝ)..v, q₀ (α + β) * goursatPicard q₀ n (α, β)

/-- Zeroth Goursat Picard iterate formula. -/
theorem goursatPicard_zero (q₀ : ℝ → ℂ) (u v : ℝ) :
    goursatPicard q₀ 0 (u, v) = (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u, q₀ s := by
  rfl

/-- Inductive Goursat Picard iterate formula. -/
theorem goursatPicard_succ (q₀ : ℝ → ℂ) (n : ℕ) (u v : ℝ) :
    goursatPicard q₀ (n + 1) (u, v) =
      ∫ α in (0 : ℝ)..u, ∫ β in (0 : ℝ)..v, q₀ (α + β) * goursatPicard q₀ n (α, β) := by
  rfl

@[simp, grind =]
theorem goursatPicard_zero_left (q₀ : ℝ → ℂ) (n : ℕ) (v : ℝ) :
    goursatPicard q₀ n (0, v) = 0 := by
  cases n <;> simp [goursatPicard]

@[simp, grind =]
theorem goursatPicard_succ_zero_right (q₀ : ℝ → ℂ) (n : ℕ) (u : ℝ) :
    goursatPicard q₀ (n + 1) (u, 0) = 0 := by
  simp [goursatPicard]

/-- Complex conjugation commutes with every Goursat Picard iterate. -/
theorem goursatPicard_conj (q₀ : ℝ → ℂ) (n : ℕ) (p : ℝ × ℝ) :
    starRingEnd ℂ (goursatPicard q₀ n p) =
      goursatPicard (fun s ↦ starRingEnd ℂ (q₀ s)) n p := by
  rcases p with ⟨u, v⟩
  induction n generalizing u v with
  | zero =>
    rw [goursatPicard_zero, goursatPicard_zero, map_mul, map_div₀, map_one, map_ofNat,
      intervalIntegral.intervalIntegral_conj]
  | succ n ih =>
    rw [goursatPicard_succ, goursatPicard_succ, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    rw [map_mul, ih α β]

private lemma goursatPicard_congr_ae {q₁ q₂ : ℝ → ℂ} (hq : q₁ =ᵐ[volume] q₂) (n : ℕ) (p : ℝ × ℝ) :
    goursatPicard q₁ n p = goursatPicard q₂ n p := by
  rcases p with ⟨u, v⟩
  induction n generalizing u v with
  | zero =>
    rw [goursatPicard_zero, goursatPicard_zero]
    congr 1
    exact intervalIntegral.integral_congr_ae (hq.mono fun _ ht _ ↦ ht)
  | succ n ih =>
    rw [goursatPicard_succ, goursatPicard_succ]
    refine intervalIntegral.integral_congr fun α _ ↦ intervalIntegral.integral_congr_ae ?_
    have hadd : (fun β ↦ q₁ (α + β)) =ᵐ[volume] fun β ↦ q₂ (α + β) :=
      (measurePreserving_add_left volume α).quasiMeasurePreserving.ae_eq_comp hq
    filter_upwards [hadd] with β hβ _
    rw [hβ, ih α β]

private lemma continuousOn_goursatPicard_and_bound {l : ℝ} (hl : 0 ≤ l) {q₀ : ℝ → ℂ}
    (hq₀ : Integrable q₀ volume) (n : ℕ) :
    ContinuousOn (goursatPicard q₀ n) (Icc 0 l ×ˢ Icc 0 l) ∧
      ∀ u ∈ Icc 0 l, ∀ v ∈ Icc 0 l,
        ‖goursatPicard q₀ n (u, v)‖ ≤
          ((∫ s, ‖q₀ s‖) / 2) * ((∫ s, ‖q₀ s‖) * v) ^ n / (Nat.factorial n : ℝ) := by
  set Q₁ : ℝ := ∫ s, ‖q₀ s‖
  have hQ₁_nonneg : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · have hc : ContinuousOn (fun u : ℝ ↦ (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u, q₀ s) (Icc 0 l) :=
        continuousOn_const.mul
          (uIcc_of_le hl ▸ intervalIntegral.continuousOn_primitive_interval'
            hq₀.intervalIntegrable left_mem_uIcc)
      exact hc.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
    · intro u hu v _
      simp only [goursatPicard_zero, norm_mul, norm_div, norm_one, Complex.norm_ofNat, pow_zero,
        mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := q₀) hu.1
      have hq_le := intervalIntegral_norm_comp_add_right_le hq₀ hu.1 0
      simp only [add_zero] at hq_le
      linarith [hle.trans hq_le]
  | succ n ih =>
    rcases ih with ⟨hH_cont, hH_bound⟩
    have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ q₀ (p.1 + p.2) * goursatPicard q₀ n p)
        (Ioc 0 l ×ˢ Ioc 0 l) (volume.prod volume) :=
      integrableOn_add_mul_of_continuousOn hl hq₀ hH_cont
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH_cont
    let M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
    have hM_bound : ∀ p ∈ Icc 0 l ×ˢ Icc 0 l, ‖goursatPicard q₀ n p‖ ≤ M :=
      fun p hp ↦ (hM₀ p hp).trans (le_max_left M₀ 0)
    have hswap : ∀ u ∈ Icc 0 l, ∀ v ∈ Icc 0 l,
        goursatPicard q₀ (n + 1) (u, v) =
          ∫ β in (0 : ℝ)..v, ∫ α in (0 : ℝ)..u, q₀ (α + β) * goursatPicard q₀ n (α, β) := by
      intro u hu v hv
      rw [goursatPicard_succ]
      apply intervalIntegral_intervalIntegral_swap
      rw [uIoc_of_le hu.1, uIoc_of_le hv.1]
      exact hint_prod.mono_set
        (Set.prod_mono (Ioc_subset_Ioc_right hu.2) (Ioc_subset_Ioc_right hv.2))
    refine ⟨?_, ?_⟩
    · rw [Metric.continuousOn_iff]
      rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ε hε
      let C : ℝ := M * Q₁ + 1
      have hC_pos : 0 < C := by positivity
      refine ⟨ε / (2 * C), by positivity, ?_⟩
      rintro ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ hdist
      have hdu : |u₂ - u₁| < ε / (2 * C) := by
        simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hdist
      have hdv : |v₂ - v₁| < ε / (2 * C) := by
        simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hdist
      have hF_α := intervalIntegrable_outer_add_left hint_prod (⟨hl, le_rfl⟩ : l ∈ Icc 0 l) hv₂
      have hF_β := intervalIntegrable_outer_add_right hint_prod hu₁ (⟨hl, le_rfl⟩ : l ∈ Icc 0 l)
      have hdiff_u :
          ‖goursatPicard q₀ (n + 1) (u₂, v₂) - goursatPicard q₀ (n + 1) (u₁, v₂)‖ ≤
            (M * Q₁) * |u₂ - u₁| := by
        rw [goursatPicard_succ, goursatPicard_succ,
          intervalIntegral.integral_interval_sub_left
            (hF_α.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hu₂)))
            (hF_α.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hu₁)))]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Q₁)
          (f := fun α ↦ ∫ β in (0 : ℝ)..v₂, q₀ (α + β) * goursatPicard q₀ n (α, β))
          (a := u₁) (b := u₂) fun α hα ↦
            norm_integral_add_left_mul_le hq₀ hH_cont hM_nonneg hM_bound
              (uIcc_subset_Icc hu₁ hu₂ (uIoc_subset_uIcc hα)) hv₂
        simpa only [Real.norm_eq_abs, abs_sub_comm u₁ u₂] using hle
      have hdiff_v :
          ‖goursatPicard q₀ (n + 1) (u₁, v₂) - goursatPicard q₀ (n + 1) (u₁, v₁)‖ ≤
            (M * Q₁) * |v₂ - v₁| := by
        rw [hswap u₁ hu₁ v₂ hv₂, hswap u₁ hu₁ v₁ hv₁,
          intervalIntegral.integral_interval_sub_left
            (hF_β.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hv₂)))
            (hF_β.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hl ▸ hv₁)))]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M * Q₁)
          (f := fun β ↦ ∫ α in (0 : ℝ)..u₁, q₀ (α + β) * goursatPicard q₀ n (α, β))
          (a := v₁) (b := v₂) fun β hβ ↦
            norm_integral_add_right_mul_le hq₀ hH_cont hM_nonneg hM_bound
              hu₁ (uIcc_subset_Icc hv₁ hv₂ (uIoc_subset_uIcc hβ))
        simpa only [Real.norm_eq_abs, abs_sub_comm v₁ v₂] using hle
      calc dist (goursatPicard q₀ (n + 1) (u₂, v₂)) (goursatPicard q₀ (n + 1) (u₁, v₁))
          = ‖goursatPicard q₀ (n + 1) (u₂, v₂) - goursatPicard q₀ (n + 1) (u₁, v₁)‖ :=
            dist_eq_norm _ _
        _ ≤ ‖goursatPicard q₀ (n + 1) (u₂, v₂) - goursatPicard q₀ (n + 1) (u₁, v₂)‖ +
              ‖goursatPicard q₀ (n + 1) (u₁, v₂) - goursatPicard q₀ (n + 1) (u₁, v₁)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (M * Q₁) * |u₂ - u₁| + (M * Q₁) * |v₂ - v₁| := add_le_add hdiff_u hdiff_v
        _ ≤ C * |u₂ - u₁| + C * |v₂ - v₁| := by gcongr <;> linarith
        _ < C * (ε / (2 * C)) + C * (ε / (2 * C)) := by gcongr
        _ = ε := by field_simp; ring
    · intro u hu v hv
      rw [hswap u hu v hv]
      have hβ_int : IntervalIntegrable
          (fun β ↦ ‖∫ α in (0 : ℝ)..u, q₀ (α + β) * goursatPicard q₀ n (α, β)‖)
          volume 0 v :=
        (intervalIntegrable_outer_add_right hint_prod hu hv).norm
      have hrhs_int : IntervalIntegrable
          (fun β : ℝ ↦ ((Q₁ / 2) * Q₁ ^ (n + 1) / (Nat.factorial n : ℝ)) * β ^ n)
          volume 0 v :=
        ((continuous_pow n).const_mul _).intervalIntegrable 0 v
      calc ‖∫ β in (0 : ℝ)..v, ∫ α in (0 : ℝ)..u, q₀ (α + β) * goursatPicard q₀ n (α, β)‖
          ≤ ∫ β in (0 : ℝ)..v, ‖∫ α in (0 : ℝ)..u, q₀ (α + β) * goursatPicard q₀ n (α, β)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hv.1
        _ ≤ ∫ β in (0 : ℝ)..v, ((Q₁ / 2) * Q₁ ^ (n + 1) / (Nat.factorial n : ℝ)) * β ^ n := by
            refine intervalIntegral.integral_mono_on hv.1 hβ_int hrhs_int fun β hβ ↦ ?_
            have hβ_icc : β ∈ Icc 0 l := ⟨hβ.1, hβ.2.trans hv.2⟩
            have hc_nn : 0 ≤ (Q₁ / 2) * (Q₁ * β) ^ n / (Nat.factorial n : ℝ) := by
              have hβ_nn : 0 ≤ β := hβ.1
              positivity
            calc ‖∫ α in (0 : ℝ)..u, q₀ (α + β) * goursatPicard q₀ n (α, β)‖
                ≤ ∫ α in (0 : ℝ)..u, ‖q₀ (α + β) * goursatPicard q₀ n (α, β)‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hu.1
              _ ≤ ∫ α in (0 : ℝ)..u,
                    ((Q₁ / 2) * (Q₁ * β) ^ n / (Nat.factorial n : ℝ)) * ‖q₀ (α + β)‖ := by
                  refine intervalIntegral.integral_mono_on hu.1
                    (intervalIntegrable_add_right_mul hq₀ hH_cont hu hβ_icc).norm
                    ((hq₀.norm.comp_add_right β).intervalIntegrable.const_mul _) fun α hα ↦ ?_
                  rw [norm_mul, mul_comm (((Q₁ / 2) * (Q₁ * β) ^ n / _))]
                  exact mul_le_mul_of_nonneg_left
                    (hH_bound α ⟨hα.1, hα.2.trans hu.2⟩ β hβ_icc) (norm_nonneg _)
              _ = ((Q₁ / 2) * (Q₁ * β) ^ n / (Nat.factorial n : ℝ)) *
                    ∫ α in (0 : ℝ)..u, ‖q₀ (α + β)‖ := intervalIntegral.integral_const_mul _ _
              _ ≤ ((Q₁ / 2) * (Q₁ * β) ^ n / (Nat.factorial n : ℝ)) * Q₁ :=
                  mul_le_mul_of_nonneg_left
                    (intervalIntegral_norm_comp_add_right_le hq₀ hu.1 β) hc_nn
              _ = ((Q₁ / 2) * Q₁ ^ (n + 1) / (Nat.factorial n : ℝ)) * β ^ n := by
                  rw [mul_pow, pow_succ]; ring
        _ = ((Q₁ / 2) * Q₁ ^ (n + 1) / (Nat.factorial n : ℝ)) *
              (v ^ (n + 1) / (n + 1 : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
              sub_zero]
        _ = (Q₁ / 2) * (Q₁ * v) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
            have hfac : (Nat.factorial n : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            rw [Nat.factorial_succ, mul_pow, Nat.cast_mul]
            push_cast
            field_simp

/-- Every Goursat Picard iterate is jointly continuous on `[0, l] × [0, l]`. -/
theorem continuousOn_goursatPicard {l : ℝ} (hl : 0 ≤ l) {q₀ : ℝ → ℂ}
    (hq₀ : Integrable q₀ volume) (n : ℕ) :
    ContinuousOn (goursatPicard q₀ n) (Icc 0 l ×ˢ Icc 0 l) :=
  (continuousOn_goursatPicard_and_bound hl hq₀ n).1

/-- Uniform factorial decay of the Goursat Picard iterates on `[0, l] × [0, l]`. -/
theorem norm_goursatPicard_le {l : ℝ} (hl : 0 ≤ l) {q₀ : ℝ → ℂ}
    (hq₀ : Integrable q₀ volume) (n : ℕ) {u v : ℝ} (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    ‖goursatPicard q₀ n (u, v)‖ ≤
      ((∫ s, ‖q₀ s‖) / 2) * ((∫ s, ‖q₀ s‖) * v) ^ n / (Nat.factorial n : ℝ) :=
  (continuousOn_goursatPicard_and_bound hl hq₀ n).2 u hu v hv

/-! ### Goursat Kernel in Characteristic Coordinates -/

/-- The Goursat transmutation kernel `H(u, v)` in characteristic coordinates `(u, v) ∈ [0, l]²`,
defined as the sum of the Goursat Picard series for `1_{(0, l]} q`. -/
noncomputable def transmutationGoursat (l : ℝ) (q : ℝ → ℂ) (u v : ℝ) : ℂ :=
  ∑' n : ℕ, goursatPicard (Set.indicator (Ioc 0 l) q) n (u, v)

/-- Function-level defining identity of `transmutationGoursat`. -/
theorem transmutationGoursat_def (l : ℝ) (q : ℝ → ℂ) :
    transmutationGoursat l q =
      fun u v ↦ ∑' n : ℕ, goursatPicard (Set.indicator (Ioc 0 l) q) n (u, v) := by
  rfl

/-- Pointwise defining identity of `transmutationGoursat`. -/
theorem transmutationGoursat_apply (l : ℝ) (q : ℝ → ℂ) (u v : ℝ) :
    transmutationGoursat l q u v =
      ∑' n : ℕ, goursatPicard (Set.indicator (Ioc 0 l) q) n (u, v) := by
  rfl

/-- Summability of the Goursat Picard series on `[0, l] × [0, l]`. -/
theorem summable_goursatPicard {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {u v : ℝ}
    (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    Summable (fun n : ℕ ↦ goursatPicard (Set.indicator (Ioc 0 l) q) n (u, v)) := by
  have hq₀ := integrable_indicator_Ioc_of_memLp hq
  set Q₁ : ℝ := ∫ s, ‖Set.indicator (Ioc 0 l) q s‖
  have hmaj : Summable (fun n : ℕ ↦ (Q₁ / 2) * (Q₁ * v) ^ n / (Nat.factorial n : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (Q₁ * v)).mul_left (Q₁ / 2)
  exact Summable.of_norm_bounded hmaj fun n ↦ norm_goursatPicard_le hl hq₀ n hu hv

/-- Exponential bound for `transmutationGoursat` on `[0, l] × [0, l]`. -/
theorem norm_transmutationGoursat_le {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {u v : ℝ}
    (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    ‖transmutationGoursat l q u v‖ ≤
      ((∫ s in (0 : ℝ)..l, ‖q s‖) / 2) * Real.exp ((∫ s in (0 : ℝ)..l, ‖q s‖) * v) := by
  have hq₀ := integrable_indicator_Ioc_of_memLp hq
  set Q₁ : ℝ := ∫ s, ‖Set.indicator (Ioc 0 l) q s‖
  have hQ₁_eq : Q₁ = ∫ s in (0 : ℝ)..l, ‖q s‖ := integral_norm_indicator_Ioc hl q
  have hmaj : Summable (fun n : ℕ ↦ (Q₁ / 2) * (Q₁ * v) ^ n / (Nat.factorial n : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (Q₁ * v)).mul_left (Q₁ / 2)
  rw [transmutationGoursat_apply, ← hQ₁_eq]
  refine (norm_tsum_le_tsum_norm (summable_goursatPicard hl hq hu hv).norm).trans ?_
  calc ∑' n : ℕ, ‖goursatPicard (Set.indicator (Ioc 0 l) q) n (u, v)‖
      ≤ ∑' n : ℕ, (Q₁ / 2) * (Q₁ * v) ^ n / (Nat.factorial n : ℝ) :=
        (summable_goursatPicard hl hq hu hv).norm.tsum_le_tsum
          (fun n ↦ norm_goursatPicard_le hl hq₀ n hu hv) hmaj
    _ = (Q₁ / 2) * ∑' n : ℕ, (Q₁ * v) ^ n / (Nat.factorial n : ℝ) := by
        simp_rw [mul_div_assoc]
        exact tsum_mul_left
    _ = (Q₁ / 2) * Real.exp (Q₁ * v) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Joint continuity of `transmutationGoursat` on `[0, l] × [0, l]`. -/
theorem continuousOn_transmutationGoursat {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ transmutationGoursat l q p.1 p.2) (Icc 0 l ×ˢ Icc 0 l) := by
  have hq₀ := integrable_indicator_Ioc_of_memLp hq
  set Q₁ : ℝ := ∫ s, ‖Set.indicator (Ioc 0 l) q s‖
  have hQ₁_nonneg : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hmaj : Summable (fun n : ℕ ↦ (Q₁ / 2) * (Q₁ * l) ^ n / (Nat.factorial n : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (Q₁ * l)).mul_left (Q₁ / 2)
  refine continuousOn_tsum (fun n ↦ continuousOn_goursatPicard hl hq₀ n) hmaj fun n p hp ↦ ?_
  refine (norm_goursatPicard_le hl hq₀ n hp.1 hp.2).trans ?_
  have hle : Q₁ * p.2 ≤ Q₁ * l := mul_le_mul_of_nonneg_left hp.2.2 hQ₁_nonneg
  have hnn : 0 ≤ Q₁ * p.2 := mul_nonneg hQ₁_nonneg hp.2.1
  gcongr

@[simp, grind =]
theorem transmutationGoursat_zero_left (l : ℝ) (q : ℝ → ℂ) (v : ℝ) :
    transmutationGoursat l q 0 v = 0 := by
  simp [transmutationGoursat_apply]

@[simp, grind =]
theorem transmutationGoursat_zero_right (l : ℝ) (q : ℝ → ℂ) (u : ℝ) :
    transmutationGoursat l q u 0 =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u, Set.indicator (Ioc 0 l) q s := by
  rw [transmutationGoursat_apply]
  have hsum : HasSum (fun n : ℕ ↦ goursatPicard (Set.indicator (Ioc 0 l) q) n (u, 0))
      (goursatPicard (Set.indicator (Ioc 0 l) q) 0 (u, 0)) := by
    refine hasSum_single 0 fun n hn ↦ ?_
    cases n with
    | zero => exact (hn rfl).elim
    | succ k => exact goursatPicard_succ_zero_right _ k u
  exact hsum.tsum_eq

/-- Boundary value on `v = 0` for `u ∈ [0, l]`. -/
theorem transmutationGoursat_zero_right_of_mem {l : ℝ} {q : ℝ → ℂ} {u : ℝ} (hu : u ∈ Icc 0 l) :
    transmutationGoursat l q u 0 = (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u, q s := by
  rw [transmutationGoursat_zero_right]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s
  intro hs
  rw [uIoc_of_le hu.1] at hs
  have hmem : s ∈ Ioc 0 l := ⟨hs.1, hs.2.trans hu.2⟩
  exact Set.indicator_of_mem hmem q

/-- Characteristic Volterra integral equation satisfied by `transmutationGoursat` on
`[0, l] × [0, l]`. -/
theorem transmutationGoursat_eq {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {u v : ℝ}
    (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :
    transmutationGoursat l q u v =
      (1 / 2 : ℂ) * (∫ s in (0 : ℝ)..u, q s) +
        ∫ α in (0 : ℝ)..u, ∫ β in (0 : ℝ)..v,
          Set.indicator (Ioc 0 l) q (α + β) * transmutationGoursat l q α β := by
  have hq₀ := integrable_indicator_Ioc_of_memLp hq
  set q₀ : ℝ → ℂ := Set.indicator (Ioc 0 l) q
  set Q₁ : ℝ := ∫ s, ‖q₀ s‖
  have hQ₁_nonneg : 0 ≤ Q₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hsum_uv := summable_goursatPicard hl hq hu hv
  have hsplit : transmutationGoursat l q u v =
      goursatPicard q₀ 0 (u, v) + ∑' n : ℕ, goursatPicard q₀ (n + 1) (u, v) := by
    rw [transmutationGoursat_apply]
    exact hsum_uv.tsum_eq_zero_add
  have h0_eq : goursatPicard q₀ 0 (u, v) = (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u, q s := by
    rw [← transmutationGoursat_zero_right_of_mem hu, transmutationGoursat_zero_right,
      goursatPicard_zero]
  have hmaj : Summable (fun n : ℕ ↦ (Q₁ / 2) * (Q₁ * l) ^ n / (Nat.factorial n : ℝ)) := by
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (Q₁ * l)).mul_left (Q₁ / 2)
  have hunif := tendstoUniformlyOn_tsum_nat (s := Icc 0 l ×ˢ Icc 0 l)
    (f := fun n (p : ℝ × ℝ) ↦ goursatPicard q₀ n p) hmaj fun n p hp ↦ by
      refine (norm_goursatPicard_le hl hq₀ n hp.1 hp.2).trans ?_
      have hle : Q₁ * p.2 ≤ Q₁ * l := mul_le_mul_of_nonneg_left hp.2.2 hQ₁_nonneg
      have hnn : 0 ≤ Q₁ * p.2 := mul_nonneg hQ₁_nonneg hp.2.1
      gcongr
  let S : ℕ → ℝ × ℝ → ℂ := fun N p ↦ ∑ n ∈ Finset.range N, goursatPicard q₀ n p
  have hS_cont : ∀ N, ContinuousOn (S N) (Icc 0 l ×ˢ Icc 0 l) := fun N ↦
    continuousOn_finsetSum _ fun n _ ↦ continuousOn_goursatPicard hl hq₀ n
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ ↦ transmutationGoursat l q p.1 p.2)
      (Icc 0 l ×ˢ Icc 0 l) :=
    continuousOn_transmutationGoursat hl hq
  have hsum_partial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, goursatPicard q₀ (n + 1) (u, v) =
        ∫ α in (0 : ℝ)..u, ∫ β in (0 : ℝ)..v, q₀ (α + β) * S N (α, β) := by
    intro N
    induction N with
    | zero => simp [S]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, goursatPicard_succ]
      have houter_SN := intervalIntegrable_outer_add_left
        (integrableOn_add_mul_of_continuousOn hl hq₀ (hS_cont N)) hu hv
      have houter_n := intervalIntegrable_outer_add_left
        (integrableOn_add_mul_of_continuousOn hl hq₀ (continuousOn_goursatPicard hl hq₀ N)) hu hv
      rw [← intervalIntegral.integral_add houter_SN houter_n]
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      have hα_icc : α ∈ Icc 0 l := Icc_subset_Icc_right hu.2 (uIcc_of_le hu.1 ▸ hα)
      have hβ_SN := intervalIntegrable_add_left_mul hq₀ (hS_cont N) hα_icc hv
      have hβ_n := intervalIntegrable_add_left_mul hq₀ (continuousOn_goursatPicard hl hq₀ N)
        hα_icc hv
      rw [← intervalIntegral.integral_add hβ_SN hβ_n]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      simp [S, Finset.sum_range_succ, mul_add]
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, goursatPicard q₀ (n + 1) (u, v))
      atTop (𝓝 (∑' n : ℕ, goursatPicard q₀ (n + 1) (u, v))) :=
    ((summable_nat_add_iff 1).2 hsum_uv).hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ ∫ α in (0 : ℝ)..u, ∫ β in (0 : ℝ)..v, q₀ (α + β) * S N (α, β))
      atTop (𝓝 (∫ α in (0 : ℝ)..u, ∫ β in (0 : ℝ)..v,
        q₀ (α + β) * transmutationGoursat l q α β)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := u * Q₁ + 1
    have hC_pos : 0 < C := by nlinarith [hu.1, hQ₁_nonneg]
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif (ε / C) (div_pos hε hC_pos))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hδ : ∀ α ∈ Icc 0 l, ∀ β ∈ Icc 0 l,
        ‖S N (α, β) - transmutationGoursat l q α β‖ ≤ ε / C := fun α hα β hβ ↦ by
      have hd := hN₀ N hN (α, β) ⟨hα, hβ⟩
      rw [dist_comm, dist_eq_norm] at hd
      exact hd.le
    have houter_SN := intervalIntegrable_outer_add_left
      (integrableOn_add_mul_of_continuousOn hl hq₀ (hS_cont N)) hu hv
    have houter_H := intervalIntegrable_outer_add_left
      (integrableOn_add_mul_of_continuousOn hl hq₀ hH_cont) hu hv
    rw [dist_eq_norm, ← intervalIntegral.integral_sub houter_SN houter_H]
    have hbound :
        ‖∫ α in (0 : ℝ)..u,
          ((∫ β in (0 : ℝ)..v, q₀ (α + β) * S N (α, β)) -
            (∫ β in (0 : ℝ)..v, q₀ (α + β) * transmutationGoursat l q α β))‖ ≤
          u * (Q₁ * (ε / C)) := by
      calc ‖∫ α in (0 : ℝ)..u, _‖
          ≤ ∫ α in (0 : ℝ)..u,
              ‖(∫ β in (0 : ℝ)..v, q₀ (α + β) * S N (α, β)) -
                (∫ β in (0 : ℝ)..v, q₀ (α + β) * transmutationGoursat l q α β)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hu.1
        _ ≤ ∫ α in (0 : ℝ)..u, Q₁ * (ε / C) := by
            refine intervalIntegral.integral_mono_on hu.1 (houter_SN.sub houter_H).norm
              intervalIntegrable_const fun α hα ↦ ?_
            have hα_icc : α ∈ Icc 0 l := ⟨hα.1, hα.2.trans hu.2⟩
            have hβ_SN := intervalIntegrable_add_left_mul hq₀ (hS_cont N) hα_icc hv
            have hβ_H := intervalIntegrable_add_left_mul hq₀ hH_cont hα_icc hv
            rw [← intervalIntegral.integral_sub hβ_SN hβ_H]
            calc ‖∫ β in (0 : ℝ)..v, (q₀ (α + β) * S N (α, β) -
                    q₀ (α + β) * transmutationGoursat l q α β)‖
                ≤ ∫ β in (0 : ℝ)..v, ‖q₀ (α + β) * S N (α, β) -
                    q₀ (α + β) * transmutationGoursat l q α β‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hv.1
              _ ≤ ∫ β in (0 : ℝ)..v, (ε / C) * ‖q₀ (α + β)‖ := by
                  refine intervalIntegral.integral_mono_on hv.1 (hβ_SN.sub hβ_H).norm
                    ((hq₀.norm.comp_add_left α).intervalIntegrable.const_mul _) fun β hβ ↦ ?_
                  rw [← mul_sub, norm_mul, mul_comm (ε / C)]
                  exact mul_le_mul_of_nonneg_left
                    (hδ α hα_icc β ⟨hβ.1, hβ.2.trans hv.2⟩) (norm_nonneg _)
              _ = (ε / C) * ∫ β in (0 : ℝ)..v, ‖q₀ (α + β)‖ :=
                  intervalIntegral.integral_const_mul _ _
              _ ≤ (ε / C) * Q₁ :=
                  mul_le_mul_of_nonneg_left
                    (intervalIntegral_norm_comp_add_left_le hq₀ hv.1 α) (by positivity)
              _ = Q₁ * (ε / C) := mul_comm _ _
        _ = u * (Q₁ * (ε / C)) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc ‖∫ α in (0 : ℝ)..u, _‖ ≤ u * (Q₁ * (ε / C)) := hbound
      _ = (u * Q₁) * (ε / C) := by ring
      _ < C * (ε / C) := by
          gcongr
          linarith
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have heq_sum := tendsto_nhds_unique (htend_lhs.congr hsum_partial) htend_rhs
  rw [hsplit, h0_eq, heq_sum]

/-- Characteristic Volterra integral equation on the lower triangle `u + v ≤ l`, where
`Set.indicator (Ioc 0 l) q` simplifies to `q`. -/
theorem transmutationGoursat_eq_of_add_le {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {u v : ℝ}
    (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) (huv : u + v ≤ l) :
    transmutationGoursat l q u v =
      (1 / 2 : ℂ) * (∫ s in (0 : ℝ)..u, q s) +
        ∫ α in (0 : ℝ)..u, ∫ β in (0 : ℝ)..v, q (α + β) * transmutationGoursat l q α β := by
  rw [transmutationGoursat_eq hl hq hu hv]
  congr 1
  rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_
  rw [intervalIntegral.integral_of_le hv.1, intervalIntegral.integral_of_le hv.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun β hβ ↦ ?_
  have hmem : α + β ∈ Ioc 0 l := ⟨add_pos hα.1 hβ.1, (add_le_add hα.2 hβ.2).trans huv⟩
  rw [Set.indicator_of_mem hmem]

/-- Complex conjugation commutes with `transmutationGoursat`. -/
theorem transmutationGoursat_conj (l : ℝ) (q : ℝ → ℂ) (u v : ℝ) :
    starRingEnd ℂ (transmutationGoursat l q u v) =
      transmutationGoursat l (fun t ↦ starRingEnd ℂ (q t)) u v := by
  rw [transmutationGoursat_apply, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [goursatPicard_conj]
  congr 1
  ext t
  by_cases ht : t ∈ Ioc 0 l <;> simp [ht]

/-- For a real-valued potential `q : ℝ → ℝ`, `transmutationGoursat` is real-valued. -/
theorem transmutationGoursat_ofReal (l : ℝ) (q : ℝ → ℝ) (u v : ℝ) :
    (transmutationGoursat l (fun t ↦ (q t : ℂ)) u v).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simpa using transmutationGoursat_conj l (fun t ↦ (q t : ℂ)) u v

/-- `transmutationGoursat` depends on `q` only up to almost-everywhere equality on `(0, l]`. -/
theorem transmutationGoursat_congr_ae {l : ℝ} {q₁ q₂ : ℝ → ℂ}
    (hq : q₁ =ᵐ[volume.restrict (Ioc 0 l)] q₂) (u v : ℝ) :
    transmutationGoursat l q₁ u v = transmutationGoursat l q₂ u v := by
  have hae : Set.indicator (Ioc 0 l) q₁ =ᵐ[volume] Set.indicator (Ioc 0 l) q₂ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hq] with t ht
    by_cases hmem : t ∈ Ioc 0 l <;> simp [hmem, ht]
  exact tsum_congr fun n ↦ goursatPicard_congr_ae hae n (u, v)

/-! ### Poulsen–Marchenko Transmutation Kernel on the Characteristic Triangle -/

/-- The Poulsen–Marchenko transmutation kernel `K(x, t) = H((x + t) / 2, (x - t) / 2)` on
`{(x, t) : x ∈ [0, l], t ∈ [-x, x]}`. -/
noncomputable def transmutationKernel (l : ℝ) (q : ℝ → ℂ) (x t : ℝ) : ℂ :=
  transmutationGoursat l q ((x + t) / 2) ((x - t) / 2)

/-- Function-level defining identity of `transmutationKernel`. -/
theorem transmutationKernel_def (l : ℝ) (q : ℝ → ℂ) :
    transmutationKernel l q =
      fun x t ↦ transmutationGoursat l q ((x + t) / 2) ((x - t) / 2) := by
  rfl

/-- Pointwise defining identity of `transmutationKernel`. -/
theorem transmutationKernel_apply (l : ℝ) (q : ℝ → ℂ) (x t : ℝ) :
    transmutationKernel l q x t =
      transmutationGoursat l q ((x + t) / 2) ((x - t) / 2) := by
  rfl

/-- Joint continuity of `transmutationKernel` on the characteristic triangle
`{p : ℝ × ℝ | p.1 ∈ Icc 0 l ∧ p.2 ∈ Icc (-p.1) p.1}`. -/
theorem continuousOn_transmutationKernel {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ transmutationKernel l q p.1 p.2)
      {p : ℝ × ℝ | p.1 ∈ Icc 0 l ∧ p.2 ∈ Icc (-p.1) p.1} := by
  have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
      {p : ℝ × ℝ | p.1 ∈ Icc 0 l ∧ p.2 ∈ Icc (-p.1) p.1} :=
    (((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)).continuousOn
  refine (continuousOn_transmutationGoursat hl hq).comp hmap fun p hp ↦ ?_
  rcases hp with ⟨⟨hx0, hxl⟩, ⟨htl, htu⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

@[simp, grind =]
theorem transmutationKernel_diag_left (l : ℝ) (q : ℝ → ℂ) (x : ℝ) :
    transmutationKernel l q x (-x) = 0 := by
  simp [transmutationKernel_apply]

@[simp, grind =]
theorem transmutationKernel_self (l : ℝ) (q : ℝ → ℂ) (x : ℝ) :
    transmutationKernel l q x x =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..x, Set.indicator (Ioc 0 l) q s := by
  simp [transmutationKernel_apply]

/-- Diagonal trace `K(x, x) = (1 / 2) ∫₀ˣ q(s) ds` for `x ∈ [0, l]`. -/
theorem transmutationKernel_diag_right {l : ℝ} {q : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc 0 l) :
    transmutationKernel l q x x = (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..x, q s := by
  rw [transmutationKernel_apply]
  have h1 : (x + x) / 2 = x := by ring
  have h2 : (x - x) / 2 = 0 := by ring
  rw [h1, h2]
  exact transmutationGoursat_zero_right_of_mem hx

/-- Complex conjugation commutes with `transmutationKernel`. -/
theorem transmutationKernel_conj (l : ℝ) (q : ℝ → ℂ) (x t : ℝ) :
    starRingEnd ℂ (transmutationKernel l q x t) =
      transmutationKernel l (fun s ↦ starRingEnd ℂ (q s)) x t :=
  transmutationGoursat_conj l q ((x + t) / 2) ((x - t) / 2)

/-- For a real-valued potential `q : ℝ → ℝ`, `transmutationKernel` is real-valued. -/
theorem transmutationKernel_ofReal (l : ℝ) (q : ℝ → ℝ) (x t : ℝ) :
    (transmutationKernel l (fun s ↦ (q s : ℂ)) x t).im = 0 :=
  transmutationGoursat_ofReal l q ((x + t) / 2) ((x - t) / 2)

/-- `transmutationKernel` depends on `q` only up to almost-everywhere equality on `(0, l]`. -/
theorem transmutationKernel_congr_ae {l : ℝ} {q₁ q₂ : ℝ → ℂ}
    (hq : q₁ =ᵐ[volume.restrict (Ioc 0 l)] q₂) (x t : ℝ) :
    transmutationKernel l q₁ x t = transmutationKernel l q₂ x t :=
  transmutationGoursat_congr_ae hq ((x + t) / 2) ((x - t) / 2)

/-! ### Explicit Derivative Kernel, Triangle Fubini Representation, and `W^{1,2}` Regularity -/

/-- Explicit `L²(-x, x)` weak derivative of `t ↦ transmutationKernel l q x t` along horizontal
slices `t ∈ [-x, x]`. -/
noncomputable def transmutationDerivKernel (l : ℝ) (q : ℝ → ℂ) (x τ : ℝ) : ℂ :=
  (1 / 4 : ℂ) * Set.indicator (Ioc 0 l) q ((x + τ) / 2) +
    (1 / 2 : ℂ) * (∫ β in (0 : ℝ)..((x - τ) / 2),
      Set.indicator (Ioc 0 l) q ((x + τ) / 2 + β) *
        transmutationGoursat l q ((x + τ) / 2) β) -
    (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..((x + τ) / 2),
      Set.indicator (Ioc 0 l) q (α + (x - τ) / 2) *
        transmutationGoursat l q α ((x - τ) / 2)

/-- Function-level defining identity of `transmutationDerivKernel`. -/
theorem transmutationDerivKernel_def (l : ℝ) (q : ℝ → ℂ) (x : ℝ) :
    transmutationDerivKernel l q x = fun τ ↦
      (1 / 4 : ℂ) * Set.indicator (Ioc 0 l) q ((x + τ) / 2) +
        (1 / 2 : ℂ) * (∫ β in (0 : ℝ)..((x - τ) / 2),
          Set.indicator (Ioc 0 l) q ((x + τ) / 2 + β) *
            transmutationGoursat l q ((x + τ) / 2) β) -
        (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..((x + τ) / 2),
          Set.indicator (Ioc 0 l) q (α + (x - τ) / 2) *
            transmutationGoursat l q α ((x - τ) / 2) := by
  rfl

/-- Pointwise defining identity of `transmutationDerivKernel`. -/
theorem transmutationDerivKernel_apply (l : ℝ) (q : ℝ → ℂ) (x τ : ℝ) :
    transmutationDerivKernel l q x τ =
      (1 / 4 : ℂ) * Set.indicator (Ioc 0 l) q ((x + τ) / 2) +
        (1 / 2 : ℂ) * (∫ β in (0 : ℝ)..((x - τ) / 2),
          Set.indicator (Ioc 0 l) q ((x + τ) / 2 + β) *
            transmutationGoursat l q ((x + τ) / 2) β) -
        (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..((x + τ) / 2),
          Set.indicator (Ioc 0 l) q (α + (x - τ) / 2) *
            transmutationGoursat l q α ((x - τ) / 2) := by
  rfl

private lemma memLp_transmutationDerivKernel_terms {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    MemLp (fun τ ↦ (1 / 4 : ℂ) * Set.indicator (Ioc 0 l) q ((x + τ) / 2)) 2
        (volume.restrict (Ioc (-x) x)) ∧
      MemLp (fun τ ↦ (1 / 2 : ℂ) * ∫ β in (0 : ℝ)..((x - τ) / 2),
          Set.indicator (Ioc 0 l) q ((x + τ) / 2 + β) *
            transmutationGoursat l q ((x + τ) / 2) β) 2 (volume.restrict (Ioc (-x) x)) ∧
      MemLp (fun τ ↦ (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..((x + τ) / 2),
          Set.indicator (Ioc 0 l) q (α + (x - τ) / 2) *
            transmutationGoursat l q α ((x - τ) / 2)) 2 (volume.restrict (Ioc (-x) x)) := by
  set q₀ : ℝ → ℂ := Set.indicator (Ioc 0 l) q
  have hq₀ : Integrable q₀ volume := integrable_indicator_Ioc_of_memLp hq
  have hq₀_lp : MemLp q₀ 2 volume := memLp_indicator_Ioc_of_memLp hq
  set H : ℝ × ℝ → ℂ := fun p ↦ transmutationGoursat l q p.1 p.2
  have hH_cont : ContinuousOn H (Icc 0 l ×ˢ Icc 0 l) := continuousOn_transmutationGoursat hl hq
  set G : ℝ × ℝ → ℂ := fun p ↦ q₀ (p.1 + p.2) * H p
  have hG_int : IntegrableOn G (Ioc 0 l ×ˢ Ioc 0 l) (volume.prod volume) :=
    integrableOn_add_mul_of_continuousOn hl hq₀ hH_cont
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH_cont
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM_bound : ∀ p ∈ Icc 0 l ×ˢ Icc 0 l, ‖H p‖ ≤ M :=
    fun p hp ↦ (hM₀ p hp).trans (le_max_left M₀ 0)
  set Q₁ : ℝ := ∫ s, ‖q₀ s‖
  have h1 : MemLp (fun τ ↦ (1 / 4 : ℂ) * q₀ ((x + τ) / 2)) 2 (volume.restrict (Ioc (-x) x)) := by
    have hcomp : MemLp (fun τ ↦ q₀ ((1 / 2 : ℝ) * τ + x / 2)) 2 volume :=
      memLp_comp_mul_add hq₀_lp (by norm_num) (x / 2)
    have heq : (fun τ ↦ (1 / 4 : ℂ) * q₀ ((x + τ) / 2)) =
        fun τ ↦ (1 / 4 : ℂ) * q₀ ((1 / 2 : ℝ) * τ + x / 2) := by
      ext τ; ring_nf
    rw [heq]
    exact (hcomp.const_mul (1 / 4 : ℂ)).restrict (Ioc (-x) x)
  have h2 : MemLp (fun τ ↦ (1 / 2 : ℂ) * ∫ β in (0 : ℝ)..((x - τ) / 2),
      q₀ ((x + τ) / 2 + β) * H ((x + τ) / 2, β)) 2 (volume.restrict (Ioc (-x) x)) := by
    let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioc 0 x ∧ p.2 ∈ Ioc 0 (x - p.1)}
    have hS₂_meas : MeasurableSet S₂ :=
      measurableSet_region_between_oc measurable_const (measurable_const.sub measurable_id)
        measurableSet_Ioc
    have hS₂_sub : S₂ ⊆ Ioc 0 l ×ˢ Ioc 0 l := fun p hp ↦
      ⟨⟨hp.1.1, hp.1.2.trans hx.2⟩, ⟨hp.2.1, by linarith [hp.1.1, hp.2.2, hx.2]⟩⟩
    have hg₂_meas : AEStronglyMeasurable (fun α ↦ ∫ β, S₂.indicator G (α, β)) volume :=
      ((integrable_indicator_iff hS₂_meas).2 (hG_int.mono_set hS₂_sub)).aestronglyMeasurable
        |>.integral_prod_right'
    have hcomp_meas : AEStronglyMeasurable
        (fun τ ↦ ∫ β, S₂.indicator G ((x + τ) / 2, β)) (volume.restrict (Ioc (-x) x)) := by
      rw [show (fun τ ↦ ∫ β, S₂.indicator G ((x + τ) / 2, β)) =
          (fun α ↦ ∫ β, S₂.indicator G (α, β)) ∘ (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ + x / 2) by
        ext τ; dsimp; ring_nf]
      exact (hg₂_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_add (by norm_num)
        (x / 2))).mono_measure Measure.restrict_le_self
    have hae_eq : (fun τ ↦ ∫ β, S₂.indicator G ((x + τ) / 2, β)) =ᵐ[volume.restrict (Ioc (-x) x)]
        fun τ ↦ ∫ β in (0 : ℝ)..((x - τ) / 2), q₀ ((x + τ) / 2 + β) * H ((x + τ) / 2, β) := by
      rw [EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with τ hτ
      have hu : (x + τ) / 2 ∈ Ioc 0 x := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hv_nn : 0 ≤ (x - τ) / 2 := by linarith [hτ.2]
      have hsub_eq : x - (x + τ) / 2 = (x - τ) / 2 := by ring
      have hind : (fun β ↦ S₂.indicator G ((x + τ) / 2, β)) =
          Set.indicator (Ioc 0 ((x - τ) / 2))
            (fun β ↦ q₀ ((x + τ) / 2 + β) * H ((x + τ) / 2, β)) := by
        ext β
        by_cases hβ : β ∈ Ioc 0 ((x - τ) / 2)
        · have hm : ((x + τ) / 2, β) ∈ S₂ := ⟨hu, hsub_eq ▸ hβ⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hβ]
        · have hnm : ((x + τ) / 2, β) ∉ S₂ := fun hm ↦ hβ (hsub_eq ▸ hm.2)
          simp [hnm, hβ]
      rw [hind, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hv_nn]
    refine MemLp.of_bound ((hcomp_meas.congr hae_eq).const_mul (1 / 2 : ℂ))
      ((1 / 2 : ℝ) * (M * Q₁)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ_icc : τ ∈ Icc (-x) x := Ioc_subset_Icc_self hτ
    have hle := norm_integral_add_left_mul_le hq₀ hH_cont hM_nonneg hM_bound
      (α := (x + τ) / 2) (v := (x - τ) / 2)
      ⟨by linarith [hτ_icc.1], by linarith [hτ_icc.2, hx.2]⟩
      ⟨by linarith [hτ_icc.2], by linarith [hτ_icc.1, hx.2]⟩
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have h3 : MemLp (fun τ ↦ (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..((x + τ) / 2),
      q₀ (α + (x - τ) / 2) * H (α, (x - τ) / 2)) 2 (volume.restrict (Ioc (-x) x)) := by
    let S₃ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioc 0 x ∧ p.1 ∈ Ioc 0 (x - p.2)}
    have hS₃_meas : MeasurableSet S₃ := by
      rw [show S₃ = Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ Ioc 0 x ∧ p.2 ∈ Ioc 0 (x - p.1)} from rfl]
      exact (measurableSet_region_between_oc measurable_const
        (measurable_const.sub measurable_id) measurableSet_Ioc).preimage measurable_swap
    have hS₃_sub : S₃ ⊆ Ioc 0 l ×ˢ Ioc 0 l := fun p hp ↦
      ⟨⟨hp.2.1, by linarith [hp.1.1, hp.2.2, hx.2]⟩, ⟨hp.1.1, hp.1.2.trans hx.2⟩⟩
    have hg₃_meas : AEStronglyMeasurable (fun β ↦ ∫ α, S₃.indicator G (α, β)) volume :=
      ((integrable_indicator_iff hS₃_meas).2 (hG_int.mono_set hS₃_sub)).aestronglyMeasurable
        |>.prod_swap.integral_prod_right'
    have hcomp_meas : AEStronglyMeasurable
        (fun τ ↦ ∫ α, S₃.indicator G (α, (x - τ) / 2)) (volume.restrict (Ioc (-x) x)) := by
      rw [show (fun τ ↦ ∫ α, S₃.indicator G (α, (x - τ) / 2)) =
          (fun β ↦ ∫ α, S₃.indicator G (α, β)) ∘ (fun τ : ℝ ↦ (-1 / 2 : ℝ) * τ + x / 2) by
        ext τ; dsimp; ring_nf]
      exact (hg₃_meas.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_add (by norm_num)
        (x / 2))).mono_measure Measure.restrict_le_self
    have hae_eq : (fun τ ↦ ∫ α, S₃.indicator G (α, (x - τ) / 2)) =ᵐ[volume.restrict (Ioc (-x) x)]
        fun τ ↦ ∫ α in (0 : ℝ)..((x + τ) / 2), q₀ (α + (x - τ) / 2) * H (α, (x - τ) / 2) := by
      rw [EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with τ hτ
      have hv : (x - τ) / 2 ∈ Ioc 0 x := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hu_nn : 0 ≤ (x + τ) / 2 := by linarith [hτ.1]
      have hsub_eq : x - (x - τ) / 2 = (x + τ) / 2 := by ring
      have hind : (fun α ↦ S₃.indicator G (α, (x - τ) / 2)) =
          Set.indicator (Ioc 0 ((x + τ) / 2))
            (fun α ↦ q₀ (α + (x - τ) / 2) * H (α, (x - τ) / 2)) := by
        ext α
        by_cases hα : α ∈ Ioc 0 ((x + τ) / 2)
        · have hm : (α, (x - τ) / 2) ∈ S₃ := ⟨hv, hsub_eq ▸ hα⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hα]
        · have hnm : (α, (x - τ) / 2) ∉ S₃ := fun hm ↦ hα (hsub_eq ▸ hm.2)
          simp [hnm, hα]
      rw [hind, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hu_nn]
    refine MemLp.of_bound ((hcomp_meas.congr hae_eq).const_mul (1 / 2 : ℂ))
      ((1 / 2 : ℝ) * (M * Q₁)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ_icc : τ ∈ Icc (-x) x := Ioc_subset_Icc_self hτ
    have hle := norm_integral_add_right_mul_le hq₀ hH_cont hM_nonneg hM_bound
      (u := (x + τ) / 2) (β := (x - τ) / 2)
      ⟨by linarith [hτ_icc.1], by linarith [hτ_icc.2, hx.2]⟩
      ⟨by linarith [hτ_icc.2], by linarith [hτ_icc.1, hx.2]⟩
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact ⟨h1, h2, h3⟩

/-- Square-integrability of `transmutationDerivKernel l q x` on `(-x, x]` for `x ∈ [0, l]`. -/
theorem memLp_transmutationDerivKernel {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    MemLp (transmutationDerivKernel l q x) 2 (volume.restrict (Ioc (-x) x)) := by
  obtain ⟨h1, h2, h3⟩ := memLp_transmutationDerivKernel_terms hl hq hx
  rw [transmutationDerivKernel_def]
  exact (h1.add h2).sub h3

/-- Triangle Fubini integral representation: for `x ∈ [0, l]` and `t ∈ [-x, x]`,
`transmutationKernel l q x t = ∫ τ in (-x)..t, transmutationDerivKernel l q x τ`. -/
theorem transmutationKernel_eq_integral {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l)
    {t : ℝ} (ht : t ∈ Icc (-x) x) :
    transmutationKernel l q x t = ∫ τ in (-x)..t, transmutationDerivKernel l q x τ := by
  set q₀ : ℝ → ℂ := Set.indicator (Ioc 0 l) q
  have hq₀ : Integrable q₀ volume := integrable_indicator_Ioc_of_memLp hq
  set H : ℝ × ℝ → ℂ := fun p ↦ transmutationGoursat l q p.1 p.2
  have hH_cont : ContinuousOn H (Icc 0 l ×ˢ Icc 0 l) := continuousOn_transmutationGoursat hl hq
  set G : ℝ × ℝ → ℂ := fun p ↦ q₀ (p.1 + p.2) * H p
  have hG_int : IntegrableOn G (Ioc 0 l ×ˢ Ioc 0 l) (volume.prod volume) :=
    integrableOn_add_mul_of_continuousOn hl hq₀ hH_cont
  obtain ⟨h1_lp, h2_lp, h3_lp⟩ := memLp_transmutationDerivKernel_terms hl hq hx
  have hle_x : -x ≤ x := by linarith [hx.1]
  have hsub : uIcc (-x) t ⊆ uIcc (-x) x := uIcc_subset_uIcc_left (uIcc_of_le hle_x ▸ ht)
  have hint1 : IntervalIntegrable (fun τ ↦ (1 / 4 : ℂ) * q₀ ((x + τ) / 2)) volume (-x) t :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_x).2
      (h1_lp.integrable one_le_two)).mono_set hsub
  have hint2 : IntervalIntegrable (fun τ ↦ (1 / 2 : ℂ) * ∫ β in (0 : ℝ)..((x - τ) / 2),
      q₀ ((x + τ) / 2 + β) * H ((x + τ) / 2, β)) volume (-x) t :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_x).2
      (h2_lp.integrable one_le_two)).mono_set hsub
  have hint3 : IntervalIntegrable (fun τ ↦ (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..((x + τ) / 2),
      q₀ (α + (x - τ) / 2) * H (α, (x - τ) / 2)) volume (-x) t :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_x).2
      (h3_lp.integrable one_le_two)).mono_set hsub
  have hsplit_int : ∫ τ in (-x)..t, transmutationDerivKernel l q x τ =
      (∫ τ in (-x)..t, (1 / 4 : ℂ) * q₀ ((x + τ) / 2)) +
        (∫ τ in (-x)..t, (1 / 2 : ℂ) * ∫ β in (0 : ℝ)..((x - τ) / 2),
          q₀ ((x + τ) / 2 + β) * H ((x + τ) / 2, β)) -
        (∫ τ in (-x)..t, (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..((x + τ) / 2),
          q₀ (α + (x - τ) / 2) * H (α, (x - τ) / 2)) := by
    simp only [transmutationDerivKernel_def]
    rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2]
  let u₀ : ℝ := (x + t) / 2
  let v₀ : ℝ := (x - t) / 2
  have hu₀_def : u₀ = (x + t) / 2 := rfl
  have hv₀_def : v₀ = (x - t) / 2 := rfl
  have hu₀_icc : u₀ ∈ Icc 0 l := ⟨by linarith [ht.1, hu₀_def], by linarith [ht.2, hx.2, hu₀_def]⟩
  have hv₀_icc : v₀ ∈ Icc 0 l := ⟨by linarith [ht.2, hv₀_def], by linarith [ht.1, hx.2, hv₀_def]⟩
  have hv₀_le_x : v₀ ≤ x := by linarith [ht.1, hv₀_def]
  have huv_x : u₀ + v₀ = x := by rw [hu₀_def, hv₀_def]; ring
  have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
  have hT1 : (∫ τ in (-x)..t, (1 / 4 : ℂ) * q₀ ((x + τ) / 2)) =
      (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u₀, q s := by
    rw [intervalIntegral.integral_const_mul,
      show (fun τ ↦ q₀ ((x + τ) / 2)) = fun τ ↦ q₀ (x / 2 + τ / 2) by ext τ; ring_nf,
      intervalIntegral.integral_comp_add_div q₀ h2_ne (x / 2),
      show x / 2 + -x / 2 = (0 : ℝ) by ring, show x / 2 + t / 2 = u₀ by rw [hu₀_def]; ring,
      Complex.real_smul]
    calc (1 / 4 : ℂ) * ((2 : ℂ) * ∫ s in (0 : ℝ)..u₀, q₀ s)
        = (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u₀, q₀ s := by ring
      _ = (1 / 2 : ℂ) * ∫ s in (0 : ℝ)..u₀, q s := by
          rw [← transmutationGoursat_zero_right, transmutationGoursat_zero_right_of_mem hu₀_icc]
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioc 0 u₀ ∧ p.2 ∈ Ioc v₀ (x - p.1)}
  have hT_meas : MeasurableSet T :=
    measurableSet_region_between_oc measurable_const (measurable_const.sub measurable_id)
      measurableSet_Ioc
  have hT_sub : T ⊆ Ioc 0 l ×ˢ Ioc 0 l := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hu₀_icc.2⟩,
      ⟨lt_of_le_of_lt hv₀_icc.1 hp.2.1, by linarith [hp.1.1, hp.2.2, hx.2]⟩⟩
  have hT_int : Integrable (T.indicator G) (volume.prod volume) :=
    (integrable_indicator_iff hT_meas).2 (hG_int.mono_set hT_sub)
  have hT_swap_eq : ∀ p : ℝ × ℝ, p ∈ T ↔ p.2 ∈ Ioc v₀ x ∧ p.1 ∈ Ioc 0 (x - p.2) := fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h3, by linarith⟩, ⟨h1, by linarith⟩⟩,
     fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h3, by linarith [huv_x]⟩, ⟨h1, by linarith⟩⟩⟩
  have hT_prod_left : (∫ p, T.indicator G p ∂volume.prod volume) =
      ∫ α in (0 : ℝ)..u₀, ∫ β in v₀..(x - α), G (α, β) := by
    rw [integral_prod _ hT_int, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [intervalIntegral.integral_of_le hu₀_icc.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_
      have hv_le : v₀ ≤ x - α := by linarith [hα.2, huv_x]
      have hind : (fun β ↦ T.indicator G (α, β)) =
          Set.indicator (Ioc v₀ (x - α)) (fun β ↦ G (α, β)) := by
        ext β
        by_cases hβ : β ∈ Ioc v₀ (x - α)
        · have hm : (α, β) ∈ T := ⟨hα, hβ⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hβ]
        · have hnm : (α, β) ∉ T := fun hm ↦ hβ hm.2
          simp [hnm, hβ]
      rw [hind, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hv_le]
    · intro α hα
      have hzero : (fun β ↦ T.indicator G (α, β)) = 0 := by
        ext β
        have hnm : (α, β) ∉ T := fun hm ↦ hα hm.1
        simp [hnm]
      simp [hzero]
  have hT_prod_right : (∫ p, T.indicator G p ∂volume.prod volume) =
      ∫ β in v₀..x, ∫ α in (0 : ℝ)..(x - β), G (α, β) := by
    rw [integral_prod_symm _ hT_int, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [intervalIntegral.integral_of_le hv₀_le_x]
      refine setIntegral_congr_fun measurableSet_Ioc fun β hβ ↦ ?_
      have hxb_nn : 0 ≤ x - β := by linarith [hβ.2]
      have hind : (fun α ↦ T.indicator G (α, β)) =
          Set.indicator (Ioc 0 (x - β)) (fun α ↦ G (α, β)) := by
        ext α
        by_cases hα : α ∈ Ioc 0 (x - β)
        · have hm : (α, β) ∈ T := (hT_swap_eq (α, β)).2 ⟨hβ, hα⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hα]
        · have hnm : (α, β) ∉ T := fun hm ↦ hα ((hT_swap_eq (α, β)).1 hm).2
          simp [hnm, hα]
      rw [hind, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hxb_nn]
    · intro β hβ
      have hzero : (fun α ↦ T.indicator G (α, β)) = 0 := by
        ext α
        have hnm : (α, β) ∉ T := fun hm ↦ hβ ((hT_swap_eq (α, β)).1 hm).1
        simp [hnm]
      simp [hzero]
  have hT2 : (∫ τ in (-x)..t, (1 / 2 : ℂ) * ∫ β in (0 : ℝ)..((x - τ) / 2),
      q₀ ((x + τ) / 2 + β) * H ((x + τ) / 2, β)) =
      (∫ α in (0 : ℝ)..u₀, ∫ β in (0 : ℝ)..v₀, G (α, β)) +
        ∫ p, T.indicator G p ∂volume.prod volume := by
    let F₂ : ℝ → ℂ := fun α ↦ ∫ β in (0 : ℝ)..(x - α), G (α, β)
    have hF₂_eq : ∀ τ, (∫ β in (0 : ℝ)..((x - τ) / 2),
        q₀ ((x + τ) / 2 + β) * H ((x + τ) / 2, β)) = F₂ (x / 2 + τ / 2) := fun τ ↦ by
      simp [F₂, G, show (x + τ) / 2 = x / 2 + τ / 2 by ring,
        show (x - τ) / 2 = x - (x / 2 + τ / 2) by ring]
    rw [intervalIntegral.integral_const_mul]
    simp_rw [hF₂_eq]
    rw [intervalIntegral.integral_comp_add_div F₂ h2_ne (x / 2),
      show x / 2 + -x / 2 = (0 : ℝ) by ring, show x / 2 + t / 2 = u₀ by rw [hu₀_def]; ring,
      Complex.real_smul, show (1 / 2 : ℂ) * (((2 : ℝ) : ℂ) * ∫ α in (0 : ℝ)..u₀, F₂ α) =
        ∫ α in (0 : ℝ)..u₀, F₂ α by push_cast; ring]
    have hint_A := intervalIntegrable_outer_add_left hG_int hu₀_icc hv₀_icc
    have hint_B : IntervalIntegrable
        (fun α ↦ ∫ β in v₀..(x - α), G (α, β)) volume 0 u₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu₀_icc.1]
      refine IntegrableOn.congr_fun hT_int.integral_prod_left.restrict ?_ measurableSet_Ioc
      intro α hα
      have hv_le : v₀ ≤ x - α := by linarith [hα.2, huv_x]
      have hind : (fun β ↦ T.indicator G (α, β)) =
          Set.indicator (Ioc v₀ (x - α)) (fun β ↦ G (α, β)) := by
        ext β
        by_cases hβ : β ∈ Ioc v₀ (x - α)
        · have hm : (α, β) ∈ T := ⟨hα, hβ⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hβ]
        · have hnm : (α, β) ∉ T := fun hm ↦ hβ hm.2
          simp [hnm, hβ]
      dsimp only
      simp_rw [hind]
      rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hv_le]
    have hcongr : ∫ α in (0 : ℝ)..u₀, F₂ α =
        ∫ α in (0 : ℝ)..u₀,
          ((∫ β in (0 : ℝ)..v₀, G (α, β)) + ∫ β in v₀..(x - α), G (α, β)) := by
      refine intervalIntegral.integral_congr fun α hα ↦ ?_
      have hα_icc : α ∈ Icc 0 u₀ := uIcc_of_le hu₀_icc.1 ▸ hα
      have hα_l : α ∈ Icc 0 l := ⟨hα_icc.1, hα_icc.2.trans hu₀_icc.2⟩
      have hβ_int : IntervalIntegrable (fun β ↦ G (α, β)) volume 0 l :=
        intervalIntegrable_add_left_mul hq₀ hH_cont hα_l ⟨hl, le_rfl⟩
      have hv₀_u : v₀ ∈ uIcc 0 l := uIcc_of_le hl ▸ hv₀_icc
      have hxa_u : x - α ∈ uIcc 0 l :=
        uIcc_of_le hl ▸ ⟨by linarith [hα_icc.2, huv_x, hv₀_icc.1], by linarith [hα_icc.1, hx.2]⟩
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hβ_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hv₀_u))
        (hβ_int.mono_set (uIcc_subset_uIcc hv₀_u hxa_u))).symm
    rw [hcongr, intervalIntegral.integral_add hint_A hint_B, hT_prod_left]
  have hT3 : (∫ τ in (-x)..t, (1 / 2 : ℂ) * ∫ α in (0 : ℝ)..((x + τ) / 2),
      q₀ (α + (x - τ) / 2) * H (α, (x - τ) / 2)) =
      ∫ p, T.indicator G p ∂volume.prod volume := by
    let F₃ : ℝ → ℂ := fun β ↦ ∫ α in (0 : ℝ)..(x - β), G (α, β)
    have hF₃_eq : ∀ τ, (∫ α in (0 : ℝ)..((x + τ) / 2),
        q₀ (α + (x - τ) / 2) * H (α, (x - τ) / 2)) = F₃ (x / 2 - τ / 2) := fun τ ↦ by
      simp [F₃, G, show (x - τ) / 2 = x / 2 - τ / 2 by ring,
        show (x + τ) / 2 = x - (x / 2 - τ / 2) by ring]
    rw [intervalIntegral.integral_const_mul]
    simp_rw [hF₃_eq]
    rw [intervalIntegral.integral_comp_sub_div F₃ h2_ne (x / 2),
      show x / 2 - t / 2 = v₀ by rw [hv₀_def]; ring, show x / 2 - -x / 2 = x by ring,
      Complex.real_smul, show (1 / 2 : ℂ) * (((2 : ℝ) : ℂ) * ∫ β in v₀..x, F₃ β) =
        ∫ β in v₀..x, F₃ β by push_cast; ring]
    exact hT_prod_right.symm
  rw [hsplit_int, hT1, hT2, hT3]
  have heq_main : (1 / 2 : ℂ) * (∫ s in (0 : ℝ)..u₀, q s) +
      ((∫ α in (0 : ℝ)..u₀, ∫ β in (0 : ℝ)..v₀, G (α, β)) +
        ∫ p, T.indicator G p ∂volume.prod volume) -
      ∫ p, T.indicator G p ∂volume.prod volume =
      (1 / 2 : ℂ) * (∫ s in (0 : ℝ)..u₀, q s) +
        ∫ α in (0 : ℝ)..u₀, ∫ β in (0 : ℝ)..v₀, G (α, β) := by
    ring
  rw [heq_main, ← transmutationGoursat_eq hl hq hu₀_icc hv₀_icc, transmutationKernel_apply]

private lemma w1p_of_continuousOn_eq_add_intervalIntegral {f g : ℝ → ℝ} (c : ℝ)
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (heq : ∀ u ∈ Ioo (0 : ℝ) 1, f u = c + ∫ v in (0 : ℝ)..u, g v) :
    ∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hf_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hf_mem : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound hf_meas M₀ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hM₀ u (Ioo_subset_Icc_self hu))
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) := hg_mem.integrable one_le_two
  have hweak_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f g 1 := by
    have hconst := TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ)) (v := (1 : ℝ)) c
    have hprim := TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int
    refine ((hconst.add hprim).congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add g))
    change ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), c + ∫ v in (0 : ℝ)..u, g v = f u
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun u hu ↦ (heq u hu).symm
  have hweak_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (hf_mem.toLp f) (fun u ↦ innerSL ℝ ((hg_mem.toLp g) u)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv := (hweak_line.smul_direction v).congr_ae hf_mem.coeFn_toLp.symm
    rw [show (v • (1 : ℝ)) = v by simp] at hv
    refine hv.congr_ae_deriv ?_
    filter_upwards [hg_mem.coeFn_toLp] with u hu
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      hu]
  refine ⟨TauCeti.W1p.mk (hf_mem.toLp f) (hg_mem.toLp g) hweak_fderiv, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]
    exact hf_mem.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]
    exact hg_mem.coeFn_toLp

private lemma memLp_scaled_derivKernel {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) (hx_pos : 0 < x) :
    MemLp (fun u ↦ (2 * x : ℝ) • transmutationDerivKernel l q x (x * (2 * u - 1)))
      2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    MemLp (fun u ↦ (-(2 * x) : ℝ) • transmutationDerivKernel l q x (x * (1 - 2 * u)))
      2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let K' : ℝ → ℂ := transmutationDerivKernel l q x
  let K'₀ : ℝ → ℂ := Set.indicator (Ioc (-x) x) K'
  have hK'_mem : MemLp K'₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2
      (memLp_transmutationDerivKernel hl hq hx)
  have h2x_ne : 2 * x ≠ 0 := (mul_pos two_pos hx_pos).ne'
  constructor
  · have hcomp : MemLp (fun u ↦ K'₀ ((2 * x) * u + (-x))) 2 volume :=
      memLp_comp_mul_add hK'_mem h2x_ne (-x)
    have hae : (fun u ↦ (2 * x : ℝ) • K'₀ ((2 * x) * u + (-x))) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
        fun u ↦ (2 * x : ℝ) • K' (x * (2 * u - 1)) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun u hu ↦ ?_
      have harg : (2 * x) * u + (-x) = x * (2 * u - 1) := by ring
      have hmem : x * (2 * u - 1) ∈ Ioc (-x) x :=
        ⟨by nlinarith [hu.1, hx_pos], by nlinarith [hu.2, hx_pos]⟩
      dsimp only [K'₀]
      rw [harg, Set.indicator_of_mem hmem]
    exact ((hcomp.const_smul (2 * x)).restrict (Ioo (0 : ℝ) 1)).ae_eq hae
  · have hcomp : MemLp (fun u ↦ K'₀ ((-(2 * x)) * u + x)) 2 volume :=
      memLp_comp_mul_add hK'_mem (neg_ne_zero.mpr h2x_ne) x
    have hae : (fun u ↦ (-(2 * x) : ℝ) • K'₀ ((-(2 * x)) * u + x)) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)]
        fun u ↦ (-(2 * x) : ℝ) • K' (x * (1 - 2 * u)) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun u hu ↦ ?_
      have harg : (-(2 * x)) * u + x = x * (1 - 2 * u) := by ring
      have hmem : x * (1 - 2 * u) ∈ Ioc (-x) x :=
        ⟨by nlinarith [hu.2, hx_pos], by nlinarith [hu.1, hx_pos]⟩
      dsimp only [K'₀]
      rw [harg, Set.indicator_of_mem hmem]
    exact ((hcomp.const_smul (-(2 * x))).restrict (Ioo (0 : ℝ) 1)).ae_eq hae

private lemma scaled_kernel_eq_intervalIntegral {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    (∀ u ∈ Icc (0 : ℝ) 1,
      transmutationKernel l q x (x * (2 * u - 1)) =
        ∫ v in (0 : ℝ)..u, (2 * x : ℝ) • transmutationDerivKernel l q x (x * (2 * v - 1))) ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      transmutationKernel l q x (x * (1 - 2 * u)) =
        transmutationKernel l q x x +
          ∫ v in (0 : ℝ)..u,
            (-(2 * x) : ℝ) • transmutationDerivKernel l q x (x * (1 - 2 * v))) := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · constructor <;> intro u _ <;> simp
  have h2x_ne : 2 * x ≠ 0 := (mul_pos two_pos hx_pos).ne'
  have hint_full : IntervalIntegrable (transmutationDerivKernel l q x) volume (-x) x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2
      ((memLp_transmutationDerivKernel hl hq hx).integrable one_le_two)
  constructor
  · intro u hu
    have hmem : x * (2 * u - 1) ∈ Icc (-x) x :=
      ⟨by nlinarith [hu.1, hx_pos], by nlinarith [hu.2, hx_pos]⟩
    rw [transmutationKernel_eq_integral hl hq hx hmem, intervalIntegral.integral_smul,
      show (fun v ↦ transmutationDerivKernel l q x (x * (2 * v - 1))) =
        fun v ↦ transmutationDerivKernel l q x ((2 * x) * v - x) by ext v; ring_nf,
      intervalIntegral.integral_comp_mul_sub (f := transmutationDerivKernel l q x) h2x_ne x,
      show (2 * x) * (0 : ℝ) - x = -x by ring, show (2 * x) * u - x = x * (2 * u - 1) by ring,
      smul_inv_smul₀ h2x_ne]
  · intro u hu
    have hmem : x * (1 - 2 * u) ∈ Icc (-x) x :=
      ⟨by nlinarith [hu.2, hx_pos], by nlinarith [hu.1, hx_pos]⟩
    have hmem_x : x ∈ Icc (-x) x := ⟨by linarith, le_rfl⟩
    have hle_x : -x ≤ x := by linarith
    have hsub₁ : uIcc (-x) x ⊆ uIcc (-x) x := Subset.rfl
    have hsub₂ : uIcc x (x * (1 - 2 * u)) ⊆ uIcc (-x) x :=
      uIcc_subset_uIcc (uIcc_of_le hle_x ▸ hmem_x) (uIcc_of_le hle_x ▸ hmem)
    rw [transmutationKernel_eq_integral hl hq hx hmem,
      transmutationKernel_eq_integral hl hq hx hmem_x,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_full.mono_set hsub₁)
        (hint_full.mono_set hsub₂)]
    congr 1
    rw [intervalIntegral.integral_smul, neg_smul,
      show (fun v ↦ transmutationDerivKernel l q x (x * (1 - 2 * v))) =
        fun v ↦ transmutationDerivKernel l q x (x - (2 * x) * v) by ext v; ring_nf,
      intervalIntegral.integral_comp_sub_mul (f := transmutationDerivKernel l q x) h2x_ne x,
      show x - (2 * x) * u = x * (1 - 2 * u) by ring, show x - (2 * x) * 0 = x by ring,
      smul_inv_smul₀ h2x_ne, intervalIntegral.integral_symm]

private lemma continuousOn_scaled_kernel {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    ContinuousOn (fun u : ℝ ↦ transmutationKernel l q x (x * (2 * u - 1))) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (fun u : ℝ ↦ transmutationKernel l q x (x * (1 - 2 * u))) (Icc (0 : ℝ) 1) := by
  have hk := continuousOn_transmutationKernel hl hq
  constructor
  · have hmap : ContinuousOn (fun u : ℝ ↦ (x, x * (2 * u - 1))) (Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk
        (by fun_prop : Continuous fun u : ℝ ↦ x * (2 * u - 1)).continuousOn
    exact hk.comp hmap fun u hu ↦
      ⟨hx, ⟨by nlinarith [hu.1, hx.1], by nlinarith [hu.2, hx.1]⟩⟩
  · have hmap : ContinuousOn (fun u : ℝ ↦ (x, x * (1 - 2 * u))) (Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk
        (by fun_prop : Continuous fun u : ℝ ↦ x * (1 - 2 * u)).continuousOn
    exact hk.comp hmap fun u hu ↦
      ⟨hx, ⟨by nlinarith [hu.2, hx.1], by nlinarith [hu.1, hx.1]⟩⟩

private lemma memLp_scaled_clm {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l)
    (L : ℂ →L[ℝ] ℝ) :
    MemLp (fun u ↦ (2 * x) * L (transmutationDerivKernel l q x (x * (2 * u - 1))))
      2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    MemLp (fun u ↦ -(2 * x) * L (transmutationDerivKernel l q x (x * (1 - 2 * u))))
      2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp only [mul_zero, zero_mul, neg_zero]
    exact ⟨memLp_const 0, memLp_const 0⟩
  obtain ⟨hpos, hneg⟩ := memLp_scaled_derivKernel hl hq hx hx_pos
  constructor
  · have hL := L.comp_memLp' hpos
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hL
  · have hL := L.comp_memLp' hneg
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hL

private lemma scaled_clm_w1p {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l)
    (L : ℂ →L[ℝ] ℝ) :
    (∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ L (transmutationKernel l q x (x * (2 * u - 1)))) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ (2 * x) * L (transmutationDerivKernel l q x (x * (2 * u - 1))))) ∧
    (∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ L (transmutationKernel l q x (x * (1 - 2 * u)))) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ -(2 * x) * L (transmutationDerivKernel l q x (x * (1 - 2 * u))))) := by
  obtain ⟨hc₁, hc₂⟩ := continuousOn_scaled_kernel hl hq hx
  obtain ⟨hm₁, hm₂⟩ := memLp_scaled_clm hl hq hx L
  obtain ⟨heq₁, heq₂⟩ := scaled_kernel_eq_intervalIntegral hl hq hx
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hint_fn₁ : ∀ u ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable
        (fun v ↦ (2 * x : ℝ) • transmutationDerivKernel l q x (x * (2 * v - 1)))
        volume 0 u := by
    intro u hu
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp [intervalIntegrable_const]
    · have hint : IntervalIntegrable
          (fun v ↦ (2 * x : ℝ) • transmutationDerivKernel l q x (x * (2 * v - 1)))
          volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le h01).2
          ((memLp_scaled_derivKernel hl hq hx hx_pos).1.integrable one_le_two)
      exact hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le h01 ▸ Ioo_subset_Icc_self hu))
  have hint_fn₂ : ∀ u ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable
        (fun v ↦ (-(2 * x) : ℝ) • transmutationDerivKernel l q x (x * (1 - 2 * v)))
        volume 0 u := by
    intro u hu
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp [intervalIntegrable_const]
    · have hint : IntervalIntegrable
          (fun v ↦ (-(2 * x) : ℝ) • transmutationDerivKernel l q x (x * (1 - 2 * v)))
          volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le h01).2
          ((memLp_scaled_derivKernel hl hq hx hx_pos).2.integrable one_le_two)
      exact hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le h01 ▸ Ioo_subset_Icc_self hu))
  refine ⟨w1p_of_continuousOn_eq_add_intervalIntegral 0
      (L.continuous.comp_continuousOn hc₁) hm₁ fun u hu ↦ ?_,
    w1p_of_continuousOn_eq_add_intervalIntegral (L (transmutationKernel l q x x))
      (L.continuous.comp_continuousOn hc₂) hm₂ fun u hu ↦ ?_⟩
  · rw [heq₁ u (Ioo_subset_Icc_self hu), zero_add, ← L.intervalIntegral_comp_comm (hint_fn₁ u hu)]
    simp only [map_smul, smul_eq_mul]
  · rw [heq₂ u (Ioo_subset_Icc_self hu), map_add, ← L.intervalIntegral_comp_comm (hint_fn₂ u hu)]
    simp only [map_smul, smul_eq_mul]

/-- Scaled `W^{1,2}(0, 1)` Sobolev representative for the real part of the horizontal slice
`u ↦ transmutationKernel l q x (x * (2 * u - 1))`. -/
theorem transmutationKernel_scaled_w1p_re {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ (transmutationKernel l q x (x * (2 * u - 1))).re) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ (2 * x) * (transmutationDerivKernel l q x (x * (2 * u - 1))).re) :=
  (scaled_clm_w1p hl hq hx Complex.reCLM).1

/-- Scaled `W^{1,2}(0, 1)` Sobolev representative for the imaginary part of the horizontal slice
`u ↦ transmutationKernel l q x (x * (2 * u - 1))`. -/
theorem transmutationKernel_scaled_w1p_im {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ (transmutationKernel l q x (x * (2 * u - 1))).im) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ (2 * x) * (transmutationDerivKernel l q x (x * (2 * u - 1))).im) :=
  (scaled_clm_w1p hl hq hx Complex.imCLM).1

/-- Scaled `W^{1,2}(0, 1)` Sobolev representative for the real part of the reflected horizontal
slice `u ↦ transmutationKernel l q x (x * (1 - 2 * u))`. -/
theorem transmutationKernel_scaled_sub_w1p_re {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ (transmutationKernel l q x (x * (1 - 2 * u))).re) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ -(2 * x) * (transmutationDerivKernel l q x (x * (1 - 2 * u))).re) :=
  (scaled_clm_w1p hl hq hx Complex.reCLM).2

/-- Scaled `W^{1,2}(0, 1)` Sobolev representative for the imaginary part of the reflected
horizontal slice `u ↦ transmutationKernel l q x (x * (1 - 2 * u))`. -/
theorem transmutationKernel_scaled_sub_w1p_im {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    ∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ (transmutationKernel l q x (x * (1 - 2 * u))).im) ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun u ↦ -(2 * x) * (transmutationDerivKernel l q x (x * (1 - 2 * u))).im) :=
  (scaled_clm_w1p hl hq hx Complex.imCLM).2

end

end SingularSturmLiouville
