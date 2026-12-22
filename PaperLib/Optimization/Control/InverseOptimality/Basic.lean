/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Non-Affine CLF Completion of Squares and Cardano--Lyapunov Inverse Optimality

This module establishes the general infinite-horizon completion-of-squares framework for
non-affine control Lyapunov functions (CLFs) together with the Cardano--Lyapunov inverse
optimal controller for depressed-cubic CLF structures:

1. **Extended-nonnegative weights and infinite-horizon completion of squares**:
   `Dynamics.invNonneg`, `Dynamics.IsCLFTrajectory`, `Dynamics.IsCLFTrajectory.of_hasFDerivAt`,
   the class-$\mathcal{K}_\infty$ asymptotic decay lemma
   `Dynamics.tendsto_zero_of_hasDerivAt_le_neg_classKInf`, and the general `ℝ≥0∞`
   infinite-horizon dissipation identity `Dynamics.lintegral_cost_eq_of_isCLFTrajectory`
   handling degenerate origin weights where $R(0) = +\infty$.
2. **Cardano--Lyapunov inverse optimal feedback for depressed-cubic CLFs**
   ($\dot{V}(u) = \phi(u) + \beta(u) v + v^3$): `Dynamics.cardanoLyapunovQ`,
   `Dynamics.cardanoLyapunovKappa`, `Dynamics.cardanoLyapunovOptKappa`,
   `Dynamics.cardanoInvWeight`, `Dynamics.cardanoStateCost`, `Dynamics.cardanoStageCost`,
   `Dynamics.cardanoCost`, closed-loop class-$\mathcal{K}_\infty$ dissipation, joint continuity,
   stage-cost positive definiteness and infinite zero-state control penalty, and inverse
   optimality with almost-everywhere uniqueness via `Real.cardanoRoot`.

## Main declarations

- `Dynamics.invNonneg`, `Dynamics.IsCLFTrajectory`, `Dynamics.IsCLFTrajectory.of_hasFDerivAt`,
  `Dynamics.tendsto_zero_of_hasDerivAt_le_neg_classKInf`,
  `Dynamics.lintegral_cost_eq_of_isCLFTrajectory`.
- `Dynamics.cardanoLyapunovQ`, `Dynamics.cardanoLyapunovKappa`,
  `Dynamics.cardanoLyapunovOptKappa`, `Dynamics.cardanoInvWeight`,
  `Dynamics.cardanoStateCost`, `Dynamics.cardanoStageCost`, `Dynamics.cardanoCost`,
  `Dynamics.cardanoLyapunovOptKappa_cubic_eq`,
  `Dynamics.cardanoLyapunovOptKappa_dissipation_le`,
  `Dynamics.continuous_cardanoLyapunovOptKappa`,
  `Dynamics.cardanoStageCost_pos_of_ne`,
  `Dynamics.tendsto_invNonneg_cardanoInvWeight_atTop`,
  `Dynamics.depressedCubic_cardano_eq_zero_iff`,
  `Dynamics.cardanoCost_eq_add_excess`, `Dynamics.cardanoCost_minimal`,
  `Dynamics.cardanoCost_eq_iff_ae_eq`.

## References

* Mohamed Camil Belhadjoudja, Miroslav Krstic, Mohamed Maghenem, Emmanuel Witrant, *Inverse
  Optimal Cardano-Lyapunov Feedback for PDEs with Convection*, arXiv:2404.00370 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Dynamics

/-! ### 1. Extended-Nonnegative Weights and Completion of Squares -/

section GeneralCompletion

/-- Extended-nonnegative inverse weight `(ENNReal.ofReal r)⁻¹`, mapping `r > 0` to `r⁻¹` and
`r ≤ 0` to `⊤` (`+∞`). -/
noncomputable def invNonneg (r : ℝ) : ℝ≥0∞ := (ENNReal.ofReal r)⁻¹

/-- Definitional unfolding of `Dynamics.invNonneg`. -/
theorem invNonneg_def (r : ℝ) : invNonneg r = (ENNReal.ofReal r)⁻¹ := rfl

@[simp, grind =]
theorem invNonneg_zero : invNonneg 0 = ⊤ := by
  simp [invNonneg_def]

/-- For nonpositive `r`, `Dynamics.invNonneg r` evaluates to `⊤`. -/
theorem invNonneg_of_nonpos {r : ℝ} (hr : r ≤ 0) : invNonneg r = ⊤ := by
  rw [invNonneg_def, ENNReal.ofReal_of_nonpos hr, ENNReal.inv_zero]

/-- For positive `r`, `Dynamics.invNonneg r` equals `ENNReal.ofReal r⁻¹`. -/
theorem invNonneg_of_pos {r : ℝ} (hr : 0 < r) : invNonneg r = ENNReal.ofReal r⁻¹ := by
  rw [invNonneg_def, ENNReal.ofReal_inv_of_pos hr]

/-- `Dynamics.invNonneg r` is strictly positive in `ℝ≥0∞` for every real `r`. -/
theorem invNonneg_pos (r : ℝ) : 0 < invNonneg r := by
  rw [invNonneg_def, ENNReal.inv_pos]
  exact ENNReal.ofReal_ne_top

/-- `Dynamics.invNonneg r` is finite if and only if `0 < r`. -/
@[simp, grind =]
theorem invNonneg_lt_top_iff {r : ℝ} : invNonneg r < ⊤ ↔ 0 < r := by
  rw [invNonneg_def, ENNReal.inv_lt_top, ENNReal.ofReal_pos]

/-- `Dynamics.invNonneg r` is not `⊤` if and only if `0 < r`. -/
theorem invNonneg_ne_top_iff {r : ℝ} : invNonneg r ≠ ⊤ ↔ 0 < r := by
  rw [lt_top_iff_ne_top.symm, invNonneg_lt_top_iff]

/-- Cancellation `invNonneg r * ENNReal.ofReal r = 1` for positive `r`. -/
theorem invNonneg_mul_ofReal {r : ℝ} (hr : 0 < r) :
    invNonneg r * ENNReal.ofReal r = 1 := by
  rw [invNonneg_def, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]

/-- As `r → +∞`, `Dynamics.invNonneg r` converges to `0` in `ℝ≥0∞`. -/
theorem tendsto_invNonneg_atTop : Tendsto invNonneg atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | _
  · exact Eventually.of_forall fun _ ↦ le_top
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      ((ENNReal.continuous_ofReal.tendsto 0) (Iio_mem_nhds (by simpa using hε)))
    have hr₀_pos : 0 < δ / 2 := half_pos hδ_pos
    have hr₀_lt : ENNReal.ofReal (δ / 2) < ε := hδ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]
      exact half_lt_self hδ_pos)
    filter_upwards [eventually_ge_atTop (δ / 2)⁻¹] with r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (inv_pos.mpr hr₀_pos) hr
    rw [invNonneg_of_pos hr_pos]
    exact le_trans (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ hr₀_pos hr)) hr₀_lt.le

/-- Measurability of `x ↦ Dynamics.invNonneg (f x)` whenever `f` is measurable. -/
theorem measurable_invNonneg {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ invNonneg (f x)) :=
  (ENNReal.measurable_ofReal.comp hf).inv

/-- A pair `(u, v) : ℝ → E × ℝ` is a **non-affine CLF trajectory** for `(V, φ, p)` on `[0, ∞)` if
`t ↦ V (u t)` is continuous on `[0, ∞)`, differentiable on `(0, ∞)` with derivative
`φ (u t) + p (u t) (v t)`, and `t ↦ φ (u t) + p (u t) (v t)` is interval-integrable on `[0, T]`
for every `T > 0`. -/
def IsCLFTrajectory {E : Type*} (V φ : E → ℝ) (p : E → ℝ → ℝ) (u : ℝ → E) (v : ℝ → ℝ) : Prop :=
  ContinuousOn (fun t ↦ V (u t)) (Ici 0) ∧
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ V (u s)) (φ (u t) + p (u t) (v t)) t) ∧
    ∀ T > 0, IntervalIntegrable (fun t ↦ φ (u t) + p (u t) (v t)) volume 0 T

/-- Definitional unfolding of `Dynamics.IsCLFTrajectory`. -/
theorem isCLFTrajectory_def {E : Type*} (V φ : E → ℝ) (p : E → ℝ → ℝ)
    (u : ℝ → E) (v : ℝ → ℝ) :
    IsCLFTrajectory V φ p u v =
      (ContinuousOn (fun t ↦ V (u t)) (Ici 0) ∧
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ V (u s)) (φ (u t) + p (u t) (v t)) t) ∧
        ∀ T > 0, IntervalIntegrable (fun t ↦ φ (u t) + p (u t) (v t)) volume 0 T) :=
  rfl

/-- Characterization of `Dynamics.IsCLFTrajectory`. -/
@[simp, grind =]
theorem isCLFTrajectory_iff {E : Type*} {V φ : E → ℝ} {p : E → ℝ → ℝ}
    {u : ℝ → E} {v : ℝ → ℝ} :
    IsCLFTrajectory V φ p u v ↔
      ContinuousOn (fun t ↦ V (u t)) (Ici 0) ∧
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ V (u s)) (φ (u t) + p (u t) (v t)) t) ∧
        ∀ T > 0, IntervalIntegrable (fun t ↦ φ (u t) + p (u t) (v t)) volume 0 T :=
  Iff.rfl

/-- Any trajectory `(u, v)` of a continuous-time control system `u'(t) = f (u t) (v t)` with a
Fréchet-differentiable CLF `V` satisfying `DV x (f x w) = φ x + p x w` is a CLF trajectory. -/
theorem IsCLFTrajectory.of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V φ : E → ℝ} {p : E → ℝ → ℝ} {f : E → ℝ → E} {DV : E → E →L[ℝ] ℝ}
    (hV : ∀ x, HasFDerivAt V (DV x) x)
    (hlie : ∀ x w, DV x (f x w) = φ x + p x w)
    (hφ : Continuous φ) (hp : Continuous (Function.uncurry p))
    {u : ℝ → E} {v : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    (hu_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (f (u t) (v t)) t) :
    IsCLFTrajectory V φ p u v := by
  have hVcont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV x).continuousAt
  refine ⟨hVcont.comp_continuousOn hu_cont, fun t ht ↦ ?_, fun T hT ↦ ?_⟩
  · exact hlie (u t) (v t) ▸ (hV (u t)).comp_hasDerivAt t (hu_deriv t ht)
  · have hsub : uIcc (0 : ℝ) T ⊆ Ici 0 := by
      rw [uIcc_of_le hT.le]
      exact Icc_subset_Ici_self
    have h1 : ContinuousOn (fun t ↦ φ (u t)) (uIcc 0 T) :=
      (hφ.comp_continuousOn hu_cont).mono hsub
    have huv : ContinuousOn (fun t ↦ (u t, v t)) (Ici 0) := hu_cont.prodMk hv_cont
    have h2 : ContinuousOn (fun t ↦ p (u t) (v t)) (uIcc 0 T) :=
      (hp.comp_continuousOn huv).mono hsub
    exact (h1.add h2).intervalIntegrable

/-- **Class-$\mathcal{K}_\infty$ asymptotic decay lemma**: if `y : ℝ → ℝ` is continuous and
nonnegative on `[0, ∞)`, differentiable on `(0, ∞)`, and satisfies `y' t ≤ -α (y t)` for all
`t > 0` where `α` belongs to `ODE.IsClassKInf`, then `Tendsto y atTop (𝓝 0)`. -/
theorem tendsto_zero_of_hasDerivAt_le_neg_classKInf {y y' α : ℝ → ℝ}
    (hα : ODE.IsClassKInf α) (hy_cont : ContinuousOn y (Ici 0))
    (hy_nonneg : ∀ t ≥ 0, 0 ≤ y t) (hy_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt y (y' t) t)
    (hle : ∀ t ∈ Ioi (0 : ℝ), y' t ≤ -α (y t)) :
    Tendsto y atTop (𝓝 0) := by
  have hanti : AntitoneOn y (Ici 0) := by
    intro a (ha : 0 ≤ a) b (hb : 0 ≤ b) hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hcc : Icc a b ⊆ Ici 0 := fun x hx ↦ le_trans ha hx.1
      have hoo : Ioo a b ⊆ Ioi 0 := fun x hx ↦ lt_of_le_of_lt ha hx.1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y y' hlt (hy_cont.mono hcc)
        (fun x hx ↦ hy_deriv x (hoo hx))
      have hc0 : 0 < c := hoo hc
      have hyc_nonneg : 0 ≤ y c := hy_nonneg c hc0.le
      have hαc : 0 ≤ α (y c) := hα.isClassK.nonneg hyc_nonneg
      have hy'c : y' c ≤ 0 := le_trans (hle c hc0) (neg_nonpos.mpr hαc)
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hslope' : (y b - y a) / (b - a) = y' c := hslope.symm
      rw [div_eq_iff hba.ne'] at hslope'
      nlinarith
  have hbdd : BddBelow (y '' Ici 0) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hy_nonneg t ht⟩
  set L : ℝ := sInf (y '' Ici 0)
  have hL_nonneg : 0 ≤ L := le_csInf ⟨y 0, mem_image_of_mem y le_rfl⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hy_nonneg t ht)
  have hLy : ∀ t ≥ 0, L ≤ y t := fun t ht ↦ csInf_le hbdd (mem_image_of_mem y ht)
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    have hαL_pos : 0 < α L := hα.isClassK.pos hL_pos
    set t : ℝ := (y 0 + 1) / α L
    have ht_pos : 0 < t := by positivity [hy_nonneg 0 le_rfl]
    have hcc : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
    have hoo : Ioo 0 t ⊆ Ioi 0 := Ioo_subset_Ioi_self
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y y' ht_pos (hy_cont.mono hcc)
      (fun x hx ↦ hy_deriv x (hoo hx))
    have hc0 : 0 < c := hoo hc
    have hα_mono : α L ≤ α (y c) :=
      hα.isClassK.monotoneOn hL_pos.le (hy_nonneg c hc0.le) (hLy c hc0.le)
    have hy'c : y' c ≤ -α L := le_trans (hle c hc0) (neg_le_neg hα_mono)
    have hslope' : (y t - y 0) / (t - 0) = y' c := hslope.symm
    rw [sub_zero, div_eq_iff ht_pos.ne'] at hslope'
    have hyt_le : y t ≤ y 0 - α L * t := by nlinarith
    have hmul : α L * t = y 0 + 1 := by
      rw [mul_div_cancel₀ _ hαL_pos.ne']
    linarith [hy_nonneg t ht_pos.le]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨T, hT0, rfl⟩, hTlt⟩ := exists_lt_of_csInf_lt
    ⟨y 0, mem_image_of_mem y le_rfl⟩ (hL_zero.symm ▸ hε)
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans hT0 ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy_nonneg t ht0)]
  exact lt_of_le_of_lt (hanti hT0 ht0 ht) hTlt

private lemma pointwise_ennreal_completion {Rinv L q E_ex g m : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ Rinv) (hq : 0 ≤ q) (hE : 0 ≤ E_ex)
    (hid : 0 < Rinv → L + Rinv⁻¹ * q = g + Rinv⁻¹ * E_ex)
    (hzero : Rinv = 0 →
      L = 0 ∧ (q = 0 → g = -2 * m * 0 ∧ E_ex = 0) ∧ (0 < q → 0 < E_ex)) :
    ENNReal.ofReal L + invNonneg Rinv * ENNReal.ofReal q + ENNReal.ofReal (max 0 (-g)) =
      invNonneg Rinv * ENNReal.ofReal E_ex + ENNReal.ofReal (max 0 g) := by
  rcases eq_or_lt_of_le hR with hR0 | hRpos
  · obtain ⟨hL0, hq0, hqpos⟩ := hzero hR0.symm
    rw [← hR0, hL0, ENNReal.ofReal_zero, zero_add, invNonneg_zero]
    rcases eq_or_lt_of_le hq with hq_eq | hq_lt
    · obtain ⟨hg0, hE0⟩ := hq0 hq_eq.symm
      have hg_zero : g = 0 := by linarith
      simp [← hq_eq, hE0, hg_zero]
    · have hE_lt := hqpos hq_lt
      have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_lt).ne'
      have hE_ne : ENNReal.ofReal E_ex ≠ 0 := (ENNReal.ofReal_pos.mpr hE_lt).ne'
      simp [ENNReal.top_mul hq_ne, ENNReal.top_mul hE_ne]
  · rw [invNonneg_of_pos hRpos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le),
      ← ENNReal.ofReal_add hL (mul_nonneg (inv_nonneg.mpr hRpos.le) hq),
      ← ENNReal.ofReal_add (add_nonneg hL (mul_nonneg (inv_nonneg.mpr hRpos.le) hq))
        (le_max_left 0 (-g)),
      ← ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hRpos.le) hE) (le_max_left 0 g)]
    congr 1
    have hsplit : g = max 0 g - max 0 (-g) := by
      rcases le_total 0 g with hg | hg
      · rw [max_eq_right hg, max_eq_left (neg_nonpos.mpr hg), sub_zero]
      · rw [max_eq_left hg, max_eq_right (neg_nonneg.mpr hg), zero_sub, neg_neg]
    linarith [hid hRpos]

/-- **General infinite-horizon `ℝ≥0∞` completion-of-squares theorem** for non-affine CLF
trajectories, accommodating degenerate origin control weights where `Rinv x = 0`
(`invNonneg 0 = ⊤`). -/
theorem lintegral_cost_eq_of_isCLFTrajectory {E : Type*} {V φ : E → ℝ} {p L q E_ex : E → ℝ → ℝ}
    {Rinv : E → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hL : ∀ x w, 0 ≤ L x w) (hR : ∀ x, 0 ≤ Rinv x)
    (hq : ∀ x w, 0 ≤ q x w) (hE : ∀ x w, 0 ≤ E_ex x w)
    (hid : ∀ x w, 0 < Rinv x →
      L x w + (Rinv x)⁻¹ * q x w = -2 * m * (φ x + p x w) + (Rinv x)⁻¹ * E_ex x w)
    (hzero : ∀ x w, Rinv x = 0 →
      L x w = 0 ∧ (q x w = 0 → φ x + p x w = 0 ∧ E_ex x w = 0) ∧ (0 < q x w → 0 < E_ex x w))
    {u : ℝ → E} {v : ℝ → ℝ} (htraj : IsCLFTrajectory V φ p u v)
    (hV_nonneg : ∀ t ≥ 0, 0 ≤ V (u t)) (hV_tendsto : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0))
    (hmL : Measurable (fun t ↦ L (u t) (v t))) (hmR : Measurable (fun t ↦ Rinv (u t)))
    (hmq : Measurable (fun t ↦ q (u t) (v t))) (hmE : Measurable (fun t ↦ E_ex (u t) (v t))) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (L (u t) (v t)) + invNonneg (Rinv (u t)) * ENNReal.ofReal (q (u t) (v t)) =
      ENNReal.ofReal (2 * m * V (u 0)) +
        ∫⁻ t in Ioi (0 : ℝ), invNonneg (Rinv (u t)) * ENNReal.ofReal (E_ex (u t) (v t)) := by
  let costFn : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (L (u t) (v t)) + invNonneg (Rinv (u t)) * ENNReal.ofReal (q (u t) (v t))
  let exFn : ℝ → ℝ≥0∞ := fun t ↦
    invNonneg (Rinv (u t)) * ENNReal.ofReal (E_ex (u t) (v t))
  have hm_cost : Measurable costFn :=
    (ENNReal.measurable_ofReal.comp hmL).add
      ((measurable_invNonneg hmR).mul (ENNReal.measurable_ofReal.comp hmq))
  have hm_ex : Measurable exFn :=
    (measurable_invNonneg hmR).mul (ENNReal.measurable_ofReal.comp hmE)
  have hfin : ∀ T : ℝ, 0 < T →
      (∫⁻ t in Ioo 0 T, costFn t) + ENNReal.ofReal (2 * m * V (u T)) =
        ENNReal.ofReal (2 * m * V (u 0)) + ∫⁻ t in Ioo 0 T, exFn t := by
    intro T hT
    let g : ℝ → ℝ := fun t ↦ -2 * m * (φ (u t) + p (u t) (v t))
    have hg_ii : IntervalIntegrable g volume 0 T := (htraj.2.2 T hT).const_mul (-2 * m)
    have hg_int : IntegrableOn g (Ioo 0 T) volume :=
      hg_ii.1.mono_set Ioo_subset_Ioc_self
    have hg_pos_int : IntegrableOn (fun t ↦ max (g t) 0) (Ioo 0 T) volume :=
      hg_int.pos_part
    have hg_neg_int : IntegrableOn (fun t ↦ max (-g t) 0) (Ioo 0 T) volume :=
      hg_int.neg_part
    have hpt : ∀ t, costFn t + ENNReal.ofReal (max 0 (-g t)) =
        exFn t + ENNReal.ofReal (max 0 (g t)) := fun t ↦
      pointwise_ennreal_completion (m := m) (hL (u t) (v t)) (hR (u t)) (hq (u t) (v t))
        (hE (u t) (v t)) (hid (u t) (v t)) fun hR0 ↦ by
          obtain ⟨h1, h2, h3⟩ := hzero (u t) (v t) hR0
          refine ⟨h1, fun hq0 ↦ ⟨?_, (h2 hq0).2⟩, h3⟩
          simp [g, (h2 hq0).1]
    have hint_eq :
        (∫⁻ t in Ioo 0 T, costFn t) + ∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t)) =
          (∫⁻ t in Ioo 0 T, exFn t) + ∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (g t)) := by
      rw [← lintegral_add_left hm_cost, ← lintegral_add_left hm_ex]
      exact lintegral_congr hpt
    have hftc : ∫ t in (0 : ℝ)..T, (φ (u t) + p (u t) (v t)) = V (u T) - V (u 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hT
        (fun t ht ↦ htraj.2.1 t ht.1) (htraj.2.2 T hT)
        ((htraj.1 0 le_rfl).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
        ((htraj.1.continuousAt (Ici_mem_nhds hT)).tendsto.mono_left nhdsWithin_le_nhds)
    have hg_eval : ∫ t in Ioo 0 T, g t = 2 * m * V (u 0) - 2 * m * V (u T) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hT.le]
      simp only [g, intervalIntegral.integral_const_mul, hftc]
      ring
    have hg_split : (∫ t in Ioo 0 T, max (g t) 0) - (∫ t in Ioo 0 T, max (-g t) 0) =
        2 * m * V (u 0) - 2 * m * V (u T) := by
      rw [← integral_sub hg_pos_int hg_neg_int, ← hg_eval]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rcases le_total (g t) 0 with hgt | hgt
      · rw [max_eq_right hgt, max_eq_left (neg_nonneg.mpr hgt), zero_sub, neg_neg]
      · rw [max_eq_left hgt, max_eq_right (neg_nonpos.mpr hgt), sub_zero]
    have h_ofReal_pos : ENNReal.ofReal (∫ t in Ioo 0 T, max (g t) 0) =
        ∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (g t)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_pos_int
        (Eventually.of_forall fun _ ↦ le_max_right _ _)]
      refine lintegral_congr fun t ↦ ?_
      rw [max_comm]
    have h_ofReal_neg : ENNReal.ofReal (∫ t in Ioo 0 T, max (-g t) 0) =
        ∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_neg_int
        (Eventually.of_forall fun _ ↦ le_max_right _ _)]
      refine lintegral_congr fun t ↦ ?_
      rw [max_comm]
    have h_real_add : (∫ t in Ioo 0 T, max (g t) 0) + 2 * m * V (u T) =
        (∫ t in Ioo 0 T, max (-g t) 0) + 2 * m * V (u 0) := by linarith
    have h_enn_add :
        (∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (g t))) + ENNReal.ofReal (2 * m * V (u T)) =
          (∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t))) + ENNReal.ofReal (2 * m * V (u 0)) := by
      have hp1 : 0 ≤ ∫ t in Ioo 0 T, max (g t) 0 :=
        integral_nonneg fun _ ↦ le_max_right _ _
      have hp2 : 0 ≤ 2 * m * V (u T) := mul_nonneg (mul_nonneg zero_le_two hm) (hV_nonneg T hT.le)
      have hn1 : 0 ≤ ∫ t in Ioo 0 T, max (-g t) 0 :=
        integral_nonneg fun _ ↦ le_max_right _ _
      have hn2 : 0 ≤ 2 * m * V (u 0) := mul_nonneg (mul_nonneg zero_le_two hm) (hV_nonneg 0 le_rfl)
      rw [← h_ofReal_pos, ← h_ofReal_neg, ← ENNReal.ofReal_add hp1 hp2,
        ← ENNReal.ofReal_add hn1 hn2, h_real_add]
    have h_cancel :
        ((∫⁻ t in Ioo 0 T, costFn t) + ENNReal.ofReal (2 * m * V (u T))) +
            (∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t))) =
          (ENNReal.ofReal (2 * m * V (u 0)) + ∫⁻ t in Ioo 0 T, exFn t) +
            (∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t))) := by
      calc
        ((∫⁻ t in Ioo 0 T, costFn t) + ENNReal.ofReal (2 * m * V (u T))) +
            (∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t)))
            = ((∫⁻ t in Ioo 0 T, costFn t) + ∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t))) +
                ENNReal.ofReal (2 * m * V (u T)) := by ac_rfl
        _ = ((∫⁻ t in Ioo 0 T, exFn t) + ∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (g t))) +
              ENNReal.ofReal (2 * m * V (u T)) := by rw [hint_eq]
        _ = (∫⁻ t in Ioo 0 T, exFn t) +
              ((∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (g t))) +
                ENNReal.ofReal (2 * m * V (u T))) := by ac_rfl
        _ = (∫⁻ t in Ioo 0 T, exFn t) +
              ((∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t))) +
                ENNReal.ofReal (2 * m * V (u 0))) := by rw [h_enn_add]
        _ = (ENNReal.ofReal (2 * m * V (u 0)) + ∫⁻ t in Ioo 0 T, exFn t) +
              (∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t))) := by ac_rfl
    have h_ne_top : (∫⁻ t in Ioo 0 T, ENNReal.ofReal (max 0 (-g t))) ≠ ⊤ := by
      rw [← h_ofReal_neg]
      exact ENNReal.ofReal_ne_top
    exact (ENNReal.add_left_inj h_ne_top).mp h_cancel
  have h_tendsto_set : ∀ (F : ℝ → ℝ≥0∞), Measurable F →
      Tendsto (fun n : ℕ ↦ ∫⁻ t in Ioo (0 : ℝ) ((n : ℝ) + 1), F t) atTop
        (𝓝 (∫⁻ t in Ioi (0 : ℝ), F t)) := by
    intro F hF
    simp only [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n ↦ (hF.indicator measurableSet_Ioo).aemeasurable) ?_ ?_
    · refine Eventually.of_forall fun t n k hnk ↦
        Set.indicator_le_indicator_of_subset
          (Ioo_subset_Ioo_right (by exact_mod_cast Nat.add_le_add_right hnk 1))
          (fun _ ↦ zero_le) t
    · refine Eventually.of_forall fun t ↦ ?_
      by_cases ht : 0 < t
      · rw [Set.indicator_of_mem ht]
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil t) fun n hn ↦ ?_
        have hlt : t < (n : ℝ) + 1 := by
          have hle : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
          have hn' : (Nat.ceil t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact Set.indicator_of_mem (⟨ht, hlt⟩ : t ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)) F
      · have hnot : ∀ n : ℕ, t ∉ Ioo (0 : ℝ) ((n : ℝ) + 1) := fun n h ↦ ht h.1
        have ht' : t ∉ Ioi (0 : ℝ) := ht
        simp [Set.indicator_of_notMem ht', Set.indicator_of_notMem (hnot _)]
  have h_lhs :
      Tendsto (fun n : ℕ ↦
          (∫⁻ t in Ioo (0 : ℝ) ((n : ℝ) + 1), costFn t) +
            ENNReal.ofReal (2 * m * V (u ((n : ℝ) + 1))))
        atTop (𝓝 (∫⁻ t in Ioi (0 : ℝ), costFn t)) := by
    have hV_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * m * V (u ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ ↦ 2 * m * V (u ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (hV_tendsto.comp h1).const_mul (2 * m)
      simpa using ENNReal.tendsto_ofReal h2
    simpa using (h_tendsto_set costFn hm_cost).add hV_lim
  have h_rhs :
      Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (2 * m * V (u 0)) + ∫⁻ t in Ioo (0 : ℝ) ((n : ℝ) + 1), exFn t)
        atTop (𝓝 (ENNReal.ofReal (2 * m * V (u 0)) + ∫⁻ t in Ioi (0 : ℝ), exFn t)) :=
    tendsto_const_nhds.add (h_tendsto_set exFn hm_ex)
  have h_eq_nat :
      (fun n : ℕ ↦
        (∫⁻ t in Ioo (0 : ℝ) ((n : ℝ) + 1), costFn t) +
          ENNReal.ofReal (2 * m * V (u ((n : ℝ) + 1)))) =
      fun n : ℕ ↦
        ENNReal.ofReal (2 * m * V (u 0)) + ∫⁻ t in Ioo (0 : ℝ) ((n : ℝ) + 1), exFn t :=
    funext fun n ↦ hfin ((n : ℝ) + 1) (by positivity)
  rw [h_eq_nat] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

end GeneralCompletion

/-! ### 2. Cardano--Lyapunov Inverse Optimal Feedback -/

section CardanoLyapunov

/-- Auxiliary Cardano function
`q_c(φ, β, v_val) = |φ| + (2 * √3 / 9) * |β| ^ (3 / 2) + α v_val`. -/
noncomputable def cardanoLyapunovQ (φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  |φ| + (2 * √3 / 9) * |β| ^ ((3 : ℝ) / 2) + α vVal

/-- Definitional unfolding of `Dynamics.cardanoLyapunovQ`. -/
theorem cardanoLyapunovQ_def (φ β vVal : ℝ) (α : ℝ → ℝ) :
    cardanoLyapunovQ φ β vVal α = |φ| + (2 * √3 / 9) * |β| ^ ((3 : ℝ) / 2) + α vVal :=
  rfl

/-- Unscaled Cardano--Lyapunov feedback `κ_c(φ, β, v_val) = Real.cardanoRoot β (q_c(φ, β, v_val))`
using the odd real cube root `Real.signedCbrt`. -/
noncomputable def cardanoLyapunovKappa (φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  Real.cardanoRoot β (cardanoLyapunovQ φ β vVal α)

/-- Definitional unfolding of `Dynamics.cardanoLyapunovKappa`. -/
theorem cardanoLyapunovKappa_def (φ β vVal : ℝ) (α : ℝ → ℝ) :
    cardanoLyapunovKappa φ β vVal α = Real.cardanoRoot β (cardanoLyapunovQ φ β vVal α) :=
  rfl

/-- Scaled inverse-optimal Cardano--Lyapunov feedback
`κ_c*(φ, β, v_val) = m * κ_c(φ, β / m ^ 2, v_val)`. -/
noncomputable def cardanoLyapunovOptKappa (m φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  m * cardanoLyapunovKappa φ (β / m ^ 2) vVal α

/-- Definitional unfolding of `Dynamics.cardanoLyapunovOptKappa`. -/
theorem cardanoLyapunovOptKappa_def (m φ β vVal : ℝ) (α : ℝ → ℝ) :
    cardanoLyapunovOptKappa m φ β vVal α = m * cardanoLyapunovKappa φ (β / m ^ 2) vVal α :=
  rfl

/-- Inverse control penalty weight `R_c(u)⁻¹` for the Cardano--Lyapunov cost functional. -/
noncomputable def cardanoInvWeight (m φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  m ^ 2 * cardanoLyapunovQ φ (β / m ^ 2) vVal α

/-- Definitional unfolding of `Dynamics.cardanoInvWeight`. -/
theorem cardanoInvWeight_def (m φ β vVal : ℝ) (α : ℝ → ℝ) :
    cardanoInvWeight m φ β vVal α = m ^ 2 * cardanoLyapunovQ φ (β / m ^ 2) vVal α :=
  rfl

/-- State running cost `L_c(u) = m * (m - 2) * R_c(u)⁻¹ - 2 * m * (φ(u) - R_c(u)⁻¹)` for the
Cardano--Lyapunov cost functional. -/
noncomputable def cardanoStateCost (m φ β vVal : ℝ) (α : ℝ → ℝ) : ℝ :=
  m * (m - 2) * cardanoInvWeight m φ β vVal α - 2 * m * (φ - cardanoInvWeight m φ β vVal α)

/-- Definitional unfolding of `Dynamics.cardanoStateCost`. -/
theorem cardanoStateCost_def (m φ β vVal : ℝ) (α : ℝ → ℝ) :
    cardanoStateCost m φ β vVal α =
      m * (m - 2) * cardanoInvWeight m φ β vVal α - 2 * m * (φ - cardanoInvWeight m φ β vVal α) :=
  rfl

/-- Instantaneous extended-nonnegative Lagrangian `L_c(u) + R_c(u) * (β(u) + v ^ 2) ^ 2 * v ^ 2`.
-/
noncomputable def cardanoStageCost (m φ β vVal : ℝ) (α : ℝ → ℝ) (v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cardanoStateCost m φ β vVal α) +
    invNonneg (cardanoInvWeight m φ β vVal α) * ENNReal.ofReal ((β + v ^ 2) ^ 2 * v ^ 2)

/-- Definitional unfolding of `Dynamics.cardanoStageCost`. -/
theorem cardanoStageCost_def (m φ β vVal : ℝ) (α : ℝ → ℝ) (v : ℝ) :
    cardanoStageCost m φ β vVal α v =
      ENNReal.ofReal (cardanoStateCost m φ β vVal α) +
        invNonneg (cardanoInvWeight m φ β vVal α) * ENNReal.ofReal ((β + v ^ 2) ^ 2 * v ^ 2) :=
  rfl

/-- Infinite-horizon Cardano--Lyapunov inverse optimal cost functional `J_c(u, v)` in `ℝ≥0∞`. -/
noncomputable def cardanoCost {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (u : ℝ → E) (v : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), cardanoStageCost m (φ (u t)) (β (u t)) (V (u t)) α (v t)

/-- Definitional unfolding of `Dynamics.cardanoCost`. -/
theorem cardanoCost_def {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (u : ℝ → E) (v : ℝ → ℝ) :
    cardanoCost m V φ β α u v =
      ∫⁻ t in Ioi (0 : ℝ), cardanoStageCost m (φ (u t)) (β (u t)) (V (u t)) α (v t) :=
  rfl

/-- Nonnegativity of `cardanoLyapunovQ` whenever `0 ≤ α vVal`. -/
theorem cardanoLyapunovQ_nonneg {φ β vVal : ℝ} {α : ℝ → ℝ} (hα : 0 ≤ α vVal) :
    0 ≤ cardanoLyapunovQ φ β vVal α := by
  rw [cardanoLyapunovQ_def]
  positivity

/-- Nonnegativity of `cardanoInvWeight` whenever `0 ≤ α vVal`. -/
theorem cardanoInvWeight_nonneg (m : ℝ) {φ β vVal : ℝ} {α : ℝ → ℝ} (hα : 0 ≤ α vVal) :
    0 ≤ cardanoInvWeight m φ β vVal α := by
  rw [cardanoInvWeight_def]
  exact mul_nonneg (sq_nonneg m) (cardanoLyapunovQ_nonneg hα)

private lemma depressedCubicDiscriminant_cardanoLyapunovQ {φ β vVal : ℝ} {α : ℝ → ℝ}
    (hα : 0 ≤ α vVal) :
    Real.depressedCubicDiscriminant β (cardanoLyapunovQ φ β vVal α) ≤ 0 := by
  rw [Real.depressedCubicDiscriminant_def, cardanoLyapunovQ_def]
  set A : ℝ := |φ| + α vVal
  have hA : 0 ≤ A := add_nonneg (abs_nonneg φ) hα
  set B : ℝ := |β| ^ ((3 : ℝ) / 2)
  have hB : 0 ≤ B := Real.rpow_nonneg (abs_nonneg β) _
  have hB2 : B ^ 2 = |β| ^ 3 := by
    rw [← Real.rpow_natCast B 2, ← Real.rpow_mul (abs_nonneg β)]
    norm_num
  have hq2 : (2 * √3 / 9 * B) ^ 2 = 4 / 27 * |β| ^ 3 := by
    calc
      (2 * √3 / 9 * B) ^ 2 = 4 * (√3) ^ 2 / 81 * B ^ 2 := by ring
      _ = 4 * 3 / 81 * |β| ^ 3 := by rw [Real.sq_sqrt (by norm_num), hB2]
      _ = 4 / 27 * |β| ^ 3 := by ring
  have hbound : 4 * β ^ 3 + 27 * (A + 2 * √3 / 9 * B) ^ 2 ≥ 0 := by
    have habs3 : -(|β| ^ 3) ≤ β ^ 3 := by
      rw [← abs_pow]
      exact neg_abs_le _
    calc
      4 * β ^ 3 + 27 * (A + 2 * √3 / 9 * B) ^ 2
          = 4 * β ^ 3 + 27 * A ^ 2 + 27 * (4 * √3 / 9 * A * B) +
              27 * (2 * √3 / 9 * B) ^ 2 := by ring
      _ = 4 * (β ^ 3 + |β| ^ 3) + 27 * A ^ 2 + 12 * √3 * A * B := by rw [hq2]; ring
      _ ≥ 0 := by nlinarith [sq_nonneg A, mul_nonneg hA hB, Real.sqrt_nonneg 3]
  linarith

/-- Key cubic identity for the unscaled Cardano--Lyapunov feedback:
`β * κ_c + κ_c ^ 3 = -cardanoLyapunovQ φ β vVal α`. -/
theorem cardanoLyapunovKappa_cubic_eq {φ β vVal : ℝ} {α : ℝ → ℝ} (hα : 0 ≤ α vVal) :
    β * cardanoLyapunovKappa φ β vVal α + cardanoLyapunovKappa φ β vVal α ^ 3 =
      -cardanoLyapunovQ φ β vVal α := by
  have hroot := Real.depressedCubic_cardanoRoot
    (depressedCubicDiscriminant_cardanoLyapunovQ (φ := φ) (β := β) hα)
  rw [Real.depressedCubic_def, ← cardanoLyapunovKappa_def] at hroot
  linarith

/-- Key cubic identity for the scaled Cardano--Lyapunov feedback when `m ≠ 0`:
`β * κ_c* + (κ_c*) ^ 3 = -m * cardanoInvWeight m φ β vVal α`. -/
theorem cardanoLyapunovOptKappa_cubic_eq {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : m ≠ 0) (hα : 0 ≤ α vVal) :
    β * cardanoLyapunovOptKappa m φ β vVal α + cardanoLyapunovOptKappa m φ β vVal α ^ 3 =
      -m * cardanoInvWeight m φ β vVal α := by
  rw [cardanoLyapunovOptKappa_def, cardanoInvWeight_def]
  have hbase := cardanoLyapunovKappa_cubic_eq (φ := φ) (β := β / m ^ 2) hα
  calc
    β * (m * cardanoLyapunovKappa φ (β / m ^ 2) vVal α) +
        (m * cardanoLyapunovKappa φ (β / m ^ 2) vVal α) ^ 3
        = m ^ 3 * ((β / m ^ 2) * cardanoLyapunovKappa φ (β / m ^ 2) vVal α +
            cardanoLyapunovKappa φ (β / m ^ 2) vVal α ^ 3) := by
          field_simp [hm]
    _ = m ^ 3 * (-cardanoLyapunovQ φ (β / m ^ 2) vVal α) := by rw [hbase]
    _ = -m * (m ^ 2 * cardanoLyapunovQ φ (β / m ^ 2) vVal α) := by ring

/-- Pointwise CLF dissipation bound `φ + β * κ_c* + (κ_c*) ^ 3 ≤ -α vVal` for `m ≥ 2`. -/
theorem cardanoLyapunovOptKappa_dissipation_le {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal) :
    φ + β * cardanoLyapunovOptKappa m φ β vVal α +
        cardanoLyapunovOptKappa m φ β vVal α ^ 3 ≤ -α vVal := by
  have hm0 : m ≠ 0 := by linarith
  rw [add_assoc, cardanoLyapunovOptKappa_cubic_eq (φ := φ) (β := β) hm0 hα,
    cardanoInvWeight_def, cardanoLyapunovQ_def]
  have hm3 : 1 ≤ m ^ 3 := one_le_pow₀ (by linarith : 1 ≤ m)
  have h1 : φ ≤ m ^ 3 * |φ| :=
    le_trans (le_abs_self φ) (le_mul_of_one_le_left (abs_nonneg φ) hm3)
  have h2 : α vVal ≤ m ^ 3 * α vVal := le_mul_of_one_le_left hα hm3
  have h3 : 0 ≤ m ^ 3 * (2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2)) := by positivity
  nlinarith

/-- Nonnegativity of `cardanoStateCost` when `m ≥ 2` and `0 ≤ α vVal`. -/
theorem cardanoStateCost_nonneg {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal) :
    0 ≤ cardanoStateCost m φ β vVal α := by
  rw [cardanoStateCost_def, cardanoInvWeight_def, cardanoLyapunovQ_def]
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hφ : φ ≤ m ^ 2 * |φ| :=
    le_trans (le_abs_self φ) (le_mul_of_one_le_left (abs_nonneg φ) hm2)
  have hq : 0 ≤ |φ| + 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal := by positivity
  have ht1 :
      0 ≤ m * (m - 2) * (m ^ 2 * (|φ| + 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (sq_nonneg m) hq)
  have ht2 :
      0 ≤ 2 * m * (m ^ 2 * (|φ| + 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal) - φ) := by
    refine mul_nonneg (by linarith) ?_
    have hextra : 0 ≤ m ^ 2 * (2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal) := by positivity
    linarith
  linarith

private lemma cardanoStateCost_pos_of_pos_sum {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal)
    (hsum : 0 < |φ| + 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal) :
    0 < cardanoStateCost m φ β vVal α ∧ 0 < cardanoInvWeight m φ β vVal α := by
  have hm_pos : 0 < m := by linarith
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hR_pos : 0 < cardanoInvWeight m φ β vVal α := by
    rw [cardanoInvWeight_def, cardanoLyapunovQ_def]
    exact mul_pos (sq_pos_of_pos hm_pos) hsum
  refine ⟨?_, hR_pos⟩
  rw [cardanoStateCost_def, cardanoInvWeight_def, cardanoLyapunovQ_def]
  have h1 : 4 * |φ| ≤ m ^ 2 * |φ| := by nlinarith [abs_nonneg φ]
  have h2 : φ ≤ |φ| := le_abs_self φ
  have hB : 0 ≤ 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal := by positivity
  have h3 : 4 * (2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal) ≤
      m ^ 2 * (2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal) := by nlinarith
  have hsub : 0 < m ^ 2 * (|φ| + 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal) - φ := by
    linarith
  have ht1 :
      0 ≤ m * (m - 2) * (m ^ 2 * (|φ| + 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal)) :=
    mul_nonneg (mul_nonneg hm_pos.le (by linarith)) (mul_nonneg (sq_nonneg m) hsum.le)
  have ht2 :
      0 < 2 * m * (m ^ 2 * (|φ| + 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal) - φ) :=
    mul_pos (by linarith) hsub
  linarith

/-- Strict positivity of `cardanoStateCost` and `cardanoInvWeight` when `m ≥ 2` and `0 < α vVal`. -/
theorem cardanoStateCost_pos_of_pos {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 < α vVal) :
    0 < cardanoStateCost m φ β vVal α ∧ 0 < cardanoInvWeight m φ β vVal α :=
  cardanoStateCost_pos_of_pos_sum hm hα.le (by positivity)

/-- Joint continuity of `u ↦ cardanoLyapunovOptKappa m (φ u) (β u) (V u) α` on `E`. -/
theorem continuous_cardanoLyapunovOptKappa {E : Type*} [TopologicalSpace E]
    (m : ℝ) {V φ β : E → ℝ} {α : ℝ → ℝ}
    (hφ : Continuous φ) (hβ : Continuous β) (hα : Continuous (α ∘ V)) :
    Continuous (fun u ↦ cardanoLyapunovOptKappa m (φ u) (β u) (V u) α) := by
  have hq : Continuous (fun u ↦ cardanoLyapunovQ (φ u) (β u / m ^ 2) (V u) α) := by
    simp only [cardanoLyapunovQ_def]
    have hp : Continuous (fun u ↦ |β u / m ^ 2| ^ ((3 : ℝ) / 2)) :=
      (hβ.div_const (m ^ 2)).abs.rpow_const (fun _ ↦ Or.inr (by norm_num))
    exact (hφ.abs.add (continuous_const.mul hp)).add hα
  have hk : Continuous (fun u ↦ cardanoLyapunovKappa (φ u) (β u / m ^ 2) (V u) α) :=
    Real.continuous_cardanoRoot.comp ((hβ.div_const (m ^ 2)).prodMk hq)
  exact continuous_const.mul hk

/-- Vanishing of `cardanoLyapunovOptKappa` at zero arguments. -/
@[simp, grind =]
theorem cardanoLyapunovOptKappa_zero (m : ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) :
    cardanoLyapunovOptKappa m 0 0 0 α = 0 := by
  have hq0 : cardanoLyapunovQ 0 (0 / m ^ 2) 0 α = 0 := by
    simp [cardanoLyapunovQ_def, hα0]
  rw [cardanoLyapunovOptKappa_def, cardanoLyapunovKappa_def, hq0, zero_div,
    Real.cardanoRoot_eq_zero_of_q_eq_zero le_rfl, mul_zero]

/-- Vanishing of `cardanoStageCost` at the origin `(0, 0)`. -/
@[simp, grind =]
theorem cardanoStageCost_zero (m : ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) :
    cardanoStageCost m 0 0 0 α 0 = 0 := by
  rw [cardanoStageCost_def, cardanoStateCost_def, cardanoInvWeight_def, cardanoLyapunovQ_def]
  simp [hα0]

/-- Infinite control penalty at zero state for nonzero control `v ≠ 0`:
`cardanoStageCost m 0 0 0 α v = ⊤`. -/
theorem cardanoStageCost_zero_state (m : ℝ) {α : ℝ → ℝ} (hα0 : α 0 = 0) {v : ℝ} (hv : v ≠ 0) :
    cardanoStageCost m 0 0 0 α v = ⊤ := by
  have hR0 : cardanoInvWeight m 0 0 0 α = 0 := by
    simp [cardanoInvWeight_def, cardanoLyapunovQ_def, hα0]
  have hpos : 0 < ((0 : ℝ) + v ^ 2) ^ 2 * v ^ 2 := by positivity [sq_pos_of_ne_zero hv]
  have hne : ENNReal.ofReal (((0 : ℝ) + v ^ 2) ^ 2 * v ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [cardanoStageCost_def, hR0, invNonneg_zero, ENNReal.top_mul hne, add_top]

/-- Positive definiteness of `cardanoStageCost` in `ℝ≥0∞` whenever `(φ, β, v) ≠ (0, 0, 0)` or
`0 < α vVal` (for `m ≥ 2` and `0 ≤ α vVal`). -/
theorem cardanoStageCost_pos_of_ne {m φ β vVal v : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal) (hne : 0 < α vVal ∨ φ ≠ 0 ∨ β ≠ 0 ∨ v ≠ 0) :
    0 < cardanoStageCost m φ β vVal α v := by
  have hm_pos : 0 < m := by linarith
  by_cases hR : cardanoInvWeight m φ β vVal α = 0
  · have hQ0 : cardanoLyapunovQ φ (β / m ^ 2) vVal α = 0 := by
      rw [cardanoInvWeight_def] at hR
      exact (mul_eq_zero.mp hR).resolve_left (pow_ne_zero 2 hm_pos.ne')
    have hφ0 : φ = 0 := by
      have hB : 0 ≤ 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) := by positivity
      have hle : |φ| ≤ 0 := by
        rw [cardanoLyapunovQ_def] at hQ0
        linarith
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hβ0 : β = 0 := by
      have hB_nn : 0 ≤ |β / m ^ 2| ^ ((3 : ℝ) / 2) := by positivity
      have hB_le : |β / m ^ 2| ^ ((3 : ℝ) / 2) ≤ 0 := by
        rw [cardanoLyapunovQ_def, hφ0, abs_zero, zero_add] at hQ0
        have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
        nlinarith
      have hB0 : |β / m ^ 2| ^ ((3 : ℝ) / 2) = 0 := le_antisymm hB_le hB_nn
      rw [Real.rpow_eq_zero (abs_nonneg _) (by norm_num)] at hB0
      exact (div_eq_zero_iff.mp (abs_eq_zero.mp hB0)).resolve_right (pow_ne_zero 2 hm_pos.ne')
    have hα0 : α vVal = 0 := by
      rw [cardanoLyapunovQ_def, hφ0, hβ0] at hQ0
      simpa using hQ0
    have hv_ne : v ≠ 0 := by
      rcases hne with h | h | h | h
      · linarith
      · exact absurd hφ0 h
      · exact absurd hβ0 h
      · exact h
    rw [cardanoStageCost_def, hR, invNonneg_zero]
    have hq_pos : 0 < (β + v ^ 2) ^ 2 * v ^ 2 := by
      rw [hβ0, zero_add]
      positivity [sq_pos_of_ne_zero hv_ne]
    have hne0 : ENNReal.ofReal ((β + v ^ 2) ^ 2 * v ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hq_pos).ne'
    rw [ENNReal.top_mul hne0, add_top]
    simp
  · have hR_pos : 0 < cardanoInvWeight m φ β vVal α :=
      lt_of_le_of_ne (cardanoInvWeight_nonneg m hα) (Ne.symm hR)
    rw [cardanoInvWeight_def] at hR_pos
    have hsum : 0 < cardanoLyapunovQ φ (β / m ^ 2) vVal α :=
      pos_of_mul_pos_right hR_pos (sq_nonneg m)
    rw [cardanoLyapunovQ_def] at hsum
    rw [cardanoStageCost_def]
    exact lt_of_lt_of_le
      (ENNReal.ofReal_pos.mpr (cardanoStateCost_pos_of_pos_sum hm hα hsum).1) le_self_add

/-- Vanishing of the Cardano--Lyapunov control penalty weight `R_c(u) = (R_c(u)⁻¹)⁻¹` as
`V(u) → +∞`. -/
theorem tendsto_invNonneg_cardanoInvWeight_atTop {ι : Type*} {l : Filter ι}
    (m : ℝ) (hm : m ≠ 0) (φ β vVal : ι → ℝ) {α : ℝ → ℝ}
    (hα : ODE.IsClassKInf α) (hV : Tendsto vVal l atTop) :
    Tendsto (fun i ↦ invNonneg (cardanoInvWeight m (φ i) (β i) (vVal i) α)) l (𝓝 0) := by
  refine tendsto_invNonneg_atTop.comp ?_
  rw [tendsto_atTop]
  intro b
  filter_upwards [tendsto_atTop.mp
    ((hα.tendsto_atTop.comp hV).const_mul_atTop (sq_pos_of_ne_zero hm)) b]
    with i hi
  rw [cardanoInvWeight_def, cardanoLyapunovQ_def]
  dsimp only [Function.comp_def] at hi
  have h1 : 0 ≤ |φ i| + 2 * √3 / 9 * |β i / m ^ 2| ^ ((3 : ℝ) / 2) := by positivity
  nlinarith [sq_nonneg m]

/-- Pointwise unique real root characterization of the depressed cubic
`v ^ 3 + β * v - β * κ_c* - (κ_c*) ^ 3 = 0` when `0 < α vVal` or `β = 0`. -/
theorem depressedCubic_cardano_eq_zero_iff {m φ β vVal : ℝ} {α : ℝ → ℝ}
    (hm : 2 ≤ m) (hα : 0 ≤ α vVal) (hpos : 0 < α vVal ∨ β = 0) (v : ℝ) :
    v ^ 3 + β * v - β * cardanoLyapunovOptKappa m φ β vVal α -
        cardanoLyapunovOptKappa m φ β vVal α ^ 3 = 0 ↔
      v = cardanoLyapunovOptKappa m φ β vVal α := by
  have hm0 : m ≠ 0 := by linarith
  set vstar := cardanoLyapunovOptKappa m φ β vVal α
  have hcub : β * vstar + vstar ^ 3 = -m * cardanoInvWeight m φ β vVal α :=
    cardanoLyapunovOptKappa_cubic_eq (φ := φ) (β := β) hm0 hα
  rcases hpos with hα_pos | rfl
  · let q : ℝ := -(β * vstar + vstar ^ 3)
    have hΔ : Real.depressedCubicDiscriminant β q < 0 := by
      rw [Real.depressedCubicDiscriminant_def]
      have hq_eq : q = m ^ 3 * (|φ| + 2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2) + α vVal) := by
        simp only [q, hcub, cardanoInvWeight_def, cardanoLyapunovQ_def]
        ring
      have hB2 : (|β / m ^ 2| ^ ((3 : ℝ) / 2)) ^ 2 = |β / m ^ 2| ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      have hq2 : (2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2)) ^ 2 = 4 / 27 * |β / m ^ 2| ^ 3 := by
        calc
          (2 * √3 / 9 * |β / m ^ 2| ^ ((3 : ℝ) / 2)) ^ 2
              = 4 * (√3) ^ 2 / 81 * (|β / m ^ 2| ^ ((3 : ℝ) / 2)) ^ 2 := by ring
          _ = 4 * 3 / 81 * |β / m ^ 2| ^ 3 := by rw [Real.sq_sqrt (by norm_num), hB2]
          _ = 4 / 27 * |β / m ^ 2| ^ 3 := by ring
      have habs_div : 27 * m ^ 6 * (4 / 27 * |β / m ^ 2| ^ 3) = 4 * |β| ^ 3 := by
        rw [abs_div, div_pow, abs_pow]
        have hsq : |m| ^ 2 = m ^ 2 := sq_abs m
        calc
          27 * m ^ 6 * (4 / 27 * (|β| ^ 3 / (|m| ^ 2) ^ 3))
              = 27 * m ^ 6 * (4 / 27 * (|β| ^ 3 / (m ^ 2) ^ 3)) := by rw [hsq]
          _ = 4 * |β| ^ 3 := by field_simp [hm0]
      set A := |φ| + α vVal
      set B := |β / m ^ 2| ^ ((3 : ℝ) / 2)
      have hA : 0 < A := by positivity [abs_nonneg φ]
      have hB : 0 ≤ B := Real.rpow_nonneg (abs_nonneg _) _
      have habs3 : 0 ≤ β ^ 3 + |β| ^ 3 := by
        rw [← abs_pow]
        linarith [neg_abs_le (β ^ 3)]
      have hsum : 4 * β ^ 3 + 27 * q ^ 2 =
          4 * (β ^ 3 + |β| ^ 3) + 27 * m ^ 6 * A ^ 2 + 12 * √3 * m ^ 6 * A * B := by
        calc
          4 * β ^ 3 + 27 * q ^ 2
              = 4 * β ^ 3 + 27 * m ^ 6 * (A ^ 2 + 4 * √3 / 9 * A * B +
                  (2 * √3 / 9 * B) ^ 2) := by rw [hq_eq]; ring
          _ = 4 * β ^ 3 + 27 * m ^ 6 * (4 / 27 * |β / m ^ 2| ^ 3) +
                27 * m ^ 6 * A ^ 2 + 12 * √3 * m ^ 6 * A * B := by rw [hq2]; ring
          _ = 4 * (β ^ 3 + |β| ^ 3) + 27 * m ^ 6 * A ^ 2 + 12 * √3 * m ^ 6 * A * B := by
                rw [habs_div]; ring
      have hpos_term : 0 < 27 * m ^ 6 * A ^ 2 := by positivity
      have hnonneg_term : 0 ≤ 12 * √3 * m ^ 6 * A * B := by positivity [Real.sqrt_nonneg 3]
      linarith
    have hiff := Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ
    have hvstar_root : vstar = Real.cardanoRoot β q := by
      refine (hiff vstar).mp ?_
      rw [Real.depressedCubic_def]
      simp only [q]
      ring
    have hpoly_eq : v ^ 3 + β * v - β * vstar - vstar ^ 3 = Real.depressedCubic β q v := by
      rw [Real.depressedCubic_def]
      simp only [q]
      ring
    rw [hpoly_eq, hiff v, hvstar_root]
  · simp only [zero_mul, sub_zero, add_zero, sub_eq_zero]
    constructor
    · intro hv3
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective hv3
    · rintro rfl
      rfl

/-- Exact `ℝ≥0∞` representation of the Cardano--Lyapunov cost functional `J_c(u, v)` along any
asymptotically stabilizing CLF trajectory:
`J_c(u, v) = ofReal (2 * m * V (u 0)) + ∫⁻ t in Ioi 0, R_c(u t) * ofReal ((β u t * v t + v t ^ 3 -
  β u t * κ_c*(u t) - κ_c*(u t) ^ 3) ^ 2)`. -/
theorem cardanoCost_eq_add_excess {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hm : 2 ≤ m) (hV_nonneg : ∀ x, 0 ≤ V x) (hα_nonneg : ∀ r ≥ 0, 0 ≤ α r)
    {u : ℝ → E} {v : ℝ → ℝ}
    (htraj : IsCLFTrajectory V φ (fun x w ↦ β x * w + w ^ 3) u v)
    (hV_tendsto : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0))
    (hmφ : Measurable (fun t ↦ φ (u t)))
    (hmβ : Measurable (fun t ↦ β (u t))) (hmv : Measurable v)
    (hmαV : Measurable (fun t ↦ α (V (u t)))) :
    cardanoCost m V φ β α u v =
      ENNReal.ofReal (2 * m * V (u 0)) +
        ∫⁻ t in Ioi (0 : ℝ),
          invNonneg (cardanoInvWeight m (φ (u t)) (β (u t)) (V (u t)) α) *
            ENNReal.ofReal
              ((β (u t) * v t + v t ^ 3 -
                β (u t) * cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α -
                cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α ^ 3) ^ 2) := by
  have hm0 : m ≠ 0 := by linarith
  have hm_nonneg : 0 ≤ m := by linarith
  let L : E → ℝ → ℝ := fun x _ ↦ cardanoStateCost m (φ x) (β x) (V x) α
  let q : E → ℝ → ℝ := fun x w ↦ (β x + w ^ 2) ^ 2 * w ^ 2
  let Rinv : E → ℝ := fun x ↦ cardanoInvWeight m (φ x) (β x) (V x) α
  let E_ex : E → ℝ → ℝ := fun x w ↦
    (β x * w + w ^ 3 - β x * cardanoLyapunovOptKappa m (φ x) (β x) (V x) α -
      cardanoLyapunovOptKappa m (φ x) (β x) (V x) α ^ 3) ^ 2
  have hL_nn : ∀ x w, 0 ≤ L x w := fun x _ ↦
    cardanoStateCost_nonneg hm (hα_nonneg (V x) (hV_nonneg x))
  have hR_nn : ∀ x, 0 ≤ Rinv x := fun x ↦
    cardanoInvWeight_nonneg m (hα_nonneg (V x) (hV_nonneg x))
  have hq_nn : ∀ x w, 0 ≤ q x w := fun x w ↦ by positivity
  have hE_nn : ∀ x w, 0 ≤ E_ex x w := fun x w ↦ sq_nonneg _
  have hid : ∀ x w, 0 < Rinv x →
      L x w + (Rinv x)⁻¹ * q x w = -2 * m * (φ x + (β x * w + w ^ 3)) + (Rinv x)⁻¹ * E_ex x w := by
    intro x w hRx
    have hcub := cardanoLyapunovOptKappa_cubic_eq (φ := φ x) (β := β x) (vVal := V x)
      hm0 (hα_nonneg (V x) (hV_nonneg x))
    simp only [L, q, Rinv, E_ex] at hRx ⊢
    rw [cardanoStateCost_def]
    set R := cardanoInvWeight m (φ x) (β x) (V x) α
    set vs := cardanoLyapunovOptKappa m (φ x) (β x) (V x) α
    have hvs : β x * vs + vs ^ 3 = -m * R := hcub
    have halg : (β x * w + w ^ 3 - β x * vs - vs ^ 3) ^ 2 =
        (β x + w ^ 2) ^ 2 * w ^ 2 + m ^ 2 * R ^ 2 + 2 * m * (β x * w + w ^ 3) * R := by
      have h1 : β x * w + w ^ 3 - β x * vs - vs ^ 3 = β x * w + w ^ 3 + m * R := by linarith
      rw [h1]
      ring
    rw [halg]
    field_simp [hRx.ne']
    ring
  have hzero : ∀ x w, Rinv x = 0 →
      L x w = 0 ∧ (q x w = 0 → φ x + (β x * w + w ^ 3) = 0 ∧ E_ex x w = 0) ∧
        (0 < q x w → 0 < E_ex x w) := by
    intro x w hRx
    have hαx : 0 ≤ α (V x) := hα_nonneg (V x) (hV_nonneg x)
    have hQ0 : cardanoLyapunovQ (φ x) (β x / m ^ 2) (V x) α = 0 := by
      dsimp only [Rinv] at hRx
      rw [cardanoInvWeight_def] at hRx
      exact (mul_eq_zero.mp hRx).resolve_left (pow_ne_zero 2 hm0)
    have hφ0 : φ x = 0 := by
      have h1 : 0 ≤ 2 * √3 / 9 * |β x / m ^ 2| ^ ((3 : ℝ) / 2) := by positivity
      have hle : |φ x| ≤ 0 := by
        rw [cardanoLyapunovQ_def] at hQ0
        linarith
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hβ0 : β x = 0 := by
      have h1 : 0 ≤ |β x / m ^ 2| ^ ((3 : ℝ) / 2) := by positivity
      have h2 : 2 * √3 / 9 * |β x / m ^ 2| ^ ((3 : ℝ) / 2) ≤ 0 := by
        rw [cardanoLyapunovQ_def] at hQ0
        linarith [abs_nonneg (φ x)]
      have h3 : |β x / m ^ 2| ^ ((3 : ℝ) / 2) ≤ 0 := by
        nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
      have h4 : |β x / m ^ 2| ^ ((3 : ℝ) / 2) = 0 := le_antisymm h3 h1
      rw [Real.rpow_eq_zero (abs_nonneg _) (by norm_num)] at h4
      exact (div_eq_zero_iff.mp (abs_eq_zero.mp h4)).resolve_right (pow_ne_zero 2 hm0)
    have hαV0 : α (V x) = 0 := by
      rw [cardanoLyapunovQ_def, hφ0, hβ0] at hQ0
      simpa using hQ0
    have hvs0 : cardanoLyapunovOptKappa m (φ x) (β x) (V x) α = 0 := by
      rw [cardanoLyapunovOptKappa_def, cardanoLyapunovKappa_def, hQ0, hβ0, zero_div,
        Real.cardanoRoot_eq_zero_of_q_eq_zero le_rfl, mul_zero]
    refine ⟨?_, ?_, ?_⟩
    · change cardanoStateCost m (φ x) (β x) (V x) α = 0
      rw [cardanoStateCost_def, show cardanoInvWeight m (φ x) (β x) (V x) α = 0 from hRx, hφ0]
      ring
    · intro hq0
      have hw0 : w = 0 := by
        simp only [q, hβ0, zero_add] at hq0
        rcases mul_eq_zero.mp hq0 with h | h
        · exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero h)
        · exact eq_zero_of_pow_eq_zero h
      refine ⟨by simp [hφ0, hβ0, hw0], ?_⟩
      dsimp only [E_ex]
      rw [hvs0, hβ0, hw0]
      norm_num
    · intro hqpos
      have hw_ne : w ≠ 0 := by
        rintro rfl
        simp [q] at hqpos
      have hE_eq : E_ex x w = (w ^ 3) ^ 2 := by
        dsimp only [E_ex]
        rw [hvs0, hβ0]
        ring_nf
      rw [hE_eq]
      exact sq_pos_of_ne_zero (pow_ne_zero 3 hw_ne)
  have hmφ_abs : Measurable (fun t ↦ |φ (u t)|) := continuous_abs.measurable.comp hmφ
  have hmR : Measurable (fun t ↦ Rinv (u t)) := by
    simp only [Rinv, cardanoInvWeight_def, cardanoLyapunovQ_def]
    exact measurable_const.mul
      ((hmφ_abs.add (measurable_const.mul
        ((continuous_abs.measurable.comp (hmβ.div_const (m ^ 2))).pow measurable_const))).add hmαV)
  have hmL : Measurable (fun t ↦ L (u t) (v t)) := by
    simp only [L, cardanoStateCost_def]
    exact (measurable_const.mul hmR).sub (measurable_const.mul (hmφ.sub hmR))
  have hmq : Measurable (fun t ↦ q (u t) (v t)) := by
    simp only [q]
    exact ((hmβ.add (hmv.pow_const 2)).pow_const 2).mul (hmv.pow_const 2)
  have hm_opt : Measurable (fun t ↦
      cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) := by
    simp only [cardanoLyapunovOptKappa_def, cardanoLyapunovKappa_def, cardanoLyapunovQ_def]
    have hq_meas : Measurable (fun t ↦
        |φ (u t)| + 2 * √3 / 9 * |β (u t) / m ^ 2| ^ ((3 : ℝ) / 2) + α (V (u t))) :=
      (hmφ_abs.add (measurable_const.mul
        ((continuous_abs.measurable.comp (hmβ.div_const (m ^ 2))).pow measurable_const))).add hmαV
    exact measurable_const.mul
      (Real.continuous_cardanoRoot.measurable.comp ((hmβ.div_const (m ^ 2)).prodMk hq_meas))
  have hmE : Measurable (fun t ↦ E_ex (u t) (v t)) := by
    simp only [E_ex]
    exact ((((hmβ.mul hmv).add (hmv.pow_const 3)).sub (hmβ.mul hm_opt)).sub
      (hm_opt.pow_const 3)).pow_const 2
  rw [cardanoCost_def]
  simpa only [cardanoStageCost_def] using
    lintegral_cost_eq_of_isCLFTrajectory hm_nonneg hL_nn hR_nn hq_nn hE_nn hid hzero
      htraj (fun t _ ↦ hV_nonneg (u t)) hV_tendsto hmL hmR hmq hmE

/-- **Inverse optimality of `cardanoLyapunovOptKappa`**: every asymptotically stabilizing CLF
trajectory `(u, v)` has cost at least `ENNReal.ofReal (2 * m * V (u 0))`, and the feedback
`v t = cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α` achieves this minimum. -/
theorem cardanoCost_minimal {E : Type*} (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hm : 2 ≤ m) (hV_nonneg : ∀ x, 0 ≤ V x) (hα_nonneg : ∀ r ≥ 0, 0 ≤ α r)
    {u : ℝ → E} {v : ℝ → ℝ}
    (htraj : IsCLFTrajectory V φ (fun x w ↦ β x * w + w ^ 3) u v)
    (hV_tendsto : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0))
    (hmφ : Measurable (fun t ↦ φ (u t)))
    (hmβ : Measurable (fun t ↦ β (u t))) (hmv : Measurable v)
    (hmαV : Measurable (fun t ↦ α (V (u t)))) :
    ENNReal.ofReal (2 * m * V (u 0)) ≤ cardanoCost m V φ β α u v ∧
      ((∀ t ∈ Ioi (0 : ℝ), v t = cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) →
        cardanoCost m V φ β α u v = ENNReal.ofReal (2 * m * V (u 0))) := by
  have hid := cardanoCost_eq_add_excess m V φ β α hm hV_nonneg hα_nonneg htraj hV_tendsto
    hmφ hmβ hmv hmαV
  refine ⟨hid ▸ le_self_add, fun hfb ↦ ?_⟩
  rw [hid]
  have hzero : ∫⁻ t in Ioi (0 : ℝ),
      invNonneg (cardanoInvWeight m (φ (u t)) (β (u t)) (V (u t)) α) *
        ENNReal.ofReal
          ((β (u t) * v t + v t ^ 3 -
            β (u t) * cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α -
            cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α ^ 3) ^ 2) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ ?_
    rw [hfb t ht]
    simp
  rw [hzero, add_zero]

/-- **Uniqueness of the Cardano--Lyapunov minimizer**: when `V x > 0` for `x ≠ 0` and
`α ∈ ODE.IsClassKInf`, an asymptotically stabilizing CLF trajectory `(u, v)` attains the minimum
cost `ENNReal.ofReal (2 * m * V (u 0))` if and only if `v t = κ_c*(u t)` Lebesgue-almost everywhere
on `(0, ∞)` (assuming `β 0 = 0`). -/
theorem cardanoCost_eq_iff_ae_eq {E : Type*} [Zero E] (m : ℝ) (V φ β : E → ℝ) (α : ℝ → ℝ)
    (hm : 2 ≤ m) (hV_pos : ∀ x ≠ 0, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hβ0 : β 0 = 0) (hα : ODE.IsClassKInf α)
    {u : ℝ → E} {v : ℝ → ℝ}
    (htraj : IsCLFTrajectory V φ (fun x w ↦ β x * w + w ^ 3) u v)
    (hV_tendsto : Tendsto (fun t ↦ V (u t)) atTop (𝓝 0))
    (hmφ : Measurable (fun t ↦ φ (u t)))
    (hmβ : Measurable (fun t ↦ β (u t))) (hmv : Measurable v)
    (hmαV : Measurable (fun t ↦ α (V (u t)))) :
    cardanoCost m V φ β α u v = ENNReal.ofReal (2 * m * V (u 0)) ↔
      ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        v t = cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α := by
  have hα_nn : ∀ r ≥ 0, 0 ≤ α r := fun _ hr ↦ hα.isClassK.nonneg hr
  rw [cardanoCost_eq_add_excess m V φ β α hm hV_nonneg hα_nn htraj hV_tendsto
    hmφ hmβ hmv hmαV]
  nth_rw 2 [← add_zero (ENNReal.ofReal (2 * m * V (u 0)))]
  rw [ENNReal.add_right_inj ENNReal.ofReal_ne_top]
  have hmφ_abs : Measurable (fun t ↦ |φ (u t)|) := continuous_abs.measurable.comp hmφ
  have hm_opt : Measurable (fun t ↦
      cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α) := by
    simp only [cardanoLyapunovOptKappa_def, cardanoLyapunovKappa_def, cardanoLyapunovQ_def]
    have hq_meas : Measurable (fun t ↦
        |φ (u t)| + 2 * √3 / 9 * |β (u t) / m ^ 2| ^ ((3 : ℝ) / 2) + α (V (u t))) :=
      (hmφ_abs.add (measurable_const.mul
        ((continuous_abs.measurable.comp (hmβ.div_const (m ^ 2))).pow measurable_const))).add hmαV
    exact measurable_const.mul
      (Real.continuous_cardanoRoot.measurable.comp ((hmβ.div_const (m ^ 2)).prodMk hq_meas))
  have hm_ex : Measurable (fun t ↦
      invNonneg (cardanoInvWeight m (φ (u t)) (β (u t)) (V (u t)) α) *
        ENNReal.ofReal
          ((β (u t) * v t + v t ^ 3 -
            β (u t) * cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α -
            cardanoLyapunovOptKappa m (φ (u t)) (β (u t)) (V (u t)) α ^ 3) ^ 2)) := by
    have hmR : Measurable (fun t ↦ cardanoInvWeight m (φ (u t)) (β (u t)) (V (u t)) α) := by
      simp only [cardanoInvWeight_def, cardanoLyapunovQ_def]
      exact measurable_const.mul
        ((hmφ_abs.add (measurable_const.mul
          ((continuous_abs.measurable.comp (hmβ.div_const (m ^ 2))).pow measurable_const))).add
          hmαV)
    exact (measurable_invNonneg hmR).mul (ENNReal.measurable_ofReal.comp
      (((((hmβ.mul hmv).add (hmv.pow_const 3)).sub (hmβ.mul hm_opt)).sub
        (hm_opt.pow_const 3)).pow_const 2))
  rw [lintegral_eq_zero_iff hm_ex]
  refine eventually_congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  simp only [Pi.zero_apply]
  have hR_pos : 0 < invNonneg (cardanoInvWeight m (φ (u t)) (β (u t)) (V (u t)) α) :=
    invNonneg_pos _
  rw [mul_eq_zero, or_iff_right hR_pos.ne', ENNReal.ofReal_eq_zero,
    sq_nonpos_iff]
  have hpos : 0 < α (V (u t)) ∨ β (u t) = 0 := by
    by_cases hut : u t = 0
    · exact Or.inr (hut ▸ hβ0)
    · exact Or.inl (hα.isClassK.pos (hV_pos (u t) hut))
  rw [add_comm (β (u t) * v t) (v t ^ 3)]
  exact depressedCubic_cardano_eq_zero_iff (φ := φ (u t)) hm (hα_nn _ (hV_nonneg _)) hpos (v t)

end CardanoLyapunov

end Dynamics
