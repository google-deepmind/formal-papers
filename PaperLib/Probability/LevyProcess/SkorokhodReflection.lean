module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Cadlag

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Pathwise Skorokhod Reflection, First-Upcrossing Times, and Boundary Integral Equations

Deterministic Skorokhod reflection at $0$ for càdlàg paths on $[0, \infty)$, left-limit supremum
formulas, Stieltjes Skorokhod existence/uniqueness, first-upcrossing times, and storage/inventory
boundary integral equations.

## Main declarations

- `leftLim0`, `skorokhodRegulator`, `skorokhodReflect`, `stieltjesOfNonnegMono`,
  `IsSkorokhodSolution`, `isSkorokhodSolution_skorokhodReflect`,
  `eq_skorokhodReflect_of_isSkorokhodSolution`, `firstUpCrossing`, `sSup_gt_iff_firstUpCrossing_lt`,
  `zeroLevelIndicator`, `IsStorageIntegralSolution`, `IsInventoryStieltjesSolution`,
  `IsInventoryNetDeficitSolution`, `inventoryRegulator_jump_eq`,
  `inventoryRegulator_eq_tsum_overshoot_of_pureJump`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Càdlàg Helpers, Left Limits, and Skorokhod Reflection -/

section SkorokhodReflection

private lemma continuousWithinAt_Ici_of_isCadlag {y : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) {t : ℝ} (ht : 0 ≤ t) : ContinuousWithinAt y (Ici t) t := by
  let t₀ : ℝ≥0 := Real.toNNReal t
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ y s) (Ici t₀) t₀ := by
    rw [← Ioi_union_left, continuousWithinAt_union]
    exact ⟨hy.isRightContinuous t₀, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, t₀, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

private lemma isBounded_image_Icc_of_isCadlag {y : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) (t : ℝ) : Bornology.IsBounded (y '' Icc 0 t) := by
  by_cases ht : 0 ≤ t
  · rw [show y '' Icc 0 t = (fun s : ℝ≥0 ↦ y s) '' Icc 0 ⟨t, ht⟩ from ext fun _ ↦
      ⟨fun ⟨s, hs, h⟩ ↦ ⟨⟨s, hs.1⟩, ⟨hs.1, hs.2⟩, h⟩,
        fun ⟨s, hs, h⟩ ↦ ⟨s, ⟨s.val_nonneg, hs.2⟩, h⟩⟩]
    exact isBounded_image_of_isCadlag_of_isCompact hy isCompact_Icc
  · rw [Icc_eq_empty ht, image_empty]; exact Bornology.isBounded_empty

private lemma isCadlag_of_monotoneOn_rightContinuous {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Ici 0)) (hrc : ∀ t ≥ 0, ContinuousWithinAt f (Ici t) t) :
    IsCadlag (fun t : ℝ≥0 ↦ f t) := by
  let F : StieltjesFunction ℝ :=
    { toFun := fun t ↦ f (max t 0)
      mono' := fun _ _ hab ↦ hmono (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hab)
      right_continuous' := fun t ↦ ContinuousWithinAt.comp (g := f) (f := fun s : ℝ ↦ max s 0)
        (hrc (max t 0) (le_max_right _ _)) (continuous_id.max continuous_const).continuousWithinAt
        fun _ hs ↦ max_le_max_right 0 hs }
  refine ⟨fun a ↦ (hrc a a.val_nonneg).comp NNReal.continuous_coe.continuousWithinAt
      fun _ h ↦ h.le,
    fun a ↦ ⟨Function.leftLim F a, ?_⟩⟩
  rcases eq_or_lt_of_le a.val_nonneg with ha0 | _
  · have ha : a = 0 := Nonneg.val_inj.mp ha0.symm; subst ha; simp [nhdsWithin]
  · exact ((F.mono.tendsto_leftLim (a : ℝ)).comp (tendsto_nhdsWithin_iff.mpr
      ⟨NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun _ h ↦ h⟩)).congr'
      (Eventually.of_forall fun x ↦ show f (max (x : ℝ) 0) = f (x : ℝ) by simp)

/-- Left limit $y^-(\tau)$: $y(0)$ for $\tau \le 0$ and $\lim_{s \uparrow \tau} y(s)$ otherwise. -/
noncomputable def leftLim0 (y : ℝ → ℝ) (τ : ℝ) : ℝ := if τ ≤ 0 then y 0 else limUnder (𝓝[<] τ) y

lemma leftLim0_def (y : ℝ → ℝ) :
    leftLim0 y = fun τ ↦ if τ ≤ 0 then y 0 else limUnder (𝓝[<] τ) y := rfl

@[simp, grind =] lemma leftLim0_apply (y : ℝ → ℝ) (τ : ℝ) :
    leftLim0 y τ = if τ ≤ 0 then y 0 else limUnder (𝓝[<] τ) y := rfl

lemma leftLim0_of_nonpos (y : ℝ → ℝ) {τ : ℝ} (hτ : τ ≤ 0) : leftLim0 y τ = y 0 := by simp [hτ]

lemma leftLim0_of_pos (y : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    leftLim0 y τ = limUnder (𝓝[<] τ) y := by simp [not_le.mpr hτ]

lemma leftLim0_eq_of_tendsto {y : ℝ → ℝ} {τ l : ℝ} (hτ : 0 < τ)
    (hl : Tendsto y (𝓝[<] τ) (𝓝 l)) : leftLim0 y τ = l := by
  have : (𝓝[<] τ).NeBot := nhdsWithin_Iio_neBot le_rfl; rw [leftLim0_of_pos y hτ, hl.limUnder_eq]

lemma tendsto_leftLim0_of_isCadlag {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t))
    {τ : ℝ} (hτ : 0 < τ) : Tendsto y (𝓝[<] τ) (𝓝 (leftLim0 y τ)) := by
  obtain ⟨l, hl⟩ := hy.tendsto_nhdsLT (Real.toNNReal τ)
  have h1 : Tendsto y (𝓝[<] τ) (𝓝 l) := (hl.comp (tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_real_toNNReal.tendsto τ).mono_left nhdsWithin_le_nhds, by
      filter_upwards [Ioo_mem_nhdsLT hτ] with s hs
      exact (Real.toNNReal_lt_toNNReal_iff hτ).mpr hs.2⟩)).congr' (by
    filter_upwards [Ioo_mem_nhdsLT hτ] with s hs; simp [Real.coe_toNNReal s hs.1.le])
  rwa [leftLim0_eq_of_tendsto hτ h1]

lemma leftLim0_eq_leftLim_of_isCadlag {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t))
    {τ : ℝ} (hτ : 0 < τ) : leftLim0 y τ = Function.leftLim y τ :=
  have : (𝓝[<] τ).NeBot := nhdsWithin_Iio_neBot le_rfl
  (leftLim_eq_of_tendsto (tendsto_leftLim0_of_isCadlag hy hτ)).symm

/-- Skorokhod regulator at $0$: $I(t) = \max(0, -(\inf_{s \in [0, t]} y(s) + z_0))$. -/
noncomputable def skorokhodRegulator (z₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  max 0 (-(sInf (y '' Icc 0 t) + z₀))

lemma skorokhodRegulator_def (z₀ : ℝ) (y : ℝ → ℝ) :
    skorokhodRegulator z₀ y = fun t ↦ max 0 (-(sInf (y '' Icc 0 t) + z₀)) := rfl

@[simp, grind =] lemma skorokhodRegulator_apply (z₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    skorokhodRegulator z₀ y t = max 0 (-(sInf (y '' Icc 0 t) + z₀)) := rfl

/-- Skorokhod reflected path on $[0, \infty)$: $Z(t) = z_0 + y(t) + I(t)$. -/
noncomputable def skorokhodReflect (z₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  z₀ + y t + skorokhodRegulator z₀ y t

lemma skorokhodReflect_def (z₀ : ℝ) (y : ℝ → ℝ) :
    skorokhodReflect z₀ y = fun t ↦ z₀ + y t + skorokhodRegulator z₀ y t := rfl

@[simp, grind =] lemma skorokhodReflect_apply (z₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    skorokhodReflect z₀ y t = z₀ + y t + skorokhodRegulator z₀ y t := rfl

lemma skorokhodRegulator_nonneg (z₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    0 ≤ skorokhodRegulator z₀ y t := le_max_left _ _

lemma skorokhodRegulator_zero {z₀ : ℝ} {y : ℝ → ℝ} (hz₀ : 0 ≤ z₀) (hy0 : y 0 = 0) :
    skorokhodRegulator z₀ y 0 = 0 := by simp [hy0, hz₀]

lemma skorokhodReflect_zero {z₀ : ℝ} {y : ℝ → ℝ} (hz₀ : 0 ≤ z₀) (hy0 : y 0 = 0) :
    skorokhodReflect z₀ y 0 = z₀ := by
  rw [skorokhodReflect_apply, skorokhodRegulator_zero hz₀ hy0, hy0, add_zero, add_zero]

private lemma neg_sInf_add_le_skorokhodRegulator (z₀ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    -(sInf (y '' Icc 0 t) + z₀) ≤ skorokhodRegulator z₀ y t := le_max_right _ _

/-- For càdlàg $y$, `skorokhodReflect z₀ y t ≥ 0` for all $t \ge 0$. -/
theorem skorokhodReflect_nonneg (z₀ : ℝ) {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t))
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ skorokhodReflect z₀ y t := by
  have := csInf_le (isBounded_image_Icc_of_isCadlag hy t).bddBelow ⟨t, right_mem_Icc.mpr ht, rfl⟩
  rw [skorokhodReflect_apply]; linarith [neg_sInf_add_le_skorokhodRegulator z₀ y t]

/-- For càdlàg $y$, `skorokhodRegulator z₀ y` is nondecreasing on $[0, \infty)$. -/
theorem monotoneOn_skorokhodRegulator (z₀ : ℝ) {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) :
    MonotoneOn (skorokhodRegulator z₀ y) (Ici 0) := fun _ hs _ _ hst ↦ max_le_max_left 0 (by
  linarith [csInf_le_csInf (isBounded_image_Icc_of_isCadlag hy _).bddBelow
    ((nonempty_Icc.mpr hs).image y) (image_mono (Icc_subset_Icc_right hst))])

/-- Minimality of `skorokhodRegulator` among monotone regulators keeping $z_0 + y + I \ge 0$. -/
theorem skorokhodRegulator_le_of_nonneg {z₀ : ℝ} {y I : ℝ → ℝ} (hI0 : I 0 = 0)
    (hmono : MonotoneOn I (Ici 0)) (hnn : ∀ s ≥ 0, 0 ≤ z₀ + y s + I s) {t : ℝ} (ht : 0 ≤ t) :
    skorokhodRegulator z₀ y t ≤ I t := max_le (hI0 ▸ hmono le_rfl ht ht) (by
  have : -(I t + z₀) ≤ sInf (y '' Icc 0 t) := le_csInf ((nonempty_Icc.mpr ht).image y)
    fun _ ⟨s, hs, h⟩ ↦ h ▸ by linarith [hnn s hs.1, hmono hs.1 ht hs.2]
  linarith)

/-- For càdlàg $y$, `skorokhodRegulator z₀ y` is càdlàg on $[0, \infty)$. -/
theorem isCadlag_skorokhodRegulator (z₀ : ℝ) {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) :
    IsCadlag (fun t : ℝ≥0 ↦ skorokhodRegulator z₀ y t) := by
  refine isCadlag_of_monotoneOn_rightContinuous (monotoneOn_skorokhodRegulator z₀ hy) fun t ht ↦
    ((continuous_const.max (continuous_id.add continuous_const).neg).tendsto _).comp
      (Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_Ici_of_isCadlag hy ht) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
  have hbdd := (isBounded_image_Icc_of_isCadlag hy t).bddBelow
  have hle := csInf_le_csInf (isBounded_image_Icc_of_isCadlag hy u).bddBelow
    ((nonempty_Icc.mpr ht).image y) (image_mono (Icc_subset_Icc_right hu))
  have hge : sInf (y '' Icc 0 t) - ε / 2 ≤ sInf (y '' Icc 0 u) :=
    le_csInf ((nonempty_Icc.mpr (ht.trans hu)).image y) fun _ ⟨r, hr, h⟩ ↦ h ▸
      (le_or_gt r t).elim (fun hrt ↦ by linarith [csInf_le hbdd ⟨r, ⟨hr.1, hrt⟩, rfl⟩]) fun htr ↦ by
        have hd := abs_lt.mp <| Real.dist_eq (y r) (y t) ▸ hc htr.le (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htr.le)]
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu)] at hdist; linarith [hr.2])
        linarith [hd.1, csInf_le hbdd ⟨t, right_mem_Icc.mpr ht, rfl⟩]
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith

/-- For càdlàg $y$, `skorokhodReflect z₀ y` is càdlàg on $[0, \infty)$. -/
theorem isCadlag_skorokhodReflect (z₀ : ℝ) {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) :
    IsCadlag (fun t : ℝ≥0 ↦ skorokhodReflect z₀ y t) :=
  (IsCadlag.const.add hy).add (isCadlag_skorokhodRegulator z₀ hy)

/-- Jump recursion at $t > 0$: $I(t) = \max(I(t-), -(y(t) + z_0))$. -/
theorem skorokhodRegulator_eq_max_leftLim0 (z₀ : ℝ) {y : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) {t : ℝ} (ht : 0 < t) :
    skorokhodRegulator z₀ y t = max (leftLim0 (skorokhodRegulator z₀ y) t) (-(y t + z₀)) := by
  have hIc := isCadlag_skorokhodRegulator z₀ hy; have hIm := monotoneOn_skorokhodRegulator z₀ hy
  have : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot le_rfl
  refine le_antisymm (max_le ((ge_of_tendsto (tendsto_leftLim0_of_isCadlag hIc ht)
      (Eventually.of_forall (skorokhodRegulator_nonneg z₀ y))).trans (le_max_left _ _)) (by
    have : -max (leftLim0 (skorokhodRegulator z₀ y) t) (-(y t + z₀)) - z₀ ≤ sInf (y '' Icc 0 t) :=
      le_csInf ((nonempty_Icc.mpr ht.le).image y) fun _ ⟨s, hs, h⟩ ↦ h ▸
        (eq_or_lt_of_le hs.2).elim (fun hst ↦ by
          rw [hst]; linarith [le_max_right (leftLim0 (skorokhodRegulator z₀ y) t) (-(y t + z₀))])
          fun hst ↦ by
            have := ge_of_tendsto (tendsto_leftLim0_of_isCadlag hIc ht) (by
              filter_upwards [Ioo_mem_nhdsLT hst] with u hu
              exact hIm hs.1 (hs.1.trans hu.1.le) hu.1.le)
            have := csInf_le (isBounded_image_Icc_of_isCadlag hy s).bddBelow
              ⟨s, right_mem_Icc.mpr hs.1, rfl⟩
            linarith [neg_sInf_add_le_skorokhodRegulator z₀ y s,
              le_max_left (leftLim0 (skorokhodRegulator z₀ y) t) (-(y t + z₀))]
    linarith)) (max_le (le_of_tendsto (tendsto_leftLim0_of_isCadlag hIc ht) (by
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs; exact hIm hs.1.le ht.le hs.2.le)) (by
    have := csInf_le (isBounded_image_Icc_of_isCadlag hy t).bddBelow
      ⟨t, right_mem_Icc.mpr ht.le, rfl⟩
    linarith [neg_sInf_add_le_skorokhodRegulator z₀ y t]))

private lemma sSup_sub_eq_sub_sInf {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t))
    {t : ℝ} (ht : 0 ≤ t) : sSup ((fun s ↦ y t - y s) '' Icc 0 t) = y t - sInf (y '' Icc 0 t) := by
  have hbdd := (isBounded_image_Icc_of_isCadlag hy t).bddBelow
  have hsup : BddAbove ((fun s ↦ y t - y s) '' Icc 0 t) :=
    ⟨y t - sInf (y '' Icc 0 t), fun _ ⟨s, hs, h⟩ ↦ h ▸ by linarith [csInf_le hbdd ⟨s, hs, rfl⟩]⟩
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, h⟩ ↦
    h ▸ by linarith [csInf_le hbdd ⟨s, hs, rfl⟩]) (by
    have : y t - sSup ((fun s ↦ y t - y s) '' Icc 0 t) ≤ sInf (y '' Icc 0 t) :=
      le_csInf ((nonempty_Icc.mpr ht).image y) fun _ ⟨s, hs, h⟩ ↦
        h ▸ by linarith [le_csSup hsup ⟨s, hs, rfl⟩]
    linarith)

/-- Zero-initial identity: `skorokhodReflect 0 y t = sSup ((fun s ↦ y t - y s) '' Icc 0 t)`. -/
theorem skorokhodReflect_zero_init_eq_sSup {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t))
    (hy0 : y 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    skorokhodReflect 0 y t = sSup ((fun s ↦ y t - y s) '' Icc 0 t) := by
  have hinf := (csInf_le (isBounded_image_Icc_of_isCadlag hy t).bddBelow
    ⟨0, left_mem_Icc.mpr ht, rfl⟩).trans_eq hy0
  rw [skorokhodReflect_apply, skorokhodRegulator_apply, zero_add, add_zero,
    max_eq_right (neg_nonneg.mpr hinf), sSup_sub_eq_sub_sInf hy ht]; ring

private lemma sSup_sub_leftLim0_eq_sub_sInf {y : ℝ → ℝ} (hy : IsCadlag (fun t : ℝ≥0 ↦ y t))
    {t : ℝ} (ht : 0 ≤ t) (hjump : leftLim0 y t ≤ y t) :
    sSup ((fun τ ↦ y t - leftLim0 y τ) '' Icc 0 t) = y t - sInf (y '' Icc 0 t) := by
  have hbdd := (isBounded_image_Icc_of_isCadlag hy t).bddBelow
  have hinf : ∀ τ ∈ Icc 0 t, sInf (y '' Icc 0 t) ≤ leftLim0 y τ := fun τ hτ ↦
    (eq_or_lt_of_le hτ.1).elim (fun h ↦ by
      rw [← h, leftLim0_of_nonpos y le_rfl]; exact csInf_le hbdd ⟨0, left_mem_Icc.mpr ht, rfl⟩)
      fun hτp ↦ have : (𝓝[<] τ).NeBot := nhdsWithin_Iio_neBot le_rfl
        ge_of_tendsto (tendsto_leftLim0_of_isCadlag hy hτp) (by
          filter_upwards [Ioo_mem_nhdsLT hτp] with u hu
          exact csInf_le hbdd ⟨u, ⟨hu.1.le, hu.2.le.trans hτ.2⟩, rfl⟩)
  have hsup : BddAbove ((fun τ ↦ y t - leftLim0 y τ) '' Icc 0 t) :=
    ⟨y t - sInf (y '' Icc 0 t), fun _ ⟨τ, hτ, h⟩ ↦ h ▸ by linarith [hinf τ hτ]⟩
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr ht).image _) fun _ ⟨τ, hτ, h⟩ ↦
    h ▸ by linarith [hinf τ hτ]) (sSup_sub_eq_sub_sInf hy ht ▸
    csSup_le ((nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, h⟩ ↦ h ▸
      (eq_or_lt_of_le hs.2).elim (fun hst ↦ by
        subst hst; exact (by linarith : y s - y s ≤ y s - leftLim0 y s).trans
          (le_csSup hsup ⟨s, hs, rfl⟩)) fun hst ↦ le_of_forall_pos_lt_add fun ε hε ↦ by
        obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
          (continuousWithinAt_Ici_of_isCadlag hy hs.1) (ε / 2) (half_pos hε)
        let τ : ℝ := min t (s + δ / 2); have hs_lt : s < τ := lt_min hst (by linarith)
        have hτp : 0 < τ := hs.1.trans_lt hs_lt
        have : (𝓝[<] τ).NeBot := nhdsWithin_Iio_neBot le_rfl
        have hlim : leftLim0 y τ ≤ y s + ε / 2 :=
          le_of_tendsto (tendsto_leftLim0_of_isCadlag hy hτp) (by
            filter_upwards [Ioo_mem_nhdsLT hs_lt] with u hu
            have hd := abs_lt.mp <| Real.dist_eq (y u) (y s) ▸ hc hu.1.le (by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
              linarith [hu.2.trans_le (min_le_right t (s + δ / 2))])
            linarith [hd.2])
        have hmem := le_csSup hsup ⟨τ, ⟨hτp.le, min_le_left _ _⟩, rfl⟩
        dsimp only at hmem; linarith)

private lemma skorokhodReflect_eq_max_sSup_sub_leftLim0_of_leftLim0_le (z₀ : ℝ) {y : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) {t : ℝ} (ht : 0 ≤ t) (hjump : leftLim0 y t ≤ y t) :
    skorokhodReflect z₀ y t = max (sSup ((fun τ ↦ y t - leftLim0 y τ) '' Icc 0 t)) (z₀ + y t) := by
  rw [sSup_sub_leftLim0_eq_sub_sInf hy ht hjump, skorokhodReflect_apply, skorokhodRegulator_apply]
  rcases le_total 0 (-(sInf (y '' Icc 0 t) + z₀)) with hle | hge
  · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hge, add_zero, max_eq_right (by linarith)]

/-- Left-limit supremum formula when $y$ has no negative jumps on $(0, t]$. -/
theorem skorokhodReflect_eq_max_sSup_sub_leftLim0_of_noNegJump (z₀ : ℝ) {y : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) {t : ℝ} (ht : 0 ≤ t)
    (hjump : ∀ τ ∈ Ioc 0 t, leftLim0 y τ ≤ y τ) :
    skorokhodReflect z₀ y t = max (sSup ((fun τ ↦ y t - leftLim0 y τ) '' Icc 0 t)) (z₀ + y t) :=
  skorokhodReflect_eq_max_sSup_sub_leftLim0_of_leftLim0_le z₀ hy ht <|
    (eq_or_lt_of_le ht).elim (fun h ↦ by subst h; simp) (fun h ↦ hjump t ⟨h, le_rfl⟩)

/-- Left-limit supremum formula for any càdlàg $y$ when `leftLim0 y t = y t`. -/
theorem skorokhodReflect_eq_max_sSup_sub_leftLim0_of_leftLim_eq (z₀ : ℝ) {y : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) {t : ℝ} (ht : 0 ≤ t) (hlim : leftLim0 y t = y t) :
    skorokhodReflect z₀ y t = max (sSup ((fun τ ↦ y t - leftLim0 y τ) '' Icc 0 t)) (z₀ + y t) :=
  skorokhodReflect_eq_max_sSup_sub_leftLim0_of_leftLim0_le z₀ hy ht hlim.le

/-- Left-limit supremum identity when $\inf_{s \in [0, t]} y(s) + z_0 \le 0$ and
$y^-(t) \le y(t)$. -/
theorem skorokhodReflect_eq_sSup_sub_leftLim0_of_sInf_add_nonpos (z₀ : ℝ) {y : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) {t : ℝ} (ht : 0 ≤ t) (hjump : leftLim0 y t ≤ y t)
    (hempty : sInf (y '' Icc 0 t) + z₀ ≤ 0) :
    skorokhodReflect z₀ y t = sSup ((fun τ ↦ y t - leftLim0 y τ) '' Icc 0 t) := by
  rw [skorokhodReflect_eq_max_sSup_sub_leftLim0_of_leftLim0_le z₀ hy ht hjump,
    sSup_sub_leftLim0_eq_sub_sInf hy ht hjump]; exact max_eq_left (by linarith)

end SkorokhodReflection

/-! ### Canonical Skorokhod Reflection Problem — Existence & Uniqueness -/

section SkorokhodProblem

section StieltjesNonneg
variable (I : ℝ → ℝ) (h0 : I 0 = 0) (hmono : MonotoneOn I (Ici 0))
  (hrc : ∀ t ≥ 0, ContinuousWithinAt I (Ici t) t)

/-- Extend monotone right-continuous $I$ on $[0, \infty)$ with $I(0) = 0$ by $0$ on
$(-\infty, 0)$. -/
noncomputable def stieltjesOfNonnegMono : StieltjesFunction ℝ where
  toFun t := if 0 ≤ t then I t else 0
  mono' a b hab := by
    dsimp only; split_ifs with ha hb hb
    · exact hmono ha hb hab
    · exact absurd (ha.trans hab) hb
    · exact h0 ▸ hmono le_rfl hb hb
    · exact le_rfl
  right_continuous' t := by
    have h : (fun s : ℝ ↦ if 0 ≤ s then I s else 0) = fun s ↦ I (max s 0) := funext fun s ↦ by
      split_ifs with hs; · rw [max_eq_left hs]
      · rw [max_eq_right (le_of_not_ge hs), h0]
    exact h ▸ ContinuousWithinAt.comp (g := I) (f := fun s : ℝ ↦ max s 0)
      (hrc (max t 0) (le_max_right _ _)) (continuous_id.max continuous_const).continuousWithinAt
      fun _ hs ↦ max_le_max_right 0 hs

@[simp, grind =] lemma stieltjesOfNonnegMono_apply (t : ℝ) :
    stieltjesOfNonnegMono I h0 hmono hrc t = if 0 ≤ t then I t else 0 := rfl

lemma stieltjesOfNonnegMono_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    stieltjesOfNonnegMono I h0 hmono hrc t = I t := by simp [ht]

lemma stieltjesOfNonnegMono_of_neg {t : ℝ} (ht : t < 0) :
    stieltjesOfNonnegMono I h0 hmono hrc t = 0 := by simp [not_le.mpr ht]
end StieltjesNonneg

private lemma leftLim_stieltjesOfNonnegMono {I : ℝ → ℝ} (h0 : I 0 = 0)
    (hmono : MonotoneOn I (Ici 0)) (hcad : IsCadlag (fun t : ℝ≥0 ↦ I t)) {u : ℝ} (hu : 0 < u) :
    Function.leftLim (stieltjesOfNonnegMono I h0 hmono
      fun _ ht ↦ continuousWithinAt_Ici_of_isCadlag hcad ht) u = leftLim0 I u :=
  have : (𝓝[<] u).NeBot := nhdsWithin_Iio_neBot le_rfl
  leftLim_eq_of_tendsto ((tendsto_leftLim0_of_isCadlag hcad hu).congr' (by
    filter_upwards [Ioo_mem_nhdsLT hu] with s hs; simp [hs.1.le]))

/-- Canonical Skorokhod reflection problem on $[0, \infty)$ with Stieltjes flat-off condition. -/
def IsSkorokhodSolution (z₀ : ℝ) (y Z I : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ Z t) ∧ I 0 = 0 ∧ MonotoneOn I (Ici 0) ∧ IsCadlag (fun t : ℝ≥0 ↦ I t) ∧
    (∀ t ≥ 0, Z t = z₀ + y t + I t) ∧ ∀ t ≥ 0, ∃ F : StieltjesFunction ℝ,
      (∀ s ≥ 0, F s = I s) ∧ F.measure {u ∈ Ioc 0 t | 0 < Z u} = 0

@[simp, grind =] lemma isSkorokhodSolution_iff (z₀ : ℝ) (y Z I : ℝ → ℝ) :
    IsSkorokhodSolution z₀ y Z I ↔
      (∀ t ≥ 0, 0 ≤ Z t) ∧ I 0 = 0 ∧ MonotoneOn I (Ici 0) ∧ IsCadlag (fun t : ℝ≥0 ↦ I t) ∧
        (∀ t ≥ 0, Z t = z₀ + y t + I t) ∧ ∀ t ≥ 0, ∃ F : StieltjesFunction ℝ,
          (∀ s ≥ 0, F s = I s) ∧ F.measure {u ∈ Ioc 0 t | 0 < Z u} = 0 := Iff.rfl

private lemma skorokhodRegulator_eq_right_of_pos {z₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) {u : ℝ} (hu : 0 ≤ u) (hZ : 0 < skorokhodReflect z₀ y u) :
    ∃ δ > 0, ∀ v ∈ Ico u (u + δ), skorokhodRegulator z₀ y v = skorokhodRegulator z₀ y u := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_Ici_of_isCadlag hy hu) (skorokhodReflect z₀ y u / 2) (half_pos hZ)
  refine ⟨δ, hδ, fun v hv ↦ le_antisymm (max_le (skorokhodRegulator_nonneg z₀ y u) (by
    have : -(skorokhodRegulator z₀ y u + z₀) ≤ sInf (y '' Icc 0 v) :=
      le_csInf ((nonempty_Icc.mpr (hu.trans hv.1)).image y) fun _ ⟨r, hr, h⟩ ↦ h ▸
        (le_or_gt r u).elim (fun hru ↦ by
          have := csInf_le (isBounded_image_Icc_of_isCadlag hy u).bddBelow ⟨r, ⟨hr.1, hru⟩, rfl⟩
          linarith [neg_sInf_add_le_skorokhodRegulator z₀ y u]) fun hur ↦ by
            have hd := abs_lt.mp <| Real.dist_eq (y r) (y u) ▸ hc hur.le (by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hur.le)]; linarith [hr.2, hv.2])
            rw [skorokhodReflect_apply] at hZ hd; linarith [hd.1]
    linarith)) (monotoneOn_skorokhodRegulator z₀ hy hu (hu.trans hv.1) hv.1)⟩

/-- Existence for `IsSkorokhodSolution` for every càdlàg $y$ with $y(0) = 0$ and $z_0 \ge 0$. -/
theorem isSkorokhodSolution_skorokhodReflect {z₀ : ℝ} (hz₀ : 0 ≤ z₀) {y : ℝ → ℝ}
    (hy0 : y 0 = 0) (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) :
    IsSkorokhodSolution z₀ y (skorokhodReflect z₀ y) (skorokhodRegulator z₀ y) := by
  let I := skorokhodRegulator z₀ y; have hI0 : I 0 = 0 := skorokhodRegulator_zero hz₀ hy0
  have hIm := monotoneOn_skorokhodRegulator z₀ hy; have hIc := isCadlag_skorokhodRegulator z₀ hy
  let F := stieltjesOfNonnegMono I hI0 hIm fun _ ht ↦ continuousWithinAt_Ici_of_isCadlag hIc ht
  refine ⟨fun _ ht ↦ skorokhodReflect_nonneg z₀ hy ht, hI0, hIm, hIc, fun _ _ ↦ rfl,
    fun t _ ↦ ⟨F, fun _ hs ↦ stieltjesOfNonnegMono_of_nonneg _ _ _ _ hs, ?_⟩⟩
  let S : Set ℝ := {u ∈ Ioc 0 t | 0 < skorokhodReflect z₀ y u}
  have hsing : ∀ u ∈ S, F.measure {u} = 0 := fun u hu ↦ by
    have hmax := skorokhodRegulator_eq_max_leftLim0 z₀ hy hu.1.1
    have hZ : 0 < z₀ + y u + I u := hu.2
    have hlim : I u = leftLim0 I u := (le_total (leftLim0 I u) (-(y u + z₀))).elim
      (fun h ↦ by rw [max_eq_right h] at hmax; linarith) (fun h ↦ max_eq_left h ▸ hmax)
    rw [StieltjesFunction.measure_singleton, stieltjesOfNonnegMono_of_nonneg _ _ _ _ hu.1.1.le,
      leftLim_stieltjesOfNonnegMono hI0 hIm hIc hu.1.1, hlim, sub_self, ENNReal.ofReal_zero]
  let Sq : ℚ → Set ℝ := fun q ↦ {u ∈ S | u < q ∧ F q = F u}
  have hcov : S ⊆ ⋃ q : ℚ, Sq q := fun u hu ↦ by
    obtain ⟨δ, hδ, hc⟩ := skorokhodRegulator_eq_right_of_pos hy hu.1.1.le hu.2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right u hδ)
    exact mem_iUnion.mpr ⟨q, hu, hq1, by
      rw [stieltjesOfNonnegMono_of_nonneg _ _ _ _ (hu.1.1.le.trans hq1.le),
        stieltjesOfNonnegMono_of_nonneg _ _ _ _ hu.1.1.le]; exact hc q ⟨hq1.le, hq2⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun q ↦ ?_)
  by_cases hne : (Sq q).Nonempty
  · let a : ℝ := sInf (Sq q)
    choose v hv hv_lt using fun n : ℕ ↦
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right a (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    have hsub : Sq q \ {a} ⊆ ⋃ n : ℕ, Ioc (v n) q := fun u hu ↦ by
      have hbdd : BddBelow (Sq q) := ⟨0, fun _ h ↦ h.1.1.1.le⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr
        (lt_of_le_of_ne (csInf_le hbdd hu.1) (Ne.symm hu.2)))
      exact mem_iUnion.mpr ⟨n, by linarith [hv_lt n], hu.1.2.1.le⟩
    have hnull : F.measure (Sq q \ {a}) = 0 := measure_mono_null hsub (measure_iUnion_null fun n ↦
      by rw [StieltjesFunction.measure_Ioc, (hv n).2.2, sub_self, ENNReal.ofReal_zero])
    by_cases ha : a ∈ Sq q
    · exact measure_mono_null (fun u hu ↦ by by_cases h : u = a <;> simp [hu, h])
        (measure_union_null hnull (hsing a ha.1))
    · rwa [sdiff_singleton_eq_self ha] at hnull
  · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- Uniqueness of the regulator for `IsSkorokhodSolution` for every càdlàg $y$. -/
theorem eq_skorokhodRegulator_of_isSkorokhodSolution {z₀ : ℝ} {y Z I : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) (hsol : IsSkorokhodSolution z₀ y Z I)
    {t : ℝ} (ht : 0 ≤ t) : I t = skorokhodRegulator z₀ y t := by
  rcases hsol with ⟨hZ_nn, hI0, hIm, _, hZ_eq, hflat⟩
  refine le_antisymm ?_
    (skorokhodRegulator_le_of_nonneg hI0 hIm (fun s hs ↦ hZ_eq s hs ▸ hZ_nn s hs) ht)
  obtain ⟨F, hFI, hmeas⟩ := hflat t ht
  have hle_pos : ∀ a, 0 ≤ a → (∀ u ∈ Ioc a t, 0 < Z u) → I t ≤ I a := fun a ha hpos ↦ by
    have hsub : Ioc a t ⊆ {u ∈ Ioc 0 t | 0 < Z u} :=
      fun u hu ↦ ⟨⟨ha.trans_lt hu.1, hu.2⟩, hpos u hu⟩
    have h0 := measure_mono_null hsub hmeas
    rw [StieltjesFunction.measure_Ioc, ENNReal.ofReal_eq_zero, hFI t ht, hFI a ha] at h0; linarith
  let A : Set ℝ := {u ∈ Ioc 0 t | Z u = 0}
  by_cases hA : A.Nonempty
  · let τ : ℝ := sSup A; have hbdd : BddAbove A := ⟨t, fun _ hu ↦ hu.1.2⟩
    have hτp : 0 < τ := by obtain ⟨u, hu⟩ := hA; exact hu.1.1.trans_le (le_csSup hbdd hu)
    have hτt : τ ≤ t := csSup_le hA fun _ hu ↦ hu.1.2
    refine (hle_pos τ hτp.le fun u hu ↦ lt_of_le_of_ne (hZ_nn u (hτp.le.trans hu.1.le))
      fun h0 ↦ not_lt_of_ge (le_csSup hbdd ⟨⟨hτp.trans hu.1, hu.2⟩, h0.symm⟩) hu.1).trans ?_
    by_cases hZτ : Z τ = 0
    · have := csInf_le (isBounded_image_Icc_of_isCadlag hy t).bddBelow ⟨τ, ⟨hτp.le, hτt⟩, rfl⟩
      linarith [hZ_eq τ hτp.le, neg_sInf_add_le_skorokhodRegulator z₀ y t]
    · have hFτ : F τ ≤ Function.leftLim F τ := by
        have hmem : τ ∈ {u ∈ Ioc 0 t | 0 < Z u} :=
          ⟨⟨hτp, hτt⟩, lt_of_le_of_ne (hZ_nn τ hτp.le) (Ne.symm hZτ)⟩
        have h0 := measure_mono_null (singleton_subset_iff.mpr hmem) hmeas
        rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h0; linarith
      have : (𝓝[<] τ).NeBot := nhdsWithin_Iio_neBot le_rfl
      have hlim : Function.leftLim F τ ≤ skorokhodRegulator z₀ y t :=
        le_of_tendsto (F.mono.tendsto_leftLim τ) (by
          filter_upwards [self_mem_nhdsWithin] with r hr
          obtain ⟨s, hsA, hrs⟩ := exists_lt_of_lt_csSup hA hr
          have := csInf_le (isBounded_image_Icc_of_isCadlag hy t).bddBelow
            ⟨s, ⟨hsA.1.1.le, hsA.1.2⟩, rfl⟩
          exact (F.mono hrs.le).trans (by
            rw [hFI s hsA.1.1.le]
            linarith [hsA.2, hZ_eq s hsA.1.1.le, neg_sInf_add_le_skorokhodRegulator z₀ y t]))
      rw [← hFI τ hτp.le]; exact hFτ.trans hlim
  · exact ((hle_pos 0 le_rfl fun u hu ↦ lt_of_le_of_ne (hZ_nn u hu.1.le) fun h0 ↦
      hA ⟨u, hu, h0.symm⟩).trans_eq hI0).trans (skorokhodRegulator_nonneg z₀ y t)

/-- Uniqueness of the reflected trajectory for `IsSkorokhodSolution` for every càdlàg $y$. -/
theorem eq_skorokhodReflect_of_isSkorokhodSolution {z₀ : ℝ} {y Z I : ℝ → ℝ}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) (hsol : IsSkorokhodSolution z₀ y Z I)
    {t : ℝ} (ht : 0 ≤ t) : Z t = skorokhodReflect z₀ y t := by
  rw [hsol.2.2.2.2.1 t ht, eq_skorokhodRegulator_of_isSkorokhodSolution hy hsol ht,
    skorokhodReflect_apply]

private lemma skorokhodRegulator_mul_of_nonpos {z₀ a t : ℝ} (ha : a ≤ 0) (ht : 0 ≤ t) :
    skorokhodRegulator z₀ (fun s ↦ a * s) t = max 0 (-(a * t + z₀)) := by
  have hbdd : BddBelow ((fun s ↦ a * s) '' Icc 0 t) :=
    ⟨a * t, fun _ ⟨_, hs, h⟩ ↦ h ▸ mul_le_mul_of_nonpos_left hs.2 ha⟩
  rw [skorokhodRegulator_apply, le_antisymm (csInf_le hbdd ⟨t, right_mem_Icc.mpr ht, rfl⟩)
    (le_csInf ((nonempty_Icc.mpr ht).image _) fun _ ⟨_, hs, h⟩ ↦
      h ▸ mul_le_mul_of_nonpos_left hs.2 ha)]

/-- Nontrivial positive witness for `IsSkorokhodSolution`. -/
theorem exists_isSkorokhodSolution_nontrivial :
    ∃ (z₀ : ℝ) (y Z I : ℝ → ℝ), Z 0 ≠ Z 1 ∧ I 0 ≠ I 1 ∧ IsSkorokhodSolution z₀ y Z I := by
  let y : ℝ → ℝ := fun t ↦ (-2) * t
  refine ⟨1, y, skorokhodReflect 1 y, skorokhodRegulator 1 y, ?_, ?_,
    isSkorokhodSolution_skorokhodReflect zero_le_one (by simp [y])
      (continuous_const.mul NNReal.continuous_coe).isCadlag⟩
  · rw [skorokhodReflect_zero zero_le_one (by simp [y]), skorokhodReflect_apply,
      skorokhodRegulator_mul_of_nonpos (by norm_num) zero_le_one]; norm_num [y]
  · rw [skorokhodRegulator_zero zero_le_one (by simp [y]),
      skorokhodRegulator_mul_of_nonpos (by norm_num) zero_le_one]; norm_num

/-- Non-tautology witness for `IsSkorokhodSolution`. -/
theorem exists_not_isSkorokhodSolution :
    ∃ (z₀ : ℝ) (y Z I : ℝ → ℝ),
      (∀ t ≥ 0, 0 ≤ Z t) ∧ I 0 = 0 ∧ MonotoneOn I (Ici 0) ∧ ¬ IsSkorokhodSolution z₀ y Z I :=
  ⟨0, fun _ ↦ 0, id, id, fun _ ht ↦ ht, rfl, fun _ _ _ _ h ↦ h, fun hsol ↦ by
    have h1 := eq_skorokhodReflect_of_isSkorokhodSolution IsCadlag.const hsol zero_le_one
    simp [skorokhodReflect_apply, skorokhodRegulator_apply] at h1⟩

end SkorokhodProblem

/-! ### First-Upcrossing Time and Running-Supremum Bridge -/

section FirstUpCrossing

/-- First strict upcrossing time $\tau(u) = \inf \{t \ge 0 \mid z(t) > u\} \in [0, \infty]$. -/
noncomputable def firstUpCrossing (z : ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | u < z t})

lemma firstUpCrossing_def (z : ℝ → ℝ) :
    firstUpCrossing z = fun u ↦ sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | u < z t}) := rfl

@[simp, grind =] lemma firstUpCrossing_apply (z : ℝ → ℝ) (u : ℝ) :
    firstUpCrossing z u = sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | u < z t}) := rfl

/-- `firstUpCrossing` is monotone in the threshold level $u$. -/
theorem firstUpCrossing_mono_level (z : ℝ → ℝ) : Monotone (firstUpCrossing z) :=
  fun _ _ huv ↦ sInf_le_sInf (image_mono fun _ ht ↦ huv.trans_lt ht)

/-- `firstUpCrossing` is antitone in the path on $[0, \infty)$. -/
theorem firstUpCrossing_anti_path {z₁ z₂ : ℝ → ℝ} (h : ∀ t ≥ 0, z₁ t ≤ z₂ t) (u : ℝ) :
    firstUpCrossing z₂ u ≤ firstUpCrossing z₁ u :=
  sInf_le_sInf (image_mono fun t ht ↦ ht.trans_le (h t t.val_nonneg))

/-- For $t \ge 0$, $\tau(u) < t$ iff $z$ strictly exceeds $u$ at some $s \in [0, t)$. -/
theorem firstUpCrossing_lt_ofReal_iff (z : ℝ → ℝ) (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    firstUpCrossing z u < ENNReal.ofReal t ↔ ∃ s ∈ Ico 0 t, u < z s := by
  rw [firstUpCrossing_apply, sInf_lt_iff, ENNReal.ofReal_eq_coe_nnreal ht]
  refine ⟨fun ⟨_, ⟨r, hr, rfl⟩, hlt⟩ ↦ ⟨r, ⟨r.val_nonneg, ENNReal.coe_lt_coe.mp hlt⟩, hr⟩,
    fun ⟨s, hs, hzs⟩ ↦ ?_⟩
  let r : ℝ≥0 := ⟨s, hs.1⟩
  exact ⟨(r : ℝ≥0∞), ⟨r, hzs, rfl⟩, ENNReal.coe_lt_coe.mpr (show r < ⟨t, ht⟩ from hs.2)⟩

/-- Running-supremum bridge: for càdlàg $z$ continuous at $t > 0$,
$\sup_{s \in [0, t]} z(s) > u \iff \tau(u) < t$. -/
theorem sSup_gt_iff_firstUpCrossing_lt {z : ℝ → ℝ} (hz : IsCadlag (fun s : ℝ≥0 ↦ z s))
    {t : ℝ} (ht : 0 < t) (hcont : ContinuousAt z t) (u : ℝ) :
    u < sSup (z '' Icc 0 t) ↔ firstUpCrossing z u < ENNReal.ofReal t := by
  rw [firstUpCrossing_lt_ofReal_iff z u ht.le]
  refine ⟨fun hlt ↦ ?_, fun ⟨s, hs, hzs⟩ ↦ hzs.trans_le
    (le_csSup (isBounded_image_Icc_of_isCadlag hz t).bddAbove ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩)⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hzs⟩ := exists_lt_of_lt_csSup ((nonempty_Icc.mpr ht.le).image z) hlt
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · have : (𝓝[<] s).NeBot := nhdsWithin_Iio_neBot le_rfl
    obtain ⟨r, hr1, hr2⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT ht)
      (nhdsWithin_le_nhds (hcont.preimage_mem_nhds (Ioi_mem_nhds hzs))))
    exact ⟨r, ⟨hr1.1.le, hr1.2⟩, hr2⟩
  · exact ⟨s, ⟨hs.1, hst⟩, hzs⟩

/-- Right-continuity of `firstUpCrossing` in the threshold level $u$. -/
theorem tendsto_firstUpCrossing_nhdsGT (z : ℝ → ℝ) (u : ℝ) :
    Tendsto (fun ε ↦ firstUpCrossing z (u + ε)) (𝓝[>] 0) (𝓝 (firstUpCrossing z u)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha.trans_le (firstUpCrossing_mono_level z (by linarith))
  · obtain ⟨_, ⟨t, ht, rfl⟩, htb⟩ := sInf_lt_iff.mp hb
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht)] with ε hε
    have hmem : (t : ℝ≥0∞) ∈ (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) '' {r : ℝ≥0 | u + ε < z r} :=
      ⟨t, show u + ε < z t by linarith [hε.2], rfl⟩
    exact (sInf_le hmem).trans_lt htb

end FirstUpCrossing

/-! ### Boundary Integral Equations: Storage Lebesgue & Inventory Stieltjes -/

section BoundaryIntegralEquations

/-- Zero-level indicator $\mathbf{1}\{z(s) = 0\}$. -/
noncomputable def zeroLevelIndicator (z : ℝ → ℝ) (s : ℝ) : ℝ := if z s = 0 then 1 else 0

lemma zeroLevelIndicator_def (z : ℝ → ℝ) :
    zeroLevelIndicator z = fun s ↦ if z s = 0 then 1 else 0 := rfl

@[simp, grind =] lemma zeroLevelIndicator_apply (z : ℝ → ℝ) (s : ℝ) :
    zeroLevelIndicator z s = if z s = 0 then 1 else 0 := rfl

lemma zeroLevelIndicator_of_eq_zero {z : ℝ → ℝ} {s : ℝ} (h : z s = 0) :
    zeroLevelIndicator z s = 1 := by simp [h]

lemma zeroLevelIndicator_of_ne_zero {z : ℝ → ℝ} {s : ℝ} (h : z s ≠ 0) :
    zeroLevelIndicator z s = 0 := by simp [h]

lemma zeroLevelIndicator_of_pos {z : ℝ → ℝ} {s : ℝ} (h : 0 < z s) :
    zeroLevelIndicator z s = 0 := zeroLevelIndicator_of_ne_zero h.ne'

lemma zeroLevelIndicator_nonneg (z : ℝ → ℝ) (s : ℝ) : 0 ≤ zeroLevelIndicator z s := by
  rw [zeroLevelIndicator_apply]; split_ifs <;> norm_num

lemma zeroLevelIndicator_le_one (z : ℝ → ℝ) (s : ℝ) : zeroLevelIndicator z s ≤ 1 := by
  rw [zeroLevelIndicator_apply]; split_ifs <;> norm_num

private lemma integrableOn_zeroLevelIndicator_of_isCadlag {z : ℝ → ℝ}
    (hz : IsCadlag (fun t : ℝ≥0 ↦ z t)) {μ : Measure ℝ} {t : ℝ} (hμ : μ (Ioc 0 t) < ⊤) :
    IntegrableOn (zeroLevelIndicator z) (Ioc 0 t) μ := by
  classical
  let zpos : ℝ → ℝ := fun s ↦ if 0 ≤ s then z s else 0
  have hz_meas : Measurable zpos := by
    let g : ℕ → ℝ → ℝ := fun n s ↦
      if 0 ≤ s then z (((⌊s * (n + 1 : ℝ)⌋₊ : ℝ) + 1) / (n + 1 : ℝ)) else 0
    have hg : ∀ n, Measurable (g n) := fun n ↦ Measurable.ite measurableSet_Ici
      ((Measurable.of_discrete (f := fun k : ℕ ↦ z (((k : ℝ) + 1) / (n + 1 : ℝ)))).comp
        (measurable_id.mul measurable_const).nat_floor) measurable_const
    refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.mpr fun s ↦ ?_)
    by_cases hs : 0 ≤ s
    · simp only [g, zpos, hs, ↓reduceIte]
      have hge : ∀ n : ℕ, s ≤ ((⌊s * (n + 1 : ℝ)⌋₊ : ℝ) + 1) / (n + 1 : ℝ) := fun n ↦
        (le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr (Nat.lt_floor_add_one _).le
      refine (continuousWithinAt_Ici_of_isCadlag hz hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (squeeze_zero (fun n ↦ sub_nonneg.mpr (hge n)) (fun n ↦ by
              have hn : (0 : ℝ) < n + 1 := by positivity
              rw [sub_le_iff_le_add, div_le_iff₀ hn]
              linarith [Nat.floor_le (mul_nonneg hs hn.le), mul_div_cancel₀ (1 : ℝ) hn.ne'])
              tendsto_one_div_add_atTop_nhds_zero_nat).add_const s,
          Eventually.of_forall hge⟩)
    · simp [g, zpos, hs]
  let ind : ℝ → ℝ := {s : ℝ | zpos s = 0}.indicator (fun _ ↦ (1 : ℝ))
  have hind : IntegrableOn ind (Ioc 0 t) μ := Integrable.mono'
    (integrableOn_const (C := (1 : ℝ)) hμ.ne)
    (measurable_const.indicator (hz_meas (measurableSet_singleton 0))).aestronglyMeasurable
    (ae_of_all _ fun s ↦ by by_cases h : zpos s = 0 <;> simp [ind, h])
  exact hind.congr_fun (fun s hs ↦ by
    simp only [ind, zpos, hs.1.le, ↓reduceIte, zeroLevelIndicator_apply, Set.indicator_apply,
      mem_ofPred_eq]) measurableSet_Ioc

private lemma skorokhodRegulator_sub_le {z₀ : ℝ} {y g : ℝ → ℝ}
    (hbdd : ∀ w, BddBelow (y '' Icc 0 w)) (hg_mono : MonotoneOn g (Ici 0))
    (hyg : ∀ ⦃u r : ℝ⦄, 0 ≤ u → u ≤ r → y u - y r ≤ g r - g u) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) : skorokhodRegulator z₀ y v - skorokhodRegulator z₀ y u ≤ g v - g u := by
  have hv : 0 ≤ v := hu.trans huv; rw [sub_le_iff_le_add', skorokhodRegulator_apply]
  refine max_le (by linarith [skorokhodRegulator_nonneg z₀ y u, hg_mono hu hv huv]) (by
    have : -(skorokhodRegulator z₀ y u + (g v - g u) + z₀) ≤ sInf (y '' Icc 0 v) :=
      le_csInf ((nonempty_Icc.mpr hv).image y) fun _ ⟨r, hr, h⟩ ↦ h ▸
        (le_or_gt r u).elim (fun hru ↦ by
          have := csInf_le (hbdd u) ⟨r, ⟨hr.1, hru⟩, rfl⟩
          linarith [neg_sInf_add_le_skorokhodRegulator z₀ y u, hg_mono hu hv huv]) fun hur ↦ by
            have := csInf_le (hbdd u) ⟨u, right_mem_Icc.mpr hu, rfl⟩
            linarith [neg_sInf_add_le_skorokhodRegulator z₀ y u, hyg hu hur.le,
              hg_mono hr.1 hv hr.2]
    linarith)

private lemma lipschitzOnWith_of_mono_sub_le {L g : ℝ → ℝ} {K : ℝ≥0} {t : ℝ} (ht : 0 ≤ t)
    (hg_mono : MonotoneOn g (Ici 0)) (hg_lip : LipschitzOnWith K g (uIcc 0 t))
    (hL_mono : MonotoneOn L (Ici 0)) (hsub : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ v → L v - L u ≤ g v - g u) :
    LipschitzOnWith K L (uIcc 0 t) := by
  rw [uIcc_of_le ht, lipschitzOnWith_iff_dist_le_mul] at hg_lip ⊢
  have hstep : ∀ ⦃u v : ℝ⦄, u ∈ Icc 0 t → v ∈ Icc 0 t → u ≤ v → dist (L u) (L v) ≤ K * dist u v :=
    fun u v hu hv huv ↦ by
      have hg := hg_lip u hu v hv
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (g u) (g v),
        abs_of_nonneg (sub_nonneg.mpr (hg_mono hu.1 hv.1 huv))] at hg
      rw [Real.dist_eq, abs_sub_comm (L u) (L v),
        abs_of_nonneg (sub_nonneg.mpr (hL_mono hu.1 hv.1 huv))]
      exact (hsub hu.1 huv).trans hg
  exact fun u hu v hv ↦ (le_total u v).elim (hstep hu hv) fun hvu ↦ by
    rw [dist_comm, dist_comm u v]; exact hstep hv hu hvu

private lemma skorokhodReflect_eq_add_integral_of_ae_deriv {z₀ t : ℝ} (hz₀ : 0 ≤ z₀) (ht : 0 ≤ t)
    {y d w : ℝ → ℝ} (hy0 : y 0 = 0) (hy : IsCadlag (fun s : ℝ≥0 ↦ y s))
    (hAC : AbsolutelyContinuousOnInterval (skorokhodRegulator z₀ y) 0 t)
    (hder : ∀ᵐ s ∂volume, s ∈ Ioo 0 t → HasDerivAt y (d s) s)
    (hw : ∀ s ∈ Ioo 0 t, skorokhodReflect z₀ y s = 0 →
      DifferentiableAt ℝ (skorokhodRegulator z₀ y) s →
      deriv (skorokhodRegulator z₀ y) s = -d s → -d s = w s) :
    skorokhodReflect z₀ y t =
      z₀ + y t + ∫ s in Ioc 0 t, zeroLevelIndicator (skorokhodReflect z₀ y) s * w s := by
  have hae : ∀ᵐ s ∂volume, s ∈ Ioo 0 t → deriv (skorokhodRegulator z₀ y) s =
      zeroLevelIndicator (skorokhodReflect z₀ y) s * w s := by
    filter_upwards [hder, hAC.ae_differentiableAt] with s hdy hL hs
    have hdL := hL (by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hs)
    by_cases hZ0 : skorokhodReflect z₀ y s = 0
    · have hmin : IsLocalMin (skorokhodReflect z₀ y) s := by
        filter_upwards [Ioi_mem_nhds hs.1] with u hu
        rw [hZ0]; exact skorokhodReflect_nonneg z₀ hy hu.le
      have hdeq : deriv (skorokhodRegulator z₀ y) s = -d s := by
        linarith [hmin.hasDerivAt_eq_zero
          (((hasDerivAt_const s z₀).add (hdy hs)).add hdL.hasDerivAt)]
      rw [zeroLevelIndicator_of_eq_zero hZ0, one_mul, hdeq, hw s hs hZ0 hdL hdeq]
    · rw [zeroLevelIndicator_of_ne_zero hZ0, zero_mul]
      obtain ⟨δ, hδ, hc⟩ := skorokhodRegulator_eq_right_of_pos hy hs.1.le
        (lt_of_le_of_ne (skorokhodReflect_nonneg z₀ hy hs.1.le) (Ne.symm hZ0))
      have hev : skorokhodRegulator z₀ y =ᶠ[𝓝[Ici s] s] fun _ ↦ skorokhodRegulator z₀ y s := by
        filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right s hδ)] with u hu; exact hc u hu
      exact (hdL.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
        (((hasDerivWithinAt_const s (Ici s) _).congr_of_eventuallyEq hev rfl).derivWithin
          (uniqueDiffWithinAt_Ici s))
  rw [integral_Ioc_eq_integral_Ioo, ← setIntegral_congr_ae measurableSet_Ioo hae,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    hAC.integral_deriv_eq_sub, skorokhodRegulator_zero hz₀ hy0, sub_zero, skorokhodReflect_apply]

private lemma eq_skorokhodReflect_of_integral_comparison {z₀ : ℝ} {y z w : ℝ → ℝ}
    (hw_nn : ∀ s, 0 ≤ w s) (hZ_nn : ∀ s ≥ 0, 0 ≤ skorokhodReflect z₀ y s)
    (hZ_eq : ∀ t ≥ 0, skorokhodReflect z₀ y t =
      z₀ + y t + ∫ s in Ioc 0 t, zeroLevelIndicator (skorokhodReflect z₀ y) s * w s)
    (hZ_int : ∀ t ≥ 0,
      IntegrableOn (fun s ↦ zeroLevelIndicator (skorokhodReflect z₀ y) s * w s) (Ioc 0 t) volume)
    (hz_nn : ∀ s ≥ 0, 0 ≤ z s)
    (hz_eq : ∀ t ≥ 0, z t = z₀ + y t + ∫ s in Ioc 0 t, zeroLevelIndicator z s * w s)
    (hz_int : ∀ t ≥ 0, IntegrableOn (fun s ↦ zeroLevelIndicator z s * w s) (Ioc 0 t) volume)
    {t : ℝ} (ht : 0 ≤ t) : z t = skorokhodReflect z₀ y t := by
  let L := skorokhodRegulator z₀ y
  let L' : ℝ → ℝ := fun u ↦ ∫ s in Ioc 0 u, zeroLevelIndicator z s * w s
  have hL_le : ∀ u ≥ 0, L u ≤ L' u := fun u hu ↦ skorokhodRegulator_le_of_nonneg (by simp)
    (fun _ _ v hv huv ↦ setIntegral_mono_set (hz_int v hv)
      (ae_of_all _ fun s ↦ mul_nonneg (zeroLevelIndicator_nonneg z s) (hw_nn s))
      (Eventually.of_forall (Ioc_subset_Ioc_right huv))) (fun s hs ↦ hz_eq s hs ▸ hz_nn s hs) hu
  have hL'_le : L' t ≤ L t := by
    rw [show L t = ∫ s in Ioc 0 t, zeroLevelIndicator (skorokhodReflect z₀ y) s * w s by
      have h1 := hZ_eq t ht; rw [skorokhodReflect_apply] at h1; linarith]
    refine setIntegral_mono_on (hz_int t ht) (hZ_int t ht) measurableSet_Ioc fun s hs ↦ ?_
    by_cases hzs : z s = 0
    · have hZs : skorokhodReflect z₀ y s = 0 := le_antisymm ((by
        rw [hz_eq s hs.1.le, skorokhodReflect_apply]; linarith [hL_le s hs.1.le]
        : skorokhodReflect z₀ y s ≤ z s).trans_eq hzs) (hZ_nn s hs.1.le)
      rw [zeroLevelIndicator_of_eq_zero hzs, zeroLevelIndicator_of_eq_zero hZs]
    · rw [zeroLevelIndicator_of_ne_zero hzs, zero_mul]
      exact mul_nonneg (zeroLevelIndicator_nonneg _ s) (hw_nn s)
  rw [hz_eq t ht, skorokhodReflect_apply]
  exact congrArg (z₀ + y t + ·) (le_antisymm hL'_le (hL_le t ht))

/-- Storage boundary equation: $z(t) = z_0 + (x(t) - t) + \int_{(0, t]} \mathbf{1}\{z = 0\}\,ds$. -/
def IsStorageIntegralSolution (z₀ : ℝ) (x z : ℝ → ℝ) : Prop :=
  IsCadlag (fun t : ℝ≥0 ↦ z t) ∧ (∀ t ≥ 0, 0 ≤ z t) ∧
    ∀ t ≥ 0, z t = z₀ + (x t - t) + ∫ s in Ioc 0 t, zeroLevelIndicator z s

@[simp, grind =] lemma isStorageIntegralSolution_iff (z₀ : ℝ) (x z : ℝ → ℝ) :
    IsStorageIntegralSolution z₀ x z ↔
      IsCadlag (fun t : ℝ≥0 ↦ z t) ∧ (∀ t ≥ 0, 0 ≤ z t) ∧
        ∀ t ≥ 0, z t = z₀ + (x t - t) + ∫ s in Ioc 0 t, zeroLevelIndicator z s := Iff.rfl

/-- Existence for `IsStorageIntegralSolution` under singular monotone càdlàg inflow. -/
theorem isStorageIntegralSolution_skorokhodReflect_of_ae_hasDerivAt_zero {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    {x : ℝ → ℝ} (hx0 : x 0 = 0) (hmono : MonotoneOn x (Ici 0))
    (hx : IsCadlag (fun t : ℝ≥0 ↦ x t))
    (hder : ∀ᵐ s ∂(volume.restrict (Ioi 0)), HasDerivAt x 0 s) :
    IsStorageIntegralSolution z₀ x (skorokhodReflect z₀ (fun s ↦ x s - s)) := by
  let y : ℝ → ℝ := fun s ↦ x s - s
  have hy : IsCadlag (fun t : ℝ≥0 ↦ y t) := hx.sub NNReal.continuous_coe.isCadlag
  refine ⟨isCadlag_skorokhodReflect z₀ hy, fun _ ht ↦ skorokhodReflect_nonneg z₀ hy ht,
    fun t ht ↦ ?_⟩
  have hAC := (lipschitzOnWith_of_mono_sub_le (g := id) ht (fun _ _ _ _ h ↦ h)
    LipschitzWith.id.lipschitzOnWith (monotoneOn_skorokhodRegulator z₀ hy) fun _ _ hu huv ↦
      skorokhodRegulator_sub_le (fun w ↦ (isBounded_image_Icc_of_isCadlag hy w).bddBelow)
        (fun _ _ _ _ h ↦ h) (fun _ _ ha hab ↦ by dsimp [y]; linarith [hmono ha (ha.trans hab) hab])
        hu huv).absolutelyContinuousOnInterval
  simpa only [mul_one] using skorokhodReflect_eq_add_integral_of_ae_deriv (d := fun _ ↦ -1)
    (w := fun _ ↦ 1) hz₀ ht (by simp [y, hx0]) hy hAC (by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hder] with s hs_x hs
      have hsub : HasDerivAt y (0 - 1) s := (hs_x hs.1).sub (hasDerivAt_id s)
      rwa [zero_sub] at hsub) fun _ _ _ _ _ ↦ by norm_num

/-- Uniqueness for `IsStorageIntegralSolution` under singular derivative. -/
theorem eq_skorokhodReflect_of_isStorageIntegralSolution {z₀ : ℝ} (hz₀ : 0 ≤ z₀) {x z : ℝ → ℝ}
    (hx0 : x 0 = 0) (hmono : MonotoneOn x (Ici 0)) (hx : IsCadlag (fun t : ℝ≥0 ↦ x t))
    (hder : ∀ᵐ s ∂(volume.restrict (Ioi 0)), HasDerivAt x 0 s)
    (hsol : IsStorageIntegralSolution z₀ x z) {t : ℝ} (ht : 0 ≤ t) :
    z t = skorokhodReflect z₀ (fun s ↦ x s - s) t := by
  have hZ := isStorageIntegralSolution_skorokhodReflect_of_ae_hasDerivAt_zero hz₀ hx0 hmono hx hder
  refine eq_skorokhodReflect_of_integral_comparison (w := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    hZ.2.1 (fun u hu ↦ by simp only [mul_one]; exact hZ.2.2 u hu)
    (fun _ _ ↦ by
      simp only [mul_one]; exact integrableOn_zeroLevelIndicator_of_isCadlag hZ.1 (by simp))
    hsol.2.1 (fun u hu ↦ by simp only [mul_one]; exact hsol.2.2 u hu)
    (fun _ _ ↦ by
      simp only [mul_one]; exact integrableOn_zeroLevelIndicator_of_isCadlag hsol.1 (by simp)) ht

/-- For $0 < c < 1$, no càdlàg nonnegative $z$ solves `IsStorageIntegralSolution 0 (c * ·)`. -/
theorem not_exists_isStorageIntegralSolution_linear_drift {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ ∃ z : ℝ → ℝ, IsStorageIntegralSolution 0 (fun t ↦ c * t) z := by
  rintro ⟨z, hcad, hnn, heq⟩
  have hint : IntervalIntegrable (zeroLevelIndicator z) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_zeroLevelIndicator_of_isCadlag hcad (by simp))
  have hne1 : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by simp [ae_iff]
  have hae : ∀ᵐ s ∂volume, s ∈ Ioc (0 : ℝ) 1 → zeroLevelIndicator z s = 0 := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint, hne1] with s hs hs1 hm
    by_cases hz0 : z s = 0
    · have hL := hs (by rw [uIcc_of_le zero_le_one]; exact ⟨hm.1.le, hm.2⟩) 0
        (by rw [uIcc_of_le zero_le_one]; simp)
      have hz_eq : z =ᶠ[𝓝 s] fun u ↦ (c * u - u) + ∫ r in (0 : ℝ)..u, zeroLevelIndicator z r := by
        filter_upwards [Ioo_mem_nhds hm.1 (lt_of_le_of_ne hm.2 hs1)] with u hu
        rw [intervalIntegral.integral_of_le hu.1.le]; simpa [zero_add] using heq u hu.1.le
      have hmin : IsLocalMin z s := by
        filter_upwards [Ioi_mem_nhds hm.1] with u hu; rw [hz0]; exact hnn u hu.le
      have h0 := hmin.hasDerivAt_eq_zero ((((hasDerivAt_id s).const_mul c).sub
        (hasDerivAt_id s) |>.add hL).congr_of_eventuallyEq hz_eq)
      rw [zeroLevelIndicator_of_eq_zero hz0] at h0; linarith
    · exact zeroLevelIndicator_of_ne_zero hz0
  have h1 := heq 1 zero_le_one
  rw [setIntegral_congr_ae measurableSet_Ioc hae, integral_zero] at h1; linarith [hnn 1 zero_le_one]

/-- Nontrivial positive witness for `IsStorageIntegralSolution`. -/
theorem exists_isStorageIntegralSolution_nontrivial :
    ∃ (z₀ : ℝ) (x z : ℝ → ℝ), z 0 ≠ z 2 ∧ IsStorageIntegralSolution z₀ x z := by
  refine ⟨1, fun _ ↦ 0, _, ?_, isStorageIntegralSolution_skorokhodReflect_of_ae_hasDerivAt_zero
    zero_le_one rfl (fun _ _ _ _ _ ↦ le_rfl) IsCadlag.const
    (ae_of_all _ fun s ↦ hasDerivAt_const s (0 : ℝ))⟩
  have heq : (fun s : ℝ ↦ (0 : ℝ) - s) = fun s ↦ (-1) * s := by ext s; ring
  rw [skorokhodReflect_zero zero_le_one (by norm_num), skorokhodReflect_apply, heq,
    skorokhodRegulator_mul_of_nonpos (by norm_num) (by norm_num)]; norm_num

/-- Inventory Stieltjes equation:
$z(t) = z_0 + (t - (F(t) - F(0))) + \int_{(0, t]} \mathbf{1}\{z(s) = 0\}\,dF(s)$. -/
def IsInventoryStieltjesSolution (z₀ : ℝ) (F : StieltjesFunction ℝ) (z : ℝ → ℝ) : Prop :=
  IsCadlag (fun t : ℝ≥0 ↦ z t) ∧ (∀ t ≥ 0, 0 ≤ z t) ∧
    ∀ t ≥ 0, z t = z₀ + (t - (F t - F 0)) + ∫ s in Ioc 0 t, zeroLevelIndicator z s ∂F.measure

@[simp, grind =] lemma isInventoryStieltjesSolution_iff (z₀ : ℝ) (F : StieltjesFunction ℝ)
    (z : ℝ → ℝ) : IsInventoryStieltjesSolution z₀ F z ↔
      IsCadlag (fun t : ℝ≥0 ↦ z t) ∧ (∀ t ≥ 0, 0 ≤ z t) ∧
        ∀ t ≥ 0, z t = z₀ + (t - (F t - F 0)) +
          ∫ s in Ioc 0 t, zeroLevelIndicator z s ∂F.measure := Iff.rfl

/-- Repaired inventory net-deficit equation:
$z(t) = z_0 + (t - x(t)) + \int_{(0,t]} \mathbf{1}\{z = 0\} \max(x' - 1, 0)\,ds$. -/
def IsInventoryNetDeficitSolution (z₀ : ℝ) (x z : ℝ → ℝ) : Prop :=
  IsCadlag (fun t : ℝ≥0 ↦ z t) ∧ (∀ t ≥ 0, 0 ≤ z t) ∧
    ∀ t ≥ 0, z t = z₀ + (t - x t) +
      ∫ s in Ioc 0 t, zeroLevelIndicator z s * max (deriv x s - 1) 0

@[simp, grind =] lemma isInventoryNetDeficitSolution_iff (z₀ : ℝ) (x z : ℝ → ℝ) :
    IsInventoryNetDeficitSolution z₀ x z ↔
      IsCadlag (fun t : ℝ≥0 ↦ z t) ∧ (∀ t ≥ 0, 0 ≤ z t) ∧
        ∀ t ≥ 0, z t = z₀ + (t - x t) +
          ∫ s in Ioc 0 t, zeroLevelIndicator z s * max (deriv x s - 1) 0 := Iff.rfl

/-- Exact jump-overshoot identity: $I(t) - I(t-) = \max((x(t) - x(t-)) - Z(t-), 0)$ for $t > 0$. -/
theorem inventoryRegulator_jump_eq (z₀ : ℝ) {x : ℝ → ℝ} (hx : IsCadlag (fun t : ℝ≥0 ↦ x t))
    {t : ℝ} (ht : 0 < t) :
    skorokhodRegulator z₀ (fun s ↦ s - x s) t -
        leftLim0 (skorokhodRegulator z₀ (fun s ↦ s - x s)) t =
      max ((x t - leftLim0 x t) - leftLim0 (skorokhodReflect z₀ (fun s ↦ s - x s)) t) 0 := by
  let y : ℝ → ℝ := fun s ↦ s - x s
  have hy : IsCadlag (fun s : ℝ≥0 ↦ y s) := NNReal.continuous_coe.isCadlag.sub hx
  have hZ_lim : leftLim0 (skorokhodReflect z₀ y) t =
      z₀ + (t - leftLim0 x t) + leftLim0 (skorokhodRegulator z₀ y) t :=
    leftLim0_eq_of_tendsto ht ((tendsto_const_nhds.add
      (continuous_id.continuousAt.continuousWithinAt.tendsto.sub
        (tendsto_leftLim0_of_isCadlag hx ht))).add
      (tendsto_leftLim0_of_isCadlag (isCadlag_skorokhodRegulator z₀ hy) ht))
  rw [skorokhodRegulator_eq_max_leftLim0 z₀ hy ht, hZ_lim]; dsimp only [y]
  rcases le_total (-(t - x t + z₀)) (leftLim0 (skorokhodRegulator z₀ (fun s ↦ s - x s)) t) with
    hle | hge
  · rw [max_eq_left hle, sub_self, max_eq_right (by linarith)]
  · rw [max_eq_right hge, max_eq_left (by linarith)]; ring

/-- Pure-jump overshoot sum: when $F$'s measure on $(0, t]$ is concentrated on its jump set $J_t$,
the inventory regulator equals $\sum'_{s \in J_t} \max((F(s) - F^-(s)) - Z^-(s), 0)$. -/
theorem inventoryRegulator_eq_tsum_overshoot_of_pureJump {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    (F : StieltjesFunction ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hpure : F.measure (Ioc 0 t \ {s ∈ Ioc 0 t | F s ≠ leftLim0 F s}) = 0) :
    skorokhodRegulator z₀ (fun s ↦ s - (F s - F 0)) t =
      ∑' s : {s ∈ Ioc 0 t | F s ≠ leftLim0 F s},
        max ((F s.val - leftLim0 F s.val) -
          leftLim0 (skorokhodReflect z₀ (fun r ↦ r - (F r - F 0))) s.val) 0 := by
  let x : ℝ → ℝ := fun s ↦ F s - F 0; let y : ℝ → ℝ := fun s ↦ s - x s
  let I := skorokhodRegulator z₀ y
  have hFc : IsCadlag (fun s : ℝ≥0 ↦ F s) :=
    isCadlag_of_monotoneOn_rightContinuous (fun _ _ _ _ h ↦ F.mono h) fun s _ ↦ F.right_continuous s
  have hxc : IsCadlag (fun s : ℝ≥0 ↦ x s) := hFc.sub IsCadlag.const
  have hyc : IsCadlag (fun s : ℝ≥0 ↦ y s) := NNReal.continuous_coe.isCadlag.sub hxc
  have hI0 : I 0 = 0 := skorokhodRegulator_zero hz₀ (by simp [y, x])
  have hIm := monotoneOn_skorokhodRegulator z₀ hyc; have hIc := isCadlag_skorokhodRegulator z₀ hyc
  let FI := stieltjesOfNonnegMono I hI0 hIm fun _ hs ↦ continuousWithinAt_Ici_of_isCadlag hIc hs
  have hdom : FI.measure ≤ F.measure := by
    let g : StieltjesFunction ℝ :=
      { toFun := fun r ↦ F r - FI r
        mono' := fun a b hab ↦ by
          have h1 := skorokhodRegulator_sub_le (z₀ := z₀)
            (fun w ↦ (isBounded_image_Icc_of_isCadlag hyc w).bddBelow)
            (fun _ _ _ _ h ↦ sub_le_sub_right (F.mono h) _)
            (fun _ _ _ h ↦ by dsimp [y]; linarith) (le_max_right a 0) (max_le_max_right 0 hab)
          have hFI : ∀ r, FI r = I (max r 0) := fun r ↦ by
            simp only [FI, stieltjesOfNonnegMono_apply]; split_ifs with hr
            · rw [max_eq_left hr]
            · rw [max_eq_right (le_of_not_ge hr), hI0]
          dsimp only; rw [hFI b, hFI a]; by_cases hb : 0 ≤ b
          · rw [max_eq_left hb] at h1 ⊢; dsimp only [I, x] at h1 ⊢
            linarith [F.mono (le_max_left a 0)]
          · rw [max_eq_right (le_of_not_ge hb), max_eq_right (hab.trans (le_of_not_ge hb))]
            linarith [F.mono hab]
        right_continuous' := fun r ↦ (F.right_continuous r).sub (FI.right_continuous r) }
    rw [← show FI + g = F from StieltjesFunction.ext fun r ↦ show FI r + (F r - FI r) = F r by ring,
      StieltjesFunction.measure_add]
    exact Measure.le_add_right le_rfl
  let J : Set ℝ := {s ∈ Ioc 0 t | F s ≠ leftLim0 F s}
  have hJ_cnt : J.Countable := F.countable_leftLim_ne.mono fun s (hs : s ∈ J) ↦
    (leftLim0_eq_leftLim_of_isCadlag hFc hs.1.1 ▸ hs.2).symm
  have : Countable J := hJ_cnt.to_subtype
  have hIoc_eq : FI.measure (Ioc 0 t) = ∑' s : J, FI.measure {s.val} := by
    rw [← inter_union_sdiff (Ioc 0 t) J, inter_eq_self_of_subset_right (fun _ (hs : _ ∈ J) ↦ hs.1),
      measure_union disjoint_sdiff_self_right (measurableSet_Ioc.diff hJ_cnt.measurableSet),
      nonpos_iff_eq_zero.mp ((hdom (Ioc 0 t \ J)).trans_eq hpure), add_zero]
    conv_lhs => rw [show J = ⋃ s : J, ({s.val} : Set ℝ) by ext u; simp]
    exact measure_iUnion (fun _ _ hij ↦ disjoint_singleton.mpr fun h ↦ hij (Subtype.ext h))
      fun s ↦ measurableSet_singleton s.val
  have hsing : ∀ s : J, FI.measure {s.val} =
      ENNReal.ofReal (max ((F s.val - leftLim0 F s.val) -
        leftLim0 (skorokhodReflect z₀ y) s.val) 0) :=
    fun s ↦ by
      have hx_lim : leftLim0 x s.val = leftLim0 F s.val - F 0 :=
        leftLim0_eq_of_tendsto s.property.1.1
        ((tendsto_leftLim0_of_isCadlag hFc s.property.1.1).sub tendsto_const_nhds)
      rw [StieltjesFunction.measure_singleton,
        stieltjesOfNonnegMono_of_nonneg _ _ _ _ s.property.1.1.le,
        leftLim_stieltjesOfNonnegMono hI0 hIm hIc s.property.1.1,
        inventoryRegulator_jump_eq z₀ hxc s.property.1.1, hx_lim]; congr 2; dsimp only [x]; ring
  change I t = ∑' s : J, max ((F s.val - leftLim0 F s.val) -
    leftLim0 (skorokhodReflect z₀ y) s.val) 0
  rw [show I t = (FI.measure (Ioc 0 t)).toReal by
      rw [StieltjesFunction.measure_Ioc, stieltjesOfNonnegMono_of_nonneg _ _ _ _ ht,
        stieltjesOfNonnegMono_of_nonneg _ _ _ _ le_rfl, hI0, sub_zero,
        ENNReal.toReal_ofReal (skorokhodRegulator_nonneg z₀ y t)],
    hIoc_eq, ENNReal.tsum_toReal_eq fun s ↦ by rw [hsing s]; exact ENNReal.ofReal_ne_top]
  exact tsum_congr fun s ↦ by rw [hsing s, ENNReal.toReal_ofReal (le_max_right _ _)]

/-- Repaired locally Lipschitz existence for `IsInventoryNetDeficitSolution`. -/
theorem isInventoryNetDeficitSolution_skorokhodReflect_of_lipschitz {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    {x : ℝ → ℝ} (hx0 : x 0 = 0) (hmono : MonotoneOn x (Ici 0))
    (hlip : ∀ t ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K x (uIcc 0 t)) :
    IsInventoryNetDeficitSolution z₀ x (skorokhodReflect z₀ (fun s ↦ s - x s)) := by
  let y : ℝ → ℝ := fun s ↦ s - x s
  have hyc : IsCadlag (fun s : ℝ≥0 ↦ y s) := NNReal.continuous_coe.isCadlag.sub
    (isCadlag_of_monotoneOn_rightContinuous hmono fun t ht ↦ by
      obtain ⟨_, hK⟩ := hlip (t + 1) (by linarith)
      have hcont : ContinuousOn x (Icc 0 (t + 1)) := by
        simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] using hK.continuousOn
      exact (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht, by linarith⟩))
  have hLm := monotoneOn_skorokhodRegulator z₀ hyc
  refine ⟨isCadlag_skorokhodReflect z₀ hyc, fun _ ht ↦ skorokhodReflect_nonneg z₀ hyc ht,
    fun t ht ↦ ?_⟩
  obtain ⟨_, hKx⟩ := hlip t ht
  have hAC := (lipschitzOnWith_of_mono_sub_le ht hmono hKx hLm fun _ _ hu huv ↦
    skorokhodRegulator_sub_le (fun w ↦ (isBounded_image_Icc_of_isCadlag hyc w).bddBelow)
      hmono (fun _ _ _ hab ↦ by dsimp [y]; linarith) hu huv).absolutelyContinuousOnInterval
  refine skorokhodReflect_eq_add_integral_of_ae_deriv (d := fun s ↦ 1 - deriv x s)
    (w := fun s ↦ max (deriv x s - 1) 0) hz₀ ht (by simp [hx0]) hyc hAC (by
      filter_upwards [hKx.absolutelyContinuousOnInterval.ae_differentiableAt] with s hs_x hs
      exact (hasDerivAt_id s).sub
        (hs_x (by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hs)).hasDerivAt)
    fun s hs _ hdL hdeq ↦ ?_
  have hnn : 0 ≤ deriv (skorokhodRegulator z₀ y) s := by
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp
      (hdL.hasDerivAt.hasDerivWithinAt (s := Ioi s))
    rw [sdiff_singleton_eq_self (notMem_Ioi.mpr le_rfl)] at hsl
    have : (𝓝[>] s).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine ge_of_tendsto hsl (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : s < u); rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hLm hs.1.le (hs.1.le.trans hu.le) hu.le))
        (sub_pos.mpr hu).le)
  rw [show -(1 - deriv x s) = deriv x s - 1 by ring, max_eq_left (by linarith)]

/-- Uniqueness for `IsInventoryNetDeficitSolution` under locally Lipschitz monotone demand. -/
theorem eq_skorokhodReflect_of_isInventoryNetDeficitSolution {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    {x z : ℝ → ℝ} (hx0 : x 0 = 0) (hmono : MonotoneOn x (Ici 0))
    (hlip : ∀ t ≥ 0, ∃ K : ℝ≥0, LipschitzOnWith K x (uIcc 0 t))
    (hsol : IsInventoryNetDeficitSolution z₀ x z) {t : ℝ} (ht : 0 ≤ t) :
    z t = skorokhodReflect z₀ (fun s ↦ s - x s) t := by
  have hZ := isInventoryNetDeficitSolution_skorokhodReflect_of_lipschitz hz₀ hx0 hmono hlip
  have hint : ∀ {W : ℝ → ℝ}, IsCadlag (fun s : ℝ≥0 ↦ W s) → ∀ u ≥ 0,
      IntegrableOn (fun s ↦ zeroLevelIndicator W s * max (deriv x s - 1) 0) (Ioc 0 u) volume :=
    fun {W} hW u hu ↦ by
      have hmax : IntegrableOn (fun s ↦ max (deriv x s - 1) 0) (Ioc 0 u) volume :=
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
          (hlip u hu).choose_spec.absolutelyContinuousOnInterval.intervalIntegrable_deriv).sub
          (integrableOn_const (by simp))).sup (integrableOn_const (by simp))
      refine hmax.mono' ((integrableOn_zeroLevelIndicator_of_isCadlag hW
        (by simp)).aestronglyMeasurable.mul hmax.aestronglyMeasurable) (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zeroLevelIndicator_nonneg W s),
        abs_of_nonneg (le_max_right _ _)]
      exact mul_le_of_le_one_left (le_max_right _ _) (zeroLevelIndicator_le_one W s)
  exact eq_skorokhodReflect_of_integral_comparison (w := fun s ↦ max (deriv x s - 1) 0)
    (fun _ ↦ le_max_right _ _) hZ.2.1 hZ.2.2 (hint hZ.1) hsol.2.1 hsol.2.2 (hint hsol.1) ht

/-- Subcritical positive-margin existence for `IsInventoryStieltjesSolution`. -/
theorem isInventoryStieltjesSolution_skorokhodReflect_of_pos_margin {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    (F : StieltjesFunction ℝ) (hpos : ∀ s > 0, 0 < z₀ + (s - (F s - F 0))) :
    IsInventoryStieltjesSolution z₀ F (skorokhodReflect z₀ (fun s ↦ s - (F s - F 0))) := by
  let y : ℝ → ℝ := fun s ↦ s - (F s - F 0)
  have hyc : IsCadlag (fun s : ℝ≥0 ↦ y s) := NNReal.continuous_coe.isCadlag.sub
    ((isCadlag_of_monotoneOn_rightContinuous (fun _ _ _ _ h ↦ F.mono h)
      fun s _ ↦ F.right_continuous s).sub IsCadlag.const)
  have hreg0 : ∀ t ≥ 0, skorokhodRegulator z₀ y t = 0 := fun t ht ↦ max_eq_left (by
    have : -z₀ ≤ sInf (y '' Icc 0 t) := le_csInf ((nonempty_Icc.mpr ht).image y)
      fun _ ⟨s, hs, h⟩ ↦ h ▸ (eq_or_lt_of_le hs.1).elim
        (fun h0 ↦ by rw [← h0]; dsimp [y]; linarith) (fun hp ↦ by linarith [hpos s hp])
    linarith)
  refine ⟨isCadlag_skorokhodReflect z₀ hyc, fun _ ht ↦ skorokhodReflect_nonneg z₀ hyc ht,
    fun t ht ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ zeroLevelIndicator_of_pos (by
          rw [skorokhodReflect_apply, hreg0 s hs.1.le, add_zero]; exact hpos s hs.1),
        integral_zero, skorokhodReflect_apply, hreg0 t ht]⟩

/-- Subcritical positive-margin uniqueness for `IsInventoryStieltjesSolution`. -/
theorem eq_skorokhodReflect_of_isInventoryStieltjesSolution_of_pos_margin {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    (F : StieltjesFunction ℝ) (hpos : ∀ s > 0, 0 < z₀ + (s - (F s - F 0))) {z : ℝ → ℝ}
    (hsol : IsInventoryStieltjesSolution z₀ F z) {t : ℝ} (ht : 0 ≤ t) :
    z t = skorokhodReflect z₀ (fun s ↦ s - (F s - F 0)) t := by
  have hZ := isInventoryStieltjesSolution_skorokhodReflect_of_pos_margin hz₀ F hpos
  have hzero : ∀ {W : ℝ → ℝ},
      (∀ u ≥ 0, W u = z₀ + (u - (F u - F 0)) + ∫ s in Ioc 0 u, zeroLevelIndicator W s ∂F.measure) →
      ∫ s in Ioc 0 t, zeroLevelIndicator W s ∂F.measure = 0 := fun {W} hW ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ zeroLevelIndicator_of_pos (by
      have hnn := setIntegral_nonneg (μ := F.measure) (s := Ioc 0 s) measurableSet_Ioc
        fun r _ ↦ zeroLevelIndicator_nonneg W r
      linarith [hW s hs.1.le, hpos s hs.1]), integral_zero]
  rw [hsol.2.2 t ht, hZ.2.2 t ht, hzero hsol.2.2, hzero hZ.2.2]

private lemma skorokhodReflect_sub_two_mul {z₀ t : ℝ} (ht : 0 ≤ t) :
    skorokhodReflect z₀ (fun s ↦ s - 2 * s) t = z₀ - t + max 0 (t - z₀) := by
  have heq : (fun s : ℝ ↦ s - 2 * s) = fun s ↦ (-1) * s := by ext s; ring
  rw [skorokhodReflect_apply, heq, skorokhodRegulator_mul_of_nonpos (by norm_num) ht]; ring_nf

private lemma lipschitzOnWith_two_mul (t : ℝ) :
    LipschitzOnWith 2 (fun s : ℝ ↦ 2 * s) (uIcc 0 t) :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun _ _ _ _ ↦ by
    simp only [NNReal.coe_ofNat, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2), le_rfl]

/-- Supercritical refutation for `IsInventoryStieltjesSolution` ($F(t) = 2 t$, $z_0 = 0$). -/
theorem not_isInventoryStieltjesSolution_linear_two :
    ¬ IsInventoryStieltjesSolution 0 ((2 : ℝ≥0) • StieltjesFunction.id)
        (skorokhodReflect 0 (fun s ↦ s - 2 * s)) := fun hsol ↦ by
  let F : StieltjesFunction ℝ := (2 : ℝ≥0) • StieltjesFunction.id
  have hz0 : ∀ t ≥ 0, skorokhodReflect 0 (fun s ↦ s - 2 * s) t = 0 := fun t ht ↦ by
    rw [skorokhodReflect_sub_two_mul ht, sub_zero, max_eq_right ht]; ring
  have hint : ∫ s in Ioc (0 : ℝ) 1,
      zeroLevelIndicator (skorokhodReflect 0 (fun s ↦ s - 2 * s)) s ∂F.measure = 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      zeroLevelIndicator_of_eq_zero (hz0 s hs.1.le), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, StieltjesFunction.measure_Ioc]
    change (ENNReal.ofReal (2 * 1 - 2 * 0)).toReal = 2; norm_num
  have h1 := hsol.2.2 1 zero_le_one
  change skorokhodReflect 0 (fun s ↦ s - 2 * s) 1 = 0 + (1 - (2 * 1 - 2 * 0)) +
    ∫ s in Ioc 0 1, zeroLevelIndicator (skorokhodReflect 0 (fun s ↦ s - 2 * s)) s ∂F.measure at h1
  rw [hz0 1 zero_le_one, hint] at h1; linarith

/-- Nontrivial positive witness for `IsInventoryStieltjesSolution`. -/
theorem exists_isInventoryStieltjesSolution_nontrivial :
    ∃ (z₀ : ℝ) (F : StieltjesFunction ℝ) (z : ℝ → ℝ),
      F 0 ≠ F 1 ∧ z 0 ≠ z 1 ∧ IsInventoryStieltjesSolution z₀ F z := by
  let F : StieltjesFunction ℝ := (1 / 2 : ℝ≥0) • StieltjesFunction.id
  have hF : ∀ x : ℝ, F x = (1 / 2 : ℝ) * x := fun x ↦ by
    change ((1 / 2 : ℝ≥0) : ℝ) * x = (1 / 2 : ℝ) * x; norm_num
  have hpos : ∀ s > 0, 0 < 0 + (s - (F s - F 0)) := fun s hs ↦ by rw [hF s, hF 0]; linarith
  have hsol := isInventoryStieltjesSolution_skorokhodReflect_of_pos_margin (z₀ := 0) le_rfl F hpos
  refine ⟨0, F, _, by rw [hF 0, hF 1]; norm_num, ?_, hsol⟩
  have hz0 := skorokhodReflect_zero (z₀ := 0) (y := fun s ↦ s - (F s - F 0)) le_rfl (by simp)
  have hnn := setIntegral_nonneg (μ := F.measure) (s := Ioc 0 1) measurableSet_Ioc
    fun r _ ↦ zeroLevelIndicator_nonneg (skorokhodReflect 0 (fun s ↦ s - (F s - F 0))) r
  linarith [hsol.2.2 1 zero_le_one, hpos 1 zero_lt_one]

/-- Active-reflection positive witness for `IsInventoryNetDeficitSolution`. -/
theorem exists_isInventoryNetDeficitSolution_nontrivial :
    ∃ (z₀ : ℝ) (x z : ℝ → ℝ), x 0 ≠ x 1 ∧ z 0 ≠ z 1 ∧ IsInventoryNetDeficitSolution z₀ x z := by
  refine ⟨1, fun t ↦ 2 * t, _, by norm_num, ?_,
    isInventoryNetDeficitSolution_skorokhodReflect_of_lipschitz zero_le_one (by norm_num)
      (fun _ _ _ _ huv ↦ by linarith) fun t _ ↦ ⟨2, lipschitzOnWith_two_mul t⟩⟩
  rw [skorokhodReflect_zero zero_le_one (by norm_num), skorokhodReflect_sub_two_mul zero_le_one]
  norm_num

/-- Non-tautology witness for `IsInventoryNetDeficitSolution`. -/
theorem exists_not_isInventoryNetDeficitSolution :
    ∃ (z₀ : ℝ) (x z : ℝ → ℝ), (∀ t ≥ 0, 0 ≤ z t) ∧ ¬ IsInventoryNetDeficitSolution z₀ x z :=
  ⟨0, fun t ↦ 2 * t, id, fun _ ht ↦ ht, fun h ↦ by
    have h1 := eq_skorokhodReflect_of_isInventoryNetDeficitSolution le_rfl (by simp)
      (fun _ _ _ _ huv ↦ by linarith) (fun t _ ↦ ⟨2, lipschitzOnWith_two_mul t⟩) h zero_le_one
    rw [skorokhodReflect_sub_two_mul zero_le_one] at h1; norm_num at h1⟩

end BoundaryIntegralEquations

end ProbabilityTheory
