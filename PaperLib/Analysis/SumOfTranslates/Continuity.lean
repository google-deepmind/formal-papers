/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SumOfTranslates.Defs
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.EReal.BigOperators
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Topology.Instances.EReal
import TauCeti.Topology.Semicontinuity.CompactInfimum

/-!
# Continuity and Semicontinuity of Interval Sum of Translates Maxima

This module establishes kernel regularity and the continuity and upper semicontinuity theory for
Fenton's sum of translates maxima on the unit interval $[0, 1]$:

1. **Kernel regularity and endpoint limits**: every `IsKernelFun K` is extended continuous and
   bounded above on $[-1, 1]$ (`IsKernelFun.continuousOn_Icc`, `IsKernelFun.bddAbove_Icc`); every
   $1$-periodic kernel `IsPeriodicKernel K` is continuous on $\mathbb{R}$, bounded above, and
   descends continuously to $\mathbb{T}$ (`IsPeriodicKernel.continuous_torusFun`). Conversely, any
   real function concave on $(-1, 0)$ and $(0, 1)$ with matching limits at $0$ extends to an
   `IsKernelFun` (`kernelExtend`, `isKernelFun_kernelExtend`).
2. **Interval global maxima (Farkas–Nagy–Révész, JMAA Lemma 3.3)**: for any kernel functions
   and any external $n$-field function $J$ on $[0, 1]$, `intervalMaxSup K J` is finite and
   continuous on $[0, 1]^n$ (`intervalMaxSup_ne_bot`, `intervalMaxSup_ne_top`,
   `continuousOn_intervalMaxSup`).
3. **Interval maxima (Farkas–Nagy–Révész, JMAA Lemma 3.1 & Prop. 3.6(a))**:
   on `closedIntervalSimplex n`, each `intervalMax K J · k` is upper semicontinuous when $J$ is
   upper semicontinuous (`upperSemicontinuousOn_intervalMax_of_upperSemicontinuousOn`), and
   extended continuous when $J$ is extended continuous (`continuousOn_intervalMax_of_continuousOn`)
   or when all kernels $K_j$ are singular (`continuousOn_intervalMax_of_singular`).

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace SumOfTranslates

/-! ### Semicontinuity and continuity supremum helpers in `EReal` -/

private theorem upperSemicontinuous_iSup_of_compactSpace {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] {f : X × Y → EReal}
    (hf : UpperSemicontinuous f) : UpperSemicontinuous fun y ↦ ⨆ x, f (x, y) :=
  LowerSemicontinuous.iInf_of_compactSpace (β := ERealᵒᵈ) hf

private theorem continuous_iSup_of_compactSpace {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] {f : X × Y → EReal}
    (hf : Continuous f) : Continuous fun y ↦ ⨆ x, f (x, y) :=
  Continuous.iInf_of_compactSpace (β := ERealᵒᵈ) hf

private theorem upperSemicontinuous_add_of_ne_top {X : Type*} [TopologicalSpace X]
    {u v : X → EReal} (hu : UpperSemicontinuous u) (hv : UpperSemicontinuous v)
    (hu_top : ∀ x, u x ≠ ⊤) (hv_top : ∀ x, v x ≠ ⊤) :
    UpperSemicontinuous fun x ↦ u x + v x := by
  intro x₀ c hc
  by_cases hu_bot : u x₀ = ⊥
  · obtain ⟨B, hB⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (hv_top x₀))
    have hv_lt : ∀ᶠ x in 𝓝 x₀, v x < (B : EReal) := hv x₀ (B : EReal) hB.1
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact Filter.Eventually.of_forall fun x ↦
        lt_top_iff_ne_top.mpr (EReal.add_ne_top (hu_top x) (hv_top x))
    · have hc_nb : c ≠ ⊥ := bot_lt_iff_ne_bot.mp (bot_le.trans_lt hc)
      lift c to ℝ using ⟨hc_top, hc_nb⟩
      have hu_lt : ∀ᶠ x in 𝓝 x₀, u x < ((c - B - 1 : ℝ) : EReal) := by
        refine hu x₀ ((c - B - 1 : ℝ) : EReal) ?_
        change u x₀ < _
        rw [hu_bot]
        exact EReal.bot_lt_coe _
      filter_upwards [hu_lt, hv_lt] with x hux hvx
      have hadd : u x + v x < ((c - B - 1 : ℝ) : EReal) + (B : EReal) :=
        EReal.add_lt_add hux hvx
      refine hadd.trans_le ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · by_cases hv_bot : v x₀ = ⊥
    · obtain ⟨B, hB⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (hu_top x₀))
      have hu_lt : ∀ᶠ x in 𝓝 x₀, u x < (B : EReal) := hu x₀ (B : EReal) hB.1
      rcases eq_or_ne c ⊤ with rfl | hc_top
      · exact Filter.Eventually.of_forall fun x ↦
          lt_top_iff_ne_top.mpr (EReal.add_ne_top (hu_top x) (hv_top x))
      · have hc_nb : c ≠ ⊥ := bot_lt_iff_ne_bot.mp (bot_le.trans_lt hc)
        lift c to ℝ using ⟨hc_top, hc_nb⟩
        have hv_lt : ∀ᶠ x in 𝓝 x₀, v x < ((c - B - 1 : ℝ) : EReal) := by
          refine hv x₀ ((c - B - 1 : ℝ) : EReal) ?_
          change v x₀ < _
          rw [hv_bot]
          exact EReal.bot_lt_coe _
        filter_upwards [hu_lt, hv_lt] with x hux hvx
        have hadd : u x + v x < (B : EReal) + ((c - B - 1 : ℝ) : EReal) :=
          EReal.add_lt_add hux hvx
        refine hadd.trans_le ?_
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
    · set a := (u x₀).toReal
      set b := (v x₀).toReal
      have hua : u x₀ = (a : EReal) := (EReal.coe_toReal (hu_top x₀) hu_bot).symm
      have hvb : v x₀ = (b : EReal) := (EReal.coe_toReal (hv_top x₀) hv_bot).symm
      change u x₀ + v x₀ < c at hc
      rw [hua, hvb, ← EReal.coe_add] at hc
      obtain ⟨δ, hδ⟩ := EReal.exists_between_coe_real hc
      have hδ1 : ((a + b : ℝ) : EReal) < (δ : EReal) := hδ.1
      rw [EReal.coe_lt_coe_iff] at hδ1
      set ε := (δ - (a + b)) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hu_lt : ∀ᶠ x in 𝓝 x₀, u x < ((a + ε : ℝ) : EReal) := by
        refine hu x₀ _ ?_
        change u x₀ < _
        rw [hua, EReal.coe_lt_coe_iff]
        linarith
      have hv_lt : ∀ᶠ x in 𝓝 x₀, v x < ((b + ε : ℝ) : EReal) := by
        refine hv x₀ _ ?_
        change v x₀ < _
        rw [hvb, EReal.coe_lt_coe_iff]
        linarith
      filter_upwards [hu_lt, hv_lt] with x hux hvx
      have hadd := EReal.add_lt_add hux hvx
      rw [← EReal.coe_add] at hadd
      refine hadd.trans (lt_of_le_of_lt ?_ hδ.2)
      rw [EReal.coe_le_coe_iff]
      dsimp [ε]
      linarith

private theorem continuousOn_add_of_ne_top {X : Type*} [TopologicalSpace X] {s : Set X}
    {u v : X → EReal} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hu_top : ∀ x ∈ s, u x ≠ ⊤) (hv_top : ∀ x ∈ s, v x ≠ ⊤) :
    ContinuousOn (fun x ↦ u x + v x) s := by
  intro x hx
  have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (u x, v x) :=
    EReal.continuousAt_add (Or.inl (hu_top x hx)) (Or.inr (hv_top x hx))
  have hpair : ContinuousWithinAt (fun y ↦ (u y, v y)) s x := (hu x hx).prodMk (hv x hx)
  exact hadd.comp_continuousWithinAt hpair (f := fun y ↦ (u y, v y))

private theorem sum_ne_top_of_ne_top {ι : Type*} (t : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ t, f i ≠ ⊤) : (∑ i ∈ t, f i) ≠ ⊤ := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_top (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem sum_ne_bot_of_ne_bot {ι : Type*} (t : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ t, f i ≠ ⊥) : (∑ i ∈ t, f i) ≠ ⊥ := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, EReal.add_ne_bot_iff]
    exact ⟨hf a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private theorem ne_bot_of_le {a b : EReal} (ha : a ≠ ⊥) (hab : a ≤ b) : b ≠ ⊥ :=
  fun hb ↦ ha (le_bot_iff.mp (hab.trans_eq hb))

private theorem continuousOn_finset_sum_of_ne_top {ι X : Type*} [TopologicalSpace X]
    (s : Set X) (t : Finset ι) {f : ι → X → EReal}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) (hf_top : ∀ i ∈ t, ∀ x ∈ s, f i x ≠ ⊤) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction with
  | empty => simp [continuousOn_const]
  | @insert a u ha ih =>
    have hcont : ContinuousOn (fun x ↦ f a x + ∑ i ∈ u, f i x) s :=
      continuousOn_add_of_ne_top
        (hf a (Finset.mem_insert_self a u))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hf_top i (Finset.mem_insert_of_mem hi)))
        (hf_top a (Finset.mem_insert_self a u))
        (fun x hx ↦ sum_ne_top_of_ne_top u fun i hi ↦
          hf_top i (Finset.mem_insert_of_mem hi) x hx)
    simpa [Finset.sum_insert ha] using hcont

private theorem continuous_finset_sum_of_ne_top {ι X : Type*} [TopologicalSpace X]
    (t : Finset ι) {f : ι → X → EReal}
    (hf : ∀ i ∈ t, Continuous (f i)) (hf_top : ∀ i ∈ t, ∀ x, f i x ≠ ⊤) :
    Continuous (fun x ↦ ∑ i ∈ t, f i x) := by
  rw [← continuousOn_univ]
  exact continuousOn_finset_sum_of_ne_top univ t (fun i hi ↦ (hf i hi).continuousOn)
    fun i hi x _ ↦ hf_top i hi x

/-! ### Kernel continuity, upper bounds, and endpoint limit construction -/

/-- Every `IsKernelFun` is extended continuous on $[-1, 1]$. -/
theorem IsKernelFun.continuousOn_Icc {K : ℝ → EReal} (hK : IsKernelFun K) :
    ContinuousOn K (Icc (-1 : ℝ) 1) := by
  intro t ht
  rcases lt_or_eq_of_le ht.1 with ht1 | rfl
  · rcases lt_or_eq_of_le ht.2 with ht2 | rfl
    · rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · have hI : Ioo (-1 : ℝ) 0 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht1, hneg⟩
        have hcr : ContinuousAt (fun s ↦ (K s).toReal) t :=
          (hK.concave_neg.continuousOn isOpen_Ioo).continuousAt hI
        have hcK : ContinuousAt (fun s ↦ ((K s).toReal : EReal)) t :=
          continuous_coe_real_ereal.continuousAt.comp hcr
        have heq : (fun s ↦ ((K s).toReal : EReal)) =ᶠ[𝓝 t] K := by
          filter_upwards [hI] with s hs
          exact EReal.coe_toReal (hK.ne_top s ⟨hs.1.le, hs.2.le.trans zero_le_one⟩)
            (hK.ne_bot_neg s hs)
        exact (hcK.congr heq).continuousWithinAt
      · exact hK.continuousAt_zero.continuousWithinAt
      · have hI : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hpos, ht2⟩
        have hcr : ContinuousAt (fun s ↦ (K s).toReal) t :=
          (hK.concave_pos.continuousOn isOpen_Ioo).continuousAt hI
        have hcK : ContinuousAt (fun s ↦ ((K s).toReal : EReal)) t :=
          continuous_coe_real_ereal.continuousAt.comp hcr
        have heq : (fun s ↦ ((K s).toReal : EReal)) =ᶠ[𝓝 t] K := by
          filter_upwards [hI] with s hs
          exact EReal.coe_toReal (hK.ne_top s ⟨by linarith [hs.1], hs.2.le⟩)
            (hK.ne_bot_pos s hs)
        exact (hcK.congr heq).continuousWithinAt
    · exact hK.continuousWithinAt_one.mono Icc_subset_Iic_self
  · exact hK.continuousWithinAt_neg_one.mono Icc_subset_Ici_self

/-- Every `IsKernelFun` is bounded above by a real constant on $[-1, 1]$. -/
theorem IsKernelFun.bddAbove_Icc {K : ℝ → EReal} (hK : IsKernelFun K) :
    ∃ B : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, K t ≤ (B : EReal) := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
    hK.continuousOn_Icc
  rcases eq_or_ne (K t₀) ⊥ with hbot | hnbot
  · refine ⟨0, fun t ht ↦ ?_⟩
    have hle : K t ≤ K t₀ := hmax ht
    rw [hbot] at hle
    exact hle.trans bot_le
  · refine ⟨(K t₀).toReal, fun t ht ↦ ?_⟩
    have hcoe : ((K t₀).toReal : EReal) = K t₀ := EReal.coe_toReal (hK.ne_top t₀ ht₀) hnbot
    rw [hcoe]
    exact hmax ht

/-- Every $1$-periodic kernel function is continuous everywhere on $\mathbb{R}$. -/
theorem IsPeriodicKernel.continuous {K : ℝ → EReal} (hK : IsPeriodicKernel K) : Continuous K := by
  rw [continuous_iff_continuousAt]
  intro t
  set r := torusLift0 (t : UnitAddCircle)
  have hr : r ∈ Ico (0 : ℝ) 1 := torusLift0_mem_Ico (t : UnitAddCircle)
  have hcoe : ((r : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := coe_torusLift0 (t : UnitAddCircle)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hcoe)
  have hc_at : ContinuousAt K (t - m) := by
    have htm : t - m = r := by
      have : (m : ℤ) • (1 : ℝ) = -r + t := hm
      simp only [zsmul_eq_mul, mul_one] at this
      linarith
    rw [htm]
    rcases eq_or_lt_of_le hr.1 with hr0 | hrpos
    · rw [← hr0]
      exact hK.1.continuousAt_zero
    · exact hK.1.continuousOn_Icc.continuousAt (Icc_mem_nhds (by linarith) hr.2)
  have hcomp : ContinuousAt (K ∘ fun s ↦ s - (m : ℝ)) t :=
    ContinuousAt.comp (g := K) (f := fun s : ℝ ↦ s - (m : ℝ)) hc_at
      (continuous_id.sub continuous_const).continuousAt
  refine hcomp.congr ?_
  filter_upwards with s
  have hper := hK.2.int_mul (-m) s
  simpa [Function.comp_def, sub_eq_add_neg, zsmul_eq_mul, mul_one] using hper

/-- Every $1$-periodic kernel function is globally bounded above on $\mathbb{R}$. -/
theorem IsPeriodicKernel.bddAbove {K : ℝ → EReal} (hK : IsPeriodicKernel K) :
    ∃ B : ℝ, ∀ t : ℝ, K t ≤ (B : EReal) := by
  obtain ⟨B, hB⟩ := hK.1.bddAbove_Icc
  refine ⟨B, fun t ↦ ?_⟩
  have hmem : torusLift0 (t : UnitAddCircle) ∈ Icc (-1 : ℝ) 1 := by
    have hIco : torusLift0 (t : UnitAddCircle) ∈ Ico (0 : ℝ) 1 := torusLift0_mem_Ico _
    exact ⟨by linarith [hIco.1], hIco.2.le⟩
  have h1 := hB _ hmem
  rwa [← torusFun_def K (t : UnitAddCircle), torusFun_coe_of_periodic hK.2] at h1

/-- Descending a $1$-periodic kernel function to $\mathbb{T}$ yields a continuous map. -/
theorem IsPeriodicKernel.continuous_torusFun {K : ℝ → EReal} (hK : IsPeriodicKernel K) :
    Continuous (torusFun K) := by
  rw [(QuotientAddGroup.isQuotientMap_mk _).continuous_iff]
  have hcomp : torusFun K ∘ ((↑) : ℝ → UnitAddCircle) = K := funext (torusFun_coe_of_periodic hK.2)
  rw [hcomp]
  exact hK.continuous

/-- Extended-real extension of a function $k : (-1, 0) \cup (0, 1) \to \mathbb{R}$ concave on
both subintervals, setting $-1, 0, 1$ to its one-sided limits. -/
def kernelExtend (k : ℝ → ℝ) (t : ℝ) : EReal :=
  if t = -1 then limsup (fun s ↦ (k s : EReal)) (𝓝[>] (-1))
  else if t = 0 then limsup (fun s ↦ (k s : EReal)) (𝓝[>] 0)
  else if t = 1 then limsup (fun s ↦ (k s : EReal)) (𝓝[<] 1)
  else (k t : EReal)

/-- On $(-1, 0)$, `kernelExtend` agrees with `k`. -/
@[simp, grind =]
theorem kernelExtend_of_mem_Ioo_neg {k : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) :
    kernelExtend k t = (k t : EReal) := by
  have hm1 : t ≠ -1 := ne_of_gt ht.1
  have h0 : t ≠ 0 := ne_of_lt ht.2
  have h1 : t ≠ 1 := by linarith [ht.2]
  simp [kernelExtend, hm1, h0, h1]

/-- On $(0, 1)$, `kernelExtend` agrees with `k`. -/
@[simp, grind =]
theorem kernelExtend_of_mem_Ioo_pos {k : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    kernelExtend k t = (k t : EReal) := by
  have hm1 : t ≠ -1 := by linarith [ht.1]
  have h0 : t ≠ 0 := ne_of_gt ht.1
  have h1 : t ≠ 1 := ne_of_lt ht.2
  simp [kernelExtend, hm1, h0, h1]

private theorem bddAbove_of_concaveOn_Ioo {a b : ℝ} (hab : a < b) {k : ℝ → ℝ}
    (hk : ConcaveOn ℝ (Ioo a b) k) : ∃ B : ℝ, ∀ t ∈ Ioo a b, k t ≤ B := by
  set c := (3 * a + b) / 4
  set d := (a + b) / 2
  set e := (a + 3 * b) / 4
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have he : e ∈ Ioo a b := ⟨by dsimp [e]; linarith, by dsimp [e]; linarith⟩
  have hcd : c < d := by dsimp [c, d]; linarith
  have hde : d < e := by dsimp [d, e]; linarith
  set m₁ := (k d - k c) / (d - c)
  set m₂ := (k e - k d) / (e - d)
  refine ⟨k d + (|m₁| + |m₂|) * (b - a), fun t ht ↦ ?_⟩
  rcases lt_trichotomy t d with htd | rfl | hdt
  · have hsl := hk.slope_anti_adjacent ht he htd hde
    have hmul : m₂ * (d - t) ≤ k d - k t := (le_div_iff₀ (sub_pos.mpr htd)).mp hsl
    have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
    have hdt_le : d - t ≤ b - a := by dsimp [d]; linarith [ht.1]
    have h1 : -m₂ * (d - t) ≤ |m₂| * (b - a) := by
      have : -m₂ ≤ |m₂| := neg_le_abs m₂
      nlinarith [sub_nonneg.mpr htd.le, abs_nonneg m₂]
    have h2 : 0 ≤ |m₁| * (b - a) := mul_nonneg (abs_nonneg m₁) hba
    linarith
  · have h1 : 0 ≤ (|m₁| + |m₂|) * (b - a) :=
      mul_nonneg (add_nonneg (abs_nonneg m₁) (abs_nonneg m₂)) (sub_pos.mpr hab).le
    linarith
  · have hsl := hk.slope_anti_adjacent hc ht hcd hdt
    have hmul : k t - k d ≤ m₁ * (t - d) := (div_le_iff₀ (sub_pos.mpr hdt)).mp hsl
    have hba : 0 ≤ b - a := (sub_pos.mpr hab).le
    have htd_le : t - d ≤ b - a := by dsimp [d]; linarith [ht.2]
    have h1 : m₁ * (t - d) ≤ |m₁| * (b - a) := by
      have : m₁ ≤ |m₁| := le_abs_self m₁
      nlinarith [sub_nonneg.mpr hdt.le, abs_nonneg m₁]
    have h2 : 0 ≤ |m₂| * (b - a) := mul_nonneg (abs_nonneg m₂) hba
    linarith

private theorem exists_tendsto_nhdsLT_of_concaveOn_Ioo {a b : ℝ} (hab : a < b) {k : ℝ → ℝ}
    (hk : ConcaveOn ℝ (Ioo a b) k) :
    ∃ L : EReal, L ≠ ⊤ ∧ Tendsto (fun t ↦ (k t : EReal)) (𝓝[<] b) (𝓝 L) := by
  obtain ⟨B, hB⟩ := bddAbove_of_concaveOn_Ioo hab hk
  set c := (a + b) / 2
  have hcb : c < b := by dsimp [c]; linarith
  by_cases hmono : MonotoneOn k (Ioo c b)
  · have hne : (Ioo c b).Nonempty := ⟨(c + b) / 2, by linarith, by linarith⟩
    have hbdd : BddAbove (k '' Ioo c b) :=
      ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ⟨by dsimp [c] at ht; linarith [ht.1], ht.2⟩⟩
    have htend := hmono.tendsto_nhdsWithin_Ioo_left hne hbdd
    refine ⟨((sSup (k '' Ioo c b) : ℝ) : EReal), EReal.coe_ne_top _, ?_⟩
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp htend
  · rw [MonotoneOn] at hmono
    push Not at hmono
    obtain ⟨u, hu, v, hv, huv_le, hkuv⟩ := hmono
    have huv : u < v := lt_of_le_of_ne huv_le fun heq ↦ by subst heq; exact lt_irrefl _ hkuv
    have hvb : v < b := hv.2
    have hanti : AntitoneOn (fun t ↦ (k t : EReal)) (Ioo v b) := by
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hxylt
      · rfl
      · have hu_ab : u ∈ Ioo a b := ⟨by dsimp [c] at hu; linarith [hu.1], hu.2⟩
        have hv_ab : v ∈ Ioo a b := ⟨by dsimp [c] at hv; linarith [hv.1], hv.2⟩
        have hx_ab : x ∈ Ioo a b := ⟨by dsimp [c] at hv; linarith [hv.1, hx.1], hx.2⟩
        have hy_ab : y ∈ Ioo a b := ⟨by dsimp [c] at hv; linarith [hv.1, hx.1, hxy], hy.2⟩
        have hsl1 := hk.slope_anti_adjacent hu_ab hx_ab huv hx.1
        have hsl2 := hk.slope_anti_adjacent hv_ab hy_ab hx.1 hxylt
        have hneg : (k v - k u) / (v - u) < 0 :=
          div_neg_of_neg_of_pos (sub_neg.mpr hkuv) (sub_pos.mpr huv)
        have hlt : (k y - k x) / (y - x) < 0 := (hsl2.trans hsl1).trans_lt hneg
        have hkyx : k y < k x := sub_neg.mp ((div_neg_iff.mp hlt).elim
          (fun h ↦ absurd (sub_pos.mpr hxylt) h.2.asymm) (fun h ↦ h.1))
        exact EReal.coe_le_coe_iff.mpr hkyx.le
    have hne : (Ioo v b).Nonempty := ⟨(v + b) / 2, by linarith, by linarith⟩
    have htend := hanti.tendsto_nhdsWithin_Ioo_left hne (OrderBot.bddBelow _)
    refine ⟨sInf ((fun t ↦ (k t : EReal)) '' Ioo v b), ?_, htend⟩
    have hm : (v + b) / 2 ∈ Ioo v b := ⟨by linarith, by linarith⟩
    have hle : sInf ((fun t ↦ (k t : EReal)) '' Ioo v b) ≤ (k ((v + b) / 2) : EReal) :=
      csInf_le (OrderBot.bddBelow _) (mem_image_of_mem _ hm)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

private theorem exists_tendsto_nhdsGT_of_concaveOn_Ioo {a b : ℝ} (hab : a < b) {k : ℝ → ℝ}
    (hk : ConcaveOn ℝ (Ioo a b) k) :
    ∃ L : EReal, L ≠ ⊤ ∧ Tendsto (fun t ↦ (k t : EReal)) (𝓝[>] a) (𝓝 L) := by
  set k' : ℝ → ℝ := fun t ↦ k (-t)
  have hk' : ConcaveOn ℝ (Ioo (-b) (-a)) k' := by
    refine ⟨convex_Ioo (-b) (-a), fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hx' : -x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy' : -y ∈ Ioo a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := hk.2 hx' hy' hu hv huv
    simpa [k', smul_eq_mul, neg_add, mul_neg, add_comm] using h
  obtain ⟨L, hLtop, hL⟩ := exists_tendsto_nhdsLT_of_concaveOn_Ioo (by linarith : -b < -a) hk'
  refine ⟨L, hLtop, ?_⟩
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] a) (𝓝[<] (-a)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_lt_neg ht
  simpa [Function.comp_def, k'] using hL.comp hneg

/-- Any real function concave on $(-1, 0)$ and $(0, 1)$ with matching one-sided limits at $0$
extends via `kernelExtend` to an `IsKernelFun`. -/
theorem isKernelFun_kernelExtend {k : ℝ → ℝ} (hk_neg : ConcaveOn ℝ (Ioo (-1 : ℝ) 0) k)
    (hk_pos : ConcaveOn ℝ (Ioo (0 : ℝ) 1) k)
    (h0 : limsup (fun s ↦ (k s : EReal)) (𝓝[>] 0) =
      limsup (fun s ↦ (k s : EReal)) (𝓝[<] 0)) :
    IsKernelFun (kernelExtend k) := by
  obtain ⟨Lm1, hLm1_top, hLm1⟩ := exists_tendsto_nhdsGT_of_concaveOn_Ioo (by norm_num) hk_neg
  obtain ⟨L0m, hL0m_top, hL0m⟩ := exists_tendsto_nhdsLT_of_concaveOn_Ioo (by norm_num) hk_neg
  obtain ⟨L0p, hL0p_top, hL0p⟩ := exists_tendsto_nhdsGT_of_concaveOn_Ioo (by norm_num) hk_pos
  obtain ⟨L1, hL1_top, hL1⟩ := exists_tendsto_nhdsLT_of_concaveOn_Ioo (by norm_num) hk_pos
  have heq_m1 : kernelExtend k (-1) = Lm1 := by
    simp [kernelExtend, hLm1.limsup_eq]
  have heq_0 : kernelExtend k 0 = L0p := by
    have : kernelExtend k 0 = limsup (fun s ↦ (k s : EReal)) (𝓝[>] 0) := by
      simp [kernelExtend]
    rw [this, hL0p.limsup_eq]
  have heq_0_neg : kernelExtend k 0 = L0m := by
    have : kernelExtend k 0 = limsup (fun s ↦ (k s : EReal)) (𝓝[>] 0) := by
      simp [kernelExtend]
    rw [this, h0, hL0m.limsup_eq]
  have heq_1 : kernelExtend k 1 = L1 := by
    have hne1 : (1 : ℝ) ≠ -1 := by norm_num
    have hne0 : (1 : ℝ) ≠ 0 := by norm_num
    simp [kernelExtend, hne1, hne0, hL1.limsup_eq]
  refine
    { ne_top := fun t ht ↦ ?_
      ne_bot_neg := fun t ht ↦ by rw [kernelExtend_of_mem_Ioo_neg ht]; exact EReal.coe_ne_bot _
      ne_bot_pos := fun t ht ↦ by rw [kernelExtend_of_mem_Ioo_pos ht]; exact EReal.coe_ne_bot _
      concave_neg := hk_neg.congr fun t ht ↦ by simp [kernelExtend_of_mem_Ioo_neg ht]
      concave_pos := hk_pos.congr fun t ht ↦ by simp [kernelExtend_of_mem_Ioo_pos ht]
      continuousAt_zero := ?_
      continuousWithinAt_neg_one := ?_
      continuousWithinAt_one := ?_ }
  · rcases eq_or_lt_of_le ht.1 with rfl | htm1
    · rw [heq_m1]; exact hLm1_top
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [heq_1]; exact hL1_top
      · rcases lt_trichotomy t 0 with hneg | rfl | hpos
        · rw [kernelExtend_of_mem_Ioo_neg ⟨htm1, hneg⟩]; exact EReal.coe_ne_top _
        · rw [heq_0]; exact hL0p_top
        · rw [kernelExtend_of_mem_Ioo_pos ⟨hpos, ht1⟩]; exact EReal.coe_ne_top _
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, heq_0_neg]
      refine hL0m.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with s hs
      exact (kernelExtend_of_mem_Ioo_neg hs).symm
    · rw [ContinuousWithinAt, heq_0]
      refine hL0p.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact (kernelExtend_of_mem_Ioo_pos hs).symm
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, heq_m1]
    refine hLm1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with s hs
    exact (kernelExtend_of_mem_Ioo_neg hs).symm
  · rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, heq_1]
    refine hL1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
    exact (kernelExtend_of_mem_Ioo_pos hs).symm

/-! ### Sum of translates regularity and interval global maxima (JMAA Lemma 3.3) -/

private theorem sub_mem_Icc_neg_one_one {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : t - x ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [ht.1, hx.2], by linarith [ht.2, hx.1]⟩

/-- On $[0, 1]^n \times [0, 1]$, `pureSumTranslates K` never takes `⊤`. -/
theorem pureSumTranslates_ne_top {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pureSumTranslates K x t ≠ ⊤ := by
  rw [pureSumTranslates_apply]
  exact sum_ne_top_of_ne_top Finset.univ fun j _ ↦
    (hK j).ne_top (t - x j) (sub_mem_Icc_neg_one_one ht (hx j))

/-- On $\mathbb{R}^n \times \mathbb{R}$, periodic kernels give `pureSumTranslates K ≠ ⊤`. -/
theorem pureSumTranslates_ne_top_of_periodic {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (x : Fin n → ℝ) (t : ℝ) :
    pureSumTranslates K x t ≠ ⊤ := by
  rw [pureSumTranslates_apply]
  exact sum_ne_top_of_ne_top Finset.univ fun j _ ↦ (hK j).ne_top (t - x j)

/-- On $\mathbb{T}^n \times \mathbb{T}$, periodic kernels give `torusPureSumTranslates K ≠ ⊤`. -/
theorem torusPureSumTranslates_ne_top {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) (y : Fin n → UnitAddCircle) (t : UnitAddCircle) :
    torusPureSumTranslates K y t ≠ ⊤ := by
  rw [torusPureSumTranslates_apply]
  refine sum_ne_top_of_ne_top Finset.univ fun j _ ↦ ?_
  have hmem : torusLift0 (t - y j) ∈ Icc (-1 : ℝ) 1 := by
    have hIco : torusLift0 (t - y j) ∈ Ico (0 : ℝ) 1 := torusLift0_mem_Ico _
    exact ⟨by linarith [hIco.1], hIco.2.le⟩
  exact (hK j).1.ne_top _ hmem

/-- Joint continuity of `pureSumTranslates` on $[0, 1]^n \times [0, 1]$. -/
theorem continuousOn_pureSumTranslates {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ ↦ pureSumTranslates K p.1 p.2)
      ((Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) := by
  simp only [pureSumTranslates_apply]
  refine continuousOn_finset_sum_of_ne_top _ Finset.univ ?_ ?_
  · intro j _
    refine (hK j).continuousOn_Icc.comp
      ((continuous_snd.sub ((continuous_apply j).comp continuous_fst)).continuousOn) ?_
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    exact sub_mem_Icc_neg_one_one ht (hx j trivial)
  · intro j _ ⟨x, t⟩ ⟨hx, ht⟩
    exact (hK j).ne_top _ (sub_mem_Icc_neg_one_one ht (hx j trivial))

/-- Global joint continuity of `pureSumTranslates` for $1$-periodic kernels. -/
theorem continuous_pureSumTranslates_of_periodic {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ pureSumTranslates K p.1 p.2) := by
  simp only [pureSumTranslates_apply]
  refine continuous_finset_sum_of_ne_top Finset.univ ?_ ?_
  · intro j _
    exact (hK j).continuous.comp (continuous_snd.sub ((continuous_apply j).comp continuous_fst))
  · intro j _ ⟨x, t⟩
    exact (hK j).ne_top _

/-- Global joint continuity of `torusPureSumTranslates` for $1$-periodic kernels. -/
theorem continuous_torusPureSumTranslates {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsPeriodicKernel (K j)) :
    Continuous (fun p : (Fin n → UnitAddCircle) × UnitAddCircle ↦
      torusPureSumTranslates K p.1 p.2) := by
  simp only [torusPureSumTranslates_apply]
  refine continuous_finset_sum_of_ne_top Finset.univ ?_ ?_
  · intro j _
    exact (hK j).continuous_torusFun.comp
      (continuous_snd.sub ((continuous_apply j).comp continuous_fst))
  · intro j _ ⟨y, t⟩
    have hmem : torusLift0 (t - y j) ∈ Icc (-1 : ℝ) 1 := by
      have hIco : torusLift0 (t - y j) ∈ Ico (0 : ℝ) 1 := torusLift0_mem_Ico _
      exact ⟨by linarith [hIco.1], hIco.2.le⟩
    exact (hK j).1.ne_top _ hmem

/-- Finiteness (lower bound) of `intervalMaxSup` on $[0, 1]^n$ for an external $n$-field $J$. -/
theorem intervalMaxSup_ne_bot {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hJ : IsFieldFunOnIcc n J)
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
    intervalMaxSup K J x ≠ ⊥ := by
  rw [intervalMaxSup_def]
  rcases hJ.2 with ⟨s, hs, hcard⟩ | ⟨s, hs, hcard⟩
  · let bad : Finset ℝ := Finset.univ.image fun j ↦ if x j = 1 then (0 : ℝ) else x j
    have hbad : bad.card ≤ n := (Finset.card_image_le).trans (by simp)
    have hnon : (s \ bad).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.le_card_sdiff bad s
      omega
    obtain ⟨t₀, ht₀⟩ := hnon
    have ht₀s : t₀ ∈ s := (Finset.mem_sdiff.mp ht₀).1
    have ht₀bad : t₀ ∉ bad := (Finset.mem_sdiff.mp ht₀).2
    obtain ⟨ht₀_Ico, ht₀_ne⟩ := hs t₀ ht₀s
    have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht₀_Ico
    have hF_nbot : sumTranslates K J x t₀ ≠ ⊥ := by
      rw [sumTranslates_apply, EReal.add_ne_bot_iff]
      refine ⟨ht₀_ne, ?_⟩
      rw [pureSumTranslates_apply]
      refine sum_ne_bot_of_ne_bot Finset.univ fun j _ ↦ ?_
      have hmem_bad : (if x j = 1 then (0 : ℝ) else x j) ∈ bad :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hne : t₀ ≠ if x j = 1 then (0 : ℝ) else x j := fun heq ↦ ht₀bad (heq ▸ hmem_bad)
      by_cases hx1 : x j = 1
      · simp only [hx1, ↓reduceIte] at hne
        have hpos : 0 < t₀ := lt_of_le_of_ne ht₀_Ico.1 hne.symm
        exact (hK j).ne_bot_neg _ ⟨by linarith [hx1], by linarith [ht₀_Ico.2, hx1]⟩
      · simp only [hx1, ↓reduceIte] at hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hK j).ne_bot_neg _
            ⟨by linarith [ht₀_Ico.1, (hx j).2, Ne.lt_of_le hx1 (hx j).2], sub_neg.mpr hlt⟩
        · exact (hK j).ne_bot_pos _ ⟨sub_pos.mpr hgt, by linarith [ht₀_Ico.2, (hx j).1]⟩
    have hle : sumTranslates K J x t₀ ≤ ⨆ t ∈ Icc (0 : ℝ) 1, sumTranslates K J x t :=
      le_iSup₂ (f := fun t _ ↦ sumTranslates K J x t) t₀ ht₀_Icc
    exact ne_bot_of_le hF_nbot hle
  · let bad : Finset ℝ := Finset.univ.image fun j ↦ if x j = 0 then (1 : ℝ) else x j
    have hbad : bad.card ≤ n := (Finset.card_image_le).trans (by simp)
    have hnon : (s \ bad).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.le_card_sdiff bad s
      omega
    obtain ⟨t₀, ht₀⟩ := hnon
    have ht₀s : t₀ ∈ s := (Finset.mem_sdiff.mp ht₀).1
    have ht₀bad : t₀ ∉ bad := (Finset.mem_sdiff.mp ht₀).2
    obtain ⟨ht₀_Ioc, ht₀_ne⟩ := hs t₀ ht₀s
    have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht₀_Ioc
    have hF_nbot : sumTranslates K J x t₀ ≠ ⊥ := by
      rw [sumTranslates_apply, EReal.add_ne_bot_iff]
      refine ⟨ht₀_ne, ?_⟩
      rw [pureSumTranslates_apply]
      refine sum_ne_bot_of_ne_bot Finset.univ fun j _ ↦ ?_
      have hmem_bad : (if x j = 0 then (1 : ℝ) else x j) ∈ bad :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hne : t₀ ≠ if x j = 0 then (1 : ℝ) else x j := fun heq ↦ ht₀bad (heq ▸ hmem_bad)
      by_cases hx0 : x j = 0
      · simp only [hx0, ↓reduceIte] at hne
        have hlt1 : t₀ < 1 := lt_of_le_of_ne ht₀_Ioc.2 hne
        exact (hK j).ne_bot_pos _ ⟨by linarith [ht₀_Ioc.1, hx0], by linarith [hlt1, hx0]⟩
      · simp only [hx0, ↓reduceIte] at hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hK j).ne_bot_neg _ ⟨by linarith [ht₀_Ioc.1, (hx j).2], sub_neg.mpr hlt⟩
        · exact (hK j).ne_bot_pos _
            ⟨sub_pos.mpr hgt, by linarith [ht₀_Ioc.2, Ne.lt_of_le' hx0 (hx j).1]⟩
    have hle : sumTranslates K J x t₀ ≤ ⨆ t ∈ Icc (0 : ℝ) 1, sumTranslates K J x t :=
      le_iSup₂ (f := fun t _ ↦ sumTranslates K J x t) t₀ ht₀_Icc
    exact ne_bot_of_le hF_nbot hle

/-- Finiteness (upper bound) of `intervalMaxSup` on $[0, 1]^n$ when $J$ is bounded above. -/
theorem intervalMaxSup_ne_top {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hJ : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (B : EReal))
    {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
    intervalMaxSup K J x ≠ ⊤ := by
  obtain ⟨BJ, hBJ⟩ := hJ
  choose BK hBK using fun j ↦ (hK j).bddAbove_Icc
  rw [intervalMaxSup_def]
  refine ne_top_of_le_ne_top (EReal.coe_ne_top (BJ + ∑ j : Fin n, BK j)) ?_
  refine iSup₂_le fun t ht ↦ ?_
  rw [sumTranslates_apply, pureSumTranslates_apply]
  have hf : ∑ j : Fin n, K j (t - x j) ≤ ((∑ j : Fin n, BK j : ℝ) : EReal) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_le_sum fun j _ ↦ hBK j _ (sub_mem_Icc_neg_one_one ht (hx j))
  calc J t + ∑ j : Fin n, K j (t - x j)
      ≤ (BJ : EReal) + ((∑ j : Fin n, BK j : ℝ) : EReal) := add_le_add (hBJ t ht) hf
    _ = ((BJ + ∑ j : Fin n, BK j : ℝ) : EReal) := (EReal.coe_add _ _).symm

/-- Real-valued continuity of a truncated `pureSumTranslates` map on $[0, 1]^n \times [0, 1]$,
used in upper semicontinuity proofs for discontinuous upper-bounded $J$. -/
private theorem continuousOn_trunc_pureSumTranslates {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (C : ℝ) :
    ContinuousOn
      (fun p : (Fin n → ℝ) × ℝ ↦ (max (pureSumTranslates K p.1 p.2) (C : EReal)).toReal)
      ((Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) := by
  have hmax : ContinuousOn
      (fun p : (Fin n → ℝ) × ℝ ↦ max (pureSumTranslates K p.1 p.2) (C : EReal))
      ((Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_pureSumTranslates hK).sup continuousOn_const
  refine EReal.continuousOn_toReal.comp hmax fun p hp ↦ ?_
  have hnbot : max (pureSumTranslates K p.1 p.2) (C : EReal) ≠ ⊥ :=
    ne_bot_of_le (EReal.coe_ne_bot C) (le_max_right _ _)
  have hntop : max (pureSumTranslates K p.1 p.2) (C : EReal) ≠ ⊤ :=
    max_ne_top (pureSumTranslates_ne_top hK (fun j ↦ hp.1 j trivial) hp.2) (EReal.coe_ne_top C)
  rintro (h | h)
  · exact hnbot h
  · exact hntop h

private theorem exists_delta_trunc_pureSumTranslates {n : ℕ} {K : Fin n → ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (C ε : ℝ) (hε : 0 < ε)
    {x₀ : Fin n → ℝ} (hx₀ : ∀ j, x₀ j ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∀ x : Fin n → ℝ, (∀ j, x j ∈ Icc (0 : ℝ) 1) → dist x x₀ < δ →
      ∀ t ∈ Icc (0 : ℝ) 1,
        (max (pureSumTranslates K x t) (C : EReal)).toReal ≤
          (max (pureSumTranslates K x₀ t) (C : EReal)).toReal + ε := by
  let S : Set ((Fin n → ℝ) × ℝ) := (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1
  let g : (Fin n → ℝ) × ℝ → ℝ :=
    fun p ↦ (max (pureSumTranslates K p.1 p.2) (C : EReal)).toReal
  have hS : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have huc : UniformContinuousOn g S :=
    hS.uniformContinuousOn_of_continuous (continuousOn_trunc_pureSumTranslates hK C)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  refine ⟨δ, hδpos, fun x hx hdist t ht ↦ ?_⟩
  have hmem1 : (x, t) ∈ S := ⟨fun j _ ↦ hx j, ht⟩
  have hmem2 : (x₀, t) ∈ S := ⟨fun j _ ↦ hx₀ j, ht⟩
  have hdist_p : dist (x, t) (x₀, t) < δ := by
    simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hdist
  have hdiff := hδ (x, t) hmem1 (x₀, t) hmem2 hdist_p
  linarith [(abs_lt.mp hdiff).2]

/-- Helper for extracting an additive bound from the truncated `max (f, C)` difference. -/
private theorem pureSum_le_of_trunc_diff {fx fx₀ : EReal} {R BJ C η : ℝ}
    (hfx_ntop : fx ≠ ⊤) (hfx₀_ntop : fx₀ ≠ ⊤)
    (hcut : ((R - BJ - 1 : ℝ) : EReal) < fx)
    (hC : C = R - BJ - 2)
    (hη : η ≤ 1)
    (hdiff : (max fx (C : EReal)).toReal ≤ (max fx₀ (C : EReal)).toReal + η) :
    fx ≤ fx₀ + (η : EReal) := by
  have hfx_nbot : fx ≠ ⊥ := ne_bot_of_le (EReal.coe_ne_bot _) hcut.le
  have hC_le : (C : EReal) ≤ fx := by
    refine le_trans ?_ hcut.le
    rw [EReal.coe_le_coe_iff, hC]
    linarith
  have hgx : (max fx (C : EReal)).toReal = fx.toReal := by rw [max_eq_left hC_le]
  rw [hgx] at hdiff
  have hfx_real : R - BJ - 1 < fx.toReal := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hfx_ntop hfx_nbot]
    exact hcut
  have hC_lt_max : C < (max fx₀ (C : EReal)).toReal := by
    rw [hC] at hdiff ⊢
    linarith
  have hmax_ne_C : (C : EReal) < max fx₀ (C : EReal) := by
    have hm_nbot : max fx₀ (C : EReal) ≠ ⊥ := ne_bot_of_le (EReal.coe_ne_bot _) (le_max_right _ _)
    have hm_ntop : max fx₀ (C : EReal) ≠ ⊤ := max_ne_top hfx₀_ntop (EReal.coe_ne_top _)
    rw [← EReal.coe_toReal hm_ntop hm_nbot, EReal.coe_lt_coe_iff]
    exact hC_lt_max
  have hC_lt0 : (C : EReal) ≤ fx₀ := by
    rcases lt_or_ge fx₀ (C : EReal) with hlt | hle0
    · exfalso
      rw [max_eq_right hlt.le] at hmax_ne_C
      exact lt_irrefl _ hmax_ne_C
    · exact hle0
  have hgx0 : (max fx₀ (C : EReal)).toReal = fx₀.toReal := by rw [max_eq_left hC_lt0]
  rw [hgx0] at hdiff
  have hfx₀_nbot : fx₀ ≠ ⊥ := ne_bot_of_le (EReal.coe_ne_bot _) hC_lt0
  rw [← EReal.coe_toReal hfx_ntop hfx_nbot, ← EReal.coe_toReal hfx₀_ntop hfx₀_nbot,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hdiff

/-- **JMAA Lemma 3.3**: For kernel functions $K_1, \dots, K_n$ and an external $n$-field
function $J$ on $[0, 1]$, `intervalMaxSup K J` is extended continuous on $[0, 1]^n$ (with finite
real values). -/
theorem continuousOn_intervalMaxSup {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hJ : IsFieldFunOnIcc n J) :
    ContinuousOn (intervalMaxSup K J) (Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) := by
  intro x₀ hx₀
  have hx₀' : ∀ j, x₀ j ∈ Icc (0 : ℝ) 1 := fun j ↦ hx₀ j trivial
  have hnbot : intervalMaxSup K J x₀ ≠ ⊥ := intervalMaxSup_ne_bot hK hJ hx₀'
  have hntop : intervalMaxSup K J x₀ ≠ ⊤ := intervalMaxSup_ne_top hK hJ.1 hx₀'
  set M₀ := (intervalMaxSup K J x₀).toReal
  have hM₀ : (M₀ : EReal) = intervalMaxSup K J x₀ := EReal.coe_toReal hntop hnbot
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx₀]
  let S : Set (Fin n → ℝ) := Set.pi univ fun _ ↦ Icc (0 : ℝ) 1
  change Tendsto (fun x : S ↦ intervalMaxSup K J x.val) (𝓝 ⟨x₀, hx₀⟩) (𝓝 (intervalMaxSup K J x₀))
  rw [← hM₀, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · -- Lower bound: `a < intervalMaxSup K J x`
    rw [hM₀, intervalMaxSup_def] at ha
    simp only [lt_iSup_iff, exists_prop] at ha
    obtain ⟨t₀, ht₀, hFt₀⟩ := ha
    have hcont_F : ContinuousWithinAt (fun x ↦ sumTranslates K J x t₀) S x₀ :=
      continuousOn_add_of_ne_top continuousOn_const
        (fun x hx ↦ ((continuousOn_pureSumTranslates hK).continuousWithinAt ⟨hx, ht₀⟩).comp
          (continuousWithinAt_id.prodMk continuousWithinAt_const) fun y hy ↦ ⟨hy, ht₀⟩)
        (fun _ _ ↦ hJ.ne_top ht₀)
        (fun x hx ↦ pureSumTranslates_ne_top hK (fun j ↦ hx j trivial) ht₀) x₀ hx₀
    have hcont_F' : ContinuousAt (fun x : S ↦ sumTranslates K J x.val t₀) ⟨x₀, hx₀⟩ :=
      (continuousWithinAt_iff_continuousAt_domRestrict _ hx₀).mp hcont_F
    have hev : ∀ᶠ x : S in 𝓝 ⟨x₀, hx₀⟩, a < sumTranslates K J x.val t₀ :=
      hcont_F' (Ioi_mem_nhds hFt₀)
    filter_upwards [hev] with x hx
    exact hx.trans_le (le_iSup₂ (f := fun t _ ↦ sumTranslates K J x.val t) t₀ ht₀)
  · -- Upper bound: `intervalMaxSup K J x < b`
    obtain ⟨b₀, hb₀⟩ := EReal.exists_between_coe_real hb
    have hMb₀ : M₀ < b₀ := EReal.coe_lt_coe_iff.mp hb₀.1
    set ε := b₀ - M₀
    have hε : 0 < ε := sub_pos.mpr hMb₀
    obtain ⟨BJ, hBJ⟩ := hJ.1
    set C := M₀ - BJ - 2
    set η := min (ε / 2) 1
    have hη : 0 < η := lt_min (half_pos hε) one_pos
    obtain ⟨δ, hδpos, hδ⟩ := exists_delta_trunc_pureSumTranslates hK C η hη hx₀'
    have hball : Metric.ball (⟨x₀, hx₀⟩ : S) δ ∈ 𝓝 (⟨x₀, hx₀⟩ : S) := Metric.ball_mem_nhds _ hδpos
    filter_upwards [hball] with x hx_ball
    have hx_dist : dist x.val x₀ < δ := hx_ball
    have hx' : ∀ j, x.val j ∈ Icc (0 : ℝ) 1 := fun j ↦ x.property j trivial
    have hle : intervalMaxSup K J x.val ≤ ((M₀ + ε / 2 : ℝ) : EReal) := by
      rw [intervalMaxSup_def]
      refine iSup₂_le fun t ht ↦ ?_
      by_cases hcut : pureSumTranslates K x.val t ≤ ((M₀ - BJ - 1 : ℝ) : EReal)
      · have hle1 : sumTranslates K J x.val t ≤ (BJ : EReal) + ((M₀ - BJ - 1 : ℝ) : EReal) :=
          add_le_add (hBJ t ht) hcut
        refine hle1.trans ?_
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      · push Not at hcut
        have hfx_le : pureSumTranslates K x.val t ≤ pureSumTranslates K x₀ t + (η : EReal) :=
          pureSum_le_of_trunc_diff (pureSumTranslates_ne_top hK hx' ht)
            (pureSumTranslates_ne_top hK hx₀' ht) hcut rfl (min_le_right _ _)
            (hδ x.val hx' hx_dist t ht)
        have hF0_le : sumTranslates K J x₀ t ≤ (M₀ : EReal) := by
          rw [hM₀, intervalMaxSup_def]
          exact le_iSup₂ (f := fun s _ ↦ sumTranslates K J x₀ s) t ht
        calc sumTranslates K J x.val t
            = J t + pureSumTranslates K x.val t := sumTranslates_apply _ _ _ _
          _ ≤ J t + (pureSumTranslates K x₀ t + (η : EReal)) := add_le_add le_rfl hfx_le
          _ = sumTranslates K J x₀ t + (η : EReal) := by rw [sumTranslates_apply, add_assoc]
          _ ≤ (M₀ : EReal) + (η : EReal) := add_le_add hF0_le le_rfl
          _ = ((M₀ + η : ℝ) : EReal) := (EReal.coe_add _ _).symm
          _ ≤ ((M₀ + ε / 2 : ℝ) : EReal) :=
              EReal.coe_le_coe_iff.mpr (by linarith [min_le_left (ε / 2) 1])
    exact hle.trans_lt ((EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith)).trans hb₀.2)

/-! ### Interval maxima regularity (JMAA Lemma 3.1 & Prop. 3.6(a)) -/

private noncomputable def intervalReparam {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1))
    (u : Icc (0 : ℝ) 1) : ℝ :=
  (1 - u.val) * extendedNode x k.castSucc + u.val * extendedNode x k.succ

private theorem continuous_intervalReparam {n : ℕ} (k : Fin (n + 1)) :
    Continuous (fun p : Icc (0 : ℝ) 1 × (Fin n → ℝ) ↦ intervalReparam p.2 k p.1) := by
  unfold intervalReparam
  exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
    ((continuous_extendedNode k.castSucc).comp continuous_snd)).add
    ((continuous_subtypeVal.comp continuous_fst).mul
      ((continuous_extendedNode k.succ).comp continuous_snd))

private theorem image_intervalReparam {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ closedIntervalSimplex n)
    (k : Fin (n + 1)) :
    range (intervalReparam x k) = intervalPiece x k := by
  have hle : extendedNode x k.castSucc ≤ extendedNode x k.succ := hx (Fin.castSucc_le_succ k)
  ext t
  simp only [mem_range, Subtype.exists, mem_Icc, intervalPiece_def, intervalReparam]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨ht1, ht2⟩
    by_cases heq : extendedNode x k.castSucc = extendedNode x k.succ
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      linarith
    · have hlt : extendedNode x k.castSucc < extendedNode x k.succ := lt_of_le_of_ne hle heq
      set u := (t - extendedNode x k.castSucc) / (extendedNode x k.succ - extendedNode x k.castSucc)
      refine ⟨u, ⟨div_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr hlt).le, ?_⟩, ?_⟩
      · rw [div_le_one (sub_pos.mpr hlt)]
        linarith
      · have hne : extendedNode x k.succ - extendedNode x k.castSucc ≠ 0 := (sub_pos.mpr hlt).ne'
        dsimp [u]
        field_simp
        ring

private theorem intervalReparam_mem_Icc {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ closedIntervalSimplex n) (k : Fin (n + 1)) (u : Icc (0 : ℝ) 1) :
    intervalReparam x k u ∈ Icc (0 : ℝ) 1 := by
  have hmem : intervalReparam x k u ∈ intervalPiece x k := by
    rw [← image_intervalReparam hx k]
    exact mem_range_self u
  have h0 : extendedNode x 0 ≤ extendedNode x k.castSucc := hx (Fin.zero_le _)
  have h1 : extendedNode x k.succ ≤ extendedNode x (Fin.last (n + 1)) := hx (Fin.le_last _)
  rw [extendedNode_zero] at h0
  rw [extendedNode_last] at h1
  exact ⟨h0.trans hmem.1, hmem.2.trans h1⟩

private theorem intervalMax_eq_iSup_reparam {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    {x : Fin n → ℝ} (hx : x ∈ closedIntervalSimplex n) (k : Fin (n + 1)) :
    intervalMax K J x k =
      ⨆ u : Icc (0 : ℝ) 1, sumTranslates K J x (intervalReparam x k u) := by
  rw [intervalMax_def, ← image_intervalReparam hx k, iSup_range]

/-- **JMAA Prop. 3.6(a)**: If $J$ is upper semicontinuous on $[0, 1]$ (with $J < \top$), then
each $m_k$ is upper semicontinuous on $\overline{S}_{[0,1]}$. -/
theorem upperSemicontinuousOn_intervalMax_of_upperSemicontinuousOn {n : ℕ}
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hJ_top : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ ⊤)
    (hJ : UpperSemicontinuousOn J (Icc (0 : ℝ) 1)) (k : Fin (n + 1)) :
    UpperSemicontinuousOn (fun x ↦ intervalMax K J x k) (closedIntervalSimplex n) := by
  rw [← upperSemicontinuous_restrict_iff]
  let S := closedIntervalSimplex n
  let g : (Icc (0 : ℝ) 1) × S → EReal :=
    fun p ↦ J (intervalReparam p.2.val k p.1) +
      pureSumTranslates K p.2.val (intervalReparam p.2.val k p.1)
  have hrep : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦
      (⟨intervalReparam p.2.val k p.1,
        intervalReparam_mem_Icc p.2.property k p.1⟩ : Icc (0 : ℝ) 1)) :=
    ((continuous_intervalReparam k).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  have hJ_usc : UpperSemicontinuous (fun p : (Icc (0 : ℝ) 1) × S ↦
      J (intervalReparam p.2.val k p.1)) :=
    (upperSemicontinuous_restrict_iff.mpr hJ).comp hrep
  have hpure_cont : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦
      pureSumTranslates K p.2.val (intervalReparam p.2.val k p.1)) := by
    have hmaps : MapsTo
        (fun p : (Icc (0 : ℝ) 1) × S ↦ (p.2.val, intervalReparam p.2.val k p.1))
        univ ((Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) := by
      rintro ⟨u, x⟩ _
      exact ⟨fun j _ ↦ mem_Icc_of_mem_closedIntervalSimplex x.property j,
        intervalReparam_mem_Icc x.property k u⟩
    have hc_prod : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦
        (p.2.val, intervalReparam p.2.val k p.1)) :=
      (continuous_subtypeVal.comp continuous_snd).prodMk
        ((continuous_intervalReparam k).comp
          (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
    exact (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_pureSumTranslates hK)).comp
      (Continuous.subtype_mk hc_prod (fun p ↦ hmaps (mem_univ p)))
  have hg_usc : UpperSemicontinuous g :=
    upperSemicontinuous_add_of_ne_top hJ_usc hpure_cont.upperSemicontinuous
      (fun p ↦ hJ_top _ (intervalReparam_mem_Icc p.2.property k p.1))
      (fun p ↦ pureSumTranslates_ne_top hK
        (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex p.2.property j)
        (intervalReparam_mem_Icc p.2.property k p.1))
  have hsup : UpperSemicontinuous fun x : S ↦ ⨆ u : Icc (0 : ℝ) 1, g (u, x) :=
    upperSemicontinuous_iSup_of_compactSpace hg_usc
  have heq_fn : (fun x : S ↦ ⨆ u : Icc (0 : ℝ) 1, g (u, x)) =
      (S.domRestrict fun x ↦ intervalMax K J x k) := by
    ext x
    exact (intervalMax_eq_iSup_reparam K J x.property k).symm
  rwa [← heq_fn]

/-- If $J$ is extended continuous on $[0, 1]$ (with $J < \top$), then each $m_k$ is extended
continuous on $\overline{S}_{[0,1]}$. -/
theorem continuousOn_intervalMax_of_continuousOn {n : ℕ}
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hJ_top : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ ⊤)
    (hJ : ContinuousOn J (Icc (0 : ℝ) 1)) (k : Fin (n + 1)) :
    ContinuousOn (fun x ↦ intervalMax K J x k) (closedIntervalSimplex n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := closedIntervalSimplex n
  let g : (Icc (0 : ℝ) 1) × S → EReal :=
    fun p ↦ J (intervalReparam p.2.val k p.1) +
      pureSumTranslates K p.2.val (intervalReparam p.2.val k p.1)
  have hrep : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦
      (⟨intervalReparam p.2.val k p.1,
        intervalReparam_mem_Icc p.2.property k p.1⟩ : Icc (0 : ℝ) 1)) :=
    ((continuous_intervalReparam k).comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  have hJ_cont : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦ J (intervalReparam p.2.val k p.1)) :=
    (continuousOn_iff_continuous_domRestrict.mp hJ).comp hrep
  have hpure_cont : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦
      pureSumTranslates K p.2.val (intervalReparam p.2.val k p.1)) := by
    have hmaps : MapsTo
        (fun p : (Icc (0 : ℝ) 1) × S ↦ (p.2.val, intervalReparam p.2.val k p.1))
        univ ((Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) := by
      rintro ⟨u, x⟩ _
      exact ⟨fun j _ ↦ mem_Icc_of_mem_closedIntervalSimplex x.property j,
        intervalReparam_mem_Icc x.property k u⟩
    have hc_prod : Continuous (fun p : (Icc (0 : ℝ) 1) × S ↦
        (p.2.val, intervalReparam p.2.val k p.1)) :=
      (continuous_subtypeVal.comp continuous_snd).prodMk
        ((continuous_intervalReparam k).comp
          (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
    exact (continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_pureSumTranslates hK)).comp
      (Continuous.subtype_mk hc_prod (fun p ↦ hmaps (mem_univ p)))
  have hg_cont : Continuous g := by
    rw [← continuousOn_univ]
    exact continuousOn_add_of_ne_top hJ_cont.continuousOn hpure_cont.continuousOn
      (fun p _ ↦ hJ_top _ (intervalReparam_mem_Icc p.2.property k p.1))
      (fun p _ ↦ pureSumTranslates_ne_top hK
        (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex p.2.property j)
        (intervalReparam_mem_Icc p.2.property k p.1))
  have hsup : Continuous fun x : S ↦ ⨆ u : Icc (0 : ℝ) 1, g (u, x) :=
    continuous_iSup_of_compactSpace hg_cont
  refine hsup.congr fun x ↦ ?_
  exact (intervalMax_eq_iSup_reparam K J x.property k).symm

/-- **JMAA Lemma 3.1**: When all kernels $K_1, \dots, K_n$ are singular and $J$ is bounded above
on $[0, 1]$, every interval maximum $m_k$ is extended continuous on $\overline{S}_{[0,1]}$. -/
theorem continuousOn_intervalMax_of_singular {n : ℕ}
    {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, IsKernelFun (K j)) (hKs : ∀ j, IsSingularKernel (K j))
    (hJ : ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (B : EReal)) (k : Fin (n + 1)) :
    ContinuousOn (fun x ↦ intervalMax K J x k) (closedIntervalSimplex n) := by
  by_cases hn0 : n = 0
  · subst hn0
    intro x₀ hx₀
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_const_nhds.congr fun x ↦ by rw [Subsingleton.elim x₀ x])
  have : NeZero n := ⟨hn0⟩
  obtain ⟨BJ, hBJ⟩ := hJ
  choose BK hBK using fun j ↦ (hK j).bddAbove_Icc
  intro x₀ hx₀
  have hx₀' : ∀ j, x₀ j ∈ Icc (0 : ℝ) 1 := fun j ↦ mem_Icc_of_mem_closedIntervalSimplex hx₀ j
  have hntop : intervalMax K J x₀ k ≠ ⊤ := by
    have hm_le : intervalMax K J x₀ k ≤ intervalMaxSup K J x₀ := by
      rw [intervalMaxSup_eq_iSup_intervalMax K J hx₀]
      exact le_iSup (fun j ↦ intervalMax K J x₀ j) k
    exact ne_top_of_le_ne_top (intervalMaxSup_ne_top hK ⟨BJ, hBJ⟩ hx₀') hm_le
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ hx₀]
  let S := closedIntervalSimplex n
  change Tendsto (fun x : S ↦ intervalMax K J x.val k) (𝓝 ⟨x₀, hx₀⟩) (𝓝 (intervalMax K J x₀ k))
  rw [tendsto_order]
  refine ⟨fun y hy ↦ ?_, fun c hc ↦ ?_⟩
  · -- Lower semicontinuity
    rw [intervalMax_def] at hy
    simp only [lt_iSup_iff, exists_prop] at hy
    obtain ⟨t₀, ht₀, hFt₀⟩ := hy
    have hFt₀_nbot : sumTranslates K J x₀ t₀ ≠ ⊥ :=
      fun he ↦ absurd he (ne_of_gt (lt_of_le_of_lt bot_le hFt₀))
    have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := by
      have h0 : extendedNode x₀ 0 ≤ extendedNode x₀ k.castSucc := hx₀ (Fin.zero_le _)
      have h1 : extendedNode x₀ k.succ ≤ extendedNode x₀ (Fin.last (n + 1)) := hx₀ (Fin.le_last _)
      rw [extendedNode_zero] at h0
      rw [extendedNode_last] at h1
      exact ⟨h0.trans ht₀.1, ht₀.2.trans h1⟩
    have hK_nbot : ∀ j, K j (t₀ - x₀ j) ≠ ⊥ := by
      intro j hbot
      have hpure_bot : pureSumTranslates K x₀ t₀ = ⊥ := by
        rw [pureSumTranslates_apply,
          ← Finset.add_sum_erase Finset.univ (fun i ↦ K i (t₀ - x₀ i)) (Finset.mem_univ j), hbot]
        exact EReal.bot_add _
      apply hFt₀_nbot
      rw [sumTranslates_apply, hpure_bot]
      exact EReal.add_bot _
    have ht₀_ne : ∀ j : Fin n, t₀ ≠ x₀ j := by
      intro j heq
      apply hK_nbot j
      rw [heq, sub_self]
      exact hKs j
    have hleft : ∀ᶠ x : S in 𝓝 ⟨x₀, hx₀⟩, extendedNode x.val k.castSucc ≤ t₀ := by
      by_cases hk0 : k.val = 0
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        have hcast : k.castSucc = 0 := Fin.ext (by simp [hk0])
        rw [hcast, extendedNode_zero]
        exact ht₀_Icc.1
      · let j : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
        have hj_eq : ∀ x : Fin n → ℝ, extendedNode x k.castSucc = x j :=
          fun x ↦ extendedNode_castSucc_of_ne_zero x hk0
        have hlt : x₀ j < t₀ := by
          rw [← hj_eq x₀]
          exact lt_of_le_of_ne ht₀.1 (fun heq ↦ ht₀_ne j (by rw [← hj_eq x₀, heq]))
        have hcont : Continuous (fun x : S ↦ x.val j) :=
          (continuous_apply j).comp continuous_subtypeVal
        filter_upwards [hcont.continuousAt.eventually (Iio_mem_nhds hlt)] with x hx
        rw [hj_eq x.val]
        exact hx.le
    have hright : ∀ᶠ x : S in 𝓝 ⟨x₀, hx₀⟩, t₀ ≤ extendedNode x.val k.succ := by
      by_cases hkn : k.val = n
      · refine Filter.Eventually.of_forall fun x ↦ ?_
        have hlast : k.succ = Fin.last (n + 1) := Fin.ext (by simp [hkn])
        rw [hlast, extendedNode_last]
        exact ht₀_Icc.2
      · let j : Fin n := ⟨k.val, by have := k.isLt; omega⟩
        have hj_eq : ∀ x : Fin n → ℝ, extendedNode x k.succ = x j :=
          fun x ↦ extendedNode_succ_of_lt x (by have := k.isLt; omega)
        have hlt : t₀ < x₀ j := by
          rw [← hj_eq x₀]
          exact lt_of_le_of_ne ht₀.2 (fun heq ↦ ht₀_ne j (by rw [← hj_eq x₀, heq]))
        have hcont : Continuous (fun x : S ↦ x.val j) :=
          (continuous_apply j).comp continuous_subtypeVal
        filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hlt)] with x hx
        rw [hj_eq x.val]
        exact hx.le
    have hcont_F : ContinuousAt (fun x : S ↦ sumTranslates K J x.val t₀) ⟨x₀, hx₀⟩ := by
      have hmaps : MapsTo (fun x : S ↦ (x.val, t₀)) univ
          ((Set.pi univ fun _ ↦ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) :=
        fun x _ ↦ ⟨fun j _ ↦ mem_Icc_of_mem_closedIntervalSimplex x.property j, ht₀_Icc⟩
      have hpure : Continuous fun x : S ↦ pureSumTranslates K x.val t₀ :=
        (continuousOn_iff_continuous_domRestrict.mp (continuousOn_pureSumTranslates hK)).comp
          (Continuous.subtype_mk (continuous_subtypeVal.prodMk continuous_const)
            fun p ↦ hmaps (mem_univ p))
      have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
          (J t₀, pureSumTranslates K x₀ t₀) :=
        EReal.continuousAt_add (Or.inl ((hBJ t₀ ht₀_Icc).trans_lt (EReal.coe_lt_top _)).ne)
          (Or.inr (pureSumTranslates_ne_top hK hx₀' ht₀_Icc))
      have hadd_right : ContinuousAt (fun z : EReal ↦ J t₀ + z) (pureSumTranslates K x₀ t₀) :=
        hadd.comp (continuousAt_const.prodMk continuousAt_id)
      exact ContinuousAt.comp (f := fun x : S ↦ pureSumTranslates K x.val t₀)
        hadd_right hpure.continuousAt
    filter_upwards [hleft, hright, hcont_F (Ioi_mem_nhds hFt₀)] with x hxl hxr hxF
    exact hxF.trans_le (le_iSup₂ (f := fun t _ ↦ sumTranslates K J x.val t) t₀ ⟨hxl, hxr⟩)
  · -- Upper semicontinuity
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      have hm_le : intervalMax K J x.val k ≤ intervalMaxSup K J x.val := by
        rw [intervalMaxSup_eq_iSup_intervalMax K J x.property]
        exact le_iSup (fun j ↦ intervalMax K J x.val j) k
      exact lt_of_le_of_lt hm_le (lt_top_iff_ne_top.mpr (intervalMaxSup_ne_top hK ⟨BJ, hBJ⟩
        (fun j ↦ mem_Icc_of_mem_closedIntervalSimplex x.property j)))
    · have hc_nbot : c ≠ ⊥ := bot_lt_iff_ne_bot.mp (bot_le.trans_lt hc)
      lift c to ℝ using ⟨hc_top, hc_nbot⟩
      obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, intervalMax K J x₀ k < (r : EReal) ∧ r < c := by
        rcases eq_or_ne (intervalMax K J x₀ k) ⊥ with hbot | hnbot
        · refine ⟨c - 1, ?_, by linarith⟩
          rw [hbot]
          exact EReal.bot_lt_coe _
        · set m₀ := (intervalMax K J x₀ k).toReal
          have hm₀_eq : (m₀ : EReal) = intervalMax K J x₀ k := EReal.coe_toReal hntop hnbot
          have hm₀_lt : m₀ < c := by
            rw [← EReal.coe_lt_coe_iff, hm₀_eq]
            exact hc
          refine ⟨(m₀ + c) / 2, ?_, by linarith⟩
          rw [← hm₀_eq, EReal.coe_lt_coe_iff]
          linarith
      set ε := c - r
      have hε : 0 < ε := sub_pos.mpr hr2
      set C := r - BJ - 2
      set η := min (ε / 2) 1
      have hη : 0 < η := lt_min (half_pos hε) one_pos
      obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := exists_delta_trunc_pureSumTranslates hK C η hη hx₀'
      let sumPosBK : ℝ := ∑ j : Fin n, max (BK j) 0
      have hδ₂_ex : ∀ j : Fin n, ∃ δ > 0, ∀ s ∈ Ioo (-δ) δ,
          K j s ≤ ((r - 1 - BJ - sumPosBK : ℝ) : EReal) := by
        intro j
        have hcont0 : Tendsto (K j) (𝓝 0) (𝓝 ⊥) := by
          have hz : K j 0 = ⊥ := hKs j
          simpa [hz] using (hK j).continuousAt_zero.tendsto
        rw [EReal.tendsto_nhds_bot_iff_real] at hcont0
        obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont0 (r - 1 - BJ - sumPosBK))
        refine ⟨δ, hδpos, fun s hs ↦ ?_⟩
        have hdist : dist s 0 < δ := by simpa [Real.dist_eq, abs_lt] using hs
        exact (hδ hdist).le
      choose δ₂ hδ₂pos hδ₂ using hδ₂_ex
      set δ := min δ₁ (Finset.univ.inf' Finset.univ_nonempty δ₂)
      have hδpos : 0 < δ := lt_min hδ₁pos ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ₂pos j)
      have hball : Metric.ball (⟨x₀, hx₀⟩ : S) δ ∈ 𝓝 (⟨x₀, hx₀⟩ : S) := Metric.ball_mem_nhds _ hδpos
      filter_upwards [hball] with x hx_ball
      have hx' : ∀ j, x.val j ∈ Icc (0 : ℝ) 1 :=
        fun j ↦ mem_Icc_of_mem_closedIntervalSimplex x.property j
      have hx_dist1 : dist x.val x₀ < δ₁ := (hx_ball : dist x.val x₀ < δ).trans_le (min_le_left _ _)
      have hx_coord : ∀ j : Fin n, |x.val j - x₀ j| < δ₂ j := fun j ↦ by
        have hle := (dist_le_pi_dist x.val x₀ j).trans_lt hx_ball
        have hmin : δ ≤ δ₂ j := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
        simpa [Real.dist_eq] using hle.trans_le hmin
      have hle : intervalMax K J x.val k ≤ ((r + ε / 2 : ℝ) : EReal) := by
        rw [intervalMax_def]
        refine iSup₂_le fun t ht ↦ ?_
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 := by
          have h0 : extendedNode x.val 0 ≤ extendedNode x.val k.castSucc :=
            x.property (Fin.zero_le _)
          have h1 : extendedNode x.val k.succ ≤ extendedNode x.val (Fin.last (n + 1)) :=
            x.property (Fin.le_last _)
          rw [extendedNode_zero] at h0
          rw [extendedNode_last] at h1
          exact ⟨h0.trans ht.1, ht.2.trans h1⟩
        by_cases ht0 : t ∈ intervalPiece x₀ k
        · by_cases hcut : pureSumTranslates K x.val t ≤ ((r - BJ - 1 : ℝ) : EReal)
          · have hle1 : sumTranslates K J x.val t ≤ (BJ : EReal) + ((r - BJ - 1 : ℝ) : EReal) :=
              add_le_add (hBJ t ht_Icc) hcut
            refine hle1.trans ?_
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith
          · push Not at hcut
            have hfx_le : pureSumTranslates K x.val t ≤ pureSumTranslates K x₀ t + (η : EReal) :=
              pureSum_le_of_trunc_diff (pureSumTranslates_ne_top hK hx' ht_Icc)
                (pureSumTranslates_ne_top hK hx₀' ht_Icc) hcut rfl (min_le_right _ _)
                (hδ₁ x.val hx' hx_dist1 t ht_Icc)
            have hF0_le : sumTranslates K J x₀ t ≤ (r : EReal) := by
              have hle_max : sumTranslates K J x₀ t ≤ intervalMax K J x₀ k := by
                rw [intervalMax_def]
                exact le_iSup₂ (f := fun s _ ↦ sumTranslates K J x₀ s) t ht0
              exact hle_max.trans hr1.le
            calc sumTranslates K J x.val t
                = J t + pureSumTranslates K x.val t := sumTranslates_apply _ _ _ _
              _ ≤ J t + (pureSumTranslates K x₀ t + (η : EReal)) := add_le_add le_rfl hfx_le
              _ = sumTranslates K J x₀ t + (η : EReal) := by rw [sumTranslates_apply, add_assoc]
              _ ≤ (r : EReal) + (η : EReal) := add_le_add hF0_le le_rfl
              _ = ((r + η : ℝ) : EReal) := (EReal.coe_add _ _).symm
              _ ≤ ((r + ε / 2 : ℝ) : EReal) :=
                  EReal.coe_le_coe_iff.mpr (by linarith [min_le_left (ε / 2) 1])
        · -- `t ∉ intervalPiece x₀ k`: some endpoint node is within `< δ₂ j` of `t`.
          rw [intervalPiece_def, mem_Icc, not_and_or, not_le, not_le] at ht0
          have hbad_j : ∃ j : Fin n, K j (t - x.val j) ≤ ((r - 1 - BJ - sumPosBK : ℝ) : EReal) := by
            rcases ht0 with hlt_left | hgt_right
            · have hk_ne0 : k.val ≠ 0 := by
                intro hk0
                have hcast : k.castSucc = 0 := Fin.ext (by simp [hk0])
                have ht1 := ht.1
                rw [hcast, extendedNode_zero] at ht1 hlt_left
                linarith
              let j : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
              have hj_eq : ∀ z : Fin n → ℝ, extendedNode z k.castSucc = z j :=
                fun z ↦ extendedNode_castSucc_of_ne_zero z hk_ne0
              have ht1 : x.val j ≤ t := by rw [← hj_eq x.val]; exact ht.1
              have ht2 : t < x₀ j := by rw [← hj_eq x₀]; exact hlt_left
              have hmem : t - x.val j ∈ Ioo (-δ₂ j) (δ₂ j) := by
                have := abs_lt.mp (hx_coord j)
                exact ⟨by linarith, by linarith⟩
              exact ⟨j, hδ₂ j _ hmem⟩
            · have hk_nen : k.val ≠ n := by
                intro hkn
                have hlast : k.succ = Fin.last (n + 1) := Fin.ext (by simp [hkn])
                have ht2 := ht.2
                rw [hlast, extendedNode_last] at ht2 hgt_right
                linarith
              let j : Fin n := ⟨k.val, by have := k.isLt; omega⟩
              have hj_eq : ∀ z : Fin n → ℝ, extendedNode z k.succ = z j :=
                fun z ↦ extendedNode_succ_of_lt z (by have := k.isLt; omega)
              have ht1 : x₀ j < t := by rw [← hj_eq x₀]; exact hgt_right
              have ht2 : t ≤ x.val j := by rw [← hj_eq x.val]; exact ht.2
              have hmem : t - x.val j ∈ Ioo (-δ₂ j) (δ₂ j) := by
                have := abs_lt.mp (hx_coord j)
                exact ⟨by linarith, by linarith⟩
              exact ⟨j, hδ₂ j _ hmem⟩
          obtain ⟨j₀, hj₀⟩ := hbad_j
          have hsum_le : pureSumTranslates K x.val t ≤ ((r - 1 - BJ : ℝ) : EReal) := by
            rw [pureSumTranslates_apply,
              ← Finset.add_sum_erase Finset.univ (fun j ↦ K j (t - x.val j)) (Finset.mem_univ j₀)]
            have hrest :
                ∑ j ∈ Finset.univ.erase j₀, K j (t - x.val j) ≤ ((sumPosBK : ℝ) : EReal) := by
              have h1 : ∑ j ∈ Finset.univ.erase j₀, K j (t - x.val j) ≤
                  ((∑ j ∈ Finset.univ.erase j₀, max (BK j) 0 : ℝ) : EReal) := by
                rw [EReal.coe_finsetSum]
                refine Finset.sum_le_sum fun j _ ↦ ?_
                exact (hBK j _ (sub_mem_Icc_neg_one_one ht_Icc (hx' j))).trans
                  (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
              refine h1.trans (EReal.coe_le_coe_iff.mpr ?_)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun j _ _ ↦ le_max_right _ _
            have htot := add_le_add hj₀ hrest
            refine htot.trans ?_
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith
          have hF_le : sumTranslates K J x.val t ≤ ((r - 1 : ℝ) : EReal) := by
            rw [sumTranslates_apply]
            have h1 := add_le_add (hBJ t ht_Icc) hsum_le
            refine h1.trans ?_
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith
          refine hF_le.trans ?_
          rw [EReal.coe_le_coe_iff]
          linarith [hε]
      exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith))

end SumOfTranslates
