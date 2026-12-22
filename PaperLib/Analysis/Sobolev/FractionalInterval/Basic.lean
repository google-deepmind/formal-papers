/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fractional Sobolev Energies $H^{1/2}_{0,}$ and $H^{1/2}_{,0}$ on Bounded Intervals

One-dimensional Banach- and Hilbert-valued fractional Sobolev energies of order $1/2$ on bounded
open intervals $(a, b) \subset \mathbb{R}$, including $H^{1/2}_{0,}(a, b; H)$ and
$H^{1/2}_{,0}(a, b; H)$:
1. Slobodeckij seminorm and left/right Hardy energies (`_def`, `@[simp]`, scaling, quadratic
   subadditivity, `a.e.` congruence, time-reversal symmetry $t \mapsto a + b - t$, and $L^2$
   control by Hardy energies).
2. Exact half-line zero-extension identities on $(-\infty, b)$ and $(a, \infty)$ expressing the
   extended $H^{1/2}$ seminorm as the interior Slobodeckij energy plus twice the endpoint Hardy
   energy, together with `MemLp` and interval-integrability preservation for `extendZeroLeft`.

## Main declarations

- `MeasureTheory.slobodeckijHalfEnergyOn`, `MeasureTheory.slobodeckijHalfEnergy`,
  `MeasureTheory.slobodeckijHalfSeminormSq`, `MeasureTheory.MemSlobodeckijHalf`:
  squared $H^{1/2}$ Gagliardo–Slobodeckij energies and membership predicate.
- `MeasureTheory.leftHardyEnergy`, `MeasureTheory.rightHardyEnergy`,
  `MeasureTheory.h12LeftZeroEnergy`, `MeasureTheory.h12RightZeroEnergy`:
  endpoint Hardy energies and combined $H^{1/2}_{0,}$ / $H^{1/2}_{,0}$ energies.
- `MeasureTheory.slobodeckijHalfEnergy_timeReverse`, `MeasureTheory.leftHardyEnergy_timeReverse`,
  `MeasureTheory.rightHardyEnergy_timeReverse`, `MeasureTheory.h12LeftZeroEnergy_timeReverse`,
  `MeasureTheory.h12RightZeroEnergy_timeReverse`: time-reversal symmetry on `(a, b)`.
- `MeasureTheory.extendZeroLeft`, `MeasureTheory.extendZeroRight`,
  `MeasureTheory.lintegral_cross_extendZeroLeft_eq_leftHardyEnergy`,
  `MeasureTheory.lintegral_cross_extendZeroRight_eq_rightHardyEnergy`,
  `MeasureTheory.slobodeckijHalfEnergyOn_Iio_extendZeroLeft`,
  `MeasureTheory.slobodeckijHalfEnergyOn_Ioi_extendZeroRight`:
  half-line zero extensions and exact cross-term / extension identities.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal NNReal Interval

/-! ### Private elementary helpers -/

section Helpers

private lemma ennreal_add_sq_le (p q : ℝ≥0∞) : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
  rcases eq_or_ne p ⊤ with rfl | hp; · simp
  rcases eq_or_ne q ⊤ with rfl | hq; · simp
  lift p to ℝ≥0 using hp; lift q to ℝ≥0 using hq
  have h : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by
    exact_mod_cast (by push_cast; nlinarith [sq_nonneg ((p : ℝ) - q)] :
      ((p + q : ℝ≥0) : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ 2 + 2 * (q : ℝ) ^ 2)
  simpa only [ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_mul, ENNReal.coe_ofNat] using
    ENNReal.coe_le_coe.mpr h

private lemma enorm_add_sq_le {H : Type*} [SeminormedAddCommGroup H] (x y : H) :
    ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 :=
  (pow_le_pow_left (eNorm_add_le x y) 2).trans (ennreal_add_sq_le ‖x‖ₑ ‖y‖ₑ)

private lemma measurable_prod_slice {α : Type*} [MeasurableSpace α] {f : ℝ → ℝ → α}
    (hf : Measurable fun p : ℝ × ℝ ↦ f p.1 p.2) (t : ℝ) : Measurable (f t) :=
  hf.comp (measurable_const.prodMk measurable_id)

private lemma measurable_slobodeckijKernel {H : Type*} [SeminormedAddCommGroup H] {v : ℝ → H}
    (hv : StronglyMeasurable v) :
    Measurable fun p : ℝ × ℝ ↦ ‖v p.1 - v p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) :=
  (((hv.comp_measurable measurable_fst).sub (hv.comp_measurable measurable_snd)).eNorm.pow_const
    2).div (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal)

private lemma exists_sm_ae_eq {H : Type*} [TopologicalSpace H] [Zero H] {a b : ℝ} {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    ∃ v₀ : ℝ → H, StronglyMeasurable v₀ ∧ v =ᵐ[volume.restrict (Ioo a b)] v₀ := by
  refine ⟨(Ioo a b).indicator (hv.mk v), hv.stronglyMeasurable_mk.indicator measurableSet_Ioo, ?_⟩
  filter_upwards [hv.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with t ht hm; simp [ht, hm]

private lemma Iio_eq_Iic_union_Ioo {a b : ℝ} (hab : a < b) : Iio b = Iic a ∪ Ioo a b := by
  ext x; simp only [mem_Iio, mem_union, mem_Iic, mem_Ioo]
  exact ⟨fun hx ↦ (le_or_gt x a).imp id fun h ↦ ⟨h, hx⟩, fun h ↦ h.elim (·.trans_lt hab) (·.2)⟩

private lemma disjoint_Iic_Ioo (a b : ℝ) : Disjoint (Iic a) (Ioo a b) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma measurePreserving_sub_left_restrict (c : ℝ) {s t : Set ℝ} (ht : MeasurableSet t)
    (hpre : (fun x : ℝ ↦ c - x) ⁻¹' t = s) :
    MeasurePreserving (fun x : ℝ ↦ c - x) (volume.restrict s) (volume.restrict t) := by
  simpa only [hpre] using (Measure.measurePreserving_sub_left volume c).restrict_preimage ht

private lemma measurePreserving_sub_left_Ioo (c a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ c - t)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo (c - b) (c - a))) :=
  measurePreserving_sub_left_restrict c measurableSet_Ioo (by
    ext t; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩)

private lemma measurePreserving_timeReverse (a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ a + b - t)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo a b)) := by
  simpa only [add_sub_cancel_right, add_sub_cancel_left] using
    measurePreserving_sub_left_Ioo (a + b) a b

private lemma setLIntegral_Ioi_inv_pow {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 < k) :
    ∫⁻ u in Ioi c, (ENNReal.ofReal (u ^ k))⁻¹ =
      ENNReal.ofReal ((k - 1 : ℝ)⁻¹) * (ENNReal.ofReal (c ^ (k - 1)))⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by have : (1 : ℝ) < k := Nat.one_lt_cast.mpr hk; linarith
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun u ↦ ENNReal.ofReal (u ^ (-(k : ℝ))))
      fun u hu ↦ by
        dsimp only
        rw [← ENNReal.ofReal_inv_of_pos (pow_pos (hc.trans hu) k),
          Real.rpow_neg (hc.trans hu).le, Real.rpow_natCast],
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) hc)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ Real.rpow_nonneg (hc.trans hu).le _),
    integral_Ioi_rpow_of_lt (by linarith) hc]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hval : -c ^ (-(k : ℝ) + 1) / (-(k : ℝ) + 1) = (k - 1 : ℝ)⁻¹ * (c ^ (k - 1))⁻¹ := by
    rw [show -(k : ℝ) + 1 = -((k - 1 : ℕ) : ℝ) by linarith, Real.rpow_neg hc.le,
      Real.rpow_natCast, hcast, neg_div_neg_eq, div_eq_inv_mul]
  rw [hval, ENNReal.ofReal_mul (inv_nonneg.mpr hk1.le), ENNReal.ofReal_inv_of_pos (pow_pos hc _)]

private lemma setLIntegral_Iic_inv_sq {a t : ℝ} (hat : a < t) :
    ∫⁻ s in Iic a, (ENNReal.ofReal ((t - s) ^ 2))⁻¹ = (ENNReal.ofReal (t - a))⁻¹ := by
  have hmp := measurePreserving_sub_left_restrict t (s := Iic a) (t := Ici (t - a))
    measurableSet_Ici (by
      ext s; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith)
  rw [hmp.lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding
      (fun u ↦ (ENNReal.ofReal (u ^ 2))⁻¹),
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    setLIntegral_Ioi_inv_pow (sub_pos.mpr hat) (by decide : 1 < 2)]; norm_num

private lemma setLIntegral_Ici_inv_sq {b t : ℝ} (htb : t < b) :
    ∫⁻ s in Ici b, (ENNReal.ofReal ((t - s) ^ 2))⁻¹ = (ENNReal.ofReal (b - t))⁻¹ := by
  have hmp := measurePreserving_sub_left_restrict (2 * t) (s := Ici b) (t := Iic (2 * t - b))
    measurableSet_Iic (by
      ext s; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith)
  rw [setLIntegral_congr_fun measurableSet_Ici
      (g := fun s ↦ (ENNReal.ofReal ((t - (2 * t - s)) ^ 2))⁻¹) (fun _ _ ↦ by ring_nf),
    hmp.lintegral_comp_emb (MeasurableEquiv.subLeft (2 * t)).measurableEmbedding
      (fun u ↦ (ENNReal.ofReal ((t - u) ^ 2))⁻¹), setLIntegral_Iic_inv_sq (by linarith)]
  congr 2; ring

private lemma lintegral_Ioo_symm_eq_two_mul_lt {a b : ℝ} {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable fun p : ℝ × ℝ ↦ f p.1 p.2) (hsym : ∀ t s, f t s = f s t) :
    (∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, f t s) =
      2 * ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b,
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s) := by
  let gL : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s)
  let gR : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ f p.1 p.2) (t, s)
  have hmL : Measurable fun p : ℝ × ℝ ↦ gL p.1 p.2 :=
    hf.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hmR : Measurable fun p : ℝ × ℝ ↦ gR p.1 p.2 :=
    hf.indicator (measurableSet_lt measurable_fst measurable_snd)
  have h1 (t : ℝ) : (∫⁻ s in Ioo a b, f t s) =
      (∫⁻ s in Ioo a b, gL t s) + (∫⁻ s in Ioo a b, gR t s) := by
    rw [← lintegral_add_left (measurable_prod_slice hmL t)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs
    rcases lt_or_gt_of_ne (Ne.symm hs) with h | h <;> simp [gL, gR, h, not_lt.mpr h.le]
  have hswap : (∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, gR t s) =
      ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, gL t s := by
    rw [lintegral_lintegral_swap hmR.aemeasurable]
    exact lintegral_congr fun s ↦ lintegral_congr fun t ↦ by
      by_cases h : t < s <;> simp [gL, gR, h, hsym t s]
  simp_rw [h1]; rw [lintegral_add_left hmL.lintegral_prod_right', hswap, two_mul]

end Helpers

/-! ### Slobodeckij seminorm and Hardy-weighted energies on bounded intervals -/

section Energies

variable {H : Type*} [NormedAddCommGroup H]

/-- The squared $H^{1/2}$ Gagliardo–Slobodeckij energy of `v : ℝ → H` on `S ⊆ ℝ`. -/
def slobodeckijHalfEnergyOn (S : Set ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ∫⁻ t in S, ∫⁻ s in S, ‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)

theorem slobodeckijHalfEnergyOn_def (S : Set ℝ) (v : ℝ → H) :
    slobodeckijHalfEnergyOn S v =
      ∫⁻ t in S, ∫⁻ s in S, ‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) := by
  rfl

/-- Almost-everywhere congruence for `slobodeckijHalfEnergyOn`. -/
theorem slobodeckijHalfEnergyOn_congr_ae {S : Set ℝ} {u v : ℝ → H}
    (h : u =ᵐ[volume.restrict S] v) :
    slobodeckijHalfEnergyOn S u = slobodeckijHalfEnergyOn S v := by
  simp only [slobodeckijHalfEnergyOn_def]
  exact lintegral_congr_ae (h.mono fun _ ht ↦
    lintegral_congr_ae (h.mono fun _ hs ↦ by dsimp only; rw [ht, hs]))

/-- The squared $H^{1/2}(a, b; H)$ Gagliardo–Slobodeckij energy of `v : ℝ → H` on `(a, b)`. -/
def slobodeckijHalfEnergy (a b : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, ‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)

theorem slobodeckijHalfEnergy_def (a b : ℝ) (v : ℝ → H) :
    slobodeckijHalfEnergy a b v =
      ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, ‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) := by
  rfl

@[simp, grind =] theorem slobodeckijHalfEnergyOn_Ioo (a b : ℝ) (v : ℝ → H) :
    slobodeckijHalfEnergyOn (Ioo a b) v = slobodeckijHalfEnergy a b v := by
  rfl

/-- The real-valued squared $H^{1/2}(a, b; H)$ Slobodeckij seminorm of `v`. -/
def slobodeckijHalfSeminormSq (a b : ℝ) (v : ℝ → H) : ℝ :=
  (slobodeckijHalfEnergy a b v).toReal

theorem slobodeckijHalfSeminormSq_def (a b : ℝ) (v : ℝ → H) :
    slobodeckijHalfSeminormSq a b v = (slobodeckijHalfEnergy a b v).toReal := by
  rfl

/-- Membership of `v : ℝ → H` in $H^{1/2}(a, b; H)$: `v ∈ L²(a, b; H)` with finite Slobodeckij
energy. -/
def MemSlobodeckijHalf (a b : ℝ) (v : ℝ → H) : Prop :=
  MemLp v 2 (volume.restrict (Ioo a b)) ∧ slobodeckijHalfEnergy a b v ≠ ⊤

@[simp, grind =] theorem memSlobodeckijHalf_iff (a b : ℝ) (v : ℝ → H) :
    MemSlobodeckijHalf a b v ↔
      MemLp v 2 (volume.restrict (Ioo a b)) ∧ slobodeckijHalfEnergy a b v ≠ ⊤ :=
  Iff.rfl

/-- The left-endpoint Hardy energy $\int_a^b \|v(t)\|^2 (t - a)^{-1}\,dt \in [0, \infty]$. -/
def leftHardyEnergy (a b : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 / ENNReal.ofReal (t - a)

theorem leftHardyEnergy_def (a b : ℝ) (v : ℝ → H) :
    leftHardyEnergy a b v = ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 / ENNReal.ofReal (t - a) := by
  rfl

/-- The right-endpoint Hardy energy $\int_a^b \|v(t)\|^2 (b - t)^{-1}\,dt \in [0, \infty]$. -/
def rightHardyEnergy (a b : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 / ENNReal.ofReal (b - t)

theorem rightHardyEnergy_def (a b : ℝ) (v : ℝ → H) :
    rightHardyEnergy a b v = ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 / ENNReal.ofReal (b - t) := by
  rfl

/-- The combined $H^{1/2}_{0,}(a, b; H)$ energy: Slobodeckij energy plus left Hardy energy. -/
def h12LeftZeroEnergy (a b : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  slobodeckijHalfEnergy a b v + leftHardyEnergy a b v

theorem h12LeftZeroEnergy_def (a b : ℝ) (v : ℝ → H) :
    h12LeftZeroEnergy a b v = slobodeckijHalfEnergy a b v + leftHardyEnergy a b v := by
  rfl

/-- The combined $H^{1/2}_{,0}(a, b; H)$ energy: Slobodeckij energy plus right Hardy energy. -/
def h12RightZeroEnergy (a b : ℝ) (v : ℝ → H) : ℝ≥0∞ :=
  slobodeckijHalfEnergy a b v + rightHardyEnergy a b v

theorem h12RightZeroEnergy_def (a b : ℝ) (v : ℝ → H) :
    h12RightZeroEnergy a b v = slobodeckijHalfEnergy a b v + rightHardyEnergy a b v := by
  rfl

@[simp] theorem slobodeckijHalfEnergy_const (a b : ℝ) (c : H) :
    slobodeckijHalfEnergy a b (fun _ ↦ c) = 0 := by simp [slobodeckijHalfEnergy_def]

@[simp] theorem slobodeckijHalfEnergy_zero (a b : ℝ) :
    slobodeckijHalfEnergy a b (0 : ℝ → H) = 0 := by simp [slobodeckijHalfEnergy_def]

@[simp] theorem slobodeckijHalfSeminormSq_zero (a b : ℝ) :
    slobodeckijHalfSeminormSq a b (0 : ℝ → H) = 0 := by simp [slobodeckijHalfSeminormSq_def]

@[simp] theorem leftHardyEnergy_zero (a b : ℝ) : leftHardyEnergy a b (0 : ℝ → H) = 0 := by
  simp [leftHardyEnergy_def]

@[simp] theorem rightHardyEnergy_zero (a b : ℝ) : rightHardyEnergy a b (0 : ℝ → H) = 0 := by
  simp [rightHardyEnergy_def]

@[simp] theorem h12LeftZeroEnergy_zero (a b : ℝ) : h12LeftZeroEnergy a b (0 : ℝ → H) = 0 := by
  simp [h12LeftZeroEnergy_def]

@[simp] theorem h12RightZeroEnergy_zero (a b : ℝ) : h12RightZeroEnergy a b (0 : ℝ → H) = 0 := by
  simp [h12RightZeroEnergy_def]

@[simp] theorem slobodeckijHalfEnergy_neg (a b : ℝ) (v : ℝ → H) :
    slobodeckijHalfEnergy a b (-v) = slobodeckijHalfEnergy a b v := by
  simp only [slobodeckijHalfEnergy_def, Pi.neg_apply]
  congr 1; ext t; congr 1; ext s; rw [show -v t - -v s = -(v t - v s) by abel, eNorm_neg]

@[simp] theorem leftHardyEnergy_neg (a b : ℝ) (v : ℝ → H) :
    leftHardyEnergy a b (-v) = leftHardyEnergy a b v := by simp [leftHardyEnergy_def]

@[simp] theorem rightHardyEnergy_neg (a b : ℝ) (v : ℝ → H) :
    rightHardyEnergy a b (-v) = rightHardyEnergy a b v := by simp [rightHardyEnergy_def]

@[simp] theorem h12LeftZeroEnergy_neg (a b : ℝ) (v : ℝ → H) :
    h12LeftZeroEnergy a b (-v) = h12LeftZeroEnergy a b v := by simp [h12LeftZeroEnergy_def]

@[simp] theorem h12RightZeroEnergy_neg (a b : ℝ) (v : ℝ → H) :
    h12RightZeroEnergy a b (-v) = h12RightZeroEnergy a b v := by simp [h12RightZeroEnergy_def]

/-- Almost-everywhere congruence for `slobodeckijHalfEnergy`. -/
theorem slobodeckijHalfEnergy_congr_ae {a b : ℝ} {u v : ℝ → H}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    slobodeckijHalfEnergy a b u = slobodeckijHalfEnergy a b v :=
  slobodeckijHalfEnergyOn_congr_ae h

/-- Almost-everywhere congruence for `leftHardyEnergy`. -/
theorem leftHardyEnergy_congr_ae {a b : ℝ} {u v : ℝ → H}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) : leftHardyEnergy a b u = leftHardyEnergy a b v :=
  lintegral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Almost-everywhere congruence for `rightHardyEnergy`. -/
theorem rightHardyEnergy_congr_ae {a b : ℝ} {u v : ℝ → H}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) : rightHardyEnergy a b u = rightHardyEnergy a b v :=
  lintegral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Almost-everywhere congruence for `h12LeftZeroEnergy`. -/
theorem h12LeftZeroEnergy_congr_ae {a b : ℝ} {u v : ℝ → H}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    h12LeftZeroEnergy a b u = h12LeftZeroEnergy a b v := by
  simp only [h12LeftZeroEnergy_def, slobodeckijHalfEnergy_congr_ae h, leftHardyEnergy_congr_ae h]

/-- Almost-everywhere congruence for `h12RightZeroEnergy`. -/
theorem h12RightZeroEnergy_congr_ae {a b : ℝ} {u v : ℝ → H}
    (h : u =ᵐ[volume.restrict (Ioo a b)] v) :
    h12RightZeroEnergy a b u = h12RightZeroEnergy a b v := by
  simp only [h12RightZeroEnergy_def, slobodeckijHalfEnergy_congr_ae h, rightHardyEnergy_congr_ae h]

/-- Time reversal $t \mapsto a + b - t$ preserves `slobodeckijHalfEnergy`. -/
@[simp] theorem slobodeckijHalfEnergy_timeReverse (a b : ℝ) (v : ℝ → H) :
    slobodeckijHalfEnergy a b (fun t ↦ v (a + b - t)) = slobodeckijHalfEnergy a b v := by
  have hmp := measurePreserving_timeReverse a b
  have hemb := (MeasurableEquiv.subLeft (a + b)).measurableEmbedding
  simp only [slobodeckijHalfEnergy_def]
  have hinner (t : ℝ) :
      (∫⁻ s in Ioo a b, ‖v (a + b - t) - v (a + b - s)‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) =
        ∫⁻ u in Ioo a b,
          ‖v (a + b - t) - v u‖ₑ ^ 2 / ENNReal.ofReal ((a + b - t - u) ^ 2) := by
    have hcongr :
        (∫⁻ s in Ioo a b, ‖v (a + b - t) - v (a + b - s)‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) =
          ∫⁻ s in Ioo a b,
            ‖v (a + b - t) - v (a + b - s)‖ₑ ^ 2 /
              ENNReal.ofReal ((a + b - t - (a + b - s)) ^ 2) :=
      lintegral_congr fun s ↦ by rw [show (t - s) ^ 2 = (a + b - t - (a + b - s)) ^ 2 by ring]
    rw [hcongr]
    exact hmp.lintegral_comp_emb hemb
      (fun u ↦ ‖v (a + b - t) - v u‖ₑ ^ 2 / ENNReal.ofReal ((a + b - t - u) ^ 2))
  simp_rw [hinner]
  exact hmp.lintegral_comp_emb hemb
    (fun w ↦ ∫⁻ u in Ioo a b, ‖v w - v u‖ₑ ^ 2 / ENNReal.ofReal ((w - u) ^ 2))

/-- Time reversal $t \mapsto a + b - t$ sends `leftHardyEnergy` to `rightHardyEnergy`. -/
@[simp] theorem leftHardyEnergy_timeReverse (a b : ℝ) (v : ℝ → H) :
    leftHardyEnergy a b (fun t ↦ v (a + b - t)) = rightHardyEnergy a b v := by
  simp only [leftHardyEnergy_def, rightHardyEnergy_def]
  simp_rw [show ∀ t : ℝ, t - a = b - (a + b - t) from fun _ ↦ by ring]
  exact (measurePreserving_timeReverse a b).lintegral_comp_emb
    (MeasurableEquiv.subLeft (a + b)).measurableEmbedding
    (fun u ↦ ‖v u‖ₑ ^ 2 / ENNReal.ofReal (b - u))

/-- Time reversal $t \mapsto a + b - t$ sends `rightHardyEnergy` to `leftHardyEnergy`. -/
@[simp] theorem rightHardyEnergy_timeReverse (a b : ℝ) (v : ℝ → H) :
    rightHardyEnergy a b (fun t ↦ v (a + b - t)) = leftHardyEnergy a b v := by
  simpa only [sub_sub_cancel] using (leftHardyEnergy_timeReverse a b (fun t ↦ v (a + b - t))).symm

/-- Time reversal $t \mapsto a + b - t$ sends `h12LeftZeroEnergy` to `h12RightZeroEnergy`. -/
@[simp] theorem h12LeftZeroEnergy_timeReverse (a b : ℝ) (v : ℝ → H) :
    h12LeftZeroEnergy a b (fun t ↦ v (a + b - t)) = h12RightZeroEnergy a b v := by
  simp [h12LeftZeroEnergy_def, h12RightZeroEnergy_def]

/-- Time reversal $t \mapsto a + b - t$ sends `h12RightZeroEnergy` to `h12LeftZeroEnergy`. -/
@[simp] theorem h12RightZeroEnergy_timeReverse (a b : ℝ) (v : ℝ → H) :
    h12RightZeroEnergy a b (fun t ↦ v (a + b - t)) = h12LeftZeroEnergy a b v := by
  simp [h12LeftZeroEnergy_def, h12RightZeroEnergy_def]

/-- On `(a, b)`, the $L^2$ energy of `v` is bounded by `(b - a)` times `leftHardyEnergy a b v`. -/
theorem lintegral_enorm_sq_le_of_leftHardyEnergy {a b : ℝ} (v : ℝ → H) :
    ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 ≤ ENNReal.ofReal (b - a) * leftHardyEnergy a b v := by
  rw [leftHardyEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
  rw [div_eq_mul_inv, mul_left_comm]; refine le_mul_of_one_le_right' ?_
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht.1)).ne') (Or.inl ENNReal.ofReal_ne_top),
    one_mul]
  exact ENNReal.ofReal_le_ofReal (by linarith [ht.2])

/-- On `(a, b)`, the $L^2$ energy of `v` is bounded by `(b - a)` times `rightHardyEnergy a b v`. -/
theorem lintegral_enorm_sq_le_of_rightHardyEnergy {a b : ℝ} (v : ℝ → H) :
    ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 ≤ ENNReal.ofReal (b - a) * rightHardyEnergy a b v := by
  have h := lintegral_enorm_sq_le_of_leftHardyEnergy (a := a) (b := b) (fun t ↦ v (a + b - t))
  rwa [leftHardyEnergy_timeReverse, (measurePreserving_timeReverse a b).lintegral_comp_emb
      (MeasurableEquiv.subLeft (a + b)).measurableEmbedding (fun u ↦ ‖v u‖ₑ ^ 2)] at h

/-- Any `AEStronglyMeasurable` function with finite `leftHardyEnergy` belongs to `L²(a, b; H)`. -/
theorem memLp_two_of_leftHardyEnergy_ne_top {a b : ℝ} {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hfin : leftHardyEnergy a b v ≠ ⊤) :
    MemLp v 2 (volume.restrict (Ioo a b)) := by
  rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hv]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    ((lintegral_enorm_sq_le_of_leftHardyEnergy v).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin))).ne

/-- Quadratic subadditivity of `slobodeckijHalfEnergy`. -/
theorem slobodeckijHalfEnergy_add_le {a b : ℝ} {u v : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b)))
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    slobodeckijHalfEnergy a b (u + v) ≤
      2 * slobodeckijHalfEnergy a b u + 2 * slobodeckijHalfEnergy a b v := by
  rcases exists_sm_ae_eq hu with ⟨u₀, hu₀, hu_ae⟩
  rcases exists_sm_ae_eq hv with ⟨v₀, _, hv_ae⟩
  rw [slobodeckijHalfEnergy_congr_ae (hu_ae.add hv_ae), slobodeckijHalfEnergy_congr_ae hu_ae,
    slobodeckijHalfEnergy_congr_ae hv_ae, slobodeckijHalfEnergy_def, slobodeckijHalfEnergy_def,
    slobodeckijHalfEnergy_def]
  have hmu : Measurable fun p : ℝ × ℝ ↦
      2 * (‖u₀ p.1 - u₀ p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2)) :=
    (measurable_slobodeckijKernel hu₀).const_mul 2
  have hpull : ∀ f : ℝ → ℝ → ℝ≥0∞,
      (∫⁻ t in Ioo a b, 2 * ∫⁻ s in Ioo a b, f t s) =
        ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, 2 * f t s :=
    fun _ ↦ lintegral_congr fun _ ↦ (lintegral_const_mul' _ _ (by simp)).symm
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp), hpull, hpull,
    ← lintegral_add_left hmu.lintegral_prod_right']
  refine lintegral_mono fun t ↦ ?_
  rw [← lintegral_add_left (measurable_prod_slice (f := fun t s ↦
    2 * (‖u₀ t - u₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))) hmu t)]
  refine lintegral_mono fun s ↦ ?_
  rw [show (u₀ + v₀) t - (u₀ + v₀) s = (u₀ t - u₀ s) + (v₀ t - v₀ s) by
      simp only [Pi.add_apply]; abel,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← add_mul]
  gcongr; exact enorm_add_sq_le _ _

/-- Quadratic subadditivity of `leftHardyEnergy`. -/
theorem leftHardyEnergy_add_le {a b : ℝ} {u v : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    leftHardyEnergy a b (u + v) ≤ 2 * leftHardyEnergy a b u + 2 * leftHardyEnergy a b v := by
  have hmu : AEMeasurable (fun t : ℝ ↦ 2 * (‖u t‖ₑ ^ 2 / ENNReal.ofReal (t - a)))
      (volume.restrict (Ioo a b)) :=
    ((hu.eNorm.pow_const 2).div
      ((measurable_id.sub measurable_const).ennreal_ofReal).aemeasurable).const_mul 2
  rw [leftHardyEnergy_def, leftHardyEnergy_def, leftHardyEnergy_def,
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left' hmu]
  refine lintegral_mono fun t ↦ ?_
  simp only [Pi.add_apply, div_eq_mul_inv, ← mul_assoc, ← add_mul]
  gcongr; exact enorm_add_sq_le _ _

/-- Quadratic subadditivity of `rightHardyEnergy`. -/
theorem rightHardyEnergy_add_le {a b : ℝ} {u v : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    rightHardyEnergy a b (u + v) ≤ 2 * rightHardyEnergy a b u + 2 * rightHardyEnergy a b v := by
  have h := leftHardyEnergy_add_le (a := a) (b := b) (u := fun t ↦ u (a + b - t))
    (v := fun t ↦ v (a + b - t)) (hu.comp_measurePreserving (measurePreserving_timeReverse a b))
  rw [show (fun t ↦ u (a + b - t)) + (fun t ↦ v (a + b - t)) = fun t ↦ (u + v) (a + b - t)
      from rfl, leftHardyEnergy_timeReverse, leftHardyEnergy_timeReverse,
    leftHardyEnergy_timeReverse] at h
  exact h

/-- Quadratic subadditivity of `h12LeftZeroEnergy`. -/
theorem h12LeftZeroEnergy_add_le {a b : ℝ} {u v : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b)))
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    h12LeftZeroEnergy a b (u + v) ≤
      2 * h12LeftZeroEnergy a b u + 2 * h12LeftZeroEnergy a b v := by
  refine (add_le_add (slobodeckijHalfEnergy_add_le hu hv) (leftHardyEnergy_add_le hu)).trans_eq ?_
  simp only [h12LeftZeroEnergy_def]; ring

/-- Quadratic subadditivity of `h12RightZeroEnergy`. -/
theorem h12RightZeroEnergy_add_le {a b : ℝ} {u v : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b)))
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    h12RightZeroEnergy a b (u + v) ≤
      2 * h12RightZeroEnergy a b u + 2 * h12RightZeroEnergy a b v := by
  have h := h12LeftZeroEnergy_add_le (a := a) (b := b) (u := fun t ↦ u (a + b - t))
    (v := fun t ↦ v (a + b - t)) (hu.comp_measurePreserving (measurePreserving_timeReverse a b))
    (hv.comp_measurePreserving (measurePreserving_timeReverse a b))
  rw [show (fun t ↦ u (a + b - t)) + (fun t ↦ v (a + b - t)) = fun t ↦ (u + v) (a + b - t)
      from rfl, h12LeftZeroEnergy_timeReverse, h12LeftZeroEnergy_timeReverse,
    h12LeftZeroEnergy_timeReverse] at h
  exact h

section Smul

variable [NormedSpace ℝ H]

@[simp] theorem slobodeckijHalfEnergy_smul (a b c : ℝ) (v : ℝ → H) :
    slobodeckijHalfEnergy a b (c • v) = ‖c‖ₑ ^ 2 * slobodeckijHalfEnergy a b v := by
  simp only [slobodeckijHalfEnergy_def, Pi.smul_apply, ← smul_sub, eNorm_smul, mul_pow,
    div_eq_mul_inv, mul_assoc, lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]

@[simp] theorem leftHardyEnergy_smul (a b c : ℝ) (v : ℝ → H) :
    leftHardyEnergy a b (c • v) = ‖c‖ₑ ^ 2 * leftHardyEnergy a b v := by
  simp only [leftHardyEnergy_def, Pi.smul_apply, eNorm_smul, mul_pow, div_eq_mul_inv, mul_assoc,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]

@[simp] theorem rightHardyEnergy_smul (a b c : ℝ) (v : ℝ → H) :
    rightHardyEnergy a b (c • v) = ‖c‖ₑ ^ 2 * rightHardyEnergy a b v := by
  simp only [rightHardyEnergy_def, Pi.smul_apply, eNorm_smul, mul_pow, div_eq_mul_inv, mul_assoc,
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]

@[simp] theorem h12LeftZeroEnergy_smul (a b c : ℝ) (v : ℝ → H) :
    h12LeftZeroEnergy a b (c • v) = ‖c‖ₑ ^ 2 * h12LeftZeroEnergy a b v := by
  simp only [h12LeftZeroEnergy_def, slobodeckijHalfEnergy_smul, leftHardyEnergy_smul, mul_add]

@[simp] theorem h12RightZeroEnergy_smul (a b c : ℝ) (v : ℝ → H) :
    h12RightZeroEnergy a b (c • v) = ‖c‖ₑ ^ 2 * h12RightZeroEnergy a b v := by
  simp only [h12RightZeroEnergy_def, slobodeckijHalfEnergy_smul, rightHardyEnergy_smul, mul_add]

end Smul

/-- Shift-integral representation of `slobodeckijHalfEnergy` for strongly measurable functions:
$|v|_{H^{1/2}(a, b; H)}^2 = 2 \int_0^\infty r^{-2} \int_{a+r}^b \|v(t) - v(t - r)\|^2\,dt\,dr$. -/
theorem slobodeckijHalfEnergy_eq_shift {a b : ℝ} {v₀ : ℝ → H} (hv₀ : StronglyMeasurable v₀) :
    slobodeckijHalfEnergy a b v₀ =
      2 * ∫⁻ r in Ioi (0 : ℝ), (ENNReal.ofReal (r ^ 2))⁻¹ *
        ∫⁻ t in Ioo (a + r) b, ‖v₀ t - v₀ (t - r)‖ₑ ^ 2 := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ‖v₀ t - v₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)
  have hsym : ∀ t s : ℝ, f t s = f s t := fun t s ↦ by
    simp only [f, show ‖v₀ t - v₀ s‖ₑ = ‖v₀ s - v₀ t‖ₑ by rw [← eNorm_neg, neg_sub],
      show (t - s) ^ 2 = (s - t) ^ 2 by ring]
  rw [slobodeckijHalfEnergy_def, lintegral_Ioo_symm_eq_two_mul_lt (measurable_slobodeckijKernel hv₀)
    hsym]
  congr 1
  let R : Set (ℝ × ℝ) := {p | p.2 < p.1 - a}
  have hmR : Measurable fun p : ℝ × ℝ ↦
      R.indicator (fun p ↦ ‖v₀ p.1 - v₀ (p.1 - p.2)‖ₑ ^ 2 * (ENNReal.ofReal (p.2 ^ 2))⁻¹) p :=
    ((((hv₀.comp_measurable measurable_fst).sub
      (hv₀.comp_measurable (measurable_fst.sub measurable_snd))).eNorm.pow_const 2).mul
      ((measurable_snd.pow_const 2).ennreal_ofReal.inv)).indicator
      (measurableSet_lt measurable_snd (measurable_fst.sub measurable_const))
  have hinner : ∀ t ∈ Ioo a b,
      (∫⁻ s in Ioo a b, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s)) =
        ∫⁻ r in Ioi (0 : ℝ), R.indicator (fun p ↦
          ‖v₀ p.1 - v₀ (p.1 - p.2)‖ₑ ^ 2 * (ENNReal.ofReal (p.2 ^ 2))⁻¹) (t, r) := fun t ht ↦ by
    have hioo : (∫⁻ s in Ioo a b, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s)) =
        ∫⁻ s in Ioo a t, f t s := by
      rw [show Ioo a t = Iio t ∩ Ioo a b by
          ext s; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩⟩,
        ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
      exact lintegral_congr fun s ↦ by by_cases h : s < t <;> simp [h]
    have hmp : MeasurePreserving (fun s : ℝ ↦ t - s)
        (volume.restrict (Ioo a t)) (volume.restrict (Ioo 0 (t - a))) := by
      simpa only [sub_self] using measurePreserving_sub_left_Ioo t a t
    rw [hioo, setLIntegral_congr_fun measurableSet_Ioo
        (g := fun s ↦ ‖v₀ t - v₀ (t - (t - s))‖ₑ ^ 2 * (ENNReal.ofReal ((t - s) ^ 2))⁻¹)
        (fun _ _ ↦ by simp only [f, sub_sub_cancel, div_eq_mul_inv]),
      hmp.lintegral_comp_emb (MeasurableEquiv.subLeft t).measurableEmbedding
        (fun r ↦ ‖v₀ t - v₀ (t - r)‖ₑ ^ 2 * (ENNReal.ofReal (r ^ 2))⁻¹),
      show Ioo 0 (t - a) = Iio (t - a) ∩ Ioi 0 by ext r; simp [and_comm],
      ← Measure.restrict_restrict measurableSet_Iio, ← lintegral_indicator measurableSet_Iio]
    exact lintegral_congr fun r ↦ by by_cases hr : r < t - a <;> simp [R, hr]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, lintegral_lintegral_swap hmR.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [← lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne'),
    show Ioo (a + r) b = Ioi (a + r) ∩ Ioo a b by
      ext t; simp only [mem_Ioo, mem_inter_iff, mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith [mem_Ioi.mp hr], h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩,
    ← Measure.restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr fun t ↦ by
    by_cases ht : a + r < t
    · simp [R, ht, show r < t - a by linarith, mul_comm]
    · simp [R, ht, show ¬ (r < t - a) by linarith]

end Energies

/-! ### Exact half-line zero-extension identities -/

section ZeroExtension

variable {H : Type*} [NormedAddCommGroup H]

/-- Extension by zero to the left of `a`: equals `v t` for `a < t` and `0` for `t ≤ a`. -/
def extendZeroLeft (a : ℝ) (v : ℝ → H) (t : ℝ) : H := if a < t then v t else 0

theorem extendZeroLeft_def (a : ℝ) (v : ℝ → H) (t : ℝ) :
    extendZeroLeft a v t = if a < t then v t else 0 := by
  rfl

@[simp, grind =] theorem extendZeroLeft_of_lt {a t : ℝ} (h : a < t) (v : ℝ → H) :
    extendZeroLeft a v t = v t := by simp [extendZeroLeft_def, h]

@[simp, grind =] theorem extendZeroLeft_of_le {a t : ℝ} (h : t ≤ a) (v : ℝ → H) :
    extendZeroLeft a v t = 0 := by simp [extendZeroLeft_def, not_lt.mpr h]

/-- Extension by zero to the right of `b`: equals `v t` for `t < b` and `0` for `b ≤ t`. -/
def extendZeroRight (b : ℝ) (v : ℝ → H) (t : ℝ) : H := if t < b then v t else 0

theorem extendZeroRight_def (b : ℝ) (v : ℝ → H) (t : ℝ) :
    extendZeroRight b v t = if t < b then v t else 0 := by
  rfl

@[simp, grind =] theorem extendZeroRight_of_lt {b t : ℝ} (h : t < b) (v : ℝ → H) :
    extendZeroRight b v t = v t := by simp [extendZeroRight_def, h]

@[simp, grind =] theorem extendZeroRight_of_le {b t : ℝ} (h : b ≤ t) (v : ℝ → H) :
    extendZeroRight b v t = 0 := by simp [extendZeroRight_def, not_lt.mpr h]

/-- Time reversal intertwines `extendZeroLeft` and `extendZeroRight`. -/
theorem extendZeroLeft_timeReverse (a b : ℝ) (v : ℝ → H) (t : ℝ) :
    extendZeroLeft a (fun u ↦ v (a + b - u)) (a + b - t) = extendZeroRight b v t := by
  simp only [extendZeroLeft_def, extendZeroRight_def, sub_sub_cancel]
  by_cases ht : t < b <;> simp [ht, show a < a + b - t ↔ t < b from
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]

/-- Strong measurability is preserved by `extendZeroLeft`. -/
theorem stronglyMeasurable_extendZeroLeft {a : ℝ} {v : ℝ → H} (hv : StronglyMeasurable v) :
    StronglyMeasurable (extendZeroLeft a v) := by
  have heq : extendZeroLeft a v = (Ioi a).indicator v := by
    ext t; by_cases h : a < t <;> simp [extendZeroLeft_def, h]
  rw [heq]; exact hv.indicator measurableSet_Ioi

/-- **Exact cross-term identity for left zero-extension**. -/
theorem lintegral_cross_extendZeroLeft_eq_leftHardyEnergy (a b : ℝ) (v : ℝ → H) :
    ∫⁻ t in Ioo a b, ∫⁻ s in Iic a,
        ‖extendZeroLeft a v t - extendZeroLeft a v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) =
      leftHardyEnergy a b v := by
  rw [leftHardyEnergy_def]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Iic
        (g := fun s ↦ ‖v t‖ₑ ^ 2 * (ENNReal.ofReal ((t - s) ^ 2))⁻¹) fun s hs ↦ by
          rw [extendZeroLeft_of_lt ht.1, extendZeroLeft_of_le hs, sub_zero, div_eq_mul_inv],
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top), setLIntegral_Iic_inv_sq ht.1,
    div_eq_mul_inv]

/-- **Exact cross-term identity for right zero-extension**. -/
theorem lintegral_cross_extendZeroRight_eq_rightHardyEnergy (a b : ℝ) (v : ℝ → H) :
    ∫⁻ t in Ioo a b, ∫⁻ s in Ici b,
        ‖extendZeroRight b v t - extendZeroRight b v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2) =
      rightHardyEnergy a b v := by
  rw [rightHardyEnergy_def]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ici
        (g := fun s ↦ ‖v t‖ₑ ^ 2 * (ENNReal.ofReal ((t - s) ^ 2))⁻¹) fun s hs ↦ by
          rw [extendZeroRight_of_lt ht.2, extendZeroRight_of_le hs, sub_zero, div_eq_mul_inv],
    lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top), setLIntegral_Ici_inv_sq ht.2,
    div_eq_mul_inv]

/-- **Exact half-line zero-extension identity on $(-\infty, b)$**: for `a < b` and any
`AEStronglyMeasurable` `v : ℝ → H` on `(a, b)`,
$$|E_a^- v|_{H^{1/2}(-\infty, b; H)}^2
  = |v|_{H^{1/2}(a, b; H)}^2 + 2 \int_a^b \frac{\|v(t)\|^2}{t - a}\,dt.$$ -/
theorem slobodeckijHalfEnergyOn_Iio_extendZeroLeft {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    slobodeckijHalfEnergyOn (Iio b) (extendZeroLeft a v) =
      slobodeckijHalfEnergy a b v + 2 * leftHardyEnergy a b v := by
  rcases exists_sm_ae_eq hv with ⟨v₀, hv₀, hv₀_ae⟩
  have hE_ae : extendZeroLeft a v =ᵐ[volume.restrict (Iio b)] extendZeroLeft a v₀ := by
    rw [Filter.EventuallyEq, Iio_eq_Iic_union_Ioo hab,
      Measure.restrict_union (disjoint_Iic_Ioo a b) measurableSet_Ioo, ae_add_measure_iff]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Iic fun _ ht ↦ by
        simp [extendZeroLeft_of_le ht],
      by filter_upwards [hv₀_ae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
         simp [extendZeroLeft_of_lt hmem.1, ht]⟩
  rw [slobodeckijHalfEnergyOn_congr_ae hE_ae, slobodeckijHalfEnergy_congr_ae hv₀_ae,
    leftHardyEnergy_congr_ae hv₀_ae, slobodeckijHalfEnergyOn_def, Iio_eq_Iic_union_Ioo hab,
    lintegral_union measurableSet_Ioo (disjoint_Iic_Ioo a b)]
  simp_rw [lintegral_union measurableSet_Ioo (disjoint_Iic_Ioo a b)]
  have hE_sm := stronglyMeasurable_extendZeroLeft (a := a) hv₀
  have hmk := measurable_slobodeckijKernel hE_sm
  have h1 : (∫⁻ t in Iic a,
      ((∫⁻ s in Iic a, ‖extendZeroLeft a v₀ t - extendZeroLeft a v₀ s‖ₑ ^ 2 /
          ENNReal.ofReal ((t - s) ^ 2)) +
       (∫⁻ s in Ioo a b, ‖extendZeroLeft a v₀ t - extendZeroLeft a v₀ s‖ₑ ^ 2 /
          ENNReal.ofReal ((t - s) ^ 2)))) = leftHardyEnergy a b v₀ := by
    rw [setLIntegral_congr_fun measurableSet_Iic
        (g := fun t ↦ ∫⁻ s in Ioo a b, ‖extendZeroLeft a v₀ t - extendZeroLeft a v₀ s‖ₑ ^ 2 /
          ENNReal.ofReal ((t - s) ^ 2)) fun t ht ↦ by
      rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ≥0∞))
            (fun s hs ↦ by simp [extendZeroLeft_of_le ht, extendZeroLeft_of_le hs]),
        lintegral_zero, zero_add],
      lintegral_lintegral_swap hmk.aemeasurable,
      ← lintegral_cross_extendZeroLeft_eq_leftHardyEnergy]
    refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
    rw [show ‖extendZeroLeft a v₀ t - extendZeroLeft a v₀ s‖ₑ =
        ‖extendZeroLeft a v₀ s - extendZeroLeft a v₀ t‖ₑ by rw [← eNorm_neg, neg_sub],
      show (t - s) ^ 2 = (s - t) ^ 2 by ring]
  have h2 : (∫⁻ t in Ioo a b,
      ((∫⁻ s in Iic a, ‖extendZeroLeft a v₀ t - extendZeroLeft a v₀ s‖ₑ ^ 2 /
          ENNReal.ofReal ((t - s) ^ 2)) +
       (∫⁻ s in Ioo a b, ‖extendZeroLeft a v₀ t - extendZeroLeft a v₀ s‖ₑ ^ 2 /
          ENNReal.ofReal ((t - s) ^ 2)))) =
      leftHardyEnergy a b v₀ + slobodeckijHalfEnergy a b v₀ := by
    rw [lintegral_add_left hmk.lintegral_prod_right',
      lintegral_cross_extendZeroLeft_eq_leftHardyEnergy, slobodeckijHalfEnergy_def]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioo fun _ ht ↦
      setLIntegral_congr_fun measurableSet_Ioo fun _ hs ↦ by
        rw [extendZeroLeft_of_lt ht.1, extendZeroLeft_of_lt hs.1]
  rw [h1, h2]; ring

/-- **Exact half-line zero-extension identity on $(a, \infty)$**: for `a < b` and any
`AEStronglyMeasurable` `v : ℝ → H` on `(a, b)`,
$$|E_b^+ v|_{H^{1/2}(a, \infty; H)}^2
  = |v|_{H^{1/2}(a, b; H)}^2 + 2 \int_a^b \frac{\|v(t)\|^2}{b - t}\,dt.$$ -/
theorem slobodeckijHalfEnergyOn_Ioi_extendZeroRight {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b))) :
    slobodeckijHalfEnergyOn (Ioi a) (extendZeroRight b v) =
      slobodeckijHalfEnergy a b v + 2 * rightHardyEnergy a b v := by
  have hemb := (MeasurableEquiv.subLeft (a + b)).measurableEmbedding
  have hmp := measurePreserving_sub_left_restrict (a + b) (s := Ioi a) (t := Iio b)
    measurableSet_Iio (by
      ext t; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith)
  let E : ℝ → H := extendZeroLeft a (fun y ↦ v (a + b - y))
  have hrev : slobodeckijHalfEnergyOn (Ioi a) (extendZeroRight b v) =
      slobodeckijHalfEnergyOn (Iio b) E := by
    simp only [slobodeckijHalfEnergyOn_def]
    have hinner : ∀ t : ℝ,
        ∫⁻ s in Ioi a, ‖extendZeroRight b v t - extendZeroRight b v s‖ₑ ^ 2 /
            ENNReal.ofReal ((t - s) ^ 2) =
          ∫⁻ u in Iio b, ‖E (a + b - t) - E u‖ₑ ^ 2 / ENNReal.ofReal ((a + b - t - u) ^ 2) :=
      fun t ↦ by
        rw [setLIntegral_congr_fun measurableSet_Ioi
            (g := fun s ↦ ‖E (a + b - t) - E (a + b - s)‖ₑ ^ 2 /
              ENNReal.ofReal ((a + b - t - (a + b - s)) ^ 2)) fun s _ ↦ by
          rw [← extendZeroLeft_timeReverse a b v t, ← extendZeroLeft_timeReverse a b v s]
          congr 2; ring]
        exact hmp.lintegral_comp_emb hemb
          (fun u ↦ ‖E (a + b - t) - E u‖ₑ ^ 2 / ENNReal.ofReal ((a + b - t - u) ^ 2))
    simp_rw [hinner]
    exact hmp.lintegral_comp_emb hemb
      (fun y ↦ ∫⁻ u in Iio b, ‖E y - E u‖ₑ ^ 2 / ENNReal.ofReal ((y - u) ^ 2))
  have hv_rev :
      AEStronglyMeasurable (fun y ↦ v (a + b - y)) (volume.restrict (Ioo a b)) :=
    hv.comp_measurePreserving (measurePreserving_timeReverse a b)
  rw [hrev, show E = extendZeroLeft a (fun y ↦ v (a + b - y)) from rfl,
    slobodeckijHalfEnergyOn_Iio_extendZeroLeft hab hv_rev,
    slobodeckijHalfEnergy_timeReverse, leftHardyEnergy_timeReverse]

/-- Left zero-extension preserves `L²` membership from `(a, b)` to `(-∞, b)`. -/
theorem memLp_extendZeroLeft_Iio {a b : ℝ} (hab : a < b) {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    MemLp (extendZeroLeft a v) 2 (volume.restrict (Iio b)) := by
  have hmeas : AEStronglyMeasurable (extendZeroLeft a v) (volume.restrict (Iio b)) := by
    rw [Iio_eq_Iic_union_Ioo hab, Measure.restrict_union (disjoint_Iic_Ioo a b) measurableSet_Ioo]
    exact ((aestronglyMeasurable_const (b := (0 : H))).congr (ae_restrict_of_forall_mem
      measurableSet_Iic fun _ ht ↦ (extendZeroLeft_of_le ht v).symm)).add_measure
      (hv.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦
        (extendZeroLeft_of_lt ht.1 v).symm))
  rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hint : ∫⁻ t in Iio b, ‖extendZeroLeft a v t‖ₑ ^ 2 = ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 := by
    rw [Iio_eq_Iic_union_Ioo hab, lintegral_union measurableSet_Ioo (disjoint_Iic_Ioo a b),
      setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ≥0∞))
        (fun _ ht ↦ by simp [extendZeroLeft_of_le ht]), lintegral_zero, zero_add]
    exact setLIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ by rw [extendZeroLeft_of_lt ht.1]
  have hv_lt : ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 < ⊤ := by
    have h1 := hv.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hv.aestronglyMeasurable] at h1
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at h1
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h1
  rw [hint]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hv_lt.ne

/-- Left zero-extension of an `L²(a, b; H)` function is interval-integrable on every `[x, y]` with
`x, y ≤ b`. -/
theorem intervalIntegrable_extendZeroLeft {a b x y : ℝ} (hab : a < b)
    (hx : x ≤ b) (hy : y ≤ b) {v : ℝ → H}
    (hv : MemLp v 2 (volume.restrict (Ioo a b))) :
    IntervalIntegrable (extendZeroLeft a v) volume x y := by
  have hint_iio : IntegrableOn (extendZeroLeft a v) (Iio b) volume := by
    rw [Iio_eq_Iic_union_Ioo hab]; have := isFiniteMeasure_Ioo a b
    exact IntegrableOn.union
      ((integrableOn_zero (μ := volume) (s := Iic a)).congr_fun
        (fun _ ht ↦ (extendZeroLeft_of_le ht v).symm) measurableSet_Iic)
      ((hv.integrable one_le_two).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦
        (extendZeroLeft_of_lt ht.1 v).symm))
  have hint_ic : IntegrableOn (extendZeroLeft a v) (Iic b) volume := by
    rwa [IntegrableOn, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  exact intervalIntegrable_iff.mpr (hint_ic.mono_set fun _ ht ↦ ht.2.trans (max_le hx hy))

end ZeroExtension

end MeasureTheory
