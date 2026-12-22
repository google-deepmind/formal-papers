/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.Polarization

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Polarization Fixed-Point Rigidity and Iterated $L^1$ Convergence

On $(\mathbb{R}, \mathrm{volume})$, origin-directed polarization `MeasureTheory.polarizeZero`
fixes `MeasureTheory.realSchwarzRearr` almost everywhere. Conversely, any nonnegative integrable
function fixed almost everywhere by every nonzero polarization coincides almost everywhere with its
Schwarz rearrangement (`MeasureTheory.exists_polarizeZero_ne_ae_of_ne_realSchwarzRearr`), and
iterated polarizations `MeasureTheory.iteratedPolarizeZero` along suitably chosen nonzero axes
converge in $L^1(\mathbb{R})$ to `MeasureTheory.realSchwarzRearr` under standard Lean axioms.

## Main definitions

* `MeasureTheory.iteratedPolarizeZero`: iterated origin-directed two-point polarization along a
  sequence of reflection axes `b : ℕ → ℝ`.

## Main results

* Support invariance and exterior triviality: `MeasureTheory.polarizeZero_eq_zero_of_notMem_Icc`,
  `MeasureTheory.polarizeZero_eq_zero_ae_of_notMem_Icc`,
  `MeasureTheory.polarizeZero_eq_self_of_support_Icc`,
  `MeasureTheory.polarizeZero_eq_self_ae_of_abs_ge`.
* Polarization fixed-point rigidity:
  `MeasureTheory.exists_polarizeZero_ne_ae_of_ne_realSchwarzRearr`,
  `MeasureTheory.exists_mem_Ioo_polarizeZero_ne_ae_of_ne_realSchwarzRearr`.
* Iterated invariance and $L^1$ contraction: `MeasureTheory.Integrable.iteratedPolarizeZero`,
  `MeasureTheory.integral_iteratedPolarizeZero`,
  `MeasureTheory.realSchwarzRearr_iteratedPolarizeZero`,
  `MeasureTheory.LipschitzWith.iteratedPolarizeZero`,
  `MeasureTheory.integral_abs_iteratedPolarizeZero_sub_le`,
  `MeasureTheory.antitone_l1_dist_realSchwarzRearr`.
* Brock–Solynin $L^1$ convergence:
  `MeasureTheory.exists_tendsto_l1_iteratedPolarizeZero_of_support_Icc`,
  `MeasureTheory.exists_tendsto_l1_iteratedPolarizeZero`, and the non-vacuity benchmark
  `MeasureTheory.exists_ne_realSchwarzRearr_and_tendsto_iteratedPolarizeZero`.

## References

* Friedemann Brock and Alexander Solynin, *An approach to symmetrization via polarization*,
  Trans. Amer. Math. Soc. **352** (2000), no. 4, 1759–1796,
  `doi:10.1090/s0002-9947-99-02558-1` (Theorem 6.1).
* Albert Baernstein II, *Symmetrization in Analysis*, Cambridge University Press, 2019,
  `doi:10.1017/9781139020244` (Proposition 1.38).
* Elliott H. Lieb and Michael Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**,
  American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/014`,
  `ISBN 0-8218-2783-9`.
* Christos Papadimitriou, *Integral means of solutions of the one-dimensional Poisson equation
  with Robin boundary conditions*, arXiv:2312.12535 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace MeasureTheory

private lemma indicator_max_zero_ae_eq {R : ℝ} {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_supp : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → f x = 0) :
    f =ᵐ[volume] (Icc (-R) R).indicator fun y ↦ max 0 (f y) := by
  filter_upwards [hf_nn, hf_supp] with y (hy0 : 0 ≤ f y) hy_supp
  by_cases hy : y ∈ Icc (-R) R <;> simp [hy, hy0, hy_supp]

/-- Polarizing a nonnegative function vanishing outside `[-R, R]` across `b ∈ [-R, R]` preserves
vanishing outside `[-R, R]`. -/
theorem polarizeZero_eq_zero_of_notMem_Icc {α : Type*} [LinearOrder α] [Zero α] {R b x : ℝ}
    (hb : b ∈ Icc (-R) R) {f : ℝ → α} (hf_nn : ∀ y, 0 ≤ f y)
    (hf_supp : ∀ y, y ∉ Icc (-R) R → f y = 0) (hx : x ∉ Icc (-R) R) :
    polarizeZero b f x = 0 := by
  have hind : (Icc (-R) R).indicator f = f := funext fun y ↦
    if hy : y ∈ Icc (-R) R then indicator_of_mem hy f
    else (indicator_of_notMem hy f).trans (hf_supp y hy).symm
  exact hind ▸ polarizeZero_indicator_Icc_eq_zero_of_notMem hb hf_nn hx

/-- Almost-everywhere support invariance: polarizing an a.e.-nonnegative function vanishing a.e.
outside `[-R, R]` across `b ∈ [-R, R]` preserves vanishing a.e. outside `[-R, R]`. -/
theorem polarizeZero_eq_zero_ae_of_notMem_Icc {R b : ℝ} {f : ℝ → ℝ} (hb : b ∈ Icc (-R) R)
    (hf_nn : 0 ≤ᵐ[volume] f) (hf_supp : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → f x = 0) :
    ∀ᵐ x ∂volume, x ∉ Icc (-R) R → polarizeZero b f x = 0 := by
  have hfg := indicator_max_zero_ae_eq hf_nn hf_supp
  filter_upwards [polarizeZero_congr_ae b hfg] with x hx hnx
  rw [hx]
  exact polarizeZero_eq_zero_of_notMem_Icc hb
    (fun y ↦ indicator_nonneg (fun _ _ ↦ le_max_left 0 _) y)
    (fun y hy ↦ indicator_of_notMem hy (fun z ↦ max 0 (f z))) hnx

/-- Pointwise exterior triviality: if `0 ≤ f`, `f` vanishes outside `[-R, R]`, and `R ≤ |b|`,
then `polarizeZero b f = f`. -/
theorem polarizeZero_eq_self_of_support_Icc {α : Type*} [LinearOrder α] [Zero α] {R b : ℝ}
    (hb : R ≤ |b|) {f : ℝ → α} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, x ∉ Icc (-R) R → f x = 0) : polarizeZero b f = f := by
  ext x; rcases lt_trichotomy b 0 with hb0 | rfl | hb0
  · have hbR : b ≤ -R := by linarith [abs_of_neg hb0]
    rw [polarizeZero_of_neg hb0]; rcases lt_trichotomy x b with hxb | rfl | hbx
    · rw [polarizeRight_of_lt f hxb, hf_supp x fun hm ↦ by linarith [hm.1], min_eq_left (hf_nn _)]
    · exact polarizeRight_self x f
    · rw [polarizeRight_of_gt f hbx, hf_supp (reflectAt b x)
        (fun hm ↦ by rw [reflectAt_def] at hm; linarith [hm.1]), max_eq_left (hf_nn x)]
  · exact polarizeZero_zero f x
  · have hRb : R ≤ b := by linarith [abs_of_pos hb0]
    rw [polarizeZero_of_pos hb0]; rcases lt_trichotomy x b with hxb | rfl | hbx
    · rw [polarizeLeft_of_lt f hxb, hf_supp (reflectAt b x)
        (fun hm ↦ by rw [reflectAt_def] at hm; linarith [hm.2]), max_eq_left (hf_nn x)]
    · exact polarizeLeft_self x f
    · rw [polarizeLeft_of_gt f hbx, hf_supp x fun hm ↦ by linarith [hm.2], min_eq_left (hf_nn _)]

/-- Almost-everywhere exterior triviality when `R ≤ |b|`. -/
theorem polarizeZero_eq_self_ae_of_abs_ge {R b : ℝ} {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_supp : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → f x = 0) (hb : R ≤ |b|) :
    polarizeZero b f =ᵐ[volume] f := by
  have hfg := indicator_max_zero_ae_eq hf_nn hf_supp
  have hg := polarizeZero_eq_self_of_support_Icc hb
    (fun y ↦ indicator_nonneg (fun _ _ ↦ le_max_left 0 _) y)
    (fun y hy ↦ indicator_of_notMem hy (fun z ↦ max 0 (f z)))
  exact (polarizeZero_congr_ae b hfg).trans (hg.symm ▸ hfg.symm)

/-- **Polarization rigidity / non-symmetric axis witness**: if `0 ≤ᵐ[volume] f` and `f ∈ L¹(ℝ)` is
not a.e. equal to `realSchwarzRearr f`, there exists `b ≠ 0` with `¬ (polarizeZero b f =ᵐ f)`. -/
theorem exists_polarizeZero_ne_ae_of_ne_realSchwarzRearr {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hf : Integrable f volume) (hne : ¬ (f =ᵐ[volume] realSchwarzRearr f)) :
    ∃ b : ℝ, b ≠ 0 ∧ ¬ (polarizeZero b f =ᵐ[volume] f) := by
  by_contra! hall
  -- Step 1: Pass to a nonnegative Borel representative `f₀ =ᵐ f`.
  let f₀ : ℝ → ℝ := fun x ↦ max 0 (hf.aemeasurable.mk f x)
  have hf₀_meas : Measurable f₀ := measurable_const.max hf.aemeasurable.measurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := by
    filter_upwards [hf_nn, hf.aemeasurable.ae_eq_mk] with x (hx0 : 0 ≤ f x) hmk
    simp [f₀, ← hmk, hx0]
  have hf₀_int : Integrable f₀ volume := hf.congr hff₀
  -- Step 2: Show the inversion set `S = {(x, y) | |x| < |y| ∧ f₀ x < f₀ y}` is null via Tonelli.
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| < |p.2| ∧ f₀ p.1 < f₀ p.2}
  have hS0 : (volume.prod volume) S = 0 := by
    have hS : MeasurableSet S :=
      (measurableSet_lt (continuous_abs.measurable.comp measurable_fst)
        (continuous_abs.measurable.comp measurable_snd)).inter
        (measurableSet_lt (hf₀_meas.comp measurable_fst) (hf₀_meas.comp measurable_snd))
    let oneS : ℝ × ℝ → ℝ≥0∞ := S.indicator fun _ ↦ 1
    have hShear : Measurable fun p : ℝ × ℝ ↦ oneS (p.1, p.2 + -p.1) :=
      (measurable_const.indicator hS).comp
        (measurable_fst.prodMk (measurable_snd.add measurable_fst.neg))
    rw [← lintegral_indicator_one hS]
    change (∫⁻ z, oneS z ∂volume.prod volume) = 0
    rw [lintegral_prod _ (measurable_const.indicator hS).aemeasurable,
      lintegral_congr fun x ↦ (lintegral_add_right_eq_self (fun u ↦ oneS (x, u)) (-x)).symm,
      lintegral_lintegral_swap hShear.aemeasurable]
    have hinner : ∀ u : ℝ, (∫⁻ x, oneS (x, u + -x)) = 0 := fun u ↦ by
      by_cases hu : u = 0
      · subst hu; exact (lintegral_congr fun x ↦ indicator_of_notMem
          (fun hm ↦ by have h := hm.1; rw [zero_add, abs_neg] at h; exact lt_irrefl _ h) _).trans
          lintegral_zero
      · have hb : u / 2 ≠ 0 := div_ne_zero hu two_ne_zero
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [(polarizeZero_congr_ae (u / 2) hff₀.symm).trans
          ((hall (u / 2) hb).trans hff₀)] with x hx
        refine indicator_of_notMem (fun hm ↦ ?_) _
        rw [show u + -x = reflectAt (u / 2) x by rw [reflectAt_def]; ring] at hm
        have hsq : x ^ 2 < (reflectAt (u / 2) x) ^ 2 := sq_lt_sq.2 hm.1
        rw [reflectAt_def] at hsq
        rcases lt_or_gt_of_ne hb with hbn | hbp
        · rw [polarizeZero_of_neg hbn, polarizeRight_of_gt f₀ (by nlinarith),
            max_eq_right hm.2.le] at hx; exact hm.2.ne' hx
        · rw [polarizeZero_of_pos hbp, polarizeLeft_of_lt f₀ (by nlinarith),
            max_eq_right hm.2.le] at hx; exact hm.2.ne' hx
    simp [hinner]
  -- Step 3: Deduce all strict level-set symmetric differences between `F₀` and `G₀` are null.
  let F₀ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f₀ x)
  let G₀ : ℝ → ℝ≥0∞ := TauCeti.schwarzRearrangement volume F₀
  have hF₀_meas : Measurable F₀ := hf₀_meas.ennreal_ofReal
  have hG₀_meas : Measurable G₀ := TauCeti.measurable_schwarzRearrangement volume F₀
  have hsdiff_zero : ∀ s > (0 : ℝ),
      volume ({x | ENNReal.ofReal s < F₀ x} \ {x | ENNReal.ofReal s < G₀ x}) = 0 ∧
        volume ({x | ENNReal.ofReal s < G₀ x} \ {x | ENNReal.ofReal s < F₀ x}) = 0 := fun s hs ↦ by
    set t : ℝ≥0∞ := ENNReal.ofReal s
    set E : Set ℝ := {x | t < F₀ x}; set B : Set ℝ := {x | t < G₀ x}
    have hBE : volume B = volume E := TauCeti.addHaar_setOf_lt_schwarzRearrangement volume F₀ t
    have hge_fin : volume {x | t ≤ F₀ x} ≠ ∞ := fun htop ↦
      ne_top_of_le_ne_top hf₀_int.lintegral_lt_top.ne (mul_meas_ge_le_lintegral hF₀_meas t)
        (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hs).ne'])
    have hE_fin : volume E ≠ ∞ :=
      ne_top_of_le_ne_top hge_fin (measure_mono fun _ (hx : t < F₀ _) ↦ le_of_lt hx)
    have hsub : (B \ E) ×ˢ (E \ B) ⊆ S := fun ⟨x, y⟩ ⟨⟨hxB, hxE⟩, ⟨hyE, hyB⟩⟩ ↦ by
      have hx_b := (TauCeti.lt_schwarzRearrangement_iff volume).1 hxB
      have hy_b := not_lt.1 fun hlt ↦ hyB ((TauCeti.lt_schwarzRearrangement_iff volume).2 hlt)
      exact ⟨lt_of_not_ge fun hle ↦ (hx_b.trans_le hy_b).not_ge
          (measure_mono (ball_subset_ball (by simpa using hle))),
        lt_of_not_ge fun hle ↦ hxE (lt_of_lt_of_le hyE (ENNReal.ofReal_le_ofReal hle))⟩
    have hp0 : volume (B \ E) * volume (E \ B) = 0 := by
      rw [← Measure.prod_prod]; exact measure_mono_null hsub hS0
    have hEm : MeasurableSet E := measurableSet_lt measurable_const hF₀_meas
    have hBm : MeasurableSet B := measurableSet_lt measurable_const hG₀_meas
    have h1 := measure_inter_add_sdiff (μ := volume) B hEm
    have h2 := measure_inter_add_sdiff (μ := volume) E hBm
    have heq : volume (B \ E) = volume (E \ B) :=
      (ENNReal.add_right_inj (ne_top_of_le_ne_top (hBE ▸ hE_fin)
        (measure_mono inter_subset_left))).1 (by rw [inter_comm] at h2; rw [h1, hBE, h2])
    exact (mul_eq_zero.1 hp0).elim (fun h0 ↦ ⟨heq ▸ h0, h0⟩) (fun h0 ↦ ⟨h0, heq.symm ▸ h0⟩)
  -- Step 4: Conclude `F₀ =ᵐ G₀` via layer-cake integration and recover `f =ᵐ realSchwarzRearr f`.
  have hsub_zero : ∀ {U V : ℝ → ℝ≥0∞}, Measurable U → Measurable V →
      (∀ s > 0, volume ({x | ENNReal.ofReal s < U x} \ {x | ENNReal.ofReal s < V x}) = 0) →
      U ≤ᵐ[volume] V := fun {U V} hU hV h0 ↦ by
    have hi : (∫⁻ x, (U x - V x)) = 0 := by
      rw [TauCeti.lintegral_sub_eq_lintegral_measure_sdiff volume hU.aemeasurable hV.aemeasurable]
      exact (setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ h0 s hs).trans (by simp)
    exact ((lintegral_eq_zero_iff (hU.sub hV)).1 hi).mono fun _ hx ↦ tsub_eq_zero_iff_le.1 hx
  have hf₀_rearr : f₀ =ᵐ[volume] realSchwarzRearr f₀ := by
    filter_upwards [hsub_zero hF₀_meas hG₀_meas fun s hs ↦ (hsdiff_zero s hs).1,
      hsub_zero hG₀_meas hF₀_meas fun s hs ↦ (hsdiff_zero s hs).2,
      ENNReal.ofReal_realSchwarzRearr_ae hf₀_int] with x hx1 hx2 hR
    exact (ENNReal.ofReal_eq_ofReal_iff (le_max_left 0 _) (realSchwarzRearr_nonneg f₀ x)).1
      ((le_antisymm hx1 hx2).trans hR.symm)
  exact hne (hff₀.trans (hf₀_rearr.trans (by rw [realSchwarzRearr_congr_ae hff₀])))

/-- Compactly supported refinement: if `0 ≤ᵐ[volume] f`, `f ∈ L¹(ℝ)` vanishes a.e. outside
`[-R, R]`, and `¬ (f =ᵐ[volume] realSchwarzRearr f)`, there exists `b ∈ Ioo (-R) 0 ∪ Ioo 0 R`
with `¬ (polarizeZero b f =ᵐ[volume] f)`. -/
theorem exists_mem_Ioo_polarizeZero_ne_ae_of_ne_realSchwarzRearr {R : ℝ} {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf : Integrable f volume)
    (hf_supp : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → f x = 0)
    (hne : ¬ (f =ᵐ[volume] realSchwarzRearr f)) :
    ∃ b ∈ Ioo (-R) 0 ∪ Ioo 0 R, ¬ (polarizeZero b f =ᵐ[volume] f) := by
  obtain ⟨b, hb0, hb_ne⟩ := exists_polarizeZero_ne_ae_of_ne_realSchwarzRearr hf_nn hf hne
  have habs := abs_lt.1 (lt_of_not_ge fun hge ↦
    hb_ne (polarizeZero_eq_self_ae_of_abs_ge hf_nn hf_supp hge))
  exact (lt_or_gt_of_ne hb0).elim (fun h ↦ ⟨b, Or.inl ⟨habs.1, h⟩, hb_ne⟩)
    (fun h ↦ ⟨b, Or.inr ⟨h, habs.2⟩, hb_ne⟩)

/-- Successive origin-directed polarizations of `f : ℝ → α` along an axis sequence `b : ℕ → ℝ`. -/
def iteratedPolarizeZero {α : Type*} [LinearOrder α] (b : ℕ → ℝ) (f : ℝ → α) : ℕ → ℝ → α
  | 0 => f
  | n + 1 => polarizeZero (b n) (iteratedPolarizeZero b f n)

@[simp, grind =]
theorem iteratedPolarizeZero_zero {α : Type*} [LinearOrder α] (b : ℕ → ℝ) (f : ℝ → α) :
    iteratedPolarizeZero b f 0 = f := (rfl)

@[simp, grind =]
theorem iteratedPolarizeZero_succ {α : Type*} [LinearOrder α] (b : ℕ → ℝ) (f : ℝ → α) (n : ℕ) :
    iteratedPolarizeZero b f (n + 1) = polarizeZero (b n) (iteratedPolarizeZero b f n) := (rfl)

/-- Explicit recursion formula for `MeasureTheory.iteratedPolarizeZero`. -/
theorem iteratedPolarizeZero_def {α : Type*} [LinearOrder α] (b : ℕ → ℝ) (f : ℝ → α) (n : ℕ) :
    iteratedPolarizeZero b f n = Nat.rec f (fun k g ↦ polarizeZero (b k) g) n := by
  induction n with | zero => rfl | succ k ih => simp [ih]

private lemma iteratedPolarizeZero_add {α : Type*} [LinearOrder α] (b : ℕ → ℝ) (f : ℝ → α)
    (m k : ℕ) : iteratedPolarizeZero b f (m + k) =
      iteratedPolarizeZero (fun j ↦ b (m + j)) (iteratedPolarizeZero b f m) k := by
  induction k with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, iteratedPolarizeZero_succ, iteratedPolarizeZero_succ, ih]

private lemma iteratedPolarizeZero_congr_lt {α : Type*} [LinearOrder α] {b₁ b₂ : ℕ → ℝ}
    (f : ℝ → α) {n : ℕ} (hb : ∀ j < n, b₁ j = b₂ j) :
    iteratedPolarizeZero b₁ f n = iteratedPolarizeZero b₂ f n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iteratedPolarizeZero_succ, iteratedPolarizeZero_succ,
      hb k (Nat.lt_succ_self k), ih fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)]

/-- Almost-everywhere congruence of `iteratedPolarizeZero` on `(ℝ, volume)`. -/
theorem iteratedPolarizeZero_congr_ae {α : Type*} [LinearOrder α] (b : ℕ → ℝ) {f g : ℝ → α}
    (h : f =ᵐ[volume] g) (n : ℕ) :
    iteratedPolarizeZero b f n =ᵐ[volume] iteratedPolarizeZero b g n := by
  induction n with
  | zero => exact h
  | succ k ih => exact polarizeZero_congr_ae (b k) ih

/-- `iteratedPolarizeZero` preserves Borel measurability. -/
@[fun_prop]
theorem Measurable.iteratedPolarizeZero {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {f : ℝ → α} (hf : Measurable f) (b : ℕ → ℝ) (n : ℕ) :
    Measurable (MeasureTheory.iteratedPolarizeZero b f n) := by
  induction n with
  | zero => exact hf
  | succ k ih => exact Measurable.polarizeZero ih (b k)

/-- `iteratedPolarizeZero` preserves Lebesgue a.e. measurability. -/
@[fun_prop]
theorem AEMeasurable.iteratedPolarizeZero {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {f : ℝ → α} (hf : AEMeasurable f volume) (b : ℕ → ℝ) (n : ℕ) :
    AEMeasurable (MeasureTheory.iteratedPolarizeZero b f n) volume := by
  induction n with
  | zero => exact hf
  | succ k ih => exact AEMeasurable.polarizeZero ih (b k)

/-- `iteratedPolarizeZero` preserves Lebesgue a.e. strong measurability. -/
@[fun_prop]
theorem AEStronglyMeasurable.iteratedPolarizeZero {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] {f : ℝ → α} (hf : AEStronglyMeasurable f volume) (b : ℕ → ℝ)
    (n : ℕ) : AEStronglyMeasurable (MeasureTheory.iteratedPolarizeZero b f n) volume := by
  induction n with
  | zero => exact hf
  | succ k ih => exact AEStronglyMeasurable.polarizeZero ih (b k)

/-- Nonnegativity is preserved under `iteratedPolarizeZero`. -/
theorem iteratedPolarizeZero_nonneg {α : Type*} [LinearOrder α] [Zero α] {f : ℝ → α}
    (hf : ∀ x, 0 ≤ f x) (b : ℕ → ℝ) (n : ℕ) (x : ℝ) : 0 ≤ iteratedPolarizeZero b f n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ k ih => exact polarizeZero_nonneg ih _ _

/-- Almost-everywhere nonnegativity is preserved under `iteratedPolarizeZero`. -/
theorem iteratedPolarizeZero_nonneg_ae {f : ℝ → ℝ} (hf : 0 ≤ᵐ[volume] f) (b : ℕ → ℝ)
    (n : ℕ) : 0 ≤ᵐ[volume] iteratedPolarizeZero b f n := by
  have hc : iteratedPolarizeZero b f n =ᵐ[volume] iteratedPolarizeZero b (fun x ↦ max 0 (f x)) n :=
    iteratedPolarizeZero_congr_ae b (hf.mono fun x hx ↦ (max_eq_right hx).symm) n
  exact hc.mono fun x hx ↦
    (hx ▸ iteratedPolarizeZero_nonneg (fun _ ↦ le_max_left 0 _) b n x :
      0 ≤ iteratedPolarizeZero b f n x)

/-- Lebesgue integrability is preserved under `iteratedPolarizeZero`. -/
theorem Integrable.iteratedPolarizeZero {f : ℝ → ℝ} (hf : Integrable f volume) (b : ℕ → ℝ)
    (n : ℕ) : Integrable (MeasureTheory.iteratedPolarizeZero b f n) volume := by
  induction n with | zero => exact hf | succ k ih => exact Integrable.polarizeZero ih (b k)

/-- Bochner integral invariance of `iteratedPolarizeZero` for integrable real-valued functions. -/
theorem integral_iteratedPolarizeZero (b : ℕ → ℝ) {f : ℝ → ℝ} (hf : Integrable f volume) (n : ℕ) :
    ∫ x, iteratedPolarizeZero b f n x = ∫ x, f x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iteratedPolarizeZero_succ,
      integral_polarizeZero (b k) (Integrable.iteratedPolarizeZero hf b k), ih]

/-- `realSchwarzRearr` is invariant under `iteratedPolarizeZero`. -/
theorem realSchwarzRearr_iteratedPolarizeZero (b : ℕ → ℝ) {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) (n : ℕ) :
    realSchwarzRearr (iteratedPolarizeZero b f n) = realSchwarzRearr f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iteratedPolarizeZero_succ,
      realSchwarzRearr_polarizeZero (b k) (AEMeasurable.iteratedPolarizeZero hf b k), ih]

/-- `iteratedPolarizeZero` preserves the `K`-Lipschitz constant of `f : ℝ → ℝ`. -/
theorem LipschitzWith.iteratedPolarizeZero {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    (b : ℕ → ℝ) (n : ℕ) : LipschitzWith K (MeasureTheory.iteratedPolarizeZero b f n) := by
  induction n with | zero => exact hf | succ k ih => exact LipschitzWith.polarizeZero ih (b k)

/-- Support invariance on `[-R, R]` under `iteratedPolarizeZero` when all axes lie in `[-R, R]`. -/
theorem iteratedPolarizeZero_eq_zero_of_notMem_Icc {α : Type*} [LinearOrder α] [Zero α]
    {R : ℝ} {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Icc (-R) R) {f : ℝ → α} (hf_nn : ∀ y, 0 ≤ f y)
    (hf_supp : ∀ y, y ∉ Icc (-R) R → f y = 0) (n : ℕ) {x : ℝ} (hx : x ∉ Icc (-R) R) :
    iteratedPolarizeZero b f n x = 0 := by
  induction n generalizing x with
  | zero => exact hf_supp x hx
  | succ k ih =>
    exact polarizeZero_eq_zero_of_notMem_Icc (hb k)
      (iteratedPolarizeZero_nonneg hf_nn b k) (fun _ hy ↦ ih hy) hx

/-- **`L¹` contraction of `iteratedPolarizeZero`** for integrable `f, g : ℝ → ℝ`. -/
theorem integral_abs_iteratedPolarizeZero_sub_le (b : ℕ → ℝ) {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (n : ℕ) :
    ∫ x, |iteratedPolarizeZero b f n x - iteratedPolarizeZero b g n x| ≤ ∫ x, |f x - g x| := by
  induction n with
  | zero => exact le_rfl
  | succ k ih => exact (integral_abs_polarizeZero_sub_le (b k)
      (Integrable.iteratedPolarizeZero hf b k) (Integrable.iteratedPolarizeZero hg b k)).trans ih

/-- Along any axis sequence `b : ℕ → ℝ`, the `L¹` distance from `iteratedPolarizeZero b f n` to
`realSchwarzRearr f` is antitone in `n`. -/
theorem antitone_l1_dist_realSchwarzRearr (b : ℕ → ℝ) {f : ℝ → ℝ} (hf : Integrable f volume) :
    Antitone (fun n ↦ ∫ x, |iteratedPolarizeZero b f n x - realSchwarzRearr f x|) :=
  antitone_nat_of_succ_le fun n ↦ by
    calc (∫ x, |iteratedPolarizeZero b f (n + 1) x - realSchwarzRearr f x|)
      _ = ∫ x, |polarizeZero (b n) (iteratedPolarizeZero b f n) x -
          polarizeZero (b n) (realSchwarzRearr f) x| :=
        integral_congr_ae <| (polarizeZero_realSchwarzRearr_ae (b n) hf).mono fun x hx ↦ by
          simp only [iteratedPolarizeZero_succ, hx]
      _ ≤ ∫ x, |iteratedPolarizeZero b f n x - realSchwarzRearr f x| :=
        integral_abs_polarizeZero_sub_le (b n) (Integrable.iteratedPolarizeZero hf b n)
          hf.realSchwarzRearr

private lemma integrable_of_bdd_support_Icc {R M : ℝ} {v : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v volume) (hv_bdd : ∀ x, |v x| ≤ M)
    (hv_supp : ∀ x, x ∉ Icc (-R) R → v x = 0) : Integrable v volume := by
  refine ((integrableOn_const (s := Icc (-R) R) (hs := by simp [Real.volume_Icc])
    (C := M)).integrable_indicator measurableSet_Icc).mono' hv_meas
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx]; exact hv_bdd x
  · rw [hv_supp x hx, abs_zero, indicator_of_notMem hx]

private lemma abs_le_of_lipschitz_support_Icc {R : ℝ} (hR : 0 ≤ R) {K : ℝ≥0} {v : ℝ → ℝ}
    (hv_lip : LipschitzWith K v) (hv_supp : ∀ x, x ∉ Icc (-R) R → v x = 0) (x : ℝ) :
    |v x| ≤ |v 0| + (K : ℝ) * R := by
  by_cases hx : x ∈ Icc (-R) R
  · have hd := hv_lip.dist_le_mul x 0; rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    linarith [abs_sub_abs_le_abs_sub (v x) (v 0),
      mul_le_mul_of_nonneg_left (abs_le.2 hx) K.coe_nonneg]
  · rw [hv_supp x hx, abs_zero]; exact add_nonneg (abs_nonneg _) (mul_nonneg K.coe_nonneg hR)

private lemma integrable_of_lipschitz_support_Icc {R : ℝ} (hR : 0 ≤ R) {K : ℝ≥0} {v : ℝ → ℝ}
    (hv_lip : LipschitzWith K v) (hv_supp : ∀ x, x ∉ Icc (-R) R → v x = 0) :
    Integrable v volume :=
  integrable_of_bdd_support_Icc hv_lip.continuous.aestronglyMeasurable
    (abs_le_of_lipschitz_support_Icc hR hv_lip hv_supp) hv_supp

private lemma integral_le_of_bdd_support_Icc {R C : ℝ} (hR : 0 ≤ R) {v : ℝ → ℝ}
    (hv_int : Integrable v volume) (hv_le : ∀ x ∈ Icc (-R) R, v x ≤ C)
    (hv_supp : ∀ x, x ∉ Icc (-R) R → v x = 0) : (∫ x, v x) ≤ 2 * R * C := by
  refine (integral_mono hv_int ((integrableOn_const (s := Icc (-R) R)
    (hs := by simp [Real.volume_Icc]) (C := C)).integrable_indicator measurableSet_Icc) fun x ↦ ?_
    ).trans_eq ?_
  · by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]; exact hv_le x hx
    · rw [hv_supp x hx, indicator_of_notMem hx]
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith : -R ≤ R)]; ring

private lemma integral_abs_sub_le_three {f₁ f₂ f₃ f₄ : ℝ → ℝ} (h1 : Integrable f₁ volume)
    (h2 : Integrable f₂ volume) (h3 : Integrable f₃ volume) (h4 : Integrable f₄ volume) :
    (∫ x, |f₁ x - f₄ x|) ≤
      (∫ x, |f₁ x - f₂ x|) + (∫ x, |f₂ x - f₃ x|) + ∫ x, |f₃ x - f₄ x| := by
  have i1 : Integrable (fun x ↦ |f₁ x - f₂ x|) volume := (h1.sub h2).abs
  have i2 : Integrable (fun x ↦ |f₂ x - f₃ x|) volume := (h2.sub h3).abs
  have i3 : Integrable (fun x ↦ |f₃ x - f₄ x|) volume := (h3.sub h4).abs
  have i12 : Integrable (fun x ↦ |f₁ x - f₂ x| + |f₂ x - f₃ x|) volume := i1.add i2
  have i123 : Integrable (fun x ↦ |f₁ x - f₂ x| + |f₂ x - f₃ x| + |f₃ x - f₄ x|) volume :=
    i12.add i3
  have i14 : Integrable (fun x ↦ |f₁ x - f₄ x|) volume := (h1.sub h4).abs
  rw [← integral_add i1 i2, ← integral_add i12 i3]
  exact integral_mono i14 i123 fun x ↦
    (abs_sub_le (f₁ x) (f₂ x) (f₄ x)).trans (by linarith [abs_sub_le (f₂ x) (f₃ x) (f₄ x)])

private def tentWeight (R x : ℝ) : ℝ := max 0 (R - |x|)

private def tentFunctional (R : ℝ) (v : ℝ → ℝ) : ℝ := ∫ x, v x * tentWeight R x

private lemma integrable_mul_tentWeight {R : ℝ} (hR : 0 ≤ R) {v : ℝ → ℝ}
    (hv : Integrable v volume) : Integrable (fun x ↦ v x * tentWeight R x) volume :=
  (hv.bdd_mul (continuous_const.max (continuous_const.sub continuous_abs)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      exact max_le hR (sub_le_self R (abs_nonneg x)))).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma abs_tentFunctional_sub_le {R : ℝ} (hR : 0 ≤ R) {u v : ℝ → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    |tentFunctional R u - tentFunctional R v| ≤ R * ∫ x, |u x - v x| := by
  have hsub : tentFunctional R u - tentFunctional R v = ∫ x, (u x - v x) * tentWeight R x :=
    (integral_sub (integrable_mul_tentWeight hR hu) (integrable_mul_tentWeight hR hv)).symm.trans
      (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))
  rw [hsub, ← integral_const_mul R]
  refine (abs_integral_le_integral_abs (μ := volume)).trans
    (integral_mono (integrable_mul_tentWeight hR (hu.sub hv)).abs (((hu.sub hv).abs).const_mul R)
      fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [abs_mul, mul_comm, abs_of_nonneg (show 0 ≤ tentWeight R x from le_max_left 0 _)]
  exact mul_le_mul_of_nonneg_right (max_le hR (sub_le_self R (abs_nonneg x))) (abs_nonneg _)

private lemma tendsto_tentFunctional_of_l1 {R : ℝ} (hR : 0 ≤ R) {w : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hw : ∀ k, Integrable (w k) volume) (hv : Integrable v volume)
    (hl1 : Tendsto (fun k ↦ ∫ x, |w k x - v x|) atTop (𝓝 0)) :
    Tendsto (fun k ↦ tentFunctional R (w k)) atTop (𝓝 (tentFunctional R v)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (Real.dist_eq _ _).trans_le (abs_tentFunctional_sub_le hR (hw k) hv))
    (by simpa using hl1.const_mul R)

private lemma polarizeZero_branch_cases {b x : ℝ} (hb : b ≠ 0) (hxb : x ≠ b) (v : ℝ → ℝ) :
    (|x| < |reflectAt b x| ∧ polarizeZero b v x = max (v x) (v (reflectAt b x))) ∨
      (|reflectAt b x| < |x| ∧ polarizeZero b v x = min (v x) (v (reflectAt b x))) := by
  rcases lt_or_gt_of_ne hb with hb0 | hb0 <;> rcases lt_or_gt_of_ne hxb with hx0 | hx0
  · exact Or.inr ⟨by rw [← sq_lt_sq, reflectAt_def]; nlinarith,
      by rw [polarizeZero_of_neg hb0, polarizeRight_of_lt v hx0]⟩
  · exact Or.inl ⟨by rw [← sq_lt_sq, reflectAt_def]; nlinarith,
      by rw [polarizeZero_of_neg hb0, polarizeRight_of_gt v hx0]⟩
  · exact Or.inl ⟨by rw [← sq_lt_sq, reflectAt_def]; nlinarith,
      by rw [polarizeZero_of_pos hb0, polarizeLeft_of_lt v hx0]⟩
  · exact Or.inr ⟨by rw [← sq_lt_sq, reflectAt_def]; nlinarith,
      by rw [polarizeZero_of_pos hb0, polarizeLeft_of_gt v hx0]⟩

private lemma tentFunctional_polarizeZero_props {R : ℝ} (hR : 0 ≤ R) (b : ℝ) {v : ℝ → ℝ}
    (hv : Integrable v volume) :
    0 ≤ tentFunctional R (polarizeZero b v) - tentFunctional R v ∧
      (b ≠ 0 → 0 ≤ᵐ[volume] v → (∀ᵐ x ∂volume, x ∉ Icc (-R) R → v x = 0) →
        tentFunctional R (polarizeZero b v) = tentFunctional R v →
        polarizeZero b v =ᵐ[volume] v) := by
  let p : ℝ → ℝ := fun x ↦
    (polarizeZero b v x - v x) * (tentWeight R x - tentWeight R (reflectAt b x))
  let g : ℝ → ℝ := fun x ↦ (polarizeZero b v x - v x) * tentWeight R x
  have hp_nn : 0 ≤ p := fun x ↦ by
    dsimp only [p]
    by_cases hb0 : b = 0
    · subst hb0; simp
    by_cases hxb : x = b
    · subst hxb; simp
    rcases polarizeZero_branch_cases hb0 hxb v with ⟨habs, hmax⟩ | ⟨habs, hmin⟩
    · rw [hmax]; exact mul_nonneg (sub_nonneg.2 (le_max_left _ _))
        (sub_nonneg.2 (max_le_max_left 0 (sub_le_sub_left habs.le R)))
    · rw [hmin]; exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (min_le_left _ _))
        (sub_nonpos.2 (max_le_max_left 0 (sub_le_sub_left habs.le R)))
  have hg : Integrable g volume :=
    integrable_mul_tentWeight hR ((Integrable.polarizeZero hv b).sub hv)
  have hg_ref : Integrable (fun x ↦ g (reflectAt b x)) volume :=
    ((measurePreserving_reflectAt b).integrable_comp_emb (measurableEmbedding_reflectAt b)).2 hg
  have hpair : ∀ x, g x + g (reflectAt b x) = p x := fun x ↦ by
    have hneg : polarizeZero b v (reflectAt b x) - v (reflectAt b x) =
        -(polarizeZero b v x - v x) := by linarith [polarizeZero_add_reflectAt b v x]
    dsimp only [g, p]; rw [hneg]; ring
  have hp_int : Integrable p volume := (hg.add hg_ref).congr (Eventually.of_forall hpair)
  have hp_eq : 2 * (tentFunctional R (polarizeZero b v) - tentFunctional R v) = ∫ x, p x := by
    have hsub : tentFunctional R (polarizeZero b v) - tentFunctional R v = ∫ x, g x :=
      (integral_sub (integrable_mul_tentWeight hR (Integrable.polarizeZero hv b))
        (integrable_mul_tentWeight hR hv)).symm.trans
        (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [g]; ring))
    rw [hsub, ← integral_congr_ae (Eventually.of_forall hpair), integral_add hg hg_ref,
      (measurePreserving_reflectAt b).integral_comp (measurableEmbedding_reflectAt b) (g := g)]
    ring
  refine ⟨by linarith [integral_nonneg (μ := volume) hp_nn], fun hb hv_nn hv_supp heq ↦ ?_⟩
  have htw_lt : ∀ {x y : ℝ}, |x| < R → |x| < |y| → tentWeight R y < tentWeight R x :=
    fun hxR hxy ↦ by
      rw [tentWeight, tentWeight, max_eq_right (sub_pos.2 hxR).le]
      exact max_lt (sub_pos.2 hxR) (sub_lt_sub_left hxy R)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp_nn hp_int).1 (by linarith), hv_nn,
    (measurePreserving_reflectAt b).quasiMeasurePreserving.ae hv_nn, hv_supp,
    (measurePreserving_reflectAt b).quasiMeasurePreserving.ae hv_supp]
    with x hx0 (hvx0 : 0 ≤ v x) (hvr0 : 0 ≤ v (reflectAt b x)) hvx_s hvr_s
  by_contra hne
  have htw : tentWeight R x = tentWeight R (reflectAt b x) :=
    sub_eq_zero.1 ((mul_eq_zero.1 hx0).resolve_left (sub_ne_zero.2 hne))
  rcases polarizeZero_branch_cases (x := x) hb (fun h ↦ hne (h ▸ polarizeZero_self b v)) v with
    ⟨habs, hmax⟩ | ⟨habs, hmin⟩
  · have hv_lt : v x < v (reflectAt b x) :=
      lt_of_not_ge fun hge ↦ hne (hmax.trans (max_eq_left hge))
    exact (htw_lt (habs.trans_le (abs_le.2 (by_contra fun ho ↦
      (hvx0.trans_lt hv_lt).ne' (hvr_s ho)))) habs).ne' htw
  · have hv_lt : v (reflectAt b x) < v x :=
      lt_of_not_ge fun hge ↦ hne (hmin.trans (min_eq_left hge))
    exact (htw_lt (habs.trans_le (abs_le.2 (by_contra fun ho ↦
      (hvr0.trans_lt hv_lt).ne' (hvx_s ho)))) habs).ne htw

private lemma tendsto_zero_of_antitone_of_subseq {d : ℕ → ℝ} (hd_nn : ∀ n, 0 ≤ d n)
    (hd_anti : Antitone d) {φ : ℕ → ℕ} (hsub : Tendsto (fun k ↦ d (φ k)) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε; obtain ⟨K, hK⟩ := hsub ε hε
  refine ⟨φ K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn n)]
  have hlt : |d (φ K)| < ε := by simpa [Real.dist_eq] using hK K le_rfl
  exact (hd_anti hn).trans_lt (by rwa [abs_of_nonneg (hd_nn (φ K))] at hlt)

private def greedyGainSet (R : ℝ) (v : ℝ → ℝ) : Set ℝ :=
  (fun b ↦ tentFunctional R (polarizeZero b v) - tentFunctional R v) '' (Ioo (-R) 0 ∪ Ioo 0 R)

private lemma bddAbove_greedyGainSet {R : ℝ} (hR : 0 ≤ R) {v : ℝ → ℝ} (hv : Integrable v volume) :
    BddAbove (greedyGainSet R v) := by
  refine ⟨2 * (R * ∫ x, |v x|), ?_⟩
  rintro _ ⟨c, _, rfl⟩
  have h0 : polarizeZero c (0 : ℝ → ℝ) = 0 :=
    polarizeZero_eq_self_of_support_Icc (abs_nonneg c) (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)
  have hi := integral_abs_polarizeZero_sub_le c hv (integrable_zero ℝ ℝ volume)
  simp only [h0, Pi.zero_apply, sub_zero] at hi
  have h1 := abs_tentFunctional_sub_le hR (Integrable.polarizeZero hv c)
    (integrable_zero ℝ ℝ volume)
  have h2 := abs_tentFunctional_sub_le hR hv (integrable_zero ℝ ℝ volume)
  simp only [tentFunctional, Pi.zero_apply, zero_mul, integral_zero, sub_zero] at h1 h2
  dsimp only [tentFunctional]
  linarith [le_abs_self (∫ x, polarizeZero c v x * tentWeight R x),
    neg_le_abs (∫ x, v x * tentWeight R x), mul_le_mul_of_nonneg_left hi hR]

private lemma exists_greedy_axis {R : ℝ} (hR : 0 < R) {v : ℝ → ℝ}
    (h : BddAbove (greedyGainSet R v) ∧ 0 < sSup (greedyGainSet R v)) :
    ∃ c ∈ Ioo (-R) 0 ∪ Ioo 0 R,
      sSup (greedyGainSet R v) / 2 < tentFunctional R (polarizeZero c v) - tentFunctional R v := by
  obtain ⟨_, ⟨c, hc, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
    ⟨_, mem_image_of_mem _ (Or.inr ⟨by linarith, by linarith⟩ : R / 2 ∈ Ioo (-R) 0 ∪ Ioo 0 R)⟩
    (half_lt_self h.2)
  exact ⟨c, hc, hy⟩

private def greedyAxis {R : ℝ} (hR : 0 < R) (v : ℝ → ℝ) : ℝ :=
  @dite _ (BddAbove (greedyGainSet R v) ∧ 0 < sSup (greedyGainSet R v))
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_greedy_axis hR h)) (fun _ ↦ R / 2)

private lemma greedyAxis_mem {R : ℝ} (hR : 0 < R) (v : ℝ → ℝ) :
    greedyAxis hR v ∈ Ioo (-R) 0 ∪ Ioo 0 R := by
  classical
  dsimp only [greedyAxis]; split_ifs with hh
  · exact (Classical.choose_spec (exists_greedy_axis hR hh)).1
  · exact Or.inr ⟨by linarith, by linarith⟩

private lemma greedyAxis_gain {R : ℝ} (hR : 0 < R) {v : ℝ → ℝ} (hv : Integrable v volume)
    {b : ℝ} (hb : b ∈ Ioo (-R) 0 ∪ Ioo 0 R) :
    tentFunctional R (polarizeZero b v) - tentFunctional R v ≤
      2 * (tentFunctional R (polarizeZero (greedyAxis hR v) v) - tentFunctional R v) := by
  classical
  have hbdd := bddAbove_greedyGainSet hR.le hv
  have hle := le_csSup hbdd (mem_image_of_mem _ hb)
  dsimp only [greedyAxis]; split_ifs with hh
  · linarith [(Classical.choose_spec (exists_greedy_axis hR hh)).2]
  · have hnp : sSup (greedyGainSet R v) ≤ 0 := not_lt.1 fun hp ↦ hh ⟨hbdd, hp⟩
    linarith [(tentFunctional_polarizeZero_props hR.le (R / 2) hv).1]

private lemma polarizeZero_le_const {M : ℝ} {f : ℝ → ℝ} (hf : ∀ x, f x ≤ M) (b x : ℝ) :
    polarizeZero b f x ≤ M := by
  by_cases hb : b = 0
  · subst hb; simpa using hf x
  by_cases hxb : x = b
  · subst x; simpa using hf b
  rcases polarizeZero_branch_cases hb hxb f with ⟨_, hmax⟩ | ⟨_, hmin⟩
  · rw [hmax]; exact max_le (hf x) (hf _)
  · rw [hmin]; exact (min_le_left _ _).trans (hf x)

private lemma exists_tendsto_lipschitz_support_Icc {R : ℝ} (hR : 0 < R) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hu_supp : ∀ x, x ∉ Icc (-R) R → u x = 0)
    (hu_lip : LipschitzWith K u) :
    ∃ b : ℕ → ℝ, (∀ n, b n ∈ Ioo (-R) 0 ∪ Ioo 0 R) ∧
      Tendsto (fun n ↦ ∫ x, |iteratedPolarizeZero b u n x - realSchwarzRearr u x|)
        atTop (𝓝 0) := by
  classical
  -- Step 1: Build the greedy axis sequence maximizing `tentFunctional` gain.
  set M : ℝ := |u 0| + (K : ℝ) * R
  have hu_le : ∀ x, u x ≤ M := fun x ↦
    (le_abs_self _).trans (abs_le_of_lipschitz_support_Icc hR.le hu_lip hu_supp x)
  let uSeq : ℕ → ℝ → ℝ := Nat.rec u fun _ v ↦ polarizeZero (greedyAxis hR v) v
  let b : ℕ → ℝ := fun n ↦ greedyAxis hR (uSeq n)
  have hb_mem : ∀ n, b n ∈ Ioo (-R) 0 ∪ Ioo 0 R := fun _ ↦ greedyAxis_mem hR _
  have hb_Icc : ∀ n, b n ∈ Icc (-R) R := fun n ↦ by
    rcases hb_mem n with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hiter_eq : ∀ n, iteratedPolarizeZero b u n = uSeq n := fun n ↦ by
    induction n with | zero => rfl | succ k ih => rw [iteratedPolarizeZero_succ, ih]
  have hu_int : Integrable u volume := integrable_of_lipschitz_support_Icc hR.le hu_lip hu_supp
  have hun_le : ∀ n x, iteratedPolarizeZero b u n x ≤ M := fun n ↦ by
    induction n with | zero => exact hu_le | succ k ih => exact polarizeZero_le_const ih (b k)
  -- Step 2: Show `tentFunctional` gains vanish along every axis in `(-R, 0) ∪ (0, R)`.
  let a : ℕ → ℝ := fun n ↦ tentFunctional R (iteratedPolarizeZero b u n)
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦ by
    have := (tentFunctional_polarizeZero_props hR.le (b n)
      (Integrable.iteratedPolarizeZero hu_int b n)).1
    dsimp only [a]; rw [iteratedPolarizeZero_succ]; linarith
  have ha_bdd : BddAbove (range a) := ⟨R * ∫ x, |u x|, by
    rintro _ ⟨n, rfl⟩
    have h0 : iteratedPolarizeZero b (0 : ℝ → ℝ) n = 0 := by
      induction n with
      | zero => rfl
      | succ k ih => rw [iteratedPolarizeZero_succ, ih]; exact
          polarizeZero_eq_self_of_support_Icc (abs_nonneg _) (fun _ ↦ le_rfl) (fun _ _ ↦ rfl)
    have hi := integral_abs_iteratedPolarizeZero_sub_le b hu_int (integrable_zero ℝ ℝ volume) n
    have ht := abs_tentFunctional_sub_le hR.le (Integrable.iteratedPolarizeZero hu_int b n)
      (integrable_zero ℝ ℝ volume)
    simp only [h0, tentFunctional, Pi.zero_apply, zero_mul, integral_zero, sub_zero] at hi ht
    dsimp only [a, tentFunctional]
    linarith [le_abs_self (∫ x, iteratedPolarizeZero b u n x * tentWeight R x),
      mul_le_mul_of_nonneg_left hi hR.le]⟩
  have ha_diff : Tendsto (fun n ↦ a (n + 1) - a n) atTop (𝓝 0) := by
    have ht := tendsto_atTop_ciSup ha_mono ha_bdd
    simpa only [Function.comp_apply, sub_self] using (ht.comp (tendsto_add_atTop_nat 1)).sub ht
  have hgain_tendsto : ∀ c ∈ Ioo (-R) 0 ∪ Ioo 0 R,
      Tendsto (fun n ↦ tentFunctional R (polarizeZero c (iteratedPolarizeZero b u n)) -
        tentFunctional R (iteratedPolarizeZero b u n)) atTop (𝓝 0) := fun c hc ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha_diff.const_mul 2)
      (fun n ↦ (tentFunctional_polarizeZero_props hR.le c
        (Integrable.iteratedPolarizeZero hu_int b n)).1) fun n ↦ by
        have hspec := greedyAxis_gain hR (Integrable.iteratedPolarizeZero hu_int b n) hc
        rwa [show greedyAxis hR (iteratedPolarizeZero b u n) = b n by rw [hiter_eq n]] at hspec
  -- Step 3: Extract a uniformly convergent subsequence on `[-R, R]` via Arzelà–Ascoli.
  have : CompactSpace (Icc (-R) R) := isCompact_iff_compactSpace.1 isCompact_Icc
  let F : ℕ → (Icc (-R) R →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x : Icc (-R) R ↦ iteratedPolarizeZero b u n x.val,
      (LipschitzWith.iteratedPolarizeZero hu_lip b n).continuous.comp continuous_subtypeVal⟩
  obtain ⟨g₀, _, φ, hφ, hφ_tendsto⟩ :=
    (BoundedContinuousFunction.arzela_ascoli (Icc 0 M) isCompact_Icc (range F)
      (by rintro _ x ⟨n, rfl⟩; exact ⟨iteratedPolarizeZero_nonneg hu_nn b n x.val, hun_le n x.val⟩)
      ((_root_.LipschitzWith.uniformEquicontinuous _ K fun ⟨_, n, rfl⟩ ↦
        LipschitzWith.of_dist_le_mul fun x y ↦
          (LipschitzWith.iteratedPolarizeZero hu_lip b n).dist_le_mul x.val y.val).equicontinuous)
      ).tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  let v_lim : ℝ → ℝ := fun x ↦ if hx : x ∈ Icc (-R) R then g₀ ⟨x, hx⟩ else 0
  have hv_pt : ∀ x, Tendsto (fun k ↦ iteratedPolarizeZero b u (φ k) x) atTop (𝓝 (v_lim x)) := by
    intro x; dsimp only [v_lim]; split_ifs with hx
    · exact tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := g₀) ⟨x, hx⟩)
        (tendsto_iff_dist_tendsto_zero.1 hφ_tendsto)
    · simp [iteratedPolarizeZero_eq_zero_of_notMem_Icc hb_Icc hu_nn hu_supp _ hx]
  have hv_nn : ∀ x, 0 ≤ v_lim x := fun x ↦
    ge_of_tendsto' (hv_pt x) fun k ↦ iteratedPolarizeZero_nonneg hu_nn b (φ k) x
  have hv_supp : ∀ x, x ∉ Icc (-R) R → v_lim x = 0 := fun x _ ↦ by dsimp [v_lim]; split_ifs; rfl
  have hv_int : Integrable v_lim volume := integrable_of_bdd_support_Icc
    (measurable_of_tendsto_metrizable
      (fun k ↦ (LipschitzWith.iteratedPolarizeZero hu_lip b (φ k)).continuous.measurable)
      (tendsto_pi_nhds.2 hv_pt)).aestronglyMeasurable
    (fun x ↦ (abs_of_nonneg (hv_nn x)).trans_le
      (le_of_tendsto' (hv_pt x) fun k ↦ hun_le (φ k) x)) hv_supp
  have hl1_sub : Tendsto (fun k ↦ ∫ x, |iteratedPolarizeZero b u (φ k) x - v_lim x|)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_iff_dist_tendsto_zero.1 hφ_tendsto).const_mul (2 * R))
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦
      integral_le_of_bdd_support_Icc hR.le
        (((Integrable.iteratedPolarizeZero hu_int b (φ k)).sub hv_int).abs)
        (fun x hx ↦ by
          have hvx : v_lim x = g₀ ⟨x, hx⟩ := by dsimp [v_lim]; split_ifs; rfl
          rw [hvx, ← Real.dist_eq]
          exact BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := g₀) ⟨x, hx⟩)
        (fun x hx ↦ by
          rw [hv_supp x hx, iteratedPolarizeZero_eq_zero_of_notMem_Icc hb_Icc hu_nn hu_supp _ hx,
            sub_self, abs_zero])
  -- Step 4: Identify the limit with `realSchwarzRearr u` and conclude full `L¹` convergence.
  have hv_fix : ∀ c ∈ Ioo (-R) 0 ∪ Ioo 0 R, polarizeZero c v_lim =ᵐ[volume] v_lim := fun c hc ↦ by
    have ht1 := tendsto_tentFunctional_of_l1 hR.le
      (fun k ↦ Integrable.iteratedPolarizeZero hu_int b (φ k)) hv_int hl1_sub
    have ht2 := tendsto_tentFunctional_of_l1 hR.le
      (fun k ↦ Integrable.polarizeZero (Integrable.iteratedPolarizeZero hu_int b (φ k)) c)
      (Integrable.polarizeZero hv_int c) <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1_sub
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦
        integral_abs_polarizeZero_sub_le c (Integrable.iteratedPolarizeZero hu_int b (φ k)) hv_int
    exact (tentFunctional_polarizeZero_props hR.le c hv_int).2 (by rintro rfl; simp at hc)
      (Eventually.of_forall hv_nn) (Eventually.of_forall hv_supp) <| sub_eq_zero.1
      (tendsto_nhds_unique (ht2.sub ht1) ((hgain_tendsto c hc).comp hφ.tendsto_atTop))
  have hv_rearr : v_lim =ᵐ[volume] realSchwarzRearr v_lim := by
    by_contra hne
    obtain ⟨c, hc, hc_ne⟩ := exists_mem_Ioo_polarizeZero_ne_ae_of_ne_realSchwarzRearr
      (Eventually.of_forall hv_nn) hv_int (Eventually.of_forall hv_supp) hne
    exact hc_ne (hv_fix c hc)
  have hrearr_eq : realSchwarzRearr v_lim =ᵐ[volume] realSchwarzRearr u := by
    have hint0 : (∫ x, |realSchwarzRearr u x - realSchwarzRearr v_lim x|) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl1_sub
          (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ by
            rw [← realSchwarzRearr_iteratedPolarizeZero b hu_int.aemeasurable (φ k)]
            exact integral_abs_realSchwarzRearr_sub_le
              (Eventually.of_forall (iteratedPolarizeZero_nonneg hu_nn b (φ k)))
              (Eventually.of_forall hv_nn) (Integrable.iteratedPolarizeZero hu_int b (φ k)) hv_int)
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      ((hu_int.realSchwarzRearr.sub hv_int.realSchwarzRearr).abs)).1 hint0).mono
      fun _ hx ↦ (sub_eq_zero.1 (abs_eq_zero.1 hx)).symm
  exact ⟨b, hb_mem, tendsto_zero_of_antitone_of_subseq
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (antitone_l1_dist_realSchwarzRearr b hu_int)
    (hl1_sub.congr fun _ ↦ integral_congr_ae
      ((hv_rearr.trans hrearr_eq).mono fun _ hx ↦ by dsimp only; rw [hx]))⟩

private lemma exists_indicator_Icc_approx (r : ℕ → ℝ) {h : ℝ → ℝ} (hh : Integrable h volume)
    (hae : ∀ᵐ x ∂volume, ∃ M : ℕ, ∀ m ≥ M, h x = 0 ∨ x ∈ Icc (-r m) (r m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∫ x, |h x - (Icc (-r m₀) (r m₀)).indicator h x| < ε := by
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun m x ↦ |h x - (Icc (-r m) (r m)).indicator h x|) (f := fun _ ↦ (0 : ℝ))
    (fun x ↦ |h x|) (fun _ ↦ (hh.sub (hh.indicator measurableSet_Icc)).abs.aestronglyMeasurable)
    hh.abs (fun m ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      by_cases hx : x ∈ Icc (-r m) (r m)
      · rw [indicator_of_mem hx, sub_self, abs_zero]; exact abs_nonneg _
      · rw [indicator_of_notMem hx, sub_zero])
    (hae.mono fun x ⟨M, hM⟩ ↦ tendsto_nhds_of_eventually_eq <|
      (eventually_ge_atTop M).mono fun m hm ↦ by
        rcases hM m hm with h0 | hx
        · by_cases hxm : x ∈ Icc (-r m) (r m) <;> simp [hxm, h0]
        · rw [indicator_of_mem hx, sub_self, abs_zero])
  have ht0 : Tendsto (fun m ↦ ∫ x, |h x - (Icc (-r m) (r m)).indicator h x|) atTop (𝓝 0) := by
    simpa using ht
  exact (ht0.eventually (gt_mem_nhds hε)).exists

private lemma exists_lipschitz_approx_support_Icc {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hh_nn : 0 ≤ᵐ[volume] h) (hh_int : Integrable h volume)
    (hh_supp : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → h x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (g : ℝ → ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, x ∉ Icc (-R) R → g x = 0) ∧
      LipschitzWith K g ∧ ∫ x, |h x - g x| < ε := by
  -- Step 1: Truncate `h` to a slightly smaller interval `[-r, r] ⊂ (-R, R)` via DCT.
  let h₀ : ℝ → ℝ := (Icc (-R) R).indicator fun x ↦ max 0 (h x)
  have hh₀_ae : h =ᵐ[volume] h₀ := indicator_max_zero_ae_eq hh_nn hh_supp
  have hh₀_int : Integrable h₀ volume := hh_int.congr hh₀_ae
  have hne_end : ∀ᵐ x ∂volume, x ≠ -R ∧ x ≠ R :=
    (ae_iff.2 (by simp : volume {x : ℝ | ¬ x ≠ -R} = 0)).and
      (ae_iff.2 (by simp : volume {x : ℝ | ¬ x ≠ R} = 0))
  let rFn : ℕ → ℝ := fun m ↦ R - R / ((m : ℝ) + 2)
  obtain ⟨m₀, hm₀⟩ := exists_indicator_Icc_approx rFn hh₀_int (hne_end.mono fun x hx ↦ by
    by_cases hxR : x ∈ Icc (-R) R
    · have hpos : 0 < R - |x| := sub_pos.2 (abs_lt.2 ⟨lt_of_le_of_ne hxR.1 hx.1.symm,
        lt_of_le_of_ne hxR.2 hx.2⟩)
      obtain ⟨M, hM⟩ := exists_nat_gt (R / (R - |x|))
      refine ⟨M, fun m hm ↦ Or.inr (abs_le.1 ?_)⟩
      have hm2 : R / (R - |x|) < (m : ℝ) + 2 :=
        hM.trans (by linarith [show (M : ℝ) ≤ m from Nat.cast_le.2 hm])
      have hdiv : R / ((m : ℝ) + 2) < R - |x| := (div_lt_iff₀ (by positivity)).2
        (by linarith [(div_lt_iff₀ hpos).1 hm2])
      dsimp only [rFn]; linarith
    · exact ⟨0, fun _ _ ↦ Or.inl (indicator_of_notMem hxR _)⟩) (by positivity : 0 < ε / 3)
  set r : ℝ := rFn m₀; set δ : ℝ := (R - r) / 2
  have hδ : 0 < δ := by dsimp [δ, r, rFn]; ring_nf; positivity
  let h_r : ℝ → ℝ := (Icc (-r) r).indicator h₀
  have hh_r_int : Integrable h_r volume := hh₀_int.indicator measurableSet_Icc
  -- Step 2: Approximate by a nonnegative compactly supported continuous `h₁` vanishing near `±R`.
  obtain ⟨g₀, _, hg₀_dist, hg₀_cont, hg₀_int⟩ :=
    hh_r_int.exists_hasCompactSupport_integral_sub_le (by positivity : 0 < ε / 4)
  let g₁ : ℝ → ℝ := fun x ↦ max 0 (g₀ x)
  let η : ℝ → ℝ := fun x ↦ max 0 (min 1 ((R - δ - |x|) / δ))
  let h₁ : ℝ → ℝ := fun x ↦ η x * g₁ x
  have hh₁_cont : Continuous h₁ :=
    (continuous_const.max (continuous_const.min
      ((continuous_const.sub continuous_abs).div_const δ))).mul (continuous_const.max hg₀_cont)
  have hh₁_nn : ∀ x, 0 ≤ h₁ x := fun _ ↦ mul_nonneg (le_max_left 0 _) (le_max_left 0 _)
  have hh₁_out : ∀ x, R - δ ≤ |x| → h₁ x = 0 := fun x hx ↦ by
    have hη0 : η x = 0 := max_eq_left ((min_le_right 1 ((R - δ - |x|) / δ)).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
    simp [h₁, hη0]
  have hh₁_cpt : HasCompactSupport h₁ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun x hx ↦
      abs_le.1 (le_of_not_gt fun hgt : R < |x| ↦ hx (hh₁_out x (by linarith)))
  have hh₁_int : Integrable h₁ volume := hh₁_cont.integrable_of_hasCompactSupport hh₁_cpt
  have hh₁_dist : (∫ x, |h_r x - h₁ x|) ≤ ε / 4 :=
    (integral_mono (hh_r_int.sub hh₁_int).abs (hh_r_int.sub hg₀_int).norm fun x ↦ by
      dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs]
      have hhr0 : 0 ≤ h_r x :=
        indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ le_max_left 0 _) _) x
      have hη1 : η x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
      by_cases hxr : x ∈ Icc (-r) r
      · have hrδ : r = R - 2 * δ := by dsimp [δ]; ring
        have hge1 : 1 ≤ (R - δ - |x|) / δ := (le_div_iff₀ hδ).2 (by linarith [abs_le.2 hxr, hrδ])
        rw [show h₁ x = g₁ x by simp [h₁, η, min_eq_left hge1]]
        rcases le_or_gt 0 (g₀ x) with hg0 | hg0
        · simp [g₁, max_eq_right hg0]
        · simp only [g₁, max_eq_left hg0.le, sub_zero]
          rw [abs_of_nonneg hhr0, abs_of_nonneg (by linarith : 0 ≤ h_r x - g₀ x)]; linarith
      · rw [show h_r x = 0 from indicator_of_notMem hxr _, zero_sub, zero_sub, abs_neg, abs_neg]
        rcases le_or_gt 0 (g₀ x) with hg0 | hg0
        · rw [abs_of_nonneg (hh₁_nn x), abs_of_nonneg hg0]
          dsimp only [h₁]; rw [show g₁ x = g₀ x from max_eq_right hg0]
          exact mul_le_of_le_one_left hg0 hη1
        · rw [show h₁ x = 0 by simp [h₁, g₁, max_eq_left hg0.le], abs_zero]; exact abs_nonneg _
      ).trans hg₀_dist
  -- Step 3: Form the McShane–Whitney `L`-Lipschitz envelope `g` supported in `[-R, R]`.
  obtain ⟨M₁_raw, hM₁_raw⟩ :=
    (isCompact_Icc (a := -R) (b := R)).bddAbove_image hh₁_cont.continuousOn
  set M₁ : ℝ := max 0 M₁_raw
  have hh₁_bdd : ∀ y, h₁ y ≤ M₁ := fun y ↦
    if hy : y ∈ Icc (-R) R then (hM₁_raw (mem_image_of_mem _ hy)).trans (le_max_right 0 _)
    else by rw [hh₁_out y (by linarith [not_le.1 (mt abs_le.1 hy)])]; exact le_max_left 0 _
  set ε' : ℝ := ε / (6 * R + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.1
    (hh₁_cpt.uniformContinuous_of_continuous hh₁_cont) ε' hε'
  set L : ℝ := max (M₁ / δ + 1) (M₁ / δ₁ + 1)
  have hL : 0 < L := lt_of_lt_of_le (by have : 0 ≤ M₁ := le_max_left 0 _; positivity)
    (le_max_left _ _)
  have hLδ : M₁ < L * δ := (div_lt_iff₀ hδ).1 (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hLδ₁ : M₁ < L * δ₁ := (div_lt_iff₀ hδ₁).1 (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  let ψ : ℝ → ℝ → ℝ := fun x y ↦ max 0 (h₁ y - L * |x - y|)
  let g : ℝ → ℝ := fun x ↦ ⨆ y : ℝ, ψ x y
  have hψ_bdd : ∀ x, BddAbove (range (ψ x)) := fun _ ↦ ⟨M₁, fun _ ⟨y, hy⟩ ↦ hy ▸
    max_le (le_max_left 0 _) ((sub_le_self _ (mul_nonneg hL.le (abs_nonneg _))).trans (hh₁_bdd y))⟩
  have hg_ge : ∀ x, h₁ x ≤ g x := fun x ↦ by simpa [ψ, hh₁_nn x] using le_ciSup (hψ_bdd x) x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ (hh₁_nn x).trans (hg_ge x)
  have hg_supp : ∀ x, x ∉ Icc (-R) R → g x = 0 := fun x hx ↦ by
    have hxR : R < |x| := not_le.1 (mt abs_le.1 hx)
    have hψ0 : ∀ y, ψ x y = 0 := fun y ↦
      if hy : R - δ ≤ |y| then by simp [ψ, hh₁_out y hy, mul_nonneg hL.le (abs_nonneg _)]
      else by
        have hdlt : δ < |x - y| := by
          have := not_le.1 hy
          linarith [abs_sub_abs_le_abs_sub x y]
        exact max_eq_left (by linarith [hh₁_bdd y, mul_lt_mul_of_pos_left hdlt hL])
    simp [g, hψ0, ciSup_const]
  set K : ℝ≥0 := ⟨L, hL.le⟩
  have hg_lip : LipschitzWith K g := by
    have hle : ∀ x₁ x₂, g x₁ - g x₂ ≤ L * |x₁ - x₂| := fun x₁ x₂ ↦ sub_le_iff_le_add'.2 <|
      ciSup_le fun y ↦ max_le (add_nonneg (hg_nn x₂) (mul_nonneg hL.le (abs_nonneg _))) <| by
        have htri : |x₂ - y| - |x₁ - y| ≤ |x₁ - x₂| := by
          simpa [abs_sub_comm x₂ x₁] using abs_sub_abs_le_abs_sub (x₂ - y) (x₁ - y)
        nlinarith [(le_max_right 0 (h₁ y - L * |x₂ - y|)).trans (le_ciSup (hψ_bdd x₂) y)]
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]; change |g x₁ - g x₂| ≤ L * |x₁ - x₂|
    exact abs_sub_le_iff.2 ⟨hle x₁ x₂, by simpa [abs_sub_comm] using hle x₂ x₁⟩
  -- Step 4: Bound `‖h₁ - g‖_{L¹}` via uniform continuity and combine the three `L¹` errors.
  have hg_int : Integrable g volume := integrable_of_lipschitz_support_Icc hR.le hg_lip hg_supp
  have hg_unif : ∀ x, |h₁ x - g x| ≤ ε' := fun x ↦ by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hg_ge x)), sub_le_iff_le_add']
    refine ciSup_le fun y ↦ max_le (add_nonneg (hh₁_nn x) hε'.le) ?_
    rcases lt_or_ge |y - x| δ₁ with hdy | hdy
    · have hlt := huc (by rwa [Real.dist_eq]); rw [Real.dist_eq] at hlt
      linarith [le_abs_self (h₁ y - h₁ x), mul_nonneg hL.le (abs_nonneg (x - y))]
    · rw [abs_sub_comm] at hdy; linarith [hh₁_bdd y, mul_le_mul_of_nonneg_left hdy hL.le, hh₁_nn x]
  have hg_dist : (∫ x, |h₁ x - g x|) < ε / 3 :=
    lt_of_le_of_lt (integral_le_of_bdd_support_Icc hR.le (hh₁_int.sub hg_int).abs
      (fun x _ ↦ hg_unif x) fun x hx ↦ by
        simp [hh₁_out x (by linarith [not_le.1 (mt abs_le.1 hx)]), hg_supp x hx])
      (by dsimp only [ε']; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith)
  refine ⟨K, g, hg_nn, hg_supp, hg_lip, ?_⟩
  rw [show (∫ x, |h x - g x|) = ∫ x, |h₀ x - g x| from
    integral_congr_ae (hh₀_ae.mono fun _ hx ↦ by simp only [hx])]
  linarith [integral_abs_sub_le_three hh₀_int hh_r_int hh₁_int hg_int,
    (hm₀ : (∫ x, |h₀ x - h_r x|) < ε / 3), hh₁_dist, hg_dist]

private lemma l1_dist_iterated_le_of_approx (c : ℕ → ℝ) (L : ℕ) {h g : ℝ → ℝ}
    (hh_nn : 0 ≤ᵐ[volume] h) (hg_nn : 0 ≤ᵐ[volume] g) (hh_int : Integrable h volume)
    (hg_int : Integrable g volume) :
    (∫ x, |iteratedPolarizeZero c h L x - realSchwarzRearr h x|) ≤
      2 * (∫ x, |h x - g x|) + ∫ x, |iteratedPolarizeZero c g L x - realSchwarzRearr g x| := by
  have h2 : (∫ x, |realSchwarzRearr g x - realSchwarzRearr h x|) ≤ ∫ x, |h x - g x| := by
    simpa [abs_sub_comm] using integral_abs_realSchwarzRearr_sub_le hg_nn hh_nn hg_int hh_int
  linarith [integral_abs_iteratedPolarizeZero_sub_le c hh_int hg_int L,
    integral_abs_sub_le_three (Integrable.iteratedPolarizeZero hh_int c L)
      (Integrable.iteratedPolarizeZero hg_int c L) hg_int.realSchwarzRearr hh_int.realSchwarzRearr]

private lemma exists_finite_block_support_Icc {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hh_nn : 0 ≤ᵐ[volume] h) (hh_int : Integrable h volume)
    (hh_supp : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → h x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ × (ℕ → ℝ), 1 ≤ p.1 ∧ (∀ j, p.2 j ∈ Ioo (-R) 0 ∪ Ioo 0 R) ∧
      ∫ x, |iteratedPolarizeZero p.2 h p.1 x - realSchwarzRearr h x| < ε := by
  obtain ⟨K, g, hg_nn, hg_supp, hg_lip, hhg⟩ :=
    exists_lipschitz_approx_support_Icc hR hh_nn hh_int hh_supp (by positivity : 0 < ε / 3)
  have hg_int : Integrable g volume := integrable_of_lipschitz_support_Icc hR.le hg_lip hg_supp
  obtain ⟨c, hc_mem, hc_tend⟩ := exists_tendsto_lipschitz_support_Icc hR hg_nn hg_supp hg_lip
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hc_tend (ε / 3) (by positivity)
  set L : ℕ := max 1 N₀
  have hcg : (∫ x, |iteratedPolarizeZero c g L x - realSchwarzRearr g x|) < ε / 3 := by
    have h := hN₀ L (le_max_right 1 N₀)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  have hbnd := l1_dist_iterated_le_of_approx c L hh_nn (Eventually.of_forall hg_nn) hh_int hg_int
  exact ⟨(L, c), le_max_left 1 N₀, hc_mem, by linarith⟩

private lemma exists_concatenated_blocks (P : ℝ → Prop) (Q : (ℝ → ℝ) → Prop) {f : ℝ → ℝ}
    (hQ0 : Q f) (hf_int : Integrable f volume)
    (hQ_step : ∀ {h : ℝ → ℝ} {c : ℕ → ℝ} (L : ℕ),
      Q h → (∀ j, P (c j)) → Q (iteratedPolarizeZero c h L))
    (hblock : ∀ {h : ℝ → ℝ}, Q h → ∀ ε > 0,
      ∃ p : ℕ × (ℕ → ℝ), 1 ≤ p.1 ∧ (∀ j, P (p.2 j)) ∧
        ∫ x, |iteratedPolarizeZero p.2 h p.1 x - realSchwarzRearr h x| < ε) :
    ∃ b : ℕ → ℝ, (∀ n, P (b n)) ∧
      Tendsto (fun n ↦ ∫ x, |iteratedPolarizeZero b f n x - realSchwarzRearr f x|)
        atTop (𝓝 0) := by
  classical
  let stepChoice : {h : ℝ → ℝ // Q h} → ℕ → (ℕ × (ℕ → ℝ)) := fun h k ↦
    Classical.choose (hblock h.property (1 / ((k : ℝ) + 1)) (by positivity))
  let seqState : ℕ → {h : ℝ → ℝ // Q h} := Nat.rec ⟨f, hQ0⟩ fun k st ↦
    let lc := stepChoice st k
    have hs := Classical.choose_spec (hblock st.property (1 / ((k : ℝ) + 1)) (by positivity))
    ⟨iteratedPolarizeZero lc.2 st.val lc.1, hQ_step lc.1 st.property hs.2.1⟩
  let L_seq : ℕ → ℕ := fun k ↦ (stepChoice (seqState k) k).1
  let c_seq : ℕ → ℕ → ℝ := fun k ↦ (stepChoice (seqState k) k).2
  have hblock_spec : ∀ k, 1 ≤ L_seq k ∧ (∀ j, P (c_seq k j)) ∧
      (∫ x, |iteratedPolarizeZero (c_seq k) (seqState k).val (L_seq k) x -
        realSchwarzRearr (seqState k).val x|) < 1 / ((k : ℝ) + 1) := fun k ↦
    Classical.choose_spec (hblock (seqState k).property (1 / ((k : ℝ) + 1)) (by positivity))
  let N : ℕ → ℕ := Nat.rec 0 fun k acc ↦ acc + L_seq k
  have hN_succ : ∀ k, N (k + 1) = N k + L_seq k := fun _ ↦ rfl
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_add_of_pos_right (hblock_spec k).1
  have hex_gt : ∀ n, ∃ m, n < N m := fun n ↦
    ⟨n + 1, (Nat.lt_succ_self n).trans_le (hN_strict.id_le (n + 1))⟩
  have hdec : ∀ n, DecidablePred (fun m ↦ n < N m) := fun n m ↦ Nat.decLt n (N m)
  let kOf : ℕ → ℕ := fun n ↦ @Nat.find _ (hdec n) (hex_gt n) - 1
  have hkOf_bounds : ∀ n, N (kOf n) ≤ n ∧ n < N (kOf n + 1) := fun n ↦ by
    have hm_gt : n < N (@Nat.find _ (hdec n) (hex_gt n)) := @Nat.find_spec _ (hdec n) (hex_gt n)
    have hm_pos : 0 < @Nat.find _ (hdec n) (hex_gt n) :=
      Nat.pos_of_ne_zero fun h0 ↦ by simp [N, h0] at hm_gt
    refine ⟨not_lt.1 (@Nat.find_min _ (hdec n) (hex_gt n) (kOf n)
      (Nat.sub_lt hm_pos Nat.zero_lt_one)), ?_⟩
    rwa [dsimp% Nat.sub_add_cancel hm_pos]
  have hkOf_eq : ∀ k j, j < L_seq k → kOf (N k + j) = k := fun k j hj ↦ by
    obtain ⟨hle, hlt⟩ := hkOf_bounds (N k + j)
    have hlt1 : N (kOf (N k + j)) < N (k + 1) :=
      hle.trans_lt (by rw [hN_succ]; exact Nat.add_lt_add_left hj (N k))
    have h1 : kOf (N k + j) < k + 1 := not_le.1 fun hge ↦ (hN_strict.monotone hge).not_gt hlt1
    have h2 : k < kOf (N k + j) + 1 :=
      not_le.1 fun hge ↦ (hN_strict.monotone hge).not_gt ((Nat.le_add_right (N k) j).trans_lt hlt)
    omega
  let b : ℕ → ℝ := fun n ↦ c_seq (kOf n) (n - N (kOf n))
  have hiter_N : ∀ k, iteratedPolarizeZero b f (N k) = (seqState k).val := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hN_succ, iteratedPolarizeZero_add, ih]
      exact iteratedPolarizeZero_congr_lt (seqState k).val fun j hj ↦ by
        dsimp only [b]; rw [hkOf_eq k j hj, Nat.add_sub_cancel_left]
  exact ⟨b, fun n ↦ (hblock_spec (kOf n)).2.1 _, tendsto_zero_of_antitone_of_subseq
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (antitone_l1_dist_realSchwarzRearr b hf_int) <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ by
        rw [hiter_N (k + 1), ← realSchwarzRearr_iteratedPolarizeZero b hf_int.aemeasurable (N k),
          hiter_N k]
        exact (hblock_spec k).2.2.le⟩

/-- **Brock–Solynin 1D $L^1$ convergence on `[-R, R]`**: for `0 < R` and a.e.-nonnegative
`f ∈ L¹(ℝ)` vanishing a.e. outside `[-R, R]`, there exists `b : ℕ → ℝ` in `Ioo (-R) 0 ∪ Ioo 0 R`
along which `iteratedPolarizeZero b f n` converges in `L¹(ℝ)` to `realSchwarzRearr f`. -/
theorem exists_tendsto_l1_iteratedPolarizeZero_of_support_Icc {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf : Integrable f volume)
    (hf_supp : ∀ᵐ x ∂volume, x ∉ Icc (-R) R → f x = 0) :
    ∃ b : ℕ → ℝ, (∀ n, b n ∈ Ioo (-R) 0 ∪ Ioo 0 R) ∧
      Tendsto (fun n ↦ ∫ x, |iteratedPolarizeZero b f n x - realSchwarzRearr f x|)
        atTop (𝓝 0) := by
  refine exists_concatenated_blocks (fun x ↦ x ∈ Ioo (-R) 0 ∪ Ioo 0 R)
    (fun h ↦ 0 ≤ᵐ[volume] h ∧ Integrable h volume ∧ ∀ᵐ x ∂volume, x ∉ Icc (-R) R → h x = 0)
    ⟨hf_nn, hf, hf_supp⟩ hf (fun {h} {c} L hh hc ↦ ⟨iteratedPolarizeZero_nonneg_ae hh.1 c L,
      Integrable.iteratedPolarizeZero hh.2.1 c L, ?_⟩)
    (fun hh _ hε ↦ exists_finite_block_support_Icc hR hh.1 hh.2.1 hh.2.2 hε)
  induction L with
  | zero => exact hh.2.2
  | succ k ih =>
    have hcI : c k ∈ Icc (-R) R := by
      rcases hc k with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hae := indicator_max_zero_ae_eq (iteratedPolarizeZero_nonneg_ae hh.1 c k) ih
    filter_upwards [polarizeZero_congr_ae (c k) hae] with x hx hxo
    exact hx.trans (polarizeZero_indicator_Icc_eq_zero_of_notMem hcI (fun _ ↦ le_max_left 0 _) hxo)

/-- **Global Brock–Solynin 1D $L^1$ convergence**: for every a.e.-nonnegative `f ∈ L¹(ℝ)`, there
exists `b : ℕ → ℝ` with `∀ n, b n ≠ 0` along which `iteratedPolarizeZero b f n` converges in
`L¹(ℝ)` to `realSchwarzRearr f`. -/
theorem exists_tendsto_l1_iteratedPolarizeZero {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    (hf : Integrable f volume) :
    ∃ b : ℕ → ℝ, (∀ n, b n ≠ 0) ∧
      Tendsto (fun n ↦ ∫ x, |iteratedPolarizeZero b f n x - realSchwarzRearr f x|)
        atTop (𝓝 0) := by
  refine exists_concatenated_blocks (fun x ↦ x ≠ 0) (fun h ↦ 0 ≤ᵐ[volume] h ∧ Integrable h volume)
    ⟨hf_nn, hf⟩ hf (fun L hh _ ↦ ⟨iteratedPolarizeZero_nonneg_ae hh.1 _ L,
      Integrable.iteratedPolarizeZero hh.2 _ L⟩) fun {h} hh ε hε ↦ ?_
  obtain ⟨m₀, hm₀⟩ := exists_indicator_Icc_approx (fun m ↦ (m : ℝ) + 1) hh.2
    (Eventually.of_forall fun x ↦ by
      obtain ⟨M, hM⟩ := exists_nat_gt |x|
      exact ⟨M, fun m hm ↦ Or.inr (abs_le.1 (by
        linarith [show (M : ℝ) ≤ m from Nat.cast_le.2 hm]))⟩) (by positivity : 0 < ε / 3)
  set R' : ℝ := (m₀ : ℝ) + 1
  let h_m : ℝ → ℝ := (Icc (-R') R').indicator h
  have hhm_nn : 0 ≤ᵐ[volume] h_m := hh.1.mono fun x (hx0 : 0 ≤ h x) ↦ by
    by_cases hmem : x ∈ Icc (-R') R' <;> simp [h_m, hmem, hx0]
  have hhm_int : Integrable h_m volume := hh.2.indicator measurableSet_Icc
  obtain ⟨⟨L, c⟩, hL1, hc_mem, hc_lt⟩ := exists_finite_block_support_Icc
    (by positivity : 0 < R') hhm_nn hhm_int
    (Eventually.of_forall fun x hx ↦ indicator_of_notMem hx h) (by positivity : 0 < ε / 3)
  have hbnd := l1_dist_iterated_le_of_approx c L hh.1 hhm_nn hh.2 hhm_int
  exact ⟨(L, c), hL1, fun j _ ↦ by rcases hc_mem j with h | h <;> linarith [h.1, h.2],
    by linarith [hbnd, hc_lt, (hm₀ : (∫ x, |h x - h_m x|) < ε / 3)]⟩

/-- Concrete non-vacuity benchmark on `[-2, 2]`: `f = 1_{[1, 2]}` starts at strictly positive
`L¹` distance from `realSchwarzRearr f` and admits an axis sequence in `(-2, 0) ∪ (0, 2)` whose
iterated polarizations converge to `realSchwarzRearr f` in `L¹(ℝ)`. -/
theorem exists_ne_realSchwarzRearr_and_tendsto_iteratedPolarizeZero :
    ∃ (f : ℝ → ℝ) (b : ℕ → ℝ), Integrable f volume ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, x ∉ Icc (-2 : ℝ) 2 → f x = 0) ∧ ¬ (f =ᵐ[volume] realSchwarzRearr f) ∧
      0 < (∫ x, |iteratedPolarizeZero b f 0 x - realSchwarzRearr f x|) ∧
      (∀ n, b n ∈ Ioo (-2 : ℝ) 0 ∪ Ioo 0 2) ∧
      Tendsto (fun n ↦ ∫ x, |iteratedPolarizeZero b f n x - realSchwarzRearr f x|)
        atTop (𝓝 0) := by
  let f : ℝ → ℝ := (Icc (1 : ℝ) 2).indicator fun _ ↦ (1 : ℝ)
  have hf_int : Integrable f volume := (integrableOn_const (s := Icc (1 : ℝ) 2)
    (hs := by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_supp : ∀ x, x ∉ Icc (-2 : ℝ) 2 → f x = 0 := fun x hx ↦
    indicator_of_notMem (fun hm ↦ hx ⟨by linarith [hm.1], by linarith [hm.2]⟩) _
  have hne : ¬ (f =ᵐ[volume] realSchwarzRearr f) := fun hae ↦ by
    have hpol_fix := (polarizeZero_congr_ae (1 / 2) hae).trans
      ((polarizeZero_realSchwarzRearr_ae (1 / 2) hf_int).trans hae.symm)
    have hsub : Ioo (-1 : ℝ) 0 ⊆ {x | polarizeZero (1 / 2 : ℝ) f x ≠ f x} := fun x hx ↦ by
      rw [mem_ofPred_eq, polarizeZero_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        polarizeLeft_of_lt _ (by linarith [hx.2])]
      dsimp only [f]
      rw [indicator_of_notMem (fun hm ↦ by linarith [hx.2, hm.1]),
        indicator_of_mem (by rw [reflectAt_def]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)]
      norm_num
    exact (by simp [Real.volume_Ioo] : 0 < volume (Ioo (-1 : ℝ) 0)).ne'
      (measure_mono_null hsub (ae_iff.1 hpol_fix))
  obtain ⟨b, hb_mem, hb_tend⟩ := exists_tendsto_l1_iteratedPolarizeZero_of_support_Icc
    (by norm_num : (0 : ℝ) < 2) (Eventually.of_forall hf_nn) hf_int (Eventually.of_forall hf_supp)
  have hpos_l1 : 0 < ∫ x, |iteratedPolarizeZero b f 0 x - realSchwarzRearr f x| :=
    lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) fun h0 ↦ hne <|
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
        ((hf_int.sub hf_int.realSchwarzRearr).abs)).1
        (by simpa [iteratedPolarizeZero_zero] using h0.symm)).mono
        fun _ hx ↦ sub_eq_zero.1 (abs_eq_zero.1 hx)
  exact ⟨f, b, hf_int, hf_nn, hf_supp, hne, hpos_l1, hb_mem, hb_tend⟩

end MeasureTheory
