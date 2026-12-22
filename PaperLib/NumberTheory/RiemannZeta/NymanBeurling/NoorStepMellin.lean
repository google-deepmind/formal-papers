/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.MellinTransform.Asymptotics
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.Interval.Finset.Nat

/-!
# Noor's Multiplicative Step Functions and Their Mellin Transforms

This module defines the discrete fractional-part step functions
`PaperLib.NymanBeurling.noorStepFn k x := ⌊x⁻¹⌋ - k ⌊(k x)⁻¹⌋` on `(0, 1]` (extended by `0`
outside `(0, 1]` and for `k = 0`), verifies their `L²(mellinMeasure (1 / 2))` membership,
proves that on the critical line `σ = 1 / 2` the Mellin measure agrees with Lebesgue measure on
`(0, ∞)`, and evaluates the Mellin transform on the entire right half-plane `Re(s) > 0`
(`s ≠ 1`):
$$\mathcal{M}(\mathrm{noorStepFn}\; k)(s) = \frac{1 - k^{1 - s}}{s}\,\zeta(s).$$

## Main declarations

* `PaperLib.MeasureTheory.mellinMeasure_half_eq`: identification of `mellinMeasure (1 / 2)` with
  Lebesgue measure restricted to `(0, ∞)`.
* `PaperLib.NymanBeurling.noorStepFn`: discrete fractional-part step function
  $\lfloor x^{-1} \rfloor - k \lfloor (k x)^{-1} \rfloor$ on $(0, 1]$.
* `PaperLib.NymanBeurling.noorStepFn_memLp`: $L^2$-membership of `noorStepFn k` with respect to
  `mellinMeasure (1 / 2)`.
* `PaperLib.NymanBeurling.mellinConvergent_noorStepFn`: convergence of the Mellin transform of
  `noorStepFn k` on $\mathrm{Re}(s) > 0$.
* `PaperLib.NymanBeurling.mellin_noorStepFn_eq`: exact Mellin transform identity
  $\mathcal{M}(f_k)(s) = \frac{1 - k^{1 - s}}{s}\,\zeta(s)$ for $k \ge 1$,
  $\mathrm{Re}(s) > 0$, $s \ne 1$.

## References

* A. Beurling, *A closure problem related to the Riemann zeta-function*, Proc. Nat. Acad. Sci.
  U.S.A. **41** (1955), 312–314.
* B. Bagchi, *On Nyman, Beurling and Baez-Duarte's Hilbert space reformulation of the Riemann
  hypothesis*, Proc. Indian Acad. Sci. Math. Sci. **116** (2006), 137–146.
* S. Waleed Noor, *A Hardy space analysis of the Báez-Duarte criterion for the RH*, Adv. Math.
  **350** (2019), 242–255.
* Christopher Felder, *Forward operator monoids*, arXiv:2409.16489 (2024) (source licensed under
  CC BY 4.0).
-/

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace PaperLib.MeasureTheory

public section

/-- On the critical line $\sigma = 1/2$, `mellinMeasure (1 / 2)` is Lebesgue measure restricted
to $(0, \infty)$. -/
theorem mellinMeasure_half_eq :
    mellinMeasure (1 / 2) = (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  rw [mellinMeasure_def]
  have hden : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * (1 / 2 : ℝ) - 1))) = 1 := by
    ext t
    norm_num
  rw [hden, withDensity_one]

end

end PaperLib.MeasureTheory

namespace PaperLib.NymanBeurling

public section

/-- Noor's multiplicative step function on $(0, 1]$, defined for $k \ge 1$ by
$x \mapsto \lfloor x^{-1} \rfloor - k \lfloor (k x)^{-1} \rfloor$ on $(0, 1]$ and $0$ elsewhere,
and identically $0$ for $k = 0$. -/
noncomputable def noorStepFn (k : ℕ) (x : ℝ) : ℂ :=
  if k = 0 then 0
  else if x ∈ Set.Ioc 0 1 then
    (((⌊x⁻¹⌋₊ : ℝ) - (k : ℝ) * (⌊(k * x)⁻¹⌋₊ : ℝ) : ℝ) : ℂ)
  else 0

/-- Explicit piecewise formula for `PaperLib.NymanBeurling.noorStepFn`. -/
theorem noorStepFn_apply (k : ℕ) (x : ℝ) :
    noorStepFn k x =
      if k = 0 then 0
      else if x ∈ Set.Ioc 0 1 then
        (((⌊x⁻¹⌋₊ : ℝ) - (k : ℝ) * (⌊(k * x)⁻¹⌋₊ : ℝ) : ℝ) : ℂ)
      else 0 := by
  unfold noorStepFn
  rfl

/-- At $k = 0$, `noorStepFn 0 x = 0` for all $x \in \mathbb{R}$. -/
@[simp]
theorem noorStepFn_zero_left (x : ℝ) : noorStepFn 0 x = 0 := by
  simp [noorStepFn_apply]

/-- At $k = 1$, `noorStepFn 1 x = 0` for all $x \in \mathbb{R}$. -/
@[simp]
theorem noorStepFn_one_left (x : ℝ) : noorStepFn 1 x = 0 := by
  by_cases hx : x ∈ Set.Ioc 0 1 <;> simp [noorStepFn_apply, hx]

/-- Outside $(0, 1]$, `noorStepFn k` vanishes identically. -/
theorem noorStepFn_eq_zero_of_notMem {k : ℕ} {x : ℝ} (hx : x ∉ Set.Ioc 0 1) :
    noorStepFn k x = 0 := by
  by_cases hk : k = 0 <;> simp [noorStepFn_apply, hk, hx]

/-- Formula for `noorStepFn k x` when $k \ne 0$ and $x \in (0, 1]$. -/
theorem noorStepFn_of_mem {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    noorStepFn k x = (((⌊x⁻¹⌋₊ : ℝ) - (k : ℝ) * (⌊(k * x)⁻¹⌋₊ : ℝ) : ℝ) : ℂ) := by
  simp [noorStepFn_apply, hk, hx]

/-- Natural-number difference expression for `noorStepFn k x` on $(0, 1]$. -/
theorem noorStepFn_eq_natCast_sub_of_mem {k : ℕ} (hk : k ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    noorStepFn k x = (((⌊x⁻¹⌋₊ - k * ⌊(k * x)⁻¹⌋₊ : ℕ) : ℝ) : ℂ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hle_nat : k * ⌊(k * x)⁻¹⌋₊ ≤ ⌊x⁻¹⌋₊ := by
    rw [Nat.le_floor_iff (inv_nonneg.mpr hx.1.le)]
    have h1 : (⌊(k * x)⁻¹⌋₊ : ℝ) ≤ (k * x)⁻¹ :=
      Nat.floor_le (inv_nonneg.mpr (mul_pos hk_pos hx.1).le)
    calc
      ((k * ⌊(k * x)⁻¹⌋₊ : ℕ) : ℝ) = (k : ℝ) * (⌊(k * x)⁻¹⌋₊ : ℝ) := by push_cast; rfl
      _ ≤ (k : ℝ) * (k * x)⁻¹ := mul_le_mul_of_nonneg_left h1 hk_pos.le
      _ = x⁻¹ := by field_simp [hk_pos.ne', hx.1.ne']
  rw [noorStepFn_of_mem hk hx, Nat.cast_sub hle_nat]
  push_cast
  rfl

/-- Real-part nonnegativity of `noorStepFn k x` on $\mathbb{R}$. -/
theorem noorStepFn_nonneg_re {k : ℕ} (x : ℝ) : 0 ≤ (noorStepFn k x).re := by
  by_cases hk : k = 0
  · simp [hk]
  · by_cases hx : x ∈ Set.Ioc 0 1
    · rw [noorStepFn_eq_natCast_sub_of_mem hk hx]
      simp
    · rw [noorStepFn_eq_zero_of_notMem hx]
      simp

/-- Uniform pointwise bound `‖noorStepFn k x‖ ≤ k` on $\mathbb{R}$. -/
theorem norm_noorStepFn_le (k : ℕ) (x : ℝ) : ‖noorStepFn k x‖ ≤ (k : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · by_cases hx : x ∈ Set.Ioc 0 1
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have h1 : x⁻¹ < (k : ℝ) * ((⌊(k * x)⁻¹⌋₊ : ℝ) + 1) := by
        have hlt : (k * x)⁻¹ < (⌊(k * x)⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        calc
          x⁻¹ = (k : ℝ) * (k * x)⁻¹ := by field_simp [hk_pos.ne', hx.1.ne']
          _ < (k : ℝ) * ((⌊(k * x)⁻¹⌋₊ : ℝ) + 1) := mul_lt_mul_of_pos_left hlt hk_pos
      have hle : (⌊x⁻¹⌋₊ : ℝ) ≤ x⁻¹ := Nat.floor_le (inv_nonneg.mpr hx.1.le)
      have hsub_nonneg : 0 ≤ (⌊x⁻¹⌋₊ : ℝ) - (k : ℝ) * (⌊(k * x)⁻¹⌋₊ : ℝ) := by
        have hnat := noorStepFn_eq_natCast_sub_of_mem hk hx
        have hre := congrArg Complex.re hnat
        simp only [noorStepFn_of_mem hk hx, Complex.ofReal_re] at hre
        rw [hre]
        positivity
      rw [noorStepFn_of_mem hk hx, Complex.norm_real, Real.norm_of_nonneg hsub_nonneg]
      linarith
    · rw [noorStepFn_eq_zero_of_notMem hx, norm_zero]
      positivity

/-- Measurability of `noorStepFn k` on $\mathbb{R}$. -/
theorem measurable_noorStepFn (k : ℕ) : Measurable (noorStepFn k) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : noorStepFn 0 = 0 := by ext x; simp
    rw [h0]
    exact measurable_zero
  · have hfn : noorStepFn k =
        (Set.Ioc (0 : ℝ) 1).indicator fun x ↦
          (((⌊x⁻¹⌋₊ : ℝ) - (k : ℝ) * (⌊(k * x)⁻¹⌋₊ : ℝ) : ℝ) : ℂ) := by
      ext x
      by_cases hx : x ∈ Set.Ioc 0 1
      · simp [noorStepFn_apply, hk, hx]
      · simp [noorStepFn_eq_zero_of_notMem hx, hx]
    rw [hfn]
    refine Measurable.indicator ?_ measurableSet_Ioc
    refine Complex.measurable_ofReal.comp ?_
    refine Measurable.sub ?_ (measurable_const.mul ?_)
    · exact measurable_from_top.comp (Nat.measurable_floor.comp measurable_inv)
    · exact measurable_from_top.comp
        (Nat.measurable_floor.comp (measurable_const.mul measurable_id').inv)

/-- Almost-everywhere strong measurability of `noorStepFn k` on $(0, \infty)$. -/
theorem aestronglyMeasurable_noorStepFn (k : ℕ) :
    AEStronglyMeasurable (noorStepFn k) (volume.restrict (Set.Ioi 0)) :=
  (measurable_noorStepFn k).aestronglyMeasurable

/-- Square-integrability of `noorStepFn k` in $L^2(\mathrm{mellinMeasure}\;(1 / 2))$. -/
theorem noorStepFn_memLp (k : ℕ) :
    MemLp (noorStepFn k) 2 (mellinMeasure (1 / 2)) := by
  rw [PaperLib.MeasureTheory.mellinMeasure_half_eq]
  have hind : (Set.Ioc (0 : ℝ) 1).indicator (noorStepFn k) = noorStepFn k := by
    ext x
    by_cases hx : x ∈ Set.Ioc 0 1
    · simp [hx]
    · simp [hx, noorStepFn_eq_zero_of_notMem hx]
  rw [← hind, memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
  refine MemLp.of_bound (measurable_noorStepFn k).aestronglyMeasurable (k : ℝ) ?_
  filter_upwards with x
  exact norm_noorStepFn_le k x

end

private lemma floor_inv_eq_of_mem_Ioc {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) : ⌊x⁻¹⌋₊ = r := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < r + 1 := by positivity
  have hx0 : 0 < x := lt_trans (inv_pos.mpr hr1_pos) hx.1
  rw [Nat.floor_eq_iff (inv_nonneg.mpr hx0.le)]
  exact ⟨(le_inv_comm₀ hr_pos hx0).mpr hx.2, (inv_lt_comm₀ hx0 hr1_pos).mpr hx.1⟩

private lemma floor_mul_inv_eq_of_mem_Ioc {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) :
    ⌊((k : ℝ) * x)⁻¹⌋₊ = r / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < r + 1 := by positivity
  have hx0 : 0 < x := lt_trans (inv_pos.mpr hr1_pos) hx.1
  have hx_lo : (r : ℝ) ≤ x⁻¹ := (le_inv_comm₀ hr_pos hx0).mpr hx.2
  have hx_hi : x⁻¹ < (r : ℝ) + 1 := (inv_lt_comm₀ hx0 hr1_pos).mpr hx.1
  rw [Nat.floor_eq_iff (inv_nonneg.mpr (mul_pos hk_pos hx0).le)]
  have hinv_eq : ((k : ℝ) * x)⁻¹ = x⁻¹ / (k : ℝ) := by field_simp [hk_pos.ne', hx0.ne']
  rw [hinv_eq]
  constructor
  · have hr_ge : ((r / k : ℕ) : ℝ) * k ≤ (r : ℝ) := by
      have h1 : k * (r / k) ≤ r := Nat.mul_div_le r k
      exact_mod_cast (by nlinarith : (r / k) * k ≤ r)
    rw [le_div_iff₀ hk_pos]
    linarith
  · have hr_lt : (r : ℝ) + 1 ≤ ((r / k : ℕ) + 1 : ℝ) * k := by
      have h1 : r < k * (r / k + 1) := Nat.lt_mul_div_succ r hk
      exact_mod_cast (by nlinarith : r + 1 ≤ (r / k + 1) * k)
    rw [div_lt_iff₀ hk_pos]
    linarith

private noncomputable def truncFn (k M : ℕ) (x : ℝ) : ℂ :=
  if x ∈ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 then noorStepFn k x else 0

private lemma truncFn_eq_sum {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (x : ℝ) :
    truncFn k M x = ∑ r ∈ Finset.Ico 1 (k * M),
      (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) •
        Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x := by
  have hkM : 1 ≤ k * M := Nat.mul_pos hk hM
  have hkM_pos : (0 : ℝ) < (k * M : ℕ) := Nat.cast_pos.mpr hkM
  by_cases hx : x ∈ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1
  · have hx0 : 0 < x := lt_trans (inv_pos.mpr hkM_pos) hx.1
    have hx_Ioc : x ∈ Set.Ioc 0 1 := ⟨hx0, hx.2⟩
    have hx_inv_lo : (1 : ℝ) ≤ x⁻¹ := one_le_inv₀ hx0 |>.mpr hx.2
    have hx_inv_hi : x⁻¹ < ((k * M : ℕ) : ℝ) := (inv_lt_comm₀ hx0 hkM_pos).mpr hx.1
    set r₀ : ℕ := ⌊x⁻¹⌋₊
    have hr₀_lo : 1 ≤ r₀ :=
      (Nat.le_floor_iff (inv_nonneg.mpr hx0.le)).mpr (by simpa using hx_inv_lo)
    have hr₀_hi : r₀ < k * M := by
      rw [Nat.floor_lt (inv_nonneg.mpr hx0.le)]
      exact hx_inv_hi
    have hr₀_mem : r₀ ∈ Finset.Ico 1 (k * M) := Finset.mem_Ico.mpr ⟨hr₀_lo, hr₀_hi⟩
    have hx_r₀ : x ∈ Set.Ioc ((r₀ + 1 : ℝ)⁻¹) ((r₀ : ℝ)⁻¹) := by
      have hr₀_pos : (0 : ℝ) < r₀ := Nat.cast_pos.mpr hr₀_lo
      have hr₀1_pos : (0 : ℝ) < r₀ + 1 := by positivity
      refine ⟨(inv_lt_comm₀ hx0 hr₀1_pos).mp (Nat.lt_floor_add_one _),
              (le_inv_comm₀ hr₀_pos hx0).mp (Nat.floor_le (inv_nonneg.mpr hx0.le))⟩
    have hsum_single : ∑ r ∈ Finset.Ico 1 (k * M),
        (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) •
          Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x =
        (((r₀ : ℝ) - (k : ℝ) * ((r₀ / k : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single r₀]
      · simp [hx_r₀]
      · intro r hr hne
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        by_cases hxr : x ∈ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)
        · exact False.elim (hne (floor_inv_eq_of_mem_Ioc hr1 hxr).symm)
        · simp [hxr]
      · intro hnot; exact False.elim (hnot hr₀_mem)
    rw [hsum_single]
    unfold truncFn
    simp only [hx, ↓reduceIte]
    rw [noorStepFn_of_mem (by omega) hx_Ioc]
    rw [floor_inv_eq_of_mem_Ioc hr₀_lo hx_r₀, floor_mul_inv_eq_of_mem_Ioc hk hr₀_lo hx_r₀]
  · unfold truncFn
    simp only [hx, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    have hr2 : r + 1 ≤ k * M := (Finset.mem_Ico.mp hr).2
    have hsub : Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹) ⊆ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 := by
      intro y hy
      have hr1_pos : (0 : ℝ) < r + 1 := by positivity
      have hkM_inv_le : (((k * M : ℕ) : ℝ)⁻¹) ≤ (r + 1 : ℝ)⁻¹ :=
        inv_anti₀ hr1_pos (by exact_mod_cast hr2)
      have hr_inv_le : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr1)
      exact ⟨lt_of_le_of_lt hkM_inv_le hy.1, le_trans hy.2 hr_inv_le⟩
    have hnot : x ∉ Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹) := fun hy ↦ hx (hsub hy)
    simp [hnot]

private lemma integrableOn_noorStepFn (k : ℕ) :
    IntegrableOn (noorStepFn k) (Set.Ioi 0) volume := by
  have hind : (Set.Ioc (0 : ℝ) 1).indicator (noorStepFn k) = noorStepFn k := by
    ext x
    by_cases hx : x ∈ Set.Ioc 0 1
    · simp [hx]
    · simp [hx, noorStepFn_eq_zero_of_notMem hx]
  rw [← hind, integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
  exact Integrable.of_bound (measurable_noorStepFn k).aestronglyMeasurable (k : ℝ)
    (ae_of_all _ fun x ↦ norm_noorStepFn_le k x)

private lemma hasMellin_indicator_Ioc_inv {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (Set.indicator (Set.Ioc (0 : ℝ) (m : ℝ)⁻¹) (1 : ℝ → ℂ)) s
      ((m : ℂ) ^ (-s) / s) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  have heq : Set.indicator (Set.Ioc (0 : ℝ) (m : ℝ)⁻¹) (1 : ℝ → ℂ) =
      fun t ↦ Set.indicator (Set.Ioc 0 1) (1 : ℝ → ℂ) (m * t) := by
    ext t
    have hmem : t ∈ Set.Ioc (0 : ℝ) (m : ℝ)⁻¹ ↔ (m : ℝ) * t ∈ Set.Ioc (0 : ℝ) 1 := by
      simp only [Set.mem_Ioc]
      constructor
      · rintro ⟨ht0, ht1⟩
        refine ⟨mul_pos hm_pos ht0, ?_⟩
        calc
          (m : ℝ) * t ≤ (m : ℝ) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left ht1 hm_pos.le
          _ = 1 := mul_inv_cancel₀ hm0
      · rintro ⟨hmt0, hmt1⟩
        have ht0 : 0 < t := pos_of_mul_pos_right hmt0 hm_pos.le
        refine ⟨ht0, ?_⟩
        calc
          t = (m : ℝ)⁻¹ * ((m : ℝ) * t) := by field_simp [hm0]
          _ ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmt1 (inv_nonneg.mpr hm_pos.le)
          _ = (m : ℝ)⁻¹ := mul_one _
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) (m : ℝ)⁻¹
    · simp [ht, hmem.mp ht]
    · have hnt : (m : ℝ) * t ∉ Set.Ioc 0 1 := fun h ↦ ht (hmem.mpr h)
      simp [ht, hnt]
  have h1 := hasMellin_one_Ioc hs
  have h1c : MellinConvergent (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) s := h1.1
  have h1v : mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℂ)) s = 1 / s := h1.2
  rw [heq]
  constructor
  · exact (MellinConvergent.comp_mul_left hm_pos).mpr h1c
  · rw [mellin_comp_mul_left _ _ hm_pos, smul_eq_mul, h1v, mul_one_div,
      Complex.ofReal_natCast]

private lemma mellin_indicator_Ioc_sub {r : ℕ} (hr : 1 ≤ r) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ)) s
      (((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) / s) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hr1_pos : (0 : ℝ) < r + 1 := by positivity
  have hinv_lt : (r + 1 : ℝ)⁻¹ < (r : ℝ)⁻¹ := inv_strictAnti₀ hr_pos (by linarith)
  have hdiff : Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) =
      fun t ↦ Set.indicator (Set.Ioc (0 : ℝ) (r : ℝ)⁻¹) (1 : ℝ → ℂ) t -
        Set.indicator (Set.Ioc (0 : ℝ) ((r + 1 : ℕ) : ℝ)⁻¹) (1 : ℝ → ℂ) t := by
    ext t
    simp only [Nat.cast_add, Nat.cast_one]
    by_cases ht0 : 0 < t
    · by_cases ht1 : t ≤ (r + 1 : ℝ)⁻¹
      · have ht2 : t ≤ (r : ℝ)⁻¹ := le_trans ht1 hinv_lt.le
        simp [Set.mem_Ioc, ht0, ht1, ht2]
      · by_cases ht2 : t ≤ (r : ℝ)⁻¹
        · have ht_lo : (r + 1 : ℝ)⁻¹ < t := lt_of_not_ge ht1
          simp [Set.mem_Ioc, ht0, ht2, ht_lo]
        · simp [Set.mem_Ioc, ht1, ht2]
    · have ht_lo : ¬ (r + 1 : ℝ)⁻¹ < t := fun h ↦ ht0 (lt_trans (inv_pos.mpr hr1_pos) h)
      simp [Set.mem_Ioc, ht0, ht_lo]
  have hm1 := hasMellin_indicator_Ioc_inv hr hs
  have hm2 := hasMellin_indicator_Ioc_inv (by omega : 1 ≤ r + 1) hs
  have hsub := hasMellin_sub hm1.1 hm2.1
  rw [hm1.2, hm2.2, ← sub_div] at hsub
  simpa only [hdiff] using hsub

private lemma hasMellin_truncFn {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (truncFn k M) s
      (∑ r ∈ Finset.Ico 1 (k * M),
        (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) *
          (((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) / s)) := by
  have hsum_fn : truncFn k M = fun x ↦ ∑ r ∈ Finset.Ico 1 (k * M),
      (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) •
        Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x := by
    ext x; exact truncFn_eq_sum hk hM x
  rw [hsum_fn]
  have hterm : ∀ S : Finset ℕ, (∀ r ∈ S, 1 ≤ r) →
      HasMellin (fun x ↦ ∑ r ∈ S, (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) •
          Set.indicator (Set.Ioc ((r + 1 : ℝ)⁻¹) ((r : ℝ)⁻¹)) (1 : ℝ → ℂ) x) s
        (∑ r ∈ S, (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) *
          (((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) / s)) := by
    classical
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      constructor
      · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (0 : ℂ)) (Set.Ioi 0) volume
        simp only [smul_zero]
        exact integrableOn_zero
      · simp [mellin]
    | @insert a S ha ih =>
      have ha1 : 1 ≤ a := hS a (Finset.mem_insert_self a S)
      have hS1 : ∀ r ∈ S, 1 ≤ r := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
      have hih := ih hS1
      have hma := mellin_indicator_Ioc_sub ha1 hs
      set c : ℂ := (((a : ℝ) - (k : ℝ) * ((a / k : ℕ) : ℝ) : ℝ) : ℂ)
      have h1 : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) •
          (c • Set.indicator (Set.Ioc ((a + 1 : ℝ)⁻¹) ((a : ℝ)⁻¹)) (1 : ℝ → ℂ) t)) =
          fun t : ℝ ↦ c * ((t : ℂ) ^ (s - 1) •
            Set.indicator (Set.Ioc ((a + 1 : ℝ)⁻¹) ((a : ℝ)⁻¹)) (1 : ℝ → ℂ) t) := by
        ext t; simp only [smul_eq_mul]; ring
      have hsmul : HasMellin
          (fun x ↦ c • Set.indicator (Set.Ioc ((a + 1 : ℝ)⁻¹) ((a : ℝ)⁻¹)) (1 : ℝ → ℂ) x) s
          (c * (((a : ℂ) ^ (-s) - ((a + 1 : ℕ) : ℂ) ^ (-s)) / s)) := by
        constructor
        · change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • _) (Set.Ioi 0) volume
          rw [h1]
          exact hma.1.const_mul c
        · unfold mellin
          rw [h1, integral_const_mul]
          exact congrArg (c * ·) hma.2
      have hadd := hasMellin_add hsmul.1 hih.1
      rw [hsmul.2, hih.2] at hadd
      simpa only [Finset.sum_insert ha] using hadd
  exact hterm (Finset.Ico 1 (k * M)) fun r hr ↦ (Finset.mem_Ico.mp hr).1

private lemma telescope_nat_cpow (N : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    ∑ r ∈ Finset.Ico 1 N, (r : ℂ) * ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) =
      (∑ r ∈ Finset.Ico 1 N, (r : ℂ) ^ (-s)) - ((N - 1 : ℕ) : ℂ) * (N : ℂ) ^ (-s) := by
  have hterm : ∀ r : ℕ, 1 ≤ r →
      (r : ℂ) * ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) =
        (r : ℂ) ^ (-s) + (((r - 1 : ℕ) : ℂ) * (r : ℂ) ^ (-s) -
          (r : ℂ) * ((r + 1 : ℕ) : ℂ) ^ (-s)) := fun r hr ↦ by
    have hcast : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
      rw [Nat.cast_sub hr, Nat.cast_one]
    rw [hcast]
    ring
  have hsum_congr :
      ∑ r ∈ Finset.Ico 1 N, (r : ℂ) * ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) =
        (∑ r ∈ Finset.Ico 1 N, (r : ℂ) ^ (-s)) +
          ∑ r ∈ Finset.Ico 1 N, (((r - 1 : ℕ) : ℂ) * (r : ℂ) ^ (-s) -
            (r : ℂ) * ((r + 1 : ℕ) : ℂ) ^ (-s)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ hterm r (Finset.mem_Ico.mp hr).1
  have htel : ∀ d : ℕ,
      ∑ r ∈ Finset.Ico 1 (1 + d), (((r - 1 : ℕ) : ℂ) * (r : ℂ) ^ (-s) -
        (r : ℂ) * ((r + 1 : ℕ) : ℂ) ^ (-s)) =
      -((d : ℕ) : ℂ) * ((1 + d : ℕ) : ℂ) ^ (-s) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show 1 + (d + 1) = (1 + d) + 1 by ring, Finset.sum_Ico_succ_top (by omega : 1 ≤ 1 + d)]
      rw [ih, show (1 + d - 1 : ℕ) = d by omega]
      push_cast
      ring
  have htel' := htel (N - 1)
  have h1N : 1 + (N - 1) = N := by omega
  rw [h1N] at htel'
  rw [hsum_congr, htel']
  ring

private lemma sum_div_cpow {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) (s : ℂ) :
    ∑ r ∈ Finset.Ico 1 (k * M),
        ((k : ℂ) * ((r / k : ℕ) : ℂ)) * ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) =
      (k : ℂ) ^ (1 - s) *
        ((∑ q ∈ Finset.Ico 1 M, (q : ℂ) ^ (-s)) - ((M - 1 : ℕ) : ℂ) * (M : ℂ) ^ (-s)) := by
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hblocks : ∀ m : ℕ, 1 ≤ m →
      ∑ r ∈ Finset.Ico 1 (k * m),
        ((k : ℂ) * ((r / k : ℕ) : ℂ)) * ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) =
      (k : ℂ) ^ (1 - s) *
        ∑ q ∈ Finset.Ico 1 m, (q : ℂ) * ((q : ℂ) ^ (-s) - ((q + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Nat.zero_add, mul_one, Finset.Ico_self, Finset.sum_empty, mul_zero]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        simp [Nat.div_eq_of_lt (Finset.mem_Ico.mp hr).2]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hkm : 1 ≤ k * m := Nat.mul_pos hk hm1
        have hkm1 : k * m ≤ k * (m + 1) := Nat.mul_le_mul_left k (Nat.le_succ m)
        have hsplit : Finset.Ico 1 (k * (m + 1)) =
            Finset.Ico 1 (k * m) ∪ Finset.Ico (k * m) (k * (m + 1)) := by
          ext r
          simp only [Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.Ico 1 (k * m)) (Finset.Ico (k * m) (k * (m + 1))) := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          exact not_lt.mpr (Finset.mem_Ico.mp hr2).1 (Finset.mem_Ico.mp hr1).2
        rw [hsplit, Finset.sum_union hdisj, ih hm1]
        have hblock : ∑ r ∈ Finset.Ico (k * m) (k * (m + 1)),
            ((k : ℂ) * ((r / k : ℕ) : ℂ)) * ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) =
            ((k : ℂ) * (m : ℂ)) * (((k * m : ℕ) : ℂ) ^ (-s) - ((k * (m + 1) : ℕ) : ℂ) ^ (-s)) := by
          have hconst : ∀ r ∈ Finset.Ico (k * m) (k * (m + 1)),
              ((k : ℂ) * ((r / k : ℕ) : ℂ)) * ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) =
              ((k : ℂ) * (m : ℂ)) * ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) := by
            intro r hr
            have hr1 : k * m ≤ r := (Finset.mem_Ico.mp hr).1
            have hr2 : r < k * (m + 1) := (Finset.mem_Ico.mp hr).2
            have hdiv : r / k = m :=
              Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
            rw [hdiv]
          rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
          have htel : ∀ d : ℕ,
              ∑ r ∈ Finset.Ico (k * m) (k * m + d), ((r : ℂ) ^ (-s) - ((r + 1 : ℕ) : ℂ) ^ (-s)) =
                ((k * m : ℕ) : ℂ) ^ (-s) - ((k * m + d : ℕ) : ℂ) ^ (-s) := by
            intro d
            induction d with
            | zero => simp
            | succ d ihd =>
              rw [show k * m + (d + 1) = (k * m + d) + 1 by ring]
              rw [Finset.sum_Ico_succ_top (by omega : k * m ≤ k * m + d), ihd]
              ring
          have htel' := htel k
          have hk_mul : k * m + k = k * (m + 1) := by ring
          rw [hk_mul] at htel'
          rw [htel']
        have hcpow_m : ((k * m : ℕ) : ℂ) ^ (-s) = (k : ℂ) ^ (-s) * (m : ℂ) ^ (-s) := by
          rw [Nat.cast_mul]
          exact Complex.natCast_mul_cpow k (m : ℂ) (-s)
        have hcpow_m1 : ((k * (m + 1) : ℕ) : ℂ) ^ (-s) =
            (k : ℂ) ^ (-s) * ((m + 1 : ℕ) : ℂ) ^ (-s) := by
          rw [Nat.cast_mul]
          exact Complex.natCast_mul_cpow k ((m + 1 : ℕ) : ℂ) (-s)
        have hk1s : (k : ℂ) ^ (1 - s) = (k : ℂ) * (k : ℂ) ^ (-s) := by
          rw [sub_eq_add_neg, Complex.cpow_add 1 (-s) hk_ne, Complex.cpow_one]
        rw [hblock, hcpow_m, hcpow_m1, Finset.sum_Ico_succ_top hm1, mul_add]
        congr 1
        rw [hk1s]
        ring
  rw [hblocks M hM, telescope_nat_cpow M hM s]

public section

/-- `noorStepFn k` has convergent Mellin transform on the entire right half-plane
$\mathrm{Re}(s) > 0$. -/
theorem mellinConvergent_noorStepFn {k : ℕ} {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (noorStepFn k) s := by
  have hint :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • noorStepFn k t) (Set.Ioc 0 1) volume := by
    have hmeas_pow : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (s - 1))
        (volume.restrict (Set.Ioc 0 1)) :=
      (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const fun t ht ↦
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [ht.1]))).aestronglyMeasurable
        measurableSet_Ioc
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • noorStepFn k t) (volume.restrict (Set.Ioc 0 1)) :=
      hmeas_pow.smul (measurable_noorStepFn k).aestronglyMeasurable
    have hrpow : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * t ^ (s.re - 1)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hrpow
    refine hrpow.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp only [Complex.sub_re, Complex.one_re]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_noorStepFn_le k t) (Real.rpow_nonneg ht.1.le _)
  have hIoi1 :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • noorStepFn k t) (Set.Ioi 1) volume := by
    have h0 :
        EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • noorStepFn k t) 0 (Set.Ioi 1) := fun t ht ↦ by
      have hnt : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.2 ht
      simp [noorStepFn_eq_zero_of_notMem hnt]
    exact integrableOn_zero.congr_fun h0.symm measurableSet_Ioi
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  change IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • noorStepFn k t) (Set.Ioi 0) volume
  rw [hunion]
  exact hint.union hIoi1

/-- Exact Mellin transform of `noorStepFn k` on $\mathrm{Re}(s) > 0$ ($s \ne 1$) for $k \ge 1$:
$$\mathcal{M}(\mathrm{noorStepFn}\; k)(s) = \frac{1 - k^{1 - s}}{s}\,\zeta(s).$$ -/
theorem mellin_noorStepFn_eq {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin (noorStepFn k) s = ((1 - (k : ℂ) ^ (1 - s)) / s) * riemannZeta s := by
  have hkm_atTop : Tendsto (fun M : ℕ ↦ k * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ le_trans hM (Nat.le_mul_of_pos_left M hk)⟩
  have hmellin_gt_one : ∀ z : ℂ, 1 < z.re →
      mellin (noorStepFn k) z = ((1 - (k : ℂ) ^ (1 - z)) / z) * riemannZeta z := by
    intro z hz
    have hz0 : 0 < z.re := lt_trans zero_lt_one hz
    have hconv := mellinConvergent_noorStepFn (k := k) hz0
    have ht_lim : Tendsto (fun M : ℕ ↦ mellin (truncFn k M) z) atTop
        (𝓝 (mellin (noorStepFn k) z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hrate : Tendsto (fun M : ℕ ↦ (k : ℝ) / z.re * (((k * M : ℕ) : ℝ) ^ (-z.re)))
          atTop (𝓝 0) := by
        have hpow : Tendsto (fun M : ℕ ↦ (((k * M : ℕ) : ℝ) ^ (-z.re))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hz0).comp (tendsto_natCast_atTop_atTop.comp hkm_atTop)
        simpa using (tendsto_const_nhds.mul hpow : Tendsto (fun M : ℕ ↦
          (k : ℝ) / z.re * (((k * M : ℕ) : ℝ) ^ (-z.re))) atTop (𝓝 ((k : ℝ) / z.re * 0)))
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hrate) ε hε
      refine ⟨max M₀ 1, fun M hM ↦ ?_⟩
      have hM1 : 1 ≤ M := le_trans (le_max_right M₀ 1) hM
      have hkM_pos : (0 : ℝ) < (k * M : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hk hM1)
      have htr_m := (hasMellin_truncFn hk hM1 hz0).1
      rw [dist_comm, dist_eq_norm]
      have hdiff_eq : mellin (noorStepFn k) z - mellin (truncFn k M) z =
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) • (noorStepFn k t - truncFn k M t) := by
        unfold mellin
        rw [← integral_sub hconv htr_m]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [smul_eq_mul]; ring
      rw [hdiff_eq]
      have hbd : ∀ t ∈ Set.Ioi (0 : ℝ),
          ‖(t : ℂ) ^ (z - 1) • (noorStepFn k t - truncFn k M t)‖ ≤
            Set.indicator (Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹))
              (fun t : ℝ ↦ (k : ℝ) * t ^ (z.re - 1)) t := by
        intro t ht
        by_cases ht_ioc : t ∈ Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹)
        · have hnot : t ∉ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 := fun h ↦ not_lt.mpr ht_ioc.2 h.1
          simp only [truncFn, hnot, ↓reduceIte, sub_zero, smul_eq_mul, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
            ht_ioc, Set.indicator_of_mem]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_noorStepFn_le k t) (Real.rpow_nonneg ht.le _)
        · have hdiff0 : noorStepFn k t - truncFn k M t = 0 := by
            unfold truncFn
            by_cases ht01 : t ∈ Set.Ioc 0 1
            · have hxt : t ∈ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 :=
                ⟨lt_of_not_ge fun hle ↦ ht_ioc ⟨ht, hle⟩, ht01.2⟩
              simp only [hxt, ↓reduceIte, sub_self]
            · have hxt : t ∉ Set.Ioc (((k * M : ℕ) : ℝ)⁻¹) 1 := fun h ↦
                ht01 ⟨lt_of_le_of_lt (inv_nonneg.mpr (Nat.cast_nonneg _)) h.1, h.2⟩
              simp only [hxt, ↓reduceIte, noorStepFn_eq_zero_of_notMem ht01, sub_self]
          rw [hdiff0, smul_zero, norm_zero]
          exact Set.indicator_apply_nonneg fun _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (Real.rpow_nonneg ht.le _)
      have hint_rpow : IntegrableOn
          (Set.indicator (Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹))
            (fun t : ℝ ↦ (k : ℝ) * t ^ (z.re - 1))) (Set.Ioi 0) volume := by
        rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet,
            Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
        have hrpow : IntervalIntegrable (fun t : ℝ ↦ (k : ℝ) * t ^ (z.re - 1)) volume
            0 (((k * M : ℕ) : ℝ)⁻¹) :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < z.re - 1)).const_mul (k : ℝ)
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (inv_nonneg.mpr hkM_pos.le)] at hrpow
      have hle_int : ‖∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) •
          (noorStepFn k t - truncFn k M t)‖ ≤
          ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹))
            (fun t : ℝ ↦ (k : ℝ) * t ^ (z.re - 1)) t := by
        refine norm_integral_le_of_norm_le hint_rpow.integrable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hbd t ht
      have hcalc : ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc 0 (((k * M : ℕ) : ℝ)⁻¹))
          (fun t : ℝ ↦ (k : ℝ) * t ^ (z.re - 1)) t =
          (k : ℝ) / z.re * (((k * M : ℕ) : ℝ) ^ (-z.re)) := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
        rw [← intervalIntegral.integral_of_le (inv_nonneg.mpr hkM_pos.le),
            intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : -1 < z.re - 1))]
        rw [Real.zero_rpow (by linarith : z.re - 1 + 1 ≠ 0), sub_zero]
        have heq1 : z.re - 1 + 1 = z.re := by ring
        rw [heq1, Real.inv_rpow hkM_pos.le, ← Real.rpow_neg hkM_pos.le]
        ring
      have hlt_eps : (k : ℝ) / z.re * (((k * M : ℕ) : ℝ) ^ (-z.re)) < ε := by
        have hmem := hM₀ M (le_trans (le_max_left M₀ 1) hM)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hmem
        exact hmem
      exact lt_of_le_of_lt (hle_int.trans_eq hcalc) hlt_eps
    have hrhs_lim : Tendsto (fun M : ℕ ↦ mellin (truncFn k M) z) atTop
        (𝓝 (((1 - (k : ℂ) ^ (1 - z)) / z) * riemannZeta z)) := by
      have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz0
      have htsum_real : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ z.re) :=
        Real.summable_one_div_nat_rpow.mpr hz
      have htsum : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ z) := by
        refine Summable.of_norm_bounded htsum_real fun n ↦ ?_
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [Complex.zero_cpow hz_ne, Real.zero_rpow hz0.ne']
        · simp [Complex.norm_natCast_cpow_of_pos hn]
      have hzeta : riemannZeta z = ∑' n : ℕ, (n : ℂ) ^ (-z) := by
        rw [zeta_eq_tsum_one_div_nat_cpow hz]
        refine tsum_congr fun n ↦ ?_
        rw [one_div, Complex.cpow_neg]
      have htend_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-z))
          atTop (𝓝 (riemannZeta z)) := by
        rw [hzeta]
        have heq_sum : ∀ N : ℕ, 1 ≤ N →
            ∑ n ∈ Finset.range N, (n : ℂ) ^ (-z) =
              (0 : ℂ) ^ (-z) + ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-z) := fun N hN ↦ by
          have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
            ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero]
        have h0_cpow : (0 : ℂ) ^ (-z) = 0 := Complex.zero_cpow (neg_ne_zero.mpr hz_ne)
        have ht2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (n : ℂ) ^ (-z))
            atTop (𝓝 (∑' n : ℕ, (n : ℂ) ^ (-z))) := by
          simpa [one_div, Complex.cpow_neg] using htsum.hasSum.tendsto_sum_nat
        refine ht2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [heq_sum N hN, h0_cpow, zero_add]
      have htend_tail : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℂ) * (N : ℂ) ^ (-z))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbd : ∀ N : ℕ, 1 ≤ N →
            ‖((N - 1 : ℕ) : ℂ) * (N : ℂ) ^ (-z)‖ ≤ (N : ℝ) ^ (1 - z.re) := fun N hN ↦ by
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hN,
              Complex.neg_re]
          have h1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
          calc
            ((N - 1 : ℕ) : ℝ) * (N : ℝ) ^ (-z.re) ≤ (N : ℝ) * (N : ℝ) ^ (-z.re) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
            _ = (N : ℝ) ^ (1 - z.re) := by
              rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one]
        have hzero : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - z.re)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(z.re - 1))) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith : 0 < z.re - 1)).comp tendsto_natCast_atTop_atTop
          refine h1.congr fun N ↦ ?_
          rw [show -(z.re - 1) = 1 - z.re by ring]
        refine squeeze_zero' (Eventually.of_forall fun N ↦ norm_nonneg _) ?_ hzero
        filter_upwards [eventually_ge_atTop 1] with N hN
        exact hbd N hN
      have htend_km_sum : Tendsto (fun M : ℕ ↦ ∑ r ∈ Finset.Ico 1 (k * M), (r : ℂ) ^ (-z))
          atTop (𝓝 (riemannZeta z)) :=
        htend_sum.comp hkm_atTop
      have htend_km_tail : Tendsto (fun M : ℕ ↦ ((k * M - 1 : ℕ) : ℂ) * ((k * M : ℕ) : ℂ) ^ (-z))
          atTop (𝓝 0) :=
        htend_tail.comp hkm_atTop
      have htend_formula : Tendsto (fun M : ℕ ↦
          (((∑ r ∈ Finset.Ico 1 (k * M), (r : ℂ) ^ (-z)) -
              ((k * M - 1 : ℕ) : ℂ) * ((k * M : ℕ) : ℂ) ^ (-z)) -
            (k : ℂ) ^ (1 - z) * ((∑ q ∈ Finset.Ico 1 M, (q : ℂ) ^ (-z)) -
              ((M - 1 : ℕ) : ℂ) * (M : ℂ) ^ (-z))) / z)
          atTop (𝓝 (((riemannZeta z - 0) - (k : ℂ) ^ (1 - z) * (riemannZeta z - 0)) / z)) :=
        (((htend_km_sum.sub htend_km_tail).sub
          (tendsto_const_nhds.mul (htend_sum.sub htend_tail))).div_const z)
      have heq_target : ((riemannZeta z - 0) - (k : ℂ) ^ (1 - z) * (riemannZeta z - 0)) / z =
          ((1 - (k : ℂ) ^ (1 - z)) / z) * riemannZeta z := by ring
      rw [heq_target] at htend_formula
      refine htend_formula.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      rw [(hasMellin_truncFn hk hM hz0).2]
      have hfactor : ∑ r ∈ Finset.Ico 1 (k * M),
          (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) *
            (((r : ℂ) ^ (-z) - ((r + 1 : ℕ) : ℂ) ^ (-z)) / z) =
          ((∑ r ∈ Finset.Ico 1 (k * M),
              (r : ℂ) * ((r : ℂ) ^ (-z) - ((r + 1 : ℕ) : ℂ) ^ (-z))) -
            (∑ r ∈ Finset.Ico 1 (k * M),
              ((k : ℂ) * ((r / k : ℕ) : ℂ)) *
                ((r : ℂ) ^ (-z) - ((r + 1 : ℕ) : ℂ) ^ (-z)))) / z := by
        calc
          ∑ r ∈ Finset.Ico 1 (k * M),
              (((r : ℝ) - (k : ℝ) * ((r / k : ℕ) : ℝ) : ℝ) : ℂ) *
                (((r : ℂ) ^ (-z) - ((r + 1 : ℕ) : ℂ) ^ (-z)) / z) =
              ∑ r ∈ Finset.Ico 1 (k * M),
                ((r : ℂ) * ((r : ℂ) ^ (-z) - ((r + 1 : ℕ) : ℂ) ^ (-z)) -
                  ((k : ℂ) * ((r / k : ℕ) : ℂ)) *
                    ((r : ℂ) ^ (-z) - ((r + 1 : ℕ) : ℂ) ^ (-z))) / z := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            push_cast; ring
          _ = ((∑ r ∈ Finset.Ico 1 (k * M),
                (r : ℂ) * ((r : ℂ) ^ (-z) - ((r + 1 : ℕ) : ℂ) ^ (-z))) -
              (∑ r ∈ Finset.Ico 1 (k * M),
                ((k : ℂ) * ((r / k : ℕ) : ℂ)) *
                  ((r : ℂ) ^ (-z) - ((r + 1 : ℕ) : ℂ) ^ (-z)))) / z := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib]
      rw [hfactor, telescope_nat_cpow (k * M) (Nat.mul_pos hk hM) z, sum_div_cpow hk hM z]
    exact tendsto_nhds_unique ht_lim hrhs_lim
  let R : ℝ := max 3 (s.re + 1)
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < R ∧ z ≠ 1}
  have hR3 : 3 ≤ R := le_max_left 3 (s.re + 1)
  have hsU : s ∈ U := ⟨hs, lt_of_lt_of_le (lt_add_one s.re) (le_max_right _ _), hs1⟩
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by simp only [Complex.re_ofNat]; linarith, by norm_num⟩
  have han_mellin : AnalyticOnNhd ℂ (mellin (noorStepFn k)) U := by
    have hstrip := analyticOnNhd_mellin_verticalStrip (a := R) (b := 0) (f := noorStepFn k)
      (integrableOn_noorStepFn k).locallyIntegrableOn
      (by
        refine Asymptotics.isBigO_iff.mpr ⟨0, ?_⟩
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
        have hnt : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.2 ht
        simp [noorStepFn_eq_zero_of_notMem hnt])
      (by
        refine Asymptotics.isBigO_iff.mpr ⟨k, ?_⟩
        filter_upwards with t
        simpa using norm_noorStepFn_le k t)
    exact hstrip.mono fun z hz ↦ ⟨hz.1, hz.2.1⟩
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter isOpen_ne)
  have han_rhs :
      AnalyticOnNhd ℂ (fun z : ℂ ↦ ((1 - (k : ℂ) ^ (1 - z)) / z) * riemannZeta z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUopen
    have hz_ne0 : z ≠ 0 := fun h ↦ by have hre := hz.1; simp [h] at hre
    have hk_re : (0 : ℝ) < (k : ℂ).re := by
      simp only [Complex.natCast_re]
      exact Nat.cast_pos.mpr hk
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (k : ℂ) ^ (1 - w)) z :=
      (differentiableAt_const _).sub ((differentiableAt_const _).cpow
        ((differentiableAt_const _).sub differentiableAt_id) (Or.inl hk_re))
    exact ((h1.div differentiableAt_id hz_ne0).mul
      (differentiableAt_riemannZeta hz.2.2)).differentiableWithinAt
  have hpre : IsPreconnected U := by
    have hseg_re : ∀ a b : ℂ, ∀ t : ℝ,
        ((1 - (t : ℂ)) * a + (t : ℂ) * b).re = (1 - t) * a.re + t * b.re := fun a b t ↦ by simp
    have hseg_im : ∀ a b : ℂ, ∀ t : ℝ,
        ((1 - (t : ℂ)) * a + (t : ℂ) * b).im = (1 - t) * a.im + t * b.im := fun a b t ↦ by simp
    have hre_bounds : ∀ a b : ℂ, 0 < a.re → a.re < R → 0 < b.re → b.re < R →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          0 < ((1 - (t : ℂ)) * a + (t : ℂ) * b).re ∧
            ((1 - (t : ℂ)) * a + (t : ℂ) * b).re < R := by
      intro a b ha0 haR hb0 hbR t ht
      rw [hseg_re]
      by_cases ht0 : t = 0
      · subst ht0; simpa using ⟨ha0, haR⟩
      · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        by_cases ht1 : t = 1
        · subst ht1; simpa using ⟨hb0, hbR⟩
        · have htl : t < 1 := lt_of_le_of_ne ht.2 ht1
          exact ⟨by nlinarith, by nlinarith⟩
    have seg_joined : ∀ a b : ℂ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
        JoinedIn U a b := fun a b hab ↦ by
      refine ⟨⟨⟨fun t ↦ (1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b, by continuity⟩,
        by simp, by simp⟩, fun t ↦ hab t t.property⟩
    refine IsPathConnected.isConnected ?_ |>.isPreconnected
    refine ⟨2, h2U, fun z hz ↦ ?_⟩
    by_cases hzim : z.im = 0
    · by_cases hre1 : 1 < z.re
      · refine seg_joined 2 z fun t ht ↦ ?_
        obtain ⟨h1, h2⟩ := hre_bounds 2 z h2U.1 h2U.2.1 hz.1 hz.2.1 t ht
        refine ⟨h1, h2, fun heq ↦ ?_⟩
        have hre_eq := congrArg Complex.re heq
        rw [hseg_re, Complex.re_ofNat, Complex.one_re] at hre_eq
        by_cases ht1 : t = 1
        · subst ht1; linarith
        · have htl : t < 1 := lt_of_le_of_ne ht.2 ht1
          nlinarith [ht.1, hre1]
      · have j1 : JoinedIn U 2 (2 + Complex.I) := seg_joined 2 (2 + Complex.I) fun t ht ↦ by
          obtain ⟨h1, h2⟩ := hre_bounds 2 (2 + Complex.I) h2U.1 h2U.2.1 (by simp)
            (by simp; linarith) t ht
          refine ⟨h1, h2, fun heq ↦ ?_⟩
          have := congrArg Complex.re heq
          rw [hseg_re] at this; simp at this; nlinarith [ht.1, ht.2]
        have j2 : JoinedIn U (2 + Complex.I) (z + Complex.I) :=
          seg_joined (2 + Complex.I) (z + Complex.I) fun t ht ↦ by
            obtain ⟨h1, h2⟩ := hre_bounds (2 + Complex.I) (z + Complex.I) (by simp)
              (by simp; linarith) (by simpa using hz.1) (by simpa using hz.2.1) t ht
            refine ⟨h1, h2, fun heq ↦ ?_⟩
            have := congrArg Complex.im heq
            rw [hseg_im] at this; simp [hzim] at this
        have j3 : JoinedIn U (z + Complex.I) z := seg_joined (z + Complex.I) z fun t ht ↦ by
          obtain ⟨h1, h2⟩ := hre_bounds (z + Complex.I) z (by simpa using hz.1)
            (by simpa using hz.2.1) hz.1 hz.2.1 t ht
          refine ⟨h1, h2, fun heq ↦ ?_⟩
          have := congrArg Complex.re heq
          rw [hseg_re] at this; simp at this
          have hre_lt : z.re < 1 := lt_of_le_of_ne (not_lt.mp hre1)
            (fun h ↦ hz.2.2 (Complex.ext h hzim))
          linarith
        exact (j1.trans j2).trans j3
    · have j1 : JoinedIn U 2 (2 + (z.im : ℂ) * Complex.I) :=
        seg_joined 2 (2 + (z.im : ℂ) * Complex.I) fun t ht ↦ by
          obtain ⟨h1, h2⟩ := hre_bounds 2 (2 + (z.im : ℂ) * Complex.I) h2U.1 h2U.2.1 (by simp)
            (by simp; linarith) t ht
          refine ⟨h1, h2, fun heq ↦ ?_⟩
          have := congrArg Complex.re heq
          rw [hseg_re] at this; simp at this; nlinarith [ht.1, ht.2]
      have j2 : JoinedIn U (2 + (z.im : ℂ) * Complex.I) z :=
        seg_joined (2 + (z.im : ℂ) * Complex.I) z fun t ht ↦ by
          obtain ⟨h1, h2⟩ := hre_bounds (2 + (z.im : ℂ) * Complex.I) z (by simp)
            (by simp; linarith) hz.1 hz.2.1 t ht
          refine ⟨h1, h2, fun heq ↦ ?_⟩
          have := congrArg Complex.im heq
          rw [hseg_im] at this; simp at this
          exact hzim (by linarith)
      exact j1.trans j2
  have hev : mellin (noorStepFn k) =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ ((1 - (k : ℂ) ^ (1 - z)) / z) * riemannZeta z := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hmellin_gt_one z hz
  exact han_mellin.eqOn_of_preconnected_of_eventuallyEq han_rhs hpre h2U hev hsU

end

end PaperLib.NymanBeurling
