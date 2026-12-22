/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Higher-Order Van der Corput Oscillatory Integral and Sublevel-Set Bounds

This module proves the higher-order Pólya--Van der Corput sublevel-set inequality and Stein's
$C^k$ Van der Corput oscillatory integral lemma ($k \ge 1$, both pure-phase and with $C^1$ complex
amplitudes) on compact intervals (Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality,
and Oscillatory Integrals*, Chapter VIII, §1, Proposition 2 and Corollary).

## Main declarations

- `MeasureTheory.higherVanDerCorputConst`, `MeasureTheory.sublevelConst`: explicit constants
  $C_k = 2 \cdot 2^k - 2$ and $S_k = 2 \cdot 2^k$ for higher-order oscillatory and sublevel bounds,
  together with their positivity, recurrence, and comparison API.
- `MeasureTheory.volume_Icc_inter_preimage_Icc_le_of_contDiffAt_iteratedDeriv_ge`,
  `MeasureTheory.volume_Icc_inter_preimage_Icc_le_of_iteratedDeriv_ge`,
  `MeasureTheory.volume_inter_preimage_Icc_le_of_subset_Icc_iteratedDeriv_ge`,
  `MeasureTheory.ennreal_volume_Icc_inter_preimage_Icc_le_of_iteratedDeriv_ge`: Pólya--Van der
  Corput $k$-th derivative sublevel-set measure bounds.
- `MeasureTheory.norm_integral_exp_I_le_of_contDiffAt_iteratedDeriv_ge`,
  `MeasureTheory.norm_integral_exp_I_le_of_iteratedDeriv_ge`,
  `MeasureTheory.norm_integral_exp_I_le_of_two_le_iteratedDeriv_ge`: pure-phase $C^k$ Van der
  Corput oscillatory integral bounds.
- `MeasureTheory.norm_integral_mul_exp_I_le_of_contDiffAt_iteratedDeriv_ge`,
  `MeasureTheory.norm_integral_mul_exp_I_le_of_iteratedDeriv_ge`,
  `MeasureTheory.norm_integral_mul_exp_I_le_of_two_le_iteratedDeriv_ge`: $C^1$-amplitude $C^k$ Van
  der Corput oscillatory integral bounds.
- `MeasureTheory.norm_integral_exp_I_mul_sq_le`, `MeasureTheory.norm_integral_exp_I_mul_cube_le`,
  `MeasureTheory.norm_integral_exp_I_zero_phase_eq_one`: quadratic, cubic, and constant-phase
  sharpness witnesses.

## References

* Gaétan Leclerc, Mostafa Sabri, Tuomas Sahlsten, *Arbitrarily Fast Quantum Dispersion in
  Long-Range Crystals*, arXiv:2608.27326 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

/-! ### Explicit Van der Corput and sublevel constants -/

/-- Explicit higher-order Van der Corput constant $C_k = 2 \cdot 2^k - 2$ ($C_0 = 0$, $C_1 = 2$,
$C_2 = 6$, and $C_{k+1} = 2 C_k + 2$ for all $k \in \mathbb{N}$). -/
noncomputable def higherVanDerCorputConst (k : ℕ) : ℝ :=
  2 * (2 : ℝ) ^ k - 2

/-- Definitional unfolding of `MeasureTheory.higherVanDerCorputConst`. -/
theorem higherVanDerCorputConst_def (k : ℕ) : higherVanDerCorputConst k = 2 * (2 : ℝ) ^ k - 2 := by
  rfl

@[simp]
theorem higherVanDerCorputConst_zero : higherVanDerCorputConst 0 = 0 := by
  norm_num [higherVanDerCorputConst_def]

@[simp]
theorem higherVanDerCorputConst_one : higherVanDerCorputConst 1 = 2 := by
  norm_num [higherVanDerCorputConst_def]

@[simp]
theorem higherVanDerCorputConst_two : higherVanDerCorputConst 2 = 6 := by
  norm_num [higherVanDerCorputConst_def]

/-- Inductive splitting recurrence $C_{k+1} = 2 C_k + 2$ for
`MeasureTheory.higherVanDerCorputConst`. -/
theorem higherVanDerCorputConst_succ (k : ℕ) :
    higherVanDerCorputConst (k + 1) = 2 * higherVanDerCorputConst k + 2 := by
  simp only [higherVanDerCorputConst_def, pow_succ]; ring

/-- `MeasureTheory.higherVanDerCorputConst` is nonnegative for every $k \in \mathbb{N}$. -/
theorem higherVanDerCorputConst_nonneg (k : ℕ) : 0 ≤ higherVanDerCorputConst k := by
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith [higherVanDerCorputConst_def k]

/-- `MeasureTheory.higherVanDerCorputConst` is strictly positive for every $k \ge 1$. -/
theorem higherVanDerCorputConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < higherVanDerCorputConst k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  simp only [higherVanDerCorputConst_def, pow_add, pow_one]; linarith

@[simp]
theorem higherVanDerCorputConst_pos_iff {k : ℕ} : 0 < higherVanDerCorputConst k ↔ 1 ≤ k := by
  refine ⟨fun h ↦ ?_, higherVanDerCorputConst_pos⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at h
  · exact hk

/-- Explicit sublevel-set constant $S_k = 2 \cdot 2^k$, strictly positive for all
$k \in \mathbb{N}$. -/
noncomputable def sublevelConst (k : ℕ) : ℝ :=
  2 * (2 : ℝ) ^ k

/-- Definitional unfolding of `MeasureTheory.sublevelConst`. -/
theorem sublevelConst_def (k : ℕ) : sublevelConst k = 2 * (2 : ℝ) ^ k := by
  rfl

@[simp]
theorem sublevelConst_zero : sublevelConst 0 = 2 := by
  norm_num [sublevelConst_def]

@[simp]
theorem sublevelConst_one : sublevelConst 1 = 4 := by
  norm_num [sublevelConst_def]

/-- Doubling recurrence $S_{k+1} = 2 S_k$ for `MeasureTheory.sublevelConst`. -/
theorem sublevelConst_succ (k : ℕ) : sublevelConst (k + 1) = 2 * sublevelConst k := by
  simp only [sublevelConst_def, pow_succ]; ring

@[simp]
theorem sublevelConst_pos (k : ℕ) : 0 < sublevelConst k := by
  rw [sublevelConst_def]; positivity

/-- `MeasureTheory.sublevelConst` is nonnegative for every $k \in \mathbb{N}$. -/
theorem sublevelConst_nonneg (k : ℕ) : 0 ≤ sublevelConst k :=
  (sublevelConst_pos k).le

/-- Pointwise strict comparison $C_k < S_k$ between `MeasureTheory.higherVanDerCorputConst` and
`MeasureTheory.sublevelConst`. -/
theorem higherVanDerCorputConst_lt_sublevelConst (k : ℕ)
    : higherVanDerCorputConst k < sublevelConst k := by
  simp only [higherVanDerCorputConst_def, sublevelConst_def]; linarith

/-! ### Private calculus, monotonicity, and subinterval-splitting helpers -/

private lemma volume_ne_top_of_subset_Icc {s : Set ℝ} {a b : ℝ} (hs : s ⊆ Set.Icc a b) :
    volume s ≠ ⊤ :=
  ((measure_mono hs).trans_lt measure_Icc_lt_top).ne

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {n k : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ n g x) (hk : k < n) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
  have hg' : ContDiffWithinAt ℝ n g Set.univ x := contDiffWithinAt_univ.mpr hg
  simpa only [iteratedDerivWithin_univ] using
    hg'.hasDerivAt_iteratedDerivWithin (Nat.cast_lt.mpr hk) Filter.univ_mem

private lemma continuousAt_iteratedDeriv_of_contDiffAt {n k : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ n g x) (hk : k ≤ n) :
    ContinuousAt (iteratedDeriv k g) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
    (hg.continuousAt_iteratedFDeriv (Nat.cast_le.mpr hk))

private lemma mvt_sub_ge_mul_sub {f f' : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hge : ∀ x ∈ Set.Icc a b, c ≤ f' x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    c * (y - x) ≤ f y - f x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc x y) :=
      fun z hz ↦ (hf z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x y, HasDerivAt f (f' z) z :=
      fun z hz ↦ hf z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hpos : 0 < y - x := sub_pos.mpr hlt
    have h1 : f' ξ * (y - x) = f y - f x := by rw [hξ_eq]; exact div_mul_cancel₀ _ hpos.ne'
    nlinarith [hge ξ ⟨hx.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hy.2⟩]

private lemma const_sign_of_continuousOn_abs_ge {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hf : ContinuousOn f (Set.Icc a b)) (hge : ∀ x ∈ Set.Icc a b, c ≤ |f x|) :
    (∀ x ∈ Set.Icc a b, c ≤ f x) ∨ (∀ x ∈ Set.Icc a b, f x ≤ -c) := by
  have hne : ∀ x ∈ Set.Icc a b, f x ≠ 0 := fun x hx h0 ↦ by
    have := hge x hx; rw [h0, abs_zero] at this; linarith
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with ha | ha
  · right; intro x hx
    rcases lt_or_gt_of_ne (hne x hx) with hx' | hx'
    · have h1 := hge x hx; rw [abs_of_neg hx'] at h1; linarith
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
        (⟨ha.le, hx'.le⟩ : (0 : ℝ) ∈ Set.Icc (f a) (f x))
      exact (hne z ⟨hz.1, hz.2.trans hx.2⟩ hz0).elim
  · left; intro x hx
    rcases lt_or_gt_of_ne (hne x hx) with hx' | hx'
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hx.1
        (hf.mono (Set.Icc_subset_Icc_right hx.2))
        (⟨hx'.le, ha.le⟩ : (0 : ℝ) ∈ Set.Icc (f x) (f a))
      exact (hne z ⟨hz.1, hz.2.trans hx.2⟩ hz0).elim
    · have h1 := hge x hx; rwa [abs_of_pos hx'] at h1

private lemma split_Icc_of_deriv_ge {F F' : ℝ → ℝ} {a b c δ : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hδ : 0 < δ)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x) (hge : ∀ x ∈ Set.Icc a b, c ≤ F' x) :
    ∃ c₁ c₂ : ℝ, a ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b ∧ MonotoneOn F (Set.Icc a b) ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, δ ≤ |F x|) ∧ c₂ - c₁ ≤ 2 * δ / c ∧
      (c₂ < b → ∀ x ∈ Set.Icc c₂ b, δ ≤ |F x|) := by
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn F (Set.Icc a b) := fun x hx y hy hxy ↦ by
    have hmvt := mvt_sub_ge_mul_sub hF hge hx hy hxy
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hxy)]
  have hex₁ : ∃ c₁ : ℝ, a ≤ c₁ ∧ c₁ ≤ b ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, F x ≤ -δ) ∧ (c₁ < b → -δ ≤ F c₁) := by
    by_cases h1 : F b ≤ -δ
    · exact ⟨b, hab, le_rfl, fun _ x hx ↦ (hmono hx ⟨hab, le_rfl⟩ hx.2).trans h1,
        fun hlt ↦ (lt_irrefl b hlt).elim⟩
    · by_cases h2 : -δ ≤ F a
      · exact ⟨a, le_rfl, hab, fun hlt ↦ (lt_irrefl a hlt).elim, fun _ ↦ h2⟩
      · obtain ⟨c₁, hc₁, hc₁_eq⟩ := intermediate_value_Icc hab hF_cont
          (⟨by linarith, by linarith⟩ : -δ ∈ Set.Icc (F a) (F b))
        exact ⟨c₁, hc₁.1, hc₁.2,
          fun _ x hx ↦ (hmono ⟨hx.1, hx.2.trans hc₁.2⟩ hc₁ hx.2).trans hc₁_eq.le,
          fun _ ↦ hc₁_eq.symm.le⟩
  obtain ⟨c₁, hac₁, hc₁b, hc₁_left, hc₁_right⟩ := hex₁
  have hex₂ : ∃ c₂ : ℝ, c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (c₁ < c₂ → F c₂ ≤ δ) ∧ (c₂ < b → ∀ x ∈ Set.Icc c₂ b, δ ≤ F x) := by
    by_cases h1 : F b ≤ δ
    · exact ⟨b, hc₁b, le_rfl, fun _ ↦ h1, fun hlt ↦ (lt_irrefl b hlt).elim⟩
    · by_cases h2 : δ ≤ F c₁
      · exact ⟨c₁, le_rfl, hc₁b, fun hlt ↦ (lt_irrefl c₁ hlt).elim,
          fun _ x hx ↦ h2.trans (hmono ⟨hac₁, hc₁b⟩ ⟨hac₁.trans hx.1, hx.2⟩ hx.1)⟩
      · obtain ⟨c₂, hc₂, hc₂_eq⟩ := intermediate_value_Icc hc₁b
          (hF_cont.mono (Set.Icc_subset_Icc_left hac₁))
          (⟨by linarith, by linarith⟩ : δ ∈ Set.Icc (F c₁) (F b))
        exact ⟨c₂, hc₂.1, hc₂.2, fun _ ↦ hc₂_eq.le, fun _ x hx ↦ hc₂_eq.symm.le.trans
          (hmono ⟨hac₁.trans hc₂.1, hc₂.2⟩ ⟨hac₁.trans (hc₂.1.trans hx.1), hx.2⟩ hx.1)⟩
  obtain ⟨c₂, hc₁c₂, hc₂b, hc₂_mid, hc₂_right⟩ := hex₂
  refine ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, hmono,
    fun hlt x hx ↦ le_abs'.mpr (Or.inl (hc₁_left hlt x hx)), ?_,
    fun hlt x hx ↦ le_abs'.mpr (Or.inr (hc₂_right hlt x hx))⟩
  rcases hc₁c₂.eq_or_lt with rfl | hlt
  · rw [sub_self]; positivity
  · have hmvt := mvt_sub_ge_mul_sub hF hge ⟨hac₁, hc₁b⟩ ⟨hac₁.trans hc₁c₂, hc₂b⟩ hc₁c₂
    have hFc₁ : -δ ≤ F c₁ := hc₁_right (hlt.trans_le hc₂b)
    have hFc₂ : F c₂ ≤ δ := hc₂_mid hlt
    exact (le_div_iff₀' hc).mpr (hmvt.trans (by linarith))

private lemma split_Icc_of_abs_deriv_ge {F F' : ℝ → ℝ} {a b c δ : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hδ : 0 < δ)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x) (hF'_cont : ContinuousOn F' (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |F' x|) :
    ∃ c₁ c₂ : ℝ, a ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b ∧
      (MonotoneOn F (Set.Icc a b) ∨ AntitoneOn F (Set.Icc a b)) ∧
      (a < c₁ → ∀ x ∈ Set.Icc a c₁, δ ≤ |F x|) ∧ c₂ - c₁ ≤ 2 * δ / c ∧
      (c₂ < b → ∀ x ∈ Set.Icc c₂ b, δ ≤ |F x|) := by
  rcases const_sign_of_continuousOn_abs_ge hab hc hF'_cont hge with hpos | hneg
  · obtain ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, hmono, hleft, hmid, hright⟩ :=
      split_Icc_of_deriv_ge hab hc hδ hF hpos
    exact ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, Or.inl hmono, hleft, hmid, hright⟩
  · obtain ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, hmono, hleft, hmid, hright⟩ :=
      split_Icc_of_deriv_ge (F := fun x ↦ -F x) (F' := fun x ↦ -F' x) hab hc hδ
        (fun x hx ↦ (hF x hx).neg) (fun x hx ↦ by linarith [hneg x hx])
    refine ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b,
      Or.inr (fun x hx y hy hxy ↦ neg_le_neg_iff.mp (hmono hx hy hxy)),
      fun hlt x hx ↦ by simpa only [abs_neg] using hleft hlt x hx, hmid,
      fun hlt x hx ↦ by simpa only [abs_neg] using hright hlt x hx⟩

/-! ### Pólya--Van der Corput $k$-th derivative sublevel-set bounds -/

private lemma volume_sublevel_first_deriv {g : ℝ → ℝ} {a b c u v : ℝ}
    (hc : 0 < c) (huv : u ≤ v)
    (hg : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 g x)
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv 1 g x|) :
    volume.real (Set.Icc a b ∩ g ⁻¹' Set.Icc u v) ≤ (v - u) / c := by
  let S : Set ℝ := Set.Icc a b ∩ g ⁻¹' Set.Icc u v
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · change volume.real S ≤ (v - u) / c
    rw [hS_empty, measureReal_empty]; exact div_nonneg (sub_nonneg.mpr huv) hc.le
  have hg_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt g (deriv g x) x := fun x hx ↦ by
    have h := hasDerivAt_iteratedDeriv_of_contDiffAt (hg x hx) Nat.zero_lt_one
    rwa [iteratedDeriv_zero, iteratedDeriv_one] at h
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
  have hS_closed : IsClosed S := by
    have h1 := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Icc (a := u) (b := v))
    simpa only [S, Set.inter_comm] using h1
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
  have hxmin_mem : sInf S ∈ S := hS_compact.sInf_mem hS_ne
  have hxmax_mem : sSup S ∈ S := hS_compact.sSup_mem hS_ne
  have hle_minmax : sInf S ≤ sSup S := csInf_le hS_compact.bddBelow hxmax_mem
  have hS_sub : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx ↦
    ⟨csInf_le hS_compact.bddBelow hx, le_csSup hS_compact.bddAbove hx⟩
  have hvol_le : volume.real S ≤ sSup S - sInf S :=
    (measureReal_mono hS_sub measure_Icc_lt_top.ne).trans_eq (Real.volume_real_Icc_of_le hle_minmax)
  refine hvol_le.trans ?_
  rcases hle_minmax.eq_or_lt with heq | hlt
  · rw [heq, sub_self]; exact div_nonneg (sub_nonneg.mpr huv) hc.le
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      (hg_cont.mono (Set.Icc_subset_Icc hxmin_mem.1.1 hxmax_mem.1.2))
      (fun z hz ↦ hg_deriv z ⟨hxmin_mem.1.1.trans hz.1.le, hz.2.le.trans hxmax_mem.1.2⟩)
    have hpos : 0 < sSup S - sInf S := sub_pos.mpr hlt
    have hslope : |deriv g ξ| * (sSup S - sInf S) = |g (sSup S) - g (sInf S)| := by
      rw [← abs_of_pos hpos, ← abs_mul, hξ_eq, div_mul_cancel₀ _ hpos.ne']
    have hderiv_ge : c ≤ |deriv g ξ| := by
      simpa only [iteratedDeriv_one] using
        hge ξ ⟨hxmin_mem.1.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hxmax_mem.1.2⟩
    have hg_diff : |g (sSup S) - g (sInf S)| ≤ v - u :=
      abs_sub_le_iff.mpr ⟨by linarith [hxmin_mem.2.1, hxmax_mem.2.2],
        by linarith [hxmin_mem.2.2, hxmax_mem.2.1]⟩
    exact (le_div_iff₀' hc).mpr (by nlinarith)

private lemma volume_sublevel_le_higherVanDerCorputConst :
    ∀ (m : ℕ) {a b c u v : ℝ} {g : ℝ → ℝ}, a ≤ b → 0 < c → u ≤ v →
      (∀ x ∈ Set.Icc a b, ContDiffAt ℝ (1 + m : ℕ) g x) →
      (∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv (1 + m) g x|) →
      volume.real (Set.Icc a b ∩ g ⁻¹' Set.Icc u v) ≤
        higherVanDerCorputConst (1 + m) * ((v - u) / c) ^ (1 / ((1 + m : ℕ) : ℝ))
  | 0, a, b, c, u, v, g, _, hc, huv, hg, hge => by
    simp only [Nat.add_zero, Nat.cast_one, div_one, Real.rpow_one, higherVanDerCorputConst_one]
    have h1 := volume_sublevel_first_deriv hc huv hg hge
    have hnn : 0 ≤ (v - u) / c := div_nonneg (sub_nonneg.mpr huv) hc.le
    linarith
  | m + 1, a, b, c, u, v, g, hab, hc, huv, hg, hge => by
    let k' : ℕ := 1 + m
    have hk'_pos : 0 < (k' : ℝ) := by positivity
    have hk'1_pos : 0 < ((k' + 1 : ℕ) : ℝ) := by positivity
    have hk_eq : 1 + (m + 1) = k' + 1 := by omega
    rw [hk_eq] at hg hge ⊢
    let F : ℝ → ℝ := iteratedDeriv k' g
    let F' : ℝ → ℝ := iteratedDeriv (k' + 1) g
    have hF_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x :=
      fun x hx ↦ hasDerivAt_iteratedDeriv_of_contDiffAt (hg x hx) (Nat.lt_succ_self k')
    have hF'_cont : ContinuousOn F' (Set.Icc a b) := fun x hx ↦
      (continuousAt_iteratedDeriv_of_contDiffAt (hg x hx) le_rfl).continuousWithinAt
    have hbound_for_delta : ∀ δ : ℝ, 0 < δ →
        volume.real (Set.Icc a b ∩ g ⁻¹' Set.Icc u v) ≤
          2 * higherVanDerCorputConst k' * ((v - u) / δ) ^ (1 / (k' : ℝ)) + 2 * δ / c := by
      intro δ hδ
      obtain ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, _, hleft, hmid, hright⟩ :=
        split_Icc_of_abs_deriv_ge hab hc hδ hF_deriv hF'_cont hge
      have hpiece : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ b →
          (p < q → ∀ x ∈ Set.Icc p q, δ ≤ |F x|) →
          volume.real (Set.Icc p q ∩ g ⁻¹' Set.Icc u v) ≤
            higherVanDerCorputConst k' * ((v - u) / δ) ^ (1 / (k' : ℝ)) := by
        intro p q hap hpq hqb hpq_ge
        rcases hpq.eq_or_lt with rfl | hlt
        · have hsub : Set.Icc p p ∩ g ⁻¹' Set.Icc u v ⊆ {p} := by
            rw [Set.Icc_self]; exact Set.inter_subset_left
          have h0 : volume.real (Set.Icc p p ∩ g ⁻¹' Set.Icc u v) ≤ volume.real ({p} : Set ℝ) :=
            measureReal_mono hsub (by simp)
          simp only [Measure.real, Real.volume_singleton, ENNReal.toReal_zero] at h0
          exact h0.trans (mul_nonneg (higherVanDerCorputConst_nonneg k')
            (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr huv) hδ.le) _))
        · have hsub_ab : Set.Icc p q ⊆ Set.Icc a b := Set.Icc_subset_Icc hap hqb
          exact volume_sublevel_le_higherVanDerCorputConst m hpq hδ huv
            (fun x hx ↦ (hg x (hsub_ab hx)).of_le (Nat.cast_le.mpr (Nat.le_succ k')))
            (hpq_ge hlt)
      have h1 := hpiece le_rfl hac₁ (hc₁c₂.trans hc₂b) hleft
      have h3 := hpiece (hac₁.trans hc₁c₂) hc₂b le_rfl hright
      have h2 : volume.real (Set.Icc c₁ c₂ ∩ g ⁻¹' Set.Icc u v) ≤ 2 * δ / c :=
        ((measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne).trans_eq
          (Real.volume_real_Icc_of_le hc₁c₂)).trans hmid
      let E₁ := Set.Icc a c₁ ∩ g ⁻¹' Set.Icc u v
      let E₂ := Set.Icc c₁ c₂ ∩ g ⁻¹' Set.Icc u v
      let E₃ := Set.Icc c₂ b ∩ g ⁻¹' Set.Icc u v
      have hcov : Set.Icc a b ∩ g ⁻¹' Set.Icc u v ⊆ E₁ ∪ E₂ ∪ E₃ := fun x ⟨hx_ab, hx_uv⟩ ↦ by
        rcases le_total x c₁ with hxc₁ | hc₁x
        · exact Or.inl (Or.inl ⟨⟨hx_ab.1, hxc₁⟩, hx_uv⟩)
        · rcases le_total x c₂ with hxc₂ | hc₂x
          · exact Or.inl (Or.inr ⟨⟨hc₁x, hxc₂⟩, hx_uv⟩)
          · exact Or.inr ⟨⟨hc₂x, hx_ab.2⟩, hx_uv⟩
      have hunion_sub : E₁ ∪ E₂ ∪ E₃ ⊆ Set.Icc a b := by
        refine Set.union_subset (Set.union_subset ?_ ?_) ?_
        · exact Set.inter_subset_left.trans (Set.Icc_subset_Icc_right (hc₁c₂.trans hc₂b))
        · exact Set.inter_subset_left.trans (Set.Icc_subset_Icc hac₁ hc₂b)
        · exact Set.inter_subset_left.trans (Set.Icc_subset_Icc_left (hac₁.trans hc₁c₂))
      calc volume.real (Set.Icc a b ∩ g ⁻¹' Set.Icc u v)
          ≤ volume.real (E₁ ∪ E₂ ∪ E₃) :=
            measureReal_mono hcov (volume_ne_top_of_subset_Icc hunion_sub)
        _ ≤ volume.real (E₁ ∪ E₂) + volume.real E₃ := measureReal_union_le _ _
        _ ≤ volume.real E₁ + volume.real E₂ + volume.real E₃ := by
            gcongr; exact measureReal_union_le _ _
        _ ≤ 2 * higherVanDerCorputConst k' * ((v - u) / δ) ^ (1 / (k' : ℝ)) + 2 * δ / c := by
          linarith
    rcases huv.eq_or_lt with rfl | hlt
    · simp only [sub_self, zero_div]
      rw [Real.zero_rpow (one_div_ne_zero hk'1_pos.ne'), mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hbd := hbound_for_delta (ε * c / 2) (by positivity)
      simp only [sub_self, zero_div, Real.zero_rpow (one_div_ne_zero hk'_pos.ne'),
        mul_zero, zero_add] at hbd
      exact hbd.trans_eq (by field_simp [hc.ne'])
    · let q : ℝ := (v - u) / c
      have hq : 0 < q := div_pos (sub_pos.mpr hlt) hc
      let r : ℝ := q ^ (1 / ((k' + 1 : ℕ) : ℝ))
      have hr : 0 < r := Real.rpow_pos_of_pos hq _
      let δ : ℝ := c * r
      have hr_pow : r ^ (k' + 1) = q := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le,
          one_div_mul_cancel hk'1_pos.ne', Real.rpow_one]
      have hvu_div_δ : (v - u) / δ = r ^ k' := by
        have hvu : v - u = c * q := by dsimp only [q]; field_simp [hc.ne']
        rw [hvu, ← hr_pow, pow_succ]
        simp only [δ]; field_simp [hc.ne', hr.ne']
      have hr_k' : (r ^ k') ^ (1 / (k' : ℝ)) = r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le,
          mul_one_div_cancel hk'_pos.ne', Real.rpow_one]
      have hmid_eq : 2 * δ / c = 2 * r := by simp only [δ]; field_simp [hc.ne']
      calc volume.real (Set.Icc a b ∩ g ⁻¹' Set.Icc u v)
          ≤ 2 * higherVanDerCorputConst k' * ((v - u) / δ) ^ (1 / (k' : ℝ)) + 2 * δ / c :=
            hbound_for_delta δ (mul_pos hc hr)
        _ = (2 * higherVanDerCorputConst k' + 2) * r := by rw [hvu_div_δ, hr_k', hmid_eq]; ring
        _ = higherVanDerCorputConst (k' + 1) * ((v - u) / c) ^ (1 / ((k' + 1 : ℕ) : ℝ)) := by
            rw [higherVanDerCorputConst_succ]

/-- **Pólya--Van der Corput $k$-th derivative sublevel-set bound** (pointwise $C^k$-germ form): if
$k \ge 1$, $a \le b$, $c > 0$, $u \le v$, $g : \mathbb{R} \to \mathbb{R}$ is $C^k$ at every point
of $[a, b]$, and $|g^{(k)}(x)| \ge c$ for all $x \in [a, b]$, then
$\mathrm{Leb}(\{x \in [a, b] : g(x) \in [u, v]\}) \le S_k ((v - u) / c)^{1 / k}$. -/
theorem volume_Icc_inter_preimage_Icc_le_of_contDiffAt_iteratedDeriv_ge
    {k : ℕ} {a b c u v : ℝ} {g : ℝ → ℝ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c) (huv : u ≤ v)
    (hg : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ k g x)
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|) :
    volume.real (Set.Icc a b ∩ g ⁻¹' Set.Icc u v) ≤
      sublevelConst k * ((v - u) / c) ^ (1 / (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine (volume_sublevel_le_higherVanDerCorputConst m hab hc huv hg hge).trans ?_
  exact mul_le_mul_of_nonneg_right (higherVanDerCorputConst_lt_sublevelConst (1 + m)).le
    (Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr huv) hc.le) _)

/-- **Pólya--Van der Corput $k$-th derivative sublevel-set bound**: if $k \ge 1$, $a \le b$,
$c > 0$, $u \le v$, $g \in C^k(\mathbb{R})$, and $|g^{(k)}(x)| \ge c$ for all $x \in [a, b]$, then
$\mathrm{Leb}(\{x \in [a, b] : g(x) \in [u, v]\}) \le S_k ((v - u) / c)^{1 / k}$. -/
theorem volume_Icc_inter_preimage_Icc_le_of_iteratedDeriv_ge
    {k : ℕ} {a b c u v : ℝ} {g : ℝ → ℝ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c) (huv : u ≤ v)
    (hg : ContDiff ℝ k g)
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|) :
    volume.real (Set.Icc a b ∩ g ⁻¹' Set.Icc u v) ≤
      sublevelConst k * ((v - u) / c) ^ (1 / (k : ℝ)) :=
  volume_Icc_inter_preimage_Icc_le_of_contDiffAt_iteratedDeriv_ge hk hab hc huv
    (fun _ _ ↦ hg.contDiffAt) hge

/-- General subset corollary of the Pólya--Van der Corput $k$-th derivative sublevel-set bound,
applicable to any $s \subseteq [a, b]$ (in particular $[a, b)$, $(a, b]$, and $(a, b)$). -/
theorem volume_inter_preimage_Icc_le_of_subset_Icc_iteratedDeriv_ge
    {k : ℕ} {a b c u v : ℝ} {s : Set ℝ} {g : ℝ → ℝ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c) (huv : u ≤ v)
    (hs : s ⊆ Set.Icc a b) (hg : ContDiff ℝ k g)
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|) :
    volume.real (s ∩ g ⁻¹' Set.Icc u v) ≤
      sublevelConst k * ((v - u) / c) ^ (1 / (k : ℝ)) :=
  (measureReal_mono (Set.inter_subset_inter_left _ hs)
    (volume_ne_top_of_subset_Icc Set.inter_subset_left)).trans
    (volume_Icc_inter_preimage_Icc_le_of_iteratedDeriv_ge hk hab hc huv hg hge)

/-- `ENNReal`-valued `volume` corollary of the Pólya--Van der Corput $k$-th derivative
sublevel-set bound. -/
theorem ennreal_volume_Icc_inter_preimage_Icc_le_of_iteratedDeriv_ge
    {k : ℕ} {a b c u v : ℝ} {g : ℝ → ℝ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c) (huv : u ≤ v)
    (hg : ContDiff ℝ k g)
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|) :
    volume (Set.Icc a b ∩ g ⁻¹' Set.Icc u v) ≤
      ENNReal.ofReal (sublevelConst k * ((v - u) / c) ^ (1 / (k : ℝ))) := by
  rw [← ENNReal.ofReal_toReal (volume_ne_top_of_subset_Icc Set.inter_subset_left)]
  exact ENNReal.ofReal_le_ofReal
    (volume_Icc_inter_preimage_Icc_le_of_iteratedDeriv_ge hk hab hc huv hg hge)

/-! ### Classical $C^k$ Van der Corput oscillatory integral bounds -/

private lemma norm_exp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_integral_exp_I_first_deriv {a b c ξ : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hξ : ξ ≠ 0)
    (hg : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 g x)
    (hmono : MonotoneOn (deriv g) (Set.Icc a b) ∨ AntitoneOn (deriv g) (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv 1 g x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ ≤ 2 * (|ξ| * c)⁻¹ := by
  let G : ℝ → ℝ := fun x ↦ ξ * g x
  let G' : ℝ → ℝ := fun x ↦ ξ * deriv g x
  have hG_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt G (G' x) x := fun x hx ↦ by
    have h1 := hasDerivAt_iteratedDeriv_of_contDiffAt (hg x hx) Nat.zero_lt_one
    rw [iteratedDeriv_zero, iteratedDeriv_one] at h1
    exact h1.const_mul ξ
  have hG'_cont : ContinuousOn G' (Set.Icc a b) :=
    continuousOn_const.mul fun x hx ↦ ContinuousAt.continuousWithinAt <| by
      have h1 := continuousAt_iteratedDeriv_of_contDiffAt (hg x hx) le_rfl
      rwa [iteratedDeriv_one] at h1
  have hG'_mono : MonotoneOn G' (Set.Icc a b) ∨ AntitoneOn G' (Set.Icc a b) := by
    rcases lt_or_gt_of_ne hξ with hξ_neg | hξ_pos
    · exact hmono.symm.imp
        (fun hdec x hx y hy hxy ↦ mul_le_mul_of_nonpos_left (hdec hx hy hxy) hξ_neg.le)
        (fun hinc x hx y hy hxy ↦ mul_le_mul_of_nonpos_left (hinc hx hy hxy) hξ_neg.le)
    · exact hmono.imp
        (fun hinc x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hinc hx hy hxy) hξ_pos.le)
        (fun hdec x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hdec hx hy hxy) hξ_pos.le)
  have hG'_ge : ∀ x ∈ Set.Icc a b, |ξ| * c ≤ |G' x| := fun x hx ↦ by
    simp only [G', abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [iteratedDeriv_one] using hge x hx)
      (abs_nonneg ξ)
  have hξc_pos : 0 < |ξ| * c := mul_pos (abs_pos.mpr hξ) hc
  have hG'_ne : ∀ x ∈ Set.Icc a b, G' x ≠ 0 := fun x hx h0 ↦ by
    have := hG'_ge x hx; rw [h0, abs_zero] at this; linarith
  refine (norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hab hG_deriv hG'_cont
    hG'_mono hG'_ne).trans ?_
  gcongr
  exact max_le (inv_anti₀ hξc_pos (hG'_ge a ⟨le_rfl, hab⟩))
    (inv_anti₀ hξc_pos (hG'_ge b ⟨hab, le_rfl⟩))

private lemma norm_integral_exp_I_le_aux :
    ∀ (m : ℕ) {a b c ξ : ℝ} {g : ℝ → ℝ}, a ≤ b → 0 < c → ξ ≠ 0 →
      (∀ x ∈ Set.Icc a b, ContDiffAt ℝ (1 + m : ℕ) g x) →
      (1 + m = 1 → MonotoneOn (deriv g) (Set.Icc a b) ∨ AntitoneOn (deriv g) (Set.Icc a b)) →
      (∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv (1 + m) g x|) →
      ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ ≤
        higherVanDerCorputConst (1 + m) * (|ξ| * c) ^ (-(1 / ((1 + m : ℕ) : ℝ)))
  | 0, a, b, c, ξ, g, hab, hc, hξ, hg, hmono, hge => by
    simp only [Nat.add_zero, Nat.cast_one, div_one, higherVanDerCorputConst_one, Real.rpow_neg_one]
    exact norm_integral_exp_I_first_deriv hab hc hξ hg (hmono rfl) hge
  | m + 1, a, b, c, ξ, g, hab, hc, hξ, hg, _, hge => by
    let k' : ℕ := 1 + m
    have hk'_pos : 0 < (k' : ℝ) := by positivity
    have hk'1_pos : 0 < ((k' + 1 : ℕ) : ℝ) := by positivity
    have hk_eq : 1 + (m + 1) = k' + 1 := by omega
    rw [hk_eq] at hg hge ⊢
    let F : ℝ → ℝ := iteratedDeriv k' g
    let F' : ℝ → ℝ := iteratedDeriv (k' + 1) g
    have hF_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x :=
      fun x hx ↦ hasDerivAt_iteratedDeriv_of_contDiffAt (hg x hx) (Nat.lt_succ_self k')
    have hF'_cont : ContinuousOn F' (Set.Icc a b) := fun x hx ↦
      (continuousAt_iteratedDeriv_of_contDiffAt (hg x hx) le_rfl).continuousWithinAt
    have hξc_pos : 0 < |ξ| * c := mul_pos (abs_pos.mpr hξ) hc
    let r : ℝ := (|ξ| * c) ^ (-(1 / ((k' + 1 : ℕ) : ℝ)))
    have hr : 0 < r := Real.rpow_pos_of_pos hξc_pos _
    let δ : ℝ := c * r
    obtain ⟨c₁, c₂, hac₁, hc₁c₂, hc₂b, hF_mono, hleft, hmid, hright⟩ :=
      split_Icc_of_abs_deriv_ge hab hc (mul_pos hc hr) hF_deriv hF'_cont hge
    have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx ↦ by
      have h0 := continuousAt_iteratedDeriv_of_contDiffAt (hg x hx) (Nat.zero_le _)
      rw [iteratedDeriv_zero] at h0; exact h0.continuousWithinAt
    have hexp_cont : ContinuousOn
        (fun x ↦ Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))) (Set.Icc a b) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hg_cont)))
    have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
        IntervalIntegrable
          (fun x ↦ Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))) volume u v :=
      fun u v hau huv hvb ↦
        (hexp_cont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
    have hsplit : (∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))) =
        (∫ x in a..c₁, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))) +
        (∫ x in c₁..c₂, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))) +
        (∫ x in c₂..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hint a c₁ le_rfl hac₁ (hc₁c₂.trans hc₂b)) (hint c₁ c₂ hac₁ hc₁c₂ hc₂b),
        intervalIntegral.integral_add_adjacent_intervals
        (hint a c₂ le_rfl (hac₁.trans hc₁c₂) hc₂b) (hint c₂ b (hac₁.trans hc₁c₂) hc₂b le_rfl)]
    have hξδ_rpow : (|ξ| * δ) ^ (-(1 / (k' : ℝ))) = r := by
      have hr_pow : r ^ (k' + 1) = (|ξ| * c)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hξc_pos.le,
          neg_mul, one_div_mul_cancel hk'1_pos.ne', Real.rpow_neg_one]
      have hξδ_eq : |ξ| * δ = (r ^ k')⁻¹ := by
        have hmul : (|ξ| * c) * r ^ (k' + 1) = 1 := by
          rw [hr_pow, mul_inv_cancel₀ hξc_pos.ne']
        have hmul' : (|ξ| * δ) * r ^ k' = 1 := by
          simp only [δ]
          calc (|ξ| * (c * r)) * r ^ k' = (|ξ| * c) * (r ^ k' * r) := by ring
            _ = (|ξ| * c) * r ^ (k' + 1) := by rw [← pow_succ]
            _ = 1 := hmul
        exact eq_inv_of_mul_eq_one_left hmul'
      rw [hξδ_eq, ← Real.rpow_neg_one, ← Real.rpow_natCast,
        ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
      have hexp : (k' : ℝ) * -1 * -(1 / (k' : ℝ)) = 1 := by field_simp [hk'_pos.ne']
      rw [hexp, Real.rpow_one]
    have htail : ∀ {p q : ℝ}, a ≤ p → p ≤ q → q ≤ b →
        (p < q → ∀ x ∈ Set.Icc p q, δ ≤ |F x|) →
        ‖∫ x in p..q, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ ≤
          higherVanDerCorputConst k' * r := by
      intro p q hap hpq hqb hpq_ge
      rcases hpq.eq_or_lt with rfl | hlt
      · simp only [intervalIntegral.integral_same, norm_zero]
        exact mul_nonneg (higherVanDerCorputConst_nonneg k') hr.le
      · have hsub_ab : Set.Icc p q ⊆ Set.Icc a b := Set.Icc_subset_Icc hap hqb
        have hmono_pq : k' = 1 →
            MonotoneOn (deriv g) (Set.Icc p q) ∨ AntitoneOn (deriv g) (Set.Icc p q) := by
          intro hk'1
          have hF_eq : F = deriv g := by simp [F, hk'1]
          exact hF_mono.imp (fun h ↦ hF_eq ▸ h.mono hsub_ab) (fun h ↦ hF_eq ▸ h.mono hsub_ab)
        have hbd := norm_integral_exp_I_le_aux m hpq (mul_pos hc hr) hξ
          (fun x hx ↦ (hg x (hsub_ab hx)).of_le (Nat.cast_le.mpr (Nat.le_succ k')))
          hmono_pq (hpq_ge hlt)
        rwa [hξδ_rpow] at hbd
    have h1 := htail le_rfl hac₁ (hc₁c₂.trans hc₂b) hleft
    have h3 := htail (hac₁.trans hc₁c₂) hc₂b le_rfl hright
    have h2 : ‖∫ x in c₁..c₂, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ ≤ 2 * r := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := c₁) (b := c₂) (f := fun x ↦ Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ)))
        fun x _ ↦ by rw [norm_exp_I_ofReal]
      rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hc₁c₂)] at hbd
      exact hbd.trans (hmid.trans_eq (by field_simp [hc.ne']))
    rw [hsplit, higherVanDerCorputConst_succ]
    calc ‖_‖ ≤ ‖(∫ x in a..c₁, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))) +
            ∫ x in c₁..c₂, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ +
            ‖∫ x in c₂..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ := norm_add_le _ _
      _ ≤ ‖∫ x in a..c₁, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ +
            ‖∫ x in c₁..c₂, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ +
            ‖∫ x in c₂..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ := by
        gcongr; exact norm_add_le _ _
      _ ≤ (2 * higherVanDerCorputConst k' + 2) * r := by linarith

/-- **Higher-order $C^k$ Van der Corput oscillatory integral lemma** (pointwise $C^k$-germ form):
for $k \ge 1$, $a \le b$, $c > 0$, $\xi \ne 0$, and $g : \mathbb{R} \to \mathbb{R}$ that is $C^k$
at every point of $[a, b]$ with $|g^{(k)}(x)| \ge c$ on $[a, b]$ (assuming in addition when $k = 1$
that $g'$ is monotone or antitone on $[a, b]$),
$\|\int_a^b e^{\mathrm{i} \xi g(x)}\,\mathrm{d}x\| \le C_k (|\xi| c)^{-1 / k}$. -/
theorem norm_integral_exp_I_le_of_contDiffAt_iteratedDeriv_ge
    {k : ℕ} {a b c ξ : ℝ} {g : ℝ → ℝ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c) (hξ : ξ ≠ 0)
    (hg : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ k g x)
    (hmono : k = 1 → MonotoneOn (deriv g) (Set.Icc a b) ∨ AntitoneOn (deriv g) (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ ≤
      higherVanDerCorputConst k * (|ξ| * c) ^ (-(1 / (k : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact norm_integral_exp_I_le_aux m hab hc hξ hg hmono hge

/-- **Classical $C^k$ Van der Corput oscillatory integral lemma** ($k \ge 1$): if $a \le b$,
$c > 0$, $\xi \ne 0$, $g \in C^k(\mathbb{R})$ satisfies $|g^{(k)}(x)| \ge c$ for all
$x \in [a, b]$, and (when $k = 1$) $g'$ is monotone or antitone on $[a, b]$, then
$\|\int_a^b e^{\mathrm{i} \xi g(x)}\,\mathrm{d}x\| \le C_k (|\xi| c)^{-1 / k}$. -/
theorem norm_integral_exp_I_le_of_iteratedDeriv_ge
    {k : ℕ} {a b c ξ : ℝ} {g : ℝ → ℝ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c) (hξ : ξ ≠ 0)
    (hg : ContDiff ℝ k g)
    (hmono : k = 1 → MonotoneOn (deriv g) (Set.Icc a b) ∨ AntitoneOn (deriv g) (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ ≤
      higherVanDerCorputConst k * (|ξ| * c) ^ (-(1 / (k : ℝ))) :=
  norm_integral_exp_I_le_of_contDiffAt_iteratedDeriv_ge hk hab hc hξ
    (fun _ _ ↦ hg.contDiffAt) hmono hge

/-- **Higher-order $C^k$ Van der Corput oscillatory integral lemma** ($k \ge 2$, monotonicity-free):
if $k \ge 2$, $a \le b$, $c > 0$, $\xi \ne 0$, and $g \in C^k(\mathbb{R})$ satisfies
$|g^{(k)}(x)| \ge c$ for all $x \in [a, b]$, then
$\|\int_a^b e^{\mathrm{i} \xi g(x)}\,\mathrm{d}x\| \le C_k (|\xi| c)^{-1 / k}$. -/
theorem norm_integral_exp_I_le_of_two_le_iteratedDeriv_ge
    {k : ℕ} {a b c ξ : ℝ} {g : ℝ → ℝ}
    (hk : 2 ≤ k) (hab : a ≤ b) (hc : 0 < c) (hξ : ξ ≠ 0)
    (hg : ContDiff ℝ k g)
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))‖ ≤
      higherVanDerCorputConst k * (|ξ| * c) ^ (-(1 / (k : ℝ))) :=
  norm_integral_exp_I_le_of_iteratedDeriv_ge (by omega) hab hc hξ hg
    (fun hk1 ↦ absurd hk1 (by omega)) hge

/-! ### $C^1$-amplitude Van der Corput oscillatory integral bounds -/

/-- **$C^1$-amplitude $C^k$ Van der Corput oscillatory integral bound** (pointwise germ form):
under the hypotheses of `MeasureTheory.norm_integral_exp_I_le_of_contDiffAt_iteratedDeriv_ge`, for
any complex amplitude $\chi : \mathbb{R} \to \mathbb{C}$ that is $C^1$ at every point of $[a, b]$,
$\|\int_a^b e^{\mathrm{i} \xi g(x)} \chi(x)\,\mathrm{d}x\| \le
  C_k (|\xi| c)^{-1 / k} (\|\chi(b)\| + \int_a^b \|\chi'(x)\|\,\mathrm{d}x)$. -/
theorem norm_integral_mul_exp_I_le_of_contDiffAt_iteratedDeriv_ge
    {k : ℕ} {a b c ξ : ℝ} {g : ℝ → ℝ} {χ : ℝ → ℂ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c) (hξ : ξ ≠ 0)
    (hg : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ k g x)
    (hmono : k = 1 → MonotoneOn (deriv g) (Set.Icc a b) ∨ AntitoneOn (deriv g) (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|)
    (hχ : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 χ x) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ)) * χ x‖ ≤
      higherVanDerCorputConst k * (|ξ| * c) ^ (-(1 / (k : ℝ))) *
        (‖χ b‖ + ∫ x in a..b, ‖deriv χ x‖) := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ))
  let H : ℝ → ℂ := fun x ↦ ∫ t in a..x, e t
  let B : ℝ := higherVanDerCorputConst k * (|ξ| * c) ^ (-(1 / (k : ℝ)))
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx ↦ by
    have h0 := continuousAt_iteratedDeriv_of_contDiffAt (hg x hx) (Nat.zero_le _)
    rw [iteratedDeriv_zero] at h0; exact h0.continuousWithinAt
  have he_cont : ContinuousOn e (Set.Icc a b) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hg_cont)))
  have hχ_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt χ (deriv χ x) x :=
    fun x hx ↦ ((hχ x hx).differentiableAt one_ne_zero).hasDerivAt
  have hχ'_cont : ContinuousOn (deriv χ) (Set.Icc a b) := fun x hx ↦ by
    have h1 : ContinuousAt (iteratedDeriv 1 χ) x := by
      rw [iteratedDeriv_eq_equiv_comp]
      exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) ℂ).symm.continuous.continuousAt.comp
        ((hχ x hx).continuousAt_iteratedFDeriv (k := 1) le_rfl)
    rw [iteratedDeriv_one] at h1; exact h1.continuousWithinAt
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hH_deriv : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt H (e x) (Set.uIcc a b) x := by
    rw [huIcc]; intro x hx
    have he_int_ax : IntervalIntegrable e volume a x :=
      (he_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right he_int_ax
      (he_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (he_cont x hx)
  have hχ_within : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt χ (deriv χ x) (Set.uIcc a b) x := by
    rw [huIcc]; exact fun x hx ↦ (hχ_deriv x hx).hasDerivWithinAt
  have he_int : IntervalIntegrable e volume a b := he_cont.intervalIntegrable_of_Icc hab
  have hχ'_int : IntervalIntegrable (deriv χ) volume a b := hχ'_cont.intervalIntegrable_of_Icc hab
  have hH_bd : ∀ x ∈ Set.Icc a b, ‖H x‖ ≤ B := fun x hx ↦ by
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    exact norm_integral_exp_I_le_of_contDiffAt_iteratedDeriv_ge hk hx.1 hc hξ
      (fun y hy ↦ hg y (hsub hy))
      (fun hk1 ↦ (hmono hk1).imp (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub))
      (fun y hy ↦ hge y (hsub hy))
  have h1 : IntervalIntegrable (fun x ↦ e x * χ x) volume a b :=
    he_int.mul_continuousOn (fun x hx ↦ (hχ_within x hx).continuousWithinAt)
  have h2 : IntervalIntegrable (fun x ↦ H x * deriv χ x) volume a b :=
    hχ'_int.continuousOn_mul (fun x hx ↦ (hH_deriv x hx).continuousWithinAt)
  have htot := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    (fun x hx ↦ (hH_deriv x hx).continuousWithinAt)
    (fun x hx ↦ (hχ_within x hx).continuousWithinAt)
    (fun x hx ↦ ((hH_deriv x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (fun x hx ↦ ((hχ_within x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt) he_int hχ'_int
  rw [intervalIntegral.integral_add h1 h2] at htot
  have hHa : H a = 0 := intervalIntegral.integral_same
  have hident : ∫ x in a..b, e x * χ x = H b * χ b - ∫ x in a..b, H x * deriv χ x := by
    rw [eq_sub_of_add_eq htot, hHa, zero_mul, sub_zero]
  change ‖∫ x in a..b, e x * χ x‖ ≤ B * (‖χ b‖ + ∫ x in a..b, ‖deriv χ x‖)
  rw [hident]
  calc ‖H b * χ b - ∫ x in a..b, H x * deriv χ x‖
      ≤ ‖H b * χ b‖ + ‖∫ x in a..b, H x * deriv χ x‖ := norm_sub_le _ _
    _ ≤ B * ‖χ b‖ + ∫ x in a..b, B * ‖deriv χ x‖ := by
      gcongr
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hH_bd b ⟨hab, le_rfl⟩) (norm_nonneg _)
      · refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hχ'_int.norm.const_mul B)
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hH_bd x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _)
    _ = B * (‖χ b‖ + ∫ x in a..b, ‖deriv χ x‖) := by
      rw [intervalIntegral.integral_const_mul, mul_add]

/-- **$C^1$-amplitude $C^k$ Van der Corput oscillatory integral bound** ($k \ge 1$): if $a \le b$,
$c > 0$, $\xi \ne 0$, $g \in C^k(\mathbb{R})$ satisfies $|g^{(k)}(x)| \ge c$ on $[a, b]$ (with
$g'$ monotone or antitone on $[a, b]$ when $k = 1$), and $\chi \in C^1(\mathbb{R}, \mathbb{C})$,
then
$\|\int_a^b e^{\mathrm{i} \xi g(x)} \chi(x)\,\mathrm{d}x\| \le
  C_k (|\xi| c)^{-1 / k} (\|\chi(b)\| + \int_a^b \|\chi'(x)\|\,\mathrm{d}x)$. -/
theorem norm_integral_mul_exp_I_le_of_iteratedDeriv_ge
    {k : ℕ} {a b c ξ : ℝ} {g : ℝ → ℝ} {χ : ℝ → ℂ}
    (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c) (hξ : ξ ≠ 0)
    (hg : ContDiff ℝ k g)
    (hmono : k = 1 → MonotoneOn (deriv g) (Set.Icc a b) ∨ AntitoneOn (deriv g) (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|)
    (hχ : ContDiff ℝ 1 χ) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ)) * χ x‖ ≤
      higherVanDerCorputConst k * (|ξ| * c) ^ (-(1 / (k : ℝ))) *
        (‖χ b‖ + ∫ x in a..b, ‖deriv χ x‖) :=
  norm_integral_mul_exp_I_le_of_contDiffAt_iteratedDeriv_ge hk hab hc hξ
    (fun _ _ ↦ hg.contDiffAt) hmono hge (fun _ _ ↦ hχ.contDiffAt)

/-- **$C^1$-amplitude $C^k$ Van der Corput oscillatory integral bound** ($k \ge 2$,
monotonicity-free): if $k \ge 2$, $a \le b$, $c > 0$, $\xi \ne 0$, $g \in C^k(\mathbb{R})$
satisfies $|g^{(k)}(x)| \ge c$ on $[a, b]$, and $\chi \in C^1(\mathbb{R}, \mathbb{C})$, then
$\|\int_a^b e^{\mathrm{i} \xi g(x)} \chi(x)\,\mathrm{d}x\| \le
  C_k (|\xi| c)^{-1 / k} (\|\chi(b)\| + \int_a^b \|\chi'(x)\|\,\mathrm{d}x)$. -/
theorem norm_integral_mul_exp_I_le_of_two_le_iteratedDeriv_ge
    {k : ℕ} {a b c ξ : ℝ} {g : ℝ → ℝ} {χ : ℝ → ℂ}
    (hk : 2 ≤ k) (hab : a ≤ b) (hc : 0 < c) (hξ : ξ ≠ 0)
    (hg : ContDiff ℝ k g)
    (hge : ∀ x ∈ Set.Icc a b, c ≤ |iteratedDeriv k g x|)
    (hχ : ContDiff ℝ 1 χ) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * g x : ℝ) : ℂ)) * χ x‖ ≤
      higherVanDerCorputConst k * (|ξ| * c) ^ (-(1 / (k : ℝ))) *
        (‖χ b‖ + ∫ x in a..b, ‖deriv χ x‖) :=
  norm_integral_mul_exp_I_le_of_iteratedDeriv_ge (by omega) hab hc hξ hg
    (fun hk1 ↦ absurd hk1 (by omega)) hge hχ

/-! ### Concrete witnesses and sharpness -/

/-- **Quadratic-phase oscillatory decay witness**: for $g(x) = x^2$ on any compact interval
$[a, b]$ ($a \le b$) and any nonzero frequency $\xi \ne 0$,
$\|\int_a^b e^{\mathrm{i} \xi x^2}\,\mathrm{d}x\| \le 6 |\xi|^{-1 / 2}$. -/
theorem norm_integral_exp_I_mul_sq_le {a b ξ : ℝ} (hab : a ≤ b) (hξ : ξ ≠ 0) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * x ^ 2 : ℝ) : ℂ))‖ ≤
      6 * |ξ| ^ (-(1 / (2 : ℝ))) := by
  have hderiv2 : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) = fun _ ↦ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
      ext x; rw [(hasDerivAt_pow 2 x).deriv]; ring
    rw [hd1]; ext x; simp
  have hbd := norm_integral_exp_I_le_of_two_le_iteratedDeriv_ge
    (k := 2) (c := 2) (g := fun x : ℝ ↦ x ^ 2)
    le_rfl hab zero_lt_two hξ (contDiff_id.pow 2) (fun x _ ↦ by rw [hderiv2]; norm_num)
  rw [higherVanDerCorputConst_two] at hbd
  refine hbd.trans ?_
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hrpow_le : (|ξ| * 2) ^ (-(1 / (2 : ℝ))) ≤ |ξ| ^ (-(1 / (2 : ℝ))) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
      (Real.rpow_le_rpow hξ_pos.le (by linarith) (by positivity))
  linarith

/-- **Cubic-phase higher-order witness**: for $g(x) = x^3$ on $[a, b]$ ($a \le b$, allowing
$0 \in [a, b]$ where both $g'(0) = 0$ and $g''(0) = 0$ vanish) and $\xi \ne 0$, the $k = 3$
Van der Corput theorem yields
$\|\int_a^b e^{\mathrm{i} \xi x^3}\,\mathrm{d}x\| \le 14 |\xi|^{-1 / 3}$. -/
theorem norm_integral_exp_I_mul_cube_le {a b ξ : ℝ} (hab : a ≤ b) (hξ : ξ ≠ 0) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * x ^ 3 : ℝ) : ℂ))‖ ≤
      14 * |ξ| ^ (-(1 / (3 : ℝ))) := by
  have hderiv3 : iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3) = fun _ ↦ 6 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun x : ℝ ↦ x ^ 3) = fun x : ℝ ↦ 3 * x ^ 2 := by
      ext x; rw [(hasDerivAt_pow 3 x).deriv]; ring
    have hd2 : deriv (fun x : ℝ ↦ 3 * x ^ 2) = fun x : ℝ ↦ 6 * x := by
      ext x; rw [((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).deriv]; ring
    rw [hd1, hd2]; ext x; simp
  have hbd := norm_integral_exp_I_le_of_two_le_iteratedDeriv_ge
    (k := 3) (c := 6) (g := fun x : ℝ ↦ x ^ 3)
    (by omega) hab (by norm_num) hξ (contDiff_id.pow 3)
    (fun x _ ↦ by rw [hderiv3]; norm_num)
  have hc3 : higherVanDerCorputConst 3 = 14 := by norm_num [higherVanDerCorputConst_def]
  rw [hc3] at hbd
  refine hbd.trans ?_
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hrpow_le : (|ξ| * 6) ^ (-(1 / (3 : ℝ))) ≤ |ξ| ^ (-(1 / (3 : ℝ))) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
      (Real.rpow_le_rpow hξ_pos.le (by linarith) (by positivity))
  linarith

/-- **Constant-phase sharpness witness**: for the identically zero phase $g(x) = 0$ on $[0, 1]$,
$\|\int_0^1 e^{\mathrm{i} \xi \cdot 0}\,\mathrm{d}x\| = 1$ for every $\xi \in \mathbb{R}$, showing
that high-frequency oscillatory decay fails whenever all higher derivatives vanish identically. -/
theorem norm_integral_exp_I_zero_phase_eq_one (ξ : ℝ) :
    ‖∫ _ in (0 : ℝ)..1, Complex.exp (Complex.I * ((ξ * (0 : ℝ) : ℝ) : ℂ))‖ = 1 := by
  simp

end MeasureTheory
