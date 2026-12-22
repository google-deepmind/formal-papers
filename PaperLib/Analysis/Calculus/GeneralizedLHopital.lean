/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Generalized L'Hôpital's Rule and Converse Stolz–Cesàro Sequence Lemmas

This module proves Taylor's generalized L'Hôpital inequalities for `0 / 0` indeterminate forms in
the extended real line `EReal`, together with subsequence extraction for positive null sequences,
converse Stolz–Cesàro difference-quotient limit theorems (both scalar and vector-valued), and
concrete positive and sharpness witnesses.

## Main declarations

* `HasDerivAt.ne_zero_on_Ioo_of_deriv_ne_zero`: non-vanishing on `(a, b)` for a function with
  right limit `0` at `a` and non-vanishing derivative on `(a, b)`.
* `HasDerivAt.lhopital_zero_right_liminf_le_limsup`,
  `HasDerivAt.lhopital_zero_right_liminf_le_limsup_on_Ico`,
  `deriv.lhopital_zero_right_liminf_le_limsup`: Taylor's generalized L'Hôpital inequalities
  `liminf (f'/g') ≤ liminf (f/g)` and `limsup (f/g) ≤ limsup (f'/g')` in `EReal` as `t → a⁺`.
* `HasDerivAt.limsup_deriv_div_eq_top_of_limsup_div_eq_top`: blow-up propagation from
  `limsup (f/g) = ⊤` to `limsup (f'/g') = ⊤`.
* `Filter.exists_subseq_ratio_tendsto_atTop`: extraction of a strictly increasing subsequence `φ`
  along which `a (φ n) / a (φ (n + 1)) → +∞` for any positive real sequence tending to `0`.
* `Filter.tendsto_sub_div_sub_of_tendsto_div_of_ratio_tendsto`,
  `Filter.tendsto_sub_div_sub_of_tendsto_div_of_ratio_atTop`,
  `Filter.tendsto_inv_sub_smul_sub_of_tendsto_inv_smul_of_ratio_atTop`: converse Stolz–Cesàro ratio
  lemmas in `ℝ` and in an arbitrary real normed space `E`.
* `HasDerivAt.lhopital_oscillating_witness`,
  `HasDerivAt.lhopital_zero_right_sharpness_drop_numerator_tendsto`,
  `Filter.stolz_cesaro_converse_sharpness_ratio_one`: positive oscillating witness and hypothesis
  sharpness counterexamples.

## References

* Mohammed Alyaseen, Nikolay Atanasov, Jorge Cortés, *Continuity and Boundedness of Minimum-Norm
  CBF-Safe Controllers*, arXiv:2306.07398 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

/-! ### Generalized L'Hôpital's rule in `EReal` -/

namespace HasDerivAt

variable {a b : ℝ} {f f' g g' : ℝ → ℝ}

/-- If `g` is differentiable on `(a, b)` with non-vanishing derivative `g'` and `g(t) → 0` as
`t → a⁺`, then `g` does not vanish anywhere on `(a, b)`. -/
theorem ne_zero_on_Ioo_of_deriv_ne_zero (hgg' : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Ioo a b, g' t ≠ 0) (hga : Tendsto g (𝓝[>] a) (𝓝 0)) :
    ∀ t ∈ Ioo a b, g t ≠ 0 := by
  intro t ht hgt
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo le_rfl ht.2.le
  have hgt_left : Tendsto g (𝓝[<] t) (𝓝 0) := by
    rw [← hgt, ← nhdsWithin_Ioo_eq_nhdsLT ht.1]
    exact ((hgg' t ht).continuousAt.continuousWithinAt.mono hsub).tendsto
  obtain ⟨c, hct, hgc⟩ :=
    exists_hasDerivAt_eq_zero' ht.1 hga hgt_left fun y hy ↦ hgg' y (hsub hy)
  exact hg' c (hsub hct) hgc

/-- **Generalized L'Hôpital's rule** (Taylor 1952) for `0 / 0` indeterminate forms as
`t → a⁺`, `HasDerivAt` version in `EReal`: if `f` and `g` are differentiable on `(a, b)` with
`g' ≠ 0` on `(a, b)` and both tend to `0` as `t → a⁺`, then
`liminf (f'/g') ≤ liminf (f/g)` and `limsup (f/g) ≤ limsup (f'/g')` in `EReal`. -/
theorem lhopital_zero_right_liminf_le_limsup (hab : a < b)
    (hff' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hgg' : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Ioo a b, g' t ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0)) :
    Filter.liminf (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] a) ≤
      Filter.liminf (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ∧
    Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ≤
      Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] a) := by
  have hsub : ∀ t ∈ Ioo a b, Ioo a t ⊆ Ioo a b := fun t ht ↦ Ioo_subset_Ioo le_rfl ht.2.le
  have hg : ∀ t ∈ Ioo a b, g t ≠ 0 := ne_zero_on_Ioo_of_deriv_ne_zero hgg' hg' hga
  have hcmvt : ∀ t ∈ Ioo a b, ∃ c ∈ Ioo a t, f t * g' c = g t * f' c := by
    intro t ht
    rw [← sub_zero (f t), ← sub_zero (g t)]
    exact exists_ratio_hasDerivAt_eq_ratio_slope' g g' ht.1 f f'
      (fun y hy ↦ hgg' y (hsub t ht hy)) (fun y hy ↦ hff' y (hsub t ht hy)) hga hfa
      (tendsto_nhdsWithin_of_tendsto_nhds (hgg' t ht).continuousAt.tendsto)
      (tendsto_nhdsWithin_of_tendsto_nhds (hff' t ht).continuousAt.tendsto)
  choose! c hc using hcmvt
  have hratio : ∀ t ∈ Ioo a b, f t / g t = f' (c t) / g' (c t) := by
    intro t ht
    have hgt : g t ≠ 0 := hg t ht
    have hg'c : g' (c t) ≠ 0 := hg' (c t) (hsub t ht (hc t ht).1)
    rw [div_eq_div_iff hgt hg'c, mul_comm (f' (c t)) (g t)]
    exact (hc t ht).2
  have hc_tendsto : Tendsto c (𝓝[>] a) (𝓝[>] a) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
      · exact eventually_nhdsWithin_of_forall fun t ht ↦ (hc t ht).1.1.le
      · exact eventually_nhdsWithin_of_forall fun t ht ↦ (hc t ht).1.2.le
    · exact eventually_nhdsWithin_of_forall fun t ht ↦ hsub t ht (hc t ht).1
  have hcongr : (fun t ↦ (f t / g t : EReal)) =ᶠ[𝓝[>] a]
      ((fun s ↦ (f' s / g' s : EReal)) ∘ c) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact eventually_nhdsWithin_of_forall fun t ht ↦ by
      change ((f t / g t : ℝ) : EReal) = ((f' (c t) / g' (c t) : ℝ) : EReal)
      rw [hratio t ht]
  constructor
  · rw [liminf_congr hcongr]
    exact hc_tendsto.liminf_le_liminf_comp
  · rw [limsup_congr hcongr]
    exact hc_tendsto.limsup_comp_le_limsup

/-- Generalized L'Hôpital's rule as `t → a⁺` for functions continuous on `[a, b)` vanishing at `a`,
`HasDerivAt` version in `EReal`. -/
theorem lhopital_zero_right_liminf_le_limsup_on_Ico (hab : a < b)
    (hff' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hgg' : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hcf : ContinuousOn f (Ico a b))
    (hcg : ContinuousOn g (Ico a b))
    (hg' : ∀ t ∈ Ioo a b, g' t ≠ 0)
    (hfa : f a = 0)
    (hga : g a = 0) :
    Filter.liminf (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] a) ≤
      Filter.liminf (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ∧
    Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ≤
      Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] a) := by
  refine lhopital_zero_right_liminf_le_limsup hab hff' hgg' hg' ?_ ?_
  · rw [← hfa, ← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact ((hcf a (left_mem_Ico.mpr hab)).mono Ioo_subset_Ico_self).tendsto
  · rw [← hga, ← nhdsWithin_Ioo_eq_nhdsGT hab]
    exact ((hcg a (left_mem_Ico.mpr hab)).mono Ioo_subset_Ico_self).tendsto

/-- If `f` and `g` satisfy the right-hand `0 / 0` hypotheses on `(a, b)` and `limsup (f / g) = ⊤`
in `EReal` as `t → a⁺`, then `limsup (f' / g') = ⊤` as well. -/
theorem limsup_deriv_div_eq_top_of_limsup_div_eq_top (hab : a < b)
    (hff' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hgg' : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Ioo a b, g' t ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (htop : Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) = ⊤) :
    Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] a) = ⊤ := by
  have hle := (lhopital_zero_right_liminf_le_limsup hab hff' hgg' hg' hfa hga).2
  rw [htop] at hle
  exact top_le_iff.mp hle

end HasDerivAt

namespace deriv

variable {a b : ℝ} {f g : ℝ → ℝ}

/-- Generalized L'Hôpital's rule as `t → a⁺` in `EReal`, `deriv` version on `(a, b)`. -/
theorem lhopital_zero_right_liminf_le_limsup (hab : a < b)
    (hdf : DifferentiableOn ℝ f (Ioo a b))
    (hg' : ∀ t ∈ Ioo a b, deriv g t ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0)) :
    Filter.liminf (fun t ↦ (deriv f t / deriv g t : EReal)) (𝓝[>] a) ≤
      Filter.liminf (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ∧
    Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] a) ≤
      Filter.limsup (fun t ↦ (deriv f t / deriv g t : EReal)) (𝓝[>] a) := by
  have hdf_at : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t := fun t ht ↦
    (hdf t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
  have hdg_at : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t := fun t ht ↦
    by_contradiction fun h ↦ hg' t ht (deriv_zero_of_not_differentiableAt h)
  exact HasDerivAt.lhopital_zero_right_liminf_le_limsup hab
    (fun t ht ↦ (hdf_at t ht).hasDerivAt)
    (fun t ht ↦ (hdg_at t ht).hasDerivAt) hg' hfa hga

end deriv

/-! ### Subsequence extraction and converse Stolz–Cesàro ratio lemmas -/

namespace Filter

/-- Given a positive real sequence `a` tending to `0`, there exists a strictly increasing index
sequence `φ : ℕ → ℕ` such that the consecutive ratios `a (φ n) / a (φ (n + 1))` tend to `+∞`. -/
theorem exists_subseq_ratio_tendsto_atTop {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (hzero : Tendsto a atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ a (φ n) / a (φ (n + 1))) atTop atTop := by
  have hstep : ∀ k n : ℕ, ∃ m > k, a m < a k / (n + 1 : ℝ) := by
    intro k n
    have hε : 0 < a k / (n + 1 : ℝ) := div_pos (hpos k) (by positivity)
    have hev : ∀ᶠ m in atTop, a m < a k / (n + 1 : ℝ) :=
      hzero.eventually (gt_mem_nhds hε)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    exact ⟨max (k + 1) M, lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_left _ _),
      hM _ (le_max_right _ _)⟩
  let next : ℕ → ℕ → ℕ := fun n k ↦ Classical.choose (hstep k n)
  have hnext_gt : ∀ n k, k < next n k := fun n k ↦ (Classical.choose_spec (hstep k n)).1
  have hnext_lt : ∀ n k, a (next n k) < a k / (n + 1 : ℝ) :=
    fun n k ↦ (Classical.choose_spec (hstep k n)).2
  let φ : ℕ → ℕ := Nat.rec 0 next
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ hnext_gt n (φ n), ?_⟩
  have hadd_top : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun n ↦ ?_) hadd_top
  have hlt : a (φ (n + 1)) < a (φ n) / (n + 1 : ℝ) := hnext_lt n (φ n)
  have hpos_next : 0 < a (φ (n + 1)) := hpos (φ (n + 1))
  have hpos_den : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hmul : (n + 1 : ℝ) * a (φ (n + 1)) < a (φ n) := by
    have h1 := (lt_div_iff₀ hpos_den).mp hlt
    linarith
  exact (le_div_iff₀ hpos_next).mpr hmul.le

/-- **Converse Stolz–Cesàro ratio lemma (finite ratio `c ≠ 1`)**: if `b n ≠ 0` for all `n`,
`a n / b n → L`, and `b n / b (n + 1) → c` with `c ≠ 1`, then the consecutive difference quotients
`(a n - a (n + 1)) / (b n - b (n + 1))` converge to `L`. -/
theorem tendsto_sub_div_sub_of_tendsto_div_of_ratio_tendsto {a b : ℕ → ℝ} {L c : ℝ}
    (hb : ∀ n, b n ≠ 0)
    (hab : Tendsto (fun n ↦ a n / b n) atTop (𝓝 L))
    (hratio : Tendsto (fun n ↦ b n / b (n + 1)) atTop (𝓝 c))
    (hc : c ≠ 1) :
    Tendsto (fun n ↦ (a n - a (n + 1)) / (b n - b (n + 1))) atTop (𝓝 L) := by
  have hnum : Tendsto (fun n ↦ (a n / b n) * (b n / b (n + 1)) - a (n + 1) / b (n + 1))
      atTop (𝓝 (L * c - L)) :=
    (hab.mul hratio).sub (hab.comp (tendsto_add_atTop_nat 1))
  have hden : Tendsto (fun n ↦ b n / b (n + 1) - 1) atTop (𝓝 (c - 1)) :=
    hratio.sub tendsto_const_nhds
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hc
  have hquot : Tendsto
      (fun n ↦ ((a n / b n) * (b n / b (n + 1)) - a (n + 1) / b (n + 1)) /
        (b n / b (n + 1) - 1))
      atTop (𝓝 ((L * c - L) / (c - 1))) :=
    hnum.div hden hc1
  have hlim : (L * c - L) / (c - 1) = L := by
    have : L * c - L = L * (c - 1) := by ring
    rw [this, mul_div_cancel_right₀ L hc1]
  rw [hlim] at hquot
  refine hquot.congr fun n ↦ ?_
  have hbn : b n ≠ 0 := hb n
  have hbn1 : b (n + 1) ≠ 0 := hb (n + 1)
  have h1 : (a n / b n) * (b n / b (n + 1)) - a (n + 1) / b (n + 1) =
      (a n - a (n + 1)) / b (n + 1) := by
    field_simp [hbn, hbn1]
  have h2 : b n / b (n + 1) - 1 = (b n - b (n + 1)) / b (n + 1) := by
    field_simp [hbn1]
  rw [h1, h2, div_div_div_cancel_right₀ hbn1]

/-- **Converse Stolz–Cesàro ratio lemma (divergent ratio)**: if `b n ≠ 0` for all `n`,
`a n / b n → L`, and `b n / b (n + 1) → +∞`, then the consecutive difference quotients
`(a n - a (n + 1)) / (b n - b (n + 1))` converge to `L`. -/
theorem tendsto_sub_div_sub_of_tendsto_div_of_ratio_atTop {a b : ℕ → ℝ} {L : ℝ}
    (hb : ∀ n, b n ≠ 0)
    (hab : Tendsto (fun n ↦ a n / b n) atTop (𝓝 L))
    (hratio : Tendsto (fun n ↦ b n / b (n + 1)) atTop atTop) :
    Tendsto (fun n ↦ (a n - a (n + 1)) / (b n - b (n + 1))) atTop (𝓝 L) := by
  have hinv : Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (b n / b (n + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hratio
    exact h0.congr fun n ↦ inv_div (b n) (b (n + 1))
  have hnum : Tendsto (fun n ↦ a n / b n - (b (n + 1) / b n) * (a (n + 1) / b (n + 1)))
      atTop (𝓝 (L - 0 * L)) :=
    hab.sub (hinv.mul (hab.comp (tendsto_add_atTop_nat 1)))
  have hden : Tendsto (fun n ↦ 1 - b (n + 1) / b n) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  have hquot : Tendsto
      (fun n ↦ (a n / b n - (b (n + 1) / b n) * (a (n + 1) / b (n + 1))) /
        (1 - b (n + 1) / b n))
      atTop (𝓝 ((L - 0 * L) / (1 - 0))) :=
    hnum.div hden (by norm_num)
  have hlim : (L - 0 * L) / (1 - 0) = L := by ring
  rw [hlim] at hquot
  refine hquot.congr fun n ↦ ?_
  have hbn : b n ≠ 0 := hb n
  have hbn1 : b (n + 1) ≠ 0 := hb (n + 1)
  have h1 : a n / b n - (b (n + 1) / b n) * (a (n + 1) / b (n + 1)) =
      (a n - a (n + 1)) / b n := by
    field_simp [hbn, hbn1]
  have h2 : 1 - b (n + 1) / b n = (b n - b (n + 1)) / b n := by
    field_simp [hbn]
  rw [h1, h2, div_div_div_cancel_right₀ hbn]

/-- **Vector-valued converse Stolz–Cesàro ratio lemma**: in any real normed space `E`, if
`b n ≠ 0` for all `n`, `(b n)⁻¹ • a n → L`, and `b n / b (n + 1) → +∞`, then the rescaled
consecutive differences `(b n - b (n + 1))⁻¹ • (a n - a (n + 1))` converge to `L`. -/
theorem tendsto_inv_sub_smul_sub_of_tendsto_inv_smul_of_ratio_atTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → E} {b : ℕ → ℝ} {L : E}
    (hb : ∀ n, b n ≠ 0)
    (hab : Tendsto (fun n ↦ (b n)⁻¹ • a n) atTop (𝓝 L))
    (hratio : Tendsto (fun n ↦ b n / b (n + 1)) atTop atTop) :
    Tendsto (fun n ↦ (b n - b (n + 1))⁻¹ • (a n - a (n + 1))) atTop (𝓝 L) := by
  have hinv : Tendsto (fun n ↦ b (n + 1) / b n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ (b n / b (n + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hratio
    exact h0.congr fun n ↦ inv_div (b n) (b (n + 1))
  have hscalar : Tendsto (fun n ↦ (1 - b (n + 1) / b n)⁻¹) atTop (𝓝 ((1 - 0 : ℝ)⁻¹)) :=
    (tendsto_const_nhds.sub hinv).inv₀ (by norm_num)
  have hvec : Tendsto
      (fun n ↦ (b n)⁻¹ • a n - (b (n + 1) / b n) • ((b (n + 1))⁻¹ • a (n + 1)))
      atTop (𝓝 (L - (0 : ℝ) • L)) :=
    hab.sub (hinv.smul (hab.comp (tendsto_add_atTop_nat 1)))
  have hcomb := hscalar.smul hvec
  have hlim : (1 - (0 : ℝ))⁻¹ • (L - (0 : ℝ) • L) = L := by simp
  rw [hlim] at hcomb
  refine hcomb.congr fun n ↦ ?_
  have hbn : b n ≠ 0 := hb n
  have hbn1 : b (n + 1) ≠ 0 := hb (n + 1)
  have hsub_eq : (b n)⁻¹ • a n - (b (n + 1) / b n) • ((b (n + 1))⁻¹ • a (n + 1)) =
      (b n)⁻¹ • (a n - a (n + 1)) := by
    rw [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hbn1, one_div, smul_sub]
  have hden_eq : (1 - b (n + 1) / b n)⁻¹ * (b n)⁻¹ = (b n - b (n + 1))⁻¹ := by
    have hfrac : 1 - b (n + 1) / b n = (b n - b (n + 1)) / b n := by
      field_simp [hbn]
    rw [hfrac, inv_div, div_mul_eq_mul_div, mul_comm (b n), inv_mul_cancel₀ hbn, one_div]
  rw [hsub_eq, smul_smul, hden_eq]

end Filter

/-! ### Positive and sharpness witnesses -/

namespace HasDerivAt

/-- **Positive oscillating witness for generalized L'Hôpital's rule**: for `f(t) = t^2 sin(1 / t)`
and `g(t) = t` on `(0, 1)`, the derivative quotient `f'(t)/g'(t) = 2 t sin(1/t) - cos(1/t)`
oscillates with `liminf = -1` and `limsup = 1`, while `f(t)/g(t) = t sin(1/t) → 0` sits strictly
inside `(-1, 1)`, demonstrating strict inequality in Taylor's generalized L'Hôpital theorem. -/
theorem lhopital_oscillating_witness :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 * Real.sin (1 / t)
    let f' : ℝ → ℝ := fun t ↦ 2 * t * Real.sin (1 / t) - Real.cos (1 / t)
    let g : ℝ → ℝ := fun t ↦ t
    let g' : ℝ → ℝ := fun _ ↦ 1
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, g' t ≠ 0) ∧
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧
    Tendsto g (𝓝[>] 0) (𝓝 0) ∧
    Filter.liminf (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] 0) = -1 ∧
    Filter.liminf (fun t ↦ (f t / g t : EReal)) (𝓝[>] 0) = 0 ∧
    Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] 0) = 0 ∧
    Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] 0) = 1 := by
  intro f f' g g'
  have hff' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
      simpa [one_div] using hasDerivAt_inv ht0
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s))
        (Real.cos (1 / t) * -(t ^ 2)⁻¹) t :=
      (Real.hasDerivAt_sin (1 / t)).comp t hinv
    have hmul := hpow.mul hsin
    convert hmul using 1
    dsimp only [f']
    field_simp [ht0]
    ring
  have hgg' : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ hasDerivAt_id t
  have hg' : ∀ t ∈ Ioo (0 : ℝ) 1, g' t ≠ 0 := fun _ _ ↦ one_ne_zero
  have ht_sin_zero : Tendsto (fun t : ℝ ↦ t * Real.sin (1 / t)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ t) ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht]
        exact mul_le_of_le_one_right ht.le (Real.abs_sin_le_one (1 / t))
    · exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hfa : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) tendsto_id).mul ht_sin_zero
    rw [mul_zero] at h
    exact h.congr fun t ↦ by dsimp only [f, id_eq]; ring
  have hga : Tendsto g (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hfg_tendsto : Tendsto (fun t ↦ (f t / g t : EReal)) (𝓝[>] 0) (𝓝 (0 : EReal)) := by
    have hreal : Tendsto (fun t ↦ f t / g t) (𝓝[>] 0) (𝓝 0) := by
      refine ht_sin_zero.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
      dsimp only [f, g]
      field_simp [ht.ne']
    exact EReal.tendsto_coe.mpr hreal
  have hfg_liminf : Filter.liminf (fun t ↦ (f t / g t : EReal)) (𝓝[>] 0) = 0 :=
    hfg_tendsto.liminf_eq
  have hfg_limsup : Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] 0) = 0 :=
    hfg_tendsto.limsup_eq
  have h2tsin : Tendsto (fun t : ℝ ↦ 2 * t * Real.sin (1 / t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).mul ht_sin_zero
    rw [mul_zero] at h
    exact h.congr fun t ↦ by ring
  have hlimsup_deriv : Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] 0) = 1 := by
    apply le_antisymm
    · refine (limsup_le_iff).2 fun y hy ↦ ?_
      cases y using EReal.rec with
      | bot => exact absurd hy (not_lt_of_ge bot_le)
      | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
      | coe r =>
        have hr : (1 : ℝ) < r := EReal.coe_lt_coe_iff.mp hy
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * t * Real.sin (1 / t) < r - 1 :=
          h2tsin.eventually (gt_mem_nhds (sub_pos.mpr hr))
        refine hev.mono fun t ht ↦ ?_
        change ((f' t / g' t : ℝ) : EReal) < (r : EReal)
        rw [EReal.coe_lt_coe_iff]
        dsimp only [f', g']
        rw [div_one]
        have hcos : -1 ≤ Real.cos (1 / t) := Real.neg_one_le_cos (1 / t)
        linarith
    · refine (le_limsup_iff).2 fun y hy ↦ ?_
      rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * Real.pi * δ))
      let t : ℝ := 1 / ((2 * (m : ℝ) + 1) * Real.pi)
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hden_pos : 0 < (2 * (m : ℝ) + 1) * Real.pi := by positivity
      have ht_pos : 0 < t := div_pos one_pos hden_pos
      have ht_lt : t < δ := by
        rw [div_lt_iff₀ hden_pos]
        have hmul : 1 < (m : ℝ) * (2 * Real.pi * δ) :=
          (div_lt_iff₀ (show 0 < 2 * Real.pi * δ by positivity)).mp hm
        nlinarith
      have hinv_t : 1 / t = (2 * (m : ℝ) + 1) * Real.pi := by
        dsimp only [t]
        rw [one_div_one_div]
      have hsin_t : Real.sin (1 / t) = 0 := by
        rw [hinv_t, show (2 * (m : ℝ) + 1) * Real.pi = ((2 * m + 1 : ℕ) : ℝ) * Real.pi by
          push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * m + 1)
      have hcos_t : Real.cos (1 / t) = -1 := by
        rw [hinv_t, add_mul, one_mul,
          show 2 * (m : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by ring]
        exact Real.cos_nat_mul_two_pi_add_pi m
      refine ⟨t, ⟨ht_pos, ht_lt⟩, ?_⟩
      change y < ((f' t / g' t : ℝ) : EReal)
      dsimp only [f', g']
      rw [hsin_t, hcos_t, mul_zero, zero_sub, neg_neg, div_one]
      exact hy
  have hliminf_deriv : Filter.liminf (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] 0) = -1 := by
    apply le_antisymm
    · refine (liminf_le_iff).2 fun y hy ↦ ?_
      rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * Real.pi * δ))
      let k : ℕ := m + 1
      let t : ℝ := 1 / (2 * (k : ℝ) * Real.pi)
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hden_pos : 0 < 2 * (k : ℝ) * Real.pi := by positivity
      have ht_pos : 0 < t := div_pos one_pos hden_pos
      have ht_lt : t < δ := by
        rw [div_lt_iff₀ hden_pos]
        have hmul : 1 < (m : ℝ) * (2 * Real.pi * δ) :=
          (div_lt_iff₀ (show 0 < 2 * Real.pi * δ by positivity)).mp hm
        have hk : (m : ℝ) < (k : ℝ) := by simp [k]
        nlinarith
      have hinv_t : 1 / t = (k : ℝ) * (2 * Real.pi) := by
        dsimp only [t]
        rw [one_div_one_div]
        ring
      have hsin_t : Real.sin (1 / t) = 0 := by
        rw [hinv_t, show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by
          push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * k)
      have hcos_t : Real.cos (1 / t) = 1 := by
        rw [hinv_t, Real.cos_nat_mul_two_pi]
      refine ⟨t, ⟨ht_pos, ht_lt⟩, ?_⟩
      change ((f' t / g' t : ℝ) : EReal) < y
      dsimp only [f', g']
      rw [hsin_t, hcos_t, mul_zero, zero_sub, div_one]
      simpa using hy
    · refine (le_liminf_iff).2 fun y hy ↦ ?_
      cases y using EReal.rec with
      | top => exact absurd hy (not_lt_of_ge le_top)
      | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
      | coe r =>
        have hr : r < (-1 : ℝ) := by
          have : (r : EReal) < ((-1 : ℝ) : EReal) := by simpa using hy
          exact EReal.coe_lt_coe_iff.mp this
        have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, r + 1 < 2 * t * Real.sin (1 / t) :=
          h2tsin.eventually (lt_mem_nhds (by linarith))
        refine hev.mono fun t ht ↦ ?_
        change (r : EReal) < ((f' t / g' t : ℝ) : EReal)
        rw [EReal.coe_lt_coe_iff]
        dsimp only [f', g']
        rw [div_one]
        have hcos : Real.cos (1 / t) ≤ 1 := Real.cos_le_one (1 / t)
        linarith
  exact ⟨hff', hgg', hg', hfa, hga, hliminf_deriv, hfg_liminf, hfg_limsup, hlimsup_deriv⟩

/-- **Sharpness counterexample dropping `f → 0` in generalized L'Hôpital's rule**: for `f(t) = 1`
and `g(t) = t` on `(0, 1)`, all hypotheses except `Tendsto f (𝓝[>] 0) (𝓝 0)` hold, yet
`limsup (f / g) = ⊤` while `limsup (f' / g') = 0`. -/
theorem lhopital_zero_right_sharpness_drop_numerator_tendsto :
    let f : ℝ → ℝ := fun _ ↦ 1
    let f' : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun t ↦ t
    let g' : ℝ → ℝ := fun _ ↦ 1
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, g' t ≠ 0) ∧
    Tendsto g (𝓝[>] 0) (𝓝 0) ∧
    Filter.limsup (fun t ↦ (f t / g t : EReal)) (𝓝[>] 0) = ⊤ ∧
    Filter.limsup (fun t ↦ (f' t / g' t : EReal)) (𝓝[>] 0) = 0 := by
  intro f f' g g'
  refine ⟨fun t _ ↦ hasDerivAt_const t 1, fun t _ ↦ hasDerivAt_id t, fun _ _ ↦ one_ne_zero,
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_, ?_⟩
  · have htop : Tendsto (fun t : ℝ ↦ (f t / g t : EReal)) (𝓝[>] 0) (𝓝 ⊤) := by
      have hinv : Tendsto (fun t : ℝ ↦ f t / g t) (𝓝[>] 0) atTop := by
        simpa only [f, g, one_div] using
          (tendsto_inv_nhdsGT_zero : Tendsto Inv.inv (𝓝[>] (0 : ℝ)) atTop)
      exact EReal.tendsto_coe_nhds_top_iff.mpr hinv
    exact htop.limsup_eq
  · simp [f', g']

end HasDerivAt

namespace Filter

/-- **Sharpness counterexample for `c = 1` in the converse Stolz–Cesàro ratio lemma**: for
`b n = 1 / (n + 1)` and `a n = 1 / (n + 1) + (-1)^n / (n + 1)^2`, we have `b n ≠ 0`,
`a n / b n → 1`, and `b n / b (n + 1) → 1`, yet the consecutive difference quotients
`(a n - a (n + 1)) / (b n - b (n + 1))` do not converge to `1`. -/
theorem stolz_cesaro_converse_sharpness_ratio_one :
    let b : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) + (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2
    (∀ n, b n ≠ 0) ∧
    Tendsto (fun n ↦ a n / b n) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ b n / b (n + 1)) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n ↦ (a n - a (n + 1)) / (b n - b (n + 1))) atTop (𝓝 1) := by
  intro b a
  have hb_ne : ∀ n : ℕ, b n ≠ 0 := fun n ↦ by
    dsimp only [b]
    positivity
  have hinv_zero : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hab : Tendsto (fun n ↦ a n / b n) atTop (𝓝 1) := by
    have herr : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun n ↦ ?_) hinv_zero
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity)]
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add herr
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    dsimp only [a, b]
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
  have hratio : Tendsto (fun n ↦ b n / b (n + 1)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv_zero
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    dsimp only [b]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
  have hnot : ¬ Tendsto (fun n ↦ (a n - a (n + 1)) / (b n - b (n + 1))) atTop (𝓝 1) := by
    intro hlim
    have hev : ∀ᶠ n in atTop, |(a n - a (n + 1)) / (b n - b (n + 1)) - 1| < 1 / 2 := by
      have hsub := hlim.sub (tendsto_const_nhds (x := (1 : ℝ)))
      rw [sub_self] at hsub
      exact (tendsto_zero_iff_norm_tendsto_zero.mp hsub).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let n : ℕ := 2 * N
    have hn_ge : N ≤ n := by omega
    have hlt := hN n hn_ge
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hpow_even : (-1 : ℝ) ^ n = 1 := Even.neg_one_pow (even_two_mul N)
    have hpow_odd : (-1 : ℝ) ^ (n + 1) = -1 := by
      rw [pow_succ, hpow_even]
      ring
    have hdiff_val : (a n - a (n + 1)) / (b n - b (n + 1)) - 1 =
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) + (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
      dsimp only [a, b]
      push_cast
      rw [hpow_even, hpow_odd]
      have hden_ne : (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1)) ≠ 0 := by
        have h : 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) =
            1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          field_simp [h1, h2]
          ring
        rw [h]
        positivity
      field_simp [h1, h2, hden_ne]
      ring
    have hge_two : 2 ≤ (a n - a (n + 1)) / (b n - b (n + 1)) - 1 := by
      rw [hdiff_val]
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hsq : 0 ≤ (((n : ℝ) + 2) - ((n : ℝ) + 1)) ^ 2 := sq_nonneg _
      have hfrac : (((n : ℝ) + 2) / ((n : ℝ) + 1) + ((n : ℝ) + 1) / ((n : ℝ) + 2)) - 2 =
          (((n : ℝ) + 2) - ((n : ℝ) + 1)) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        field_simp [h1, h2]
        ring
      have hnonneg : 0 ≤ (((n : ℝ) + 2) - ((n : ℝ) + 1)) ^ 2 /
          (((n : ℝ) + 1) * ((n : ℝ) + 2)) := div_nonneg hsq (mul_pos hpos1 hpos2).le
      linarith
    have habs_ge : 2 ≤ |(a n - a (n + 1)) / (b n - b (n + 1)) - 1| :=
      hge_two.trans (le_abs_self _)
    linarith
  exact ⟨hb_ne, hab, hratio, hnot⟩

end Filter

end
