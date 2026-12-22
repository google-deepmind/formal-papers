module

public import PaperLib.Analysis.QuasiArithmeticMean.GeneralizedInverse
public import PaperLib.Analysis.QuasiArithmeticMean.MidpointConcavity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity

/-!
# Smoothness Necessity for Concave Midpoint Compositions

Second-order smoothness necessity, full `C^2` equivalence, power-generator benchmarks, and
canonical subtype-generator extension APIs for concavity of the bivariate midpoint composition
`Real.midpointInvComp F I (u, v) = F ((Function.invFunOn F I u + Function.invFunOn F I v) / 2)`
on open intervals `I ⊆ ℝ`.

On an open convex set `I ⊆ ℝ`:
* `Real.contDiffOn_two_of_concaveOn_midpointInvComp` proves the Matkowski–Páles–Pasteczka
  smoothness necessity theorem: if `F : ℝ → ℝ` is strictly increasing and continuous on `I` and
  `midpointInvComp F I` is concave on `(F '' I) ×ˢ (F '' I)`, then `F` is `C^2` on `I` with
  `0 < deriv F` on `I` and either `deriv (deriv F) = 0` on `I` or `0 < deriv (deriv F)` on `I` with
  `deriv F / deriv (deriv F)` concave on `I`.
* `Real.concaveOn_midpointInvComp_iff` combines sufficiency and necessity into the full `C^2`
  biconditional characterization on open convex `I ⊆ ℝ`.
* `Real.concaveOn_midpointInvComp_rpow_iff` characterizes concavity of the midpoint composition of
  `x ↦ x ^ p` (`0 < p`) on `Set.Ioi 0` by `1 ≤ p`.
* `Real.extendFromSubtype` and its companion lemmas provide a canonical zero-extended `ℝ → ℝ`
  representative for subtype generators `f : I → ℝ`, proving extension-independence of
  `ContDiffOn`, `deriv`, and `deriv (deriv _)` on open `I` and transporting the `C^2`
  characterization directly to subtype generators on `(Set.range f) ×ˢ (Set.range f)` and
  `Set.univ.pi fun _ : Fin 2 ↦ Set.range f`.

## Main declarations

* Smoothness necessity & full `C^2` equivalence:
  `Real.contDiffOn_two_of_concaveOn_midpointInvComp`, `Real.concaveOn_midpointInvComp_iff`.
* Power-generator characterization: `Real.concaveOn_midpointInvComp_rpow_iff`.
* Canonical subtype-generator extension & `C^2` bridge: `Real.extendFromSubtype`,
  `Real.extendFromSubtype_def`, `Real.extendFromSubtype_coe`, `Real.extendFromSubtype_apply_mem`,
  `Real.domRestrict_extendFromSubtype`, `Real.image_extendFromSubtype`,
  `Real.strictMonoOn_extendFromSubtype_iff`, `Real.continuousOn_extendFromSubtype_iff`,
  `Real.contDiffOn_iff_extendFromSubtype`, `Real.deriv_eq_deriv_extendFromSubtype`,
  `Real.deriv_deriv_eq_deriv_deriv_extendFromSubtype`,
  `Real.invFunOn_extendFromSubtype_eq_coe_invFun`, `Real.invFunOn_extendFromSubtype_eq_coe_genInv`,
  `Real.avg_mem_of_ordConnected`, `Real.midpointInvComp_extendFromSubtype_apply_mem`,
  `Real.concaveOn_midpointInvComp_extendFromSubtype_iff`,
  `Real.concaveOn_pi_fin_two_midpoint_extendFromSubtype_iff`.

## References

* Zsolt Páles, Paweł Pasteczka, *Hölder- and Minkowski-type inequalities for generalized
  quasi-arithmetic means*, arXiv:2511.05411 (2025) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Real

/-! ### 1. Right-Slope, Interval-Thickening, and Local Lipschitz Helpers -/

private lemma avg_mem_convex {I : Set ℝ} (hI : Convex ℝ I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (x + y) / 2 ∈ I := by
  convert hI hx hy (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) using 1
  ring

private lemma exists_thickened_Icc_subset {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (k : ℝ) (hk : 0 < k) :
    ∃ r > (0 : ℝ), Icc (a - k * r) (b + k * r) ⊆ I := by
  obtain ⟨ra, hra, hba⟩ := Metric.isOpen_iff.mp hI_open a ha
  obtain ⟨rb, hrb, hbb⟩ := Metric.isOpen_iff.mp hI_open b hb
  set r := min ra rb / (2 * k)
  have hr : 0 < r := by positivity
  have hkr : k * r = min ra rb / 2 := by dsimp only [r]; field_simp
  refine ⟨r, hr, hI_conv.ordConnected.out (hba ?_) (hbb ?_)⟩ <;> rw [Real.ball_eq_Ioo]
  · exact ⟨by linarith [min_le_left ra rb], by linarith [mul_pos hk hr]⟩
  · exact ⟨by linarith [mul_pos hk hr], by linarith [min_le_right ra rb]⟩

private lemma tendsto_right_slope_of_hasDerivAt {g : ℝ → ℝ} {z d c : ℝ} (hc : 0 < c)
    (hd : HasDerivAt g d z) :
    Tendsto (fun t ↦ (g (z + c * t) - g z) / (c * t)) (𝓝[>] 0) (𝓝 d) := by
  have hcont : Continuous (fun t : ℝ ↦ z + c * t) := by fun_prop
  have hnhds : Tendsto (fun t : ℝ ↦ z + c * t) (𝓝[>] 0) (𝓝 z) := by
    simpa only [mul_zero, add_zero] using
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hshift : Tendsto (fun t : ℝ ↦ z + c * t) (𝓝[>] 0) (𝓝[≠] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hnhds, by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact ne_of_gt (by linarith [mul_pos hc ht])⟩
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp hshift).congr' ?_
  filter_upwards with t; simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]

private def ChordMono (F : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x₁ ∈ I, ∀ y₁ ∈ I, ∀ x₂ ∈ I, ∀ y₂ ∈ I,
    deriv F ((x₂ + y₂) / 2) * ((F x₂ - F x₁) / deriv F x₂ + (F y₂ - F y₁) / deriv F y₂) ≤
    deriv F ((x₁ + y₁) / 2) * ((F x₂ - F x₁) / deriv F x₁ + (F y₂ - F y₁) / deriv F y₁)

private noncomputable def logD (F : ℝ → ℝ) (x : ℝ) : ℝ := Real.log (deriv F x)

private def HasFirstOrderReg (I : Set ℝ) (F : ℝ → ℝ) : Prop :=
  Convex ℝ I ∧ IsOpen I ∧ StrictMonoOn F I ∧ ContDiffOn ℝ 1 F I ∧
    (∀ z ∈ I, 0 < deriv F z) ∧ MonotoneOn (deriv F) I ∧ ChordMono F I

private lemma HasFirstOrderReg.monotoneOn_logD {I : Set ℝ} {F : ℝ → ℝ} (hR : HasFirstOrderReg I F) :
    MonotoneOn (logD F) I :=
  fun _ ha _ hb hab ↦ Real.log_le_log (hR.2.2.2.2.1 _ ha) (hR.2.2.2.2.2.1 ha hb hab)

private lemma logD_midpoint_shift_sub_le {I : Set ℝ} {F : ℝ → ℝ} (hR : HasFirstOrderReg I F)
    {x y t : ℝ} (hx : x ∈ I) (hy : y ∈ I) (ht : 0 < t) (hy2 : y + 2 * t ∈ I) :
    logD F ((x + y) / 2 + t) - logD F ((x + y) / 2) ≤ logD F (y + 2 * t) - logD F y := by
  obtain ⟨hI_conv, _, hF_mono, _, hF_pos, _, hchord⟩ := hR
  have hm : (x + y) / 2 ∈ I := avg_mem_convex hI_conv hx hy
  have hm_eq : (x + (y + 2 * t)) / 2 = (x + y) / 2 + t := by ring
  have hm2 : (x + y) / 2 + t ∈ I := hm_eq ▸ avg_mem_convex hI_conv hx hy2
  have hc := hchord x hx y hy x hx (y + 2 * t) hy2
  simp only [hm_eq, sub_self, zero_div, zero_add] at hc
  have hdm := hF_pos _ hm; have hdm2 := hF_pos _ hm2
  have hdy := hF_pos _ hy; have hdy2 := hF_pos _ hy2
  have hmul : deriv F ((x + y) / 2 + t) / deriv F (y + 2 * t) ≤
      deriv F ((x + y) / 2) / deriv F y := by
    refine le_of_mul_le_mul_right ?_ (sub_pos.mpr (hF_mono hy hy2 (by linarith)))
    calc deriv F ((x + y) / 2 + t) / deriv F (y + 2 * t) * (F (y + 2 * t) - F y)
        = deriv F ((x + y) / 2 + t) * ((F (y + 2 * t) - F y) / deriv F (y + 2 * t)) := by ring
      _ ≤ deriv F ((x + y) / 2) * ((F (y + 2 * t) - F y) / deriv F y) := hc
      _ = deriv F ((x + y) / 2) / deriv F y * (F (y + 2 * t) - F y) := by ring
  have hrat : deriv F ((x + y) / 2 + t) / deriv F ((x + y) / 2) ≤
      deriv F (y + 2 * t) / deriv F y := by
    rw [div_le_div_iff₀ hdm hdy]; linarith [(div_le_div_iff₀ hdy2 hdy).mp hmul]
  simpa only [logD, Real.log_div hdm2.ne' hdm.ne', Real.log_div hdy2.ne' hdy.ne'] using
    Real.log_le_log (div_pos hdm2 hdm) hrat

private lemma locallyLipschitzOn_logD {I : Set ℝ} {F : ℝ → ℝ} (hR : HasFirstOrderReg I F) :
    LocallyLipschitzOn I (logD F) := by
  have hL_mono := hR.monotoneOn_logD
  intro z₀ hz₀
  obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hR.1 hR.2.1 hz₀ hz₀ 4 (by norm_num)
  set C : ℝ := 2 / r * (logD F (z₀ + r) - logD F (z₀ - r))
  have hz_sub : z₀ - r ∈ I := hsub ⟨by linarith, by linarith⟩
  have hz_add : z₀ + r ∈ I := hsub ⟨by linarith, by linarith⟩
  have hdiff_nn : 0 ≤ logD F (z₀ + r) - logD F (z₀ - r) :=
    sub_nonneg.mpr (hL_mono hz_sub hz_add (by linarith))
  refine ⟨C.toNNReal, Ioo (z₀ - r / 4) (z₀ + r / 4),
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
    LipschitzOnWith.of_le_add_mul' C fun z₂ hz₂ z₁ hz₁ ↦ ?_⟩
  rcases le_or_gt z₂ z₁ with hle | hlt
  · exact (hL_mono (hsub ⟨by linarith [hz₂.1], by linarith [hz₂.2]⟩)
      (hsub ⟨by linarith [hz₁.1], by linarith [hz₁.2]⟩) hle).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) hdiff_nn) dist_nonneg))
  · set s := z₂ - z₁
    have hs_pos : 0 < s := sub_pos.mpr hlt
    have hs_lt : s < r / 2 := by linarith [hz₁.1, hz₂.2]
    set N : ℕ := ⌊r / s⌋₊
    have h2_div : (2 : ℝ) ≤ r / s := (le_div_iff₀ hs_pos).mpr (by linarith)
    have h2N : 2 ≤ N := Nat.le_floor h2_div
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hNs_le : (N : ℝ) * s ≤ r :=
      (le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg hr.le hs_pos.le))
    have hinvN : 1 / (N : ℝ) ≤ 2 * s / r := by
      rw [div_le_div_iff₀ hN_pos hr]
      have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      linarith [(div_lt_iff₀ hs_pos).mp ((Nat.lt_floor_add_one (r / s)).trans_le hN1)]
    let y : ℕ → ℝ := fun j ↦ z₀ - r + 2 * (j : ℝ) * s
    have hyN_I : y N ∈ I :=
      hsub ⟨by dsimp only [y]; linarith [mul_nonneg hN_pos.le hs_pos.le],
        by dsimp only [y]; linarith⟩
    have hsum_le : ∑ j ∈ Finset.range N, (logD F (y (j + 1)) - logD F (y j)) ≤
        logD F (z₀ + r) - logD F (z₀ - r) := by
      rw [show ∑ j ∈ Finset.range N, (logD F (y (j + 1)) - logD F (y j)) =
        logD F (y N) - logD F (z₀ - r) by
          simpa only [y, Nat.cast_zero, mul_zero, zero_mul, add_zero] using
            Finset.sum_range_sub (fun j ↦ logD F (y j)) N]
      exact sub_le_sub_right (hL_mono hyN_I hz_add (by dsimp only [y]; linarith)) _
    have hex_j : ∃ j ∈ Finset.range N,
        logD F (y (j + 1)) - logD F (y j) ≤ (logD F (z₀ + r) - logD F (z₀ - r)) / N := by
      by_contra! hgt
      have hsum_gt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hgt
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ hN_pos.ne'] at hsum_gt
      linarith
    obtain ⟨j, hj_mem, hj_le⟩ := hex_j
    have hj_lt : (j : ℝ) + 1 ≤ N := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj_mem)
    have hyj_ge : z₀ - r ≤ y j := le_add_of_nonneg_right (by positivity)
    have hyj2_le : y j + 2 * s ≤ z₀ + r := by
      have : 2 * ((j : ℝ) + 1) * s ≤ 2 * ((N : ℝ) * s) := by nlinarith
      dsimp only [y]; linarith
    have hstep := logD_midpoint_shift_sub_le hR (x := 2 * z₁ - y j) (y := y j)
      (hsub ⟨by linarith [hz₁.1, hz₁.2], by linarith [hz₁.1, hz₁.2]⟩)
      (hsub ⟨by linarith, by linarith⟩) hs_pos (hsub ⟨by linarith, by linarith⟩)
    rw [show (2 * z₁ - y j + y j) / 2 = z₁ by ring, show z₁ + s = z₂ by dsimp only [s]; ring,
      ← show y (j + 1) = y j + 2 * s by dsimp only [y]; push_cast; ring] at hstep
    have hbound : logD F z₂ - logD F z₁ ≤ C * s :=
      (hstep.trans hj_le).trans <| by
        rw [div_eq_mul_one_div]
        exact (mul_le_mul_of_nonneg_left hinvN hdiff_nn).trans_eq (by dsimp only [C]; ring)
    rw [Real.dist_eq, abs_of_pos hs_pos]; linarith

private lemma exists_lipschitzOnWith_and_ac {I : Set ℝ} (hI_conv : Convex ℝ I) {L : ℝ → ℝ}
    (hL_loc : LocallyLipschitzOn I L) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (∃ K : ℝ≥0, LipschitzOnWith K L (uIcc a b)) ∧ AbsolutelyContinuousOnInterval L a b := by
  have hsub : uIcc a b ⊆ I :=
    hI_conv.ordConnected.out (min_rec' (· ∈ I) ha hb) (max_rec' (· ∈ I) ha hb)
  obtain ⟨K, hK⟩ := (hL_loc.mono hsub).exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact ⟨⟨K, hK⟩, hK.absolutelyContinuousOnInterval⟩

/-! ### 2. Master Finite-Difference Inequality and Lower-Slope Dichotomy -/

private lemma master_logD_diff_le {I : Set ℝ} {F : ℝ → ℝ} (hR : HasFirstOrderReg I F)
    {x y α β t : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t)
    (hx2 : x + α * t ∈ I) (hy2 : y + β * t ∈ I) :
    let m := (x + y) / 2
    let γ := (α + β) / 2
    let qx := (F (x + α * t) - F x) / (deriv F x * t)
    let qy := (F (y + β * t) - F y) / (deriv F y * t)
    (qx + qy) * γ * ((logD F (m + γ * t) - logD F m) / (γ * t)) ≤
      qx * α * ((logD F (x + α * t) - logD F x) / (α * t)) +
        qy * β * ((logD F (y + β * t) - logD F y) / (β * t)) := by
  obtain ⟨hI_conv, _, hF_mono, _, hF_pos, _, hchord⟩ := hR
  intro m γ qx qy
  have hm : m ∈ I := avg_mem_convex hI_conv hx hy
  have hm2_eq : ((x + α * t) + (y + β * t)) / 2 = m + γ * t := by dsimp only [m, γ]; ring
  have hm2 : m + γ * t ∈ I := hm2_eq ▸ avg_mem_convex hI_conv hx2 hy2
  have hdx := hF_pos _ hx; have hdy := hF_pos _ hy
  have hdx2 := hF_pos _ hx2; have hdy2 := hF_pos _ hy2
  have hdm := hF_pos _ hm; have hdm2 := hF_pos _ hm2
  have hqx_pos : 0 < qx :=
    div_pos (sub_pos.mpr (hF_mono hx hx2 (by linarith [mul_pos hα ht]))) (mul_pos hdx ht)
  have hqy_pos : 0 < qy :=
    div_pos (sub_pos.mpr (hF_mono hy hy2 (by linarith [mul_pos hβ ht]))) (mul_pos hdy ht)
  have hc := hchord x hx y hy (x + α * t) hx2 (y + β * t) hy2
  rw [hm2_eq] at hc
  set w₁ := (logD F (m + γ * t) - logD F m) - (logD F (x + α * t) - logD F x)
  set w₂ := (logD F (m + γ * t) - logD F m) - (logD F (y + β * t) - logD F y)
  have hexp : ∀ {z d : ℝ} (h1 : 0 < deriv F z) (h2 : 0 < deriv F (z + d * t)),
      Real.exp ((logD F (m + γ * t) - logD F m) - (logD F (z + d * t) - logD F z)) =
        (deriv F (m + γ * t) / deriv F m) * (deriv F z / deriv F (z + d * t)) := by
    intro z d h1 h2
    simp only [logD, Real.exp_sub, Real.exp_log hdm2, Real.exp_log hdm, Real.exp_log h2,
      Real.exp_log h1, div_div_div_comm]
    field_simp [hdm.ne', hdm2.ne', h1.ne', h2.ne']
  have hc_div : qx * Real.exp w₁ + qy * Real.exp w₂ ≤ qx + qy := by
    rw [← mul_le_mul_iff_left₀ (mul_pos hdm ht)]
    have hlhs : (deriv F m * t) * (qx * Real.exp w₁ + qy * Real.exp w₂) =
        deriv F (m + γ * t) * ((F (x + α * t) - F x) / deriv F (x + α * t) +
          (F (y + β * t) - F y) / deriv F (y + β * t)) := by
      rw [hexp hdx hdx2, hexp hdy hdy2]; dsimp only [qx, qy]
      field_simp [hdm.ne', ht.ne', hdx.ne', hdy.ne', hdx2.ne', hdy2.ne']
    have hrhs : (deriv F m * t) * (qx + qy) =
        deriv F m * ((F (x + α * t) - F x) / deriv F x + (F (y + β * t) - F y) / deriv F y) := by
      dsimp only [qx, qy]; field_simp [hdm.ne', ht.ne', hdx.ne', hdy.ne']
    linarith
  have hw_lin := add_le_add (mul_le_mul_of_nonneg_left (Real.add_one_le_exp w₁) hqx_pos.le)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp w₂) hqy_pos.le)
  have hraw : (qx + qy) * (logD F (m + γ * t) - logD F m) ≤
      qx * (logD F (x + α * t) - logD F x) + qy * (logD F (y + β * t) - logD F y) := by
    dsimp only [w₁, w₂] at hw_lin; linarith [hw_lin.trans hc_div]
  have hγ_pos : 0 < γ := by positivity
  rw [mul_assoc, show γ * ((logD F (m + γ * t) - logD F m) / (γ * t)) =
      (logD F (m + γ * t) - logD F m) / t by field_simp [hγ_pos.ne', ht.ne'],
    mul_assoc, show α * ((logD F (x + α * t) - logD F x) / (α * t)) =
      (logD F (x + α * t) - logD F x) / t by field_simp [hα.ne', ht.ne'],
    mul_assoc, show β * ((logD F (y + β * t) - logD F y) / (β * t)) =
      (logD F (y + β * t) - logD F y) / t by field_simp [hβ.ne', ht.ne']]
  have hdiv := div_le_div_of_nonneg_right hraw ht.le
  linarith [show (qx * (logD F (x + α * t) - logD F x) +
      qy * (logD F (y + β * t) - logD F y)) / t =
    qx * ((logD F (x + α * t) - logD F x) / t) +
      qy * ((logD F (y + β * t) - logD F y) / t) by ring,
    show (qx + qy) * (logD F (m + γ * t) - logD F m) / t =
    (qx + qy) * ((logD F (m + γ * t) - logD F m) / t) by ring]

private lemma mvt_quotient_bounds {I : Set ℝ} {F : ℝ → ℝ} (hR : HasFirstOrderReg I F)
    {a' b' : ℝ} (hsub : Icc a' b' ⊆ I) {u α t : ℝ} (hu : u ∈ Icc a' b') (hα : 0 < α)
    (ht : 0 < t) (hu2 : u + α * t ∈ Icc a' b') :
    α ≤ (F (u + α * t) - F u) / (deriv F u * t) ∧
      (F (u + α * t) - F u) / (deriv F u * t) ≤ (deriv F b' / deriv F a') * α := by
  obtain ⟨_, hI_open, _, hF_c1, hF_pos, hF_mono_deriv, _⟩ := hR
  have hdiff : DifferentiableOn ℝ F I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hI_open).mp hF_c1).1
  have hlt : u < u + α * t := by linarith [mul_pos hα ht]
  have hsub_u : Icc u (u + α * t) ⊆ I := fun z hz ↦ hsub ⟨hu.1.trans hz.1, hz.2.trans hu2.2⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope F hlt
    (hF_c1.continuousOn.mono hsub_u) (hdiff.mono (Ioo_subset_Icc_self.trans hsub_u))
  have hξ_ab : ξ ∈ Icc a' b' := ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hu2.2⟩
  have hdu := hF_pos _ (hsub hu)
  have hF_diff : F (u + α * t) - F u = deriv F ξ * (α * t) := by
    linarith [(eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope, show u + α * t - u = α * t by ring]
  rw [show (F (u + α * t) - F u) / (deriv F u * t) = (deriv F ξ / deriv F u) * α by
    rw [hF_diff]; field_simp [hdu.ne', ht.ne']]
  exact ⟨by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right
        ((one_le_div hdu).mpr (hF_mono_deriv (hsub hu) (hsub hξ_ab) hξ.1.le)) hα.le),
    mul_le_mul_of_nonneg_right (div_le_div₀ (hF_pos _ (hsub ⟨hu.1.trans hu.2, le_rfl⟩)).le
      (hF_mono_deriv (hsub hξ_ab) (hsub ⟨hu.1.trans hu.2, le_rfl⟩) hξ_ab.2)
      (hF_pos _ (hsub ⟨le_rfl, hu.1.trans hu.2⟩))
      (hF_mono_deriv (hsub ⟨le_rfl, hu.1.trans hu.2⟩) (hsub hu) hu.1)) hα.le⟩

private lemma midpoint_slope_le_of_subinterval {I : Set ℝ} {F : ℝ → ℝ} (hR : HasFirstOrderReg I F)
    {a' b' : ℝ} (hsub : Icc a' b' ⊆ I) {K : ℝ≥0} (hK : LipschitzOnWith K (logD F) (Icc a' b'))
    {x y α t : ℝ} (hx : x ∈ Icc a' b') (hy : y ∈ Icc a' b') (hα : 0 < α) (ht : 0 < t)
    (hx2 : x + α * t ∈ Icc a' b') (hy2 : y + t ∈ Icc a' b') :
    let m := (x + y) / 2
    let γ := (α + 1) / 2
    (α + 1) ^ 2 / 2 * ((logD F (m + γ * t) - logD F m) / (γ * t)) ≤
      (deriv F b' / deriv F a') * (α ^ 2 * ((logD F (x + α * t) - logD F x) / (α * t)) + K) := by
  intro m γ
  have hmas := master_logD_diff_le hR (hsub hx) (hsub hy) hα zero_lt_one ht
    (hsub hx2) (by simpa only [one_mul] using hsub hy2)
  simp only [one_mul] at hmas
  obtain ⟨hqx_lo, hqx_hi⟩ := mvt_quotient_bounds hR hsub hx hα ht hx2
  obtain ⟨hqy_lo, hqy_hi⟩ := mvt_quotient_bounds hR hsub hy zero_lt_one ht
    (by simpa only [one_mul] using hy2)
  simp only [one_mul, mul_one] at hqy_lo hqy_hi
  have hL_mono := hR.monotoneOn_logD
  have hsl_m_nn : 0 ≤ (logD F (m + γ * t) - logD F m) / (γ * t) :=
    div_nonneg (sub_nonneg.mpr (hL_mono
      (hsub ⟨by dsimp only [m]; linarith [hx.1, hy.1], by dsimp only [m]; linarith [hx.2, hy.2]⟩)
      (hsub ⟨by dsimp only [m, γ]; linarith [hx2.1, hy2.1],
        by dsimp only [m, γ]; linarith [hx2.2, hy2.2]⟩)
      (le_add_of_nonneg_right (by positivity)))) (by positivity)
  have hsl_x_nn : 0 ≤ (logD F (x + α * t) - logD F x) / (α * t) :=
    div_nonneg (sub_nonneg.mpr (hL_mono (hsub hx) (hsub hx2)
      (le_add_of_nonneg_right (by positivity)))) (by positivity)
  have hsl_y_nn : 0 ≤ (logD F (y + t) - logD F y) / t :=
    div_nonneg (sub_nonneg.mpr (hL_mono (hsub hy) (hsub hy2) (by linarith))) ht.le
  have hsl_y_le : (logD F (y + t) - logD F y) / t ≤ K := by
    have hd := hK.le_add_mul hy2 hy
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht] at hd
    exact (div_le_iff₀ ht).mpr (by linarith)
  have hR_nn : 0 ≤ deriv F b' / deriv F a' :=
    div_nonneg (hR.2.2.2.2.1 _ (hsub ⟨hx.1.trans hx.2, le_rfl⟩)).le
      (hR.2.2.2.2.1 _ (hsub ⟨le_rfl, hx.1.trans hx.2⟩)).le
  have hlhs : (α + 1) ^ 2 / 2 * ((logD F (m + γ * t) - logD F m) / (γ * t)) ≤
      ((F (x + α * t) - F x) / (deriv F x * t) + (F (y + t) - F y) / (deriv F y * t)) *
        γ * ((logD F (m + γ * t) - logD F m) / (γ * t)) := by
    rw [show (α + 1) ^ 2 / 2 = (α + 1) * γ by dsimp only [γ]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add hqx_lo hqy_lo) (by positivity)) hsl_m_nn
  have h1 : (F (x + α * t) - F x) / (deriv F x * t) * α ≤ (deriv F b' / deriv F a') * α ^ 2 :=
    (mul_le_mul_of_nonneg_right hqx_hi hα.le).trans (by ring_nf; exact le_rfl)
  have hrhs1 : (F (x + α * t) - F x) / (deriv F x * t) * α *
        ((logD F (x + α * t) - logD F x) / (α * t)) ≤
      (deriv F b' / deriv F a') * (α ^ 2 * ((logD F (x + α * t) - logD F x) / (α * t))) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hsl_x_nn
  have hrhs2 := mul_le_mul hqy_hi hsl_y_le hsl_y_nn hR_nn
  linarith [hlhs.trans hmas]

private lemma midpoint_right_slope_lt_of_slope_lt {I : Set ℝ} {F : ℝ → ℝ}
    (hR : HasFirstOrderReg I F) {a' b' r : ℝ} (hr : 0 < r) (hsub : Icc a' b' ⊆ I) {K : ℝ≥0}
    (hK : LipschitzOnWith K (logD F) (Icc a' b')) {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    let R := deriv F b' / deriv F a'
    let α := 2 * R * (1 + K) / ε + 1
    let δ₁ := min r (min (α * r) (2 * α * δ₀ / (α + 1)))
    (a' < b' → 0 < α ∧ 0 < δ₁) ∧
      ∀ {x y s : ℝ}, a' + r ≤ x → x ≤ b' - r → a' + r ≤ y → y ≤ b' - r →
        s ∈ Ioo 0 δ₁ → (logD F (x + s) - logD F x) / s < 1 / α ^ 2 →
        let u := (α + 1) / (2 * α) * s
        u ∈ Ioo 0 δ₀ ∧ (x + y) / 2 + u ∈ I ∧
          (logD F ((x + y) / 2 + u) - logD F ((x + y) / 2)) / u < ε := by
  intro R α δ₁
  have hR_pos_of : a' < b' → 0 < R := fun hab ↦
    div_pos (hR.2.2.2.2.1 _ (hsub ⟨hab.le, le_rfl⟩)) (hR.2.2.2.2.1 _ (hsub ⟨le_rfl, hab.le⟩))
  refine ⟨fun hab ↦ ?_, fun {x y s} hx1 hx2 hy1 hy2 hs hsl_lt ↦ ?_⟩
  · have := hR_pos_of hab; have : 0 < α := by dsimp only [α]; positivity
    exact ⟨this, by dsimp only [δ₁]; positivity⟩
  · have hRp : 0 < R := hR_pos_of (by linarith)
    have hα : 0 < α := by dsimp only [α]; positivity
    set X := 2 * R * (1 + K) / ε
    have hX : 0 < X := by dsimp only [X]; positivity
    have hα_sq : X < (α + 1) ^ 2 := by change X < (X + 1 + 1) ^ 2; nlinarith
    set t := s / α; set γ := (α + 1) / 2
    have ht_pos : 0 < t := div_pos hs.1 hα
    have hs_lt_r : s < r := hs.2.trans_le (min_le_left _ _)
    have ht_lt_r : t < r := (div_lt_iff₀ hα).mpr
      (by linarith [hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))])
    have hu_eq : (α + 1) / (2 * α) * s = γ * t := by dsimp only [γ, t]; field_simp [hα.ne']
    have hgt_lt : γ * t < δ₀ := by
      have hs3 := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [← hu_eq, show (α + 1) / (2 * α) * s = (α + 1) * s / (2 * α) by ring,
        div_lt_iff₀ (by positivity)]
      linarith [(lt_div_iff₀ (by positivity : 0 < α + 1)).mp hs3]
    have hαt : α * t = s := mul_div_cancel₀ s hα.ne'
    have hx2_ab : x + α * t ∈ Icc a' b' := by rw [hαt]; exact ⟨by linarith [hs.1], by linarith⟩
    have hy2_ab : y + t ∈ Icc a' b' := ⟨by linarith, by linarith⟩
    have hstep := midpoint_slope_le_of_subinterval hR hsub hK
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hα ht_pos hx2_ab hy2_ab
    rw [hαt] at hstep
    have hα2_sl : α ^ 2 * ((logD F (x + s) - logD F x) / s) < 1 := by
      simpa only [mul_one_div_cancel (sq_pos_of_pos hα).ne'] using
        mul_lt_mul_of_pos_left hsl_lt (sq_pos_of_pos hα)
    have hrhs_lt : R * (α ^ 2 * ((logD F (x + s) - logD F x) / s) + K) < (α + 1) ^ 2 / 2 * ε := by
      have h1 := mul_lt_mul_of_pos_left (show α ^ 2 * ((logD F (x + s) - logD F x) / s) + K <
        1 + K by linarith) hRp
      have h2 : R * (1 + K) = ε * X / 2 := by dsimp only [X]; field_simp
      nlinarith
    have hm2_I : (x + y) / 2 + γ * t ∈ I := by
      rw [show (x + y) / 2 + γ * t = (x + s + (y + t)) / 2 by rw [← hαt]; dsimp only [γ]; ring]
      exact hsub ⟨by linarith [hx2_ab.1, hy2_ab.1, hαt], by linarith [hx2_ab.2, hy2_ab.2, hαt]⟩
    rw [hu_eq]
    exact ⟨⟨by positivity, hgt_lt⟩, hm2_I,
      lt_of_mul_lt_mul_left (hstep.trans_lt hrhs_lt) (by positivity)⟩

private def HasZeroRightSlope (L : ℝ → ℝ) (I : Set ℝ) (z : ℝ) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∃ s ∈ Ioo 0 δ, z + s ∈ I ∧ (L (z + s) - L z) / s < ε

private lemma hasZeroRightSlope_midpoint {I : Set ℝ} {F : ℝ → ℝ} (hR : HasFirstOrderReg I F)
    {x₀ y : ℝ} (hx₀ : x₀ ∈ I) (hy : y ∈ I) (hz₀ : HasZeroRightSlope (logD F) I x₀) :
    HasZeroRightSlope (logD F) I ((x₀ + y) / 2) := by
  obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hR.1 hR.2.1
    (min_rec' (· ∈ I) hx₀ hy) (max_rec' (· ∈ I) hx₀ hy) 1 zero_lt_one
  simp only [one_mul] at hsub
  have hab_lt : min x₀ y - r < max x₀ y + r := by linarith [min_le_max (a := x₀) (b := y)]
  obtain ⟨⟨K, hK_u⟩, _⟩ := exists_lipschitzOnWith_and_ac hR.1 (locallyLipschitzOn_logD hR)
    (hsub ⟨le_rfl, hab_lt.le⟩) (hsub ⟨hab_lt.le, le_rfl⟩)
  rw [uIcc_of_le hab_lt.le] at hK_u
  intro ε hε δ hδ
  have hcore := midpoint_right_slope_lt_of_slope_lt hR hr hsub hK_u hε hδ
  obtain ⟨hα, hδ₁⟩ := hcore.1 hab_lt
  obtain ⟨s, hs_mem, _, hsl_x⟩ := hz₀ _ (div_pos zero_lt_one (sq_pos_of_pos hα)) _ hδ₁
  obtain ⟨hu_mem, hm_I, hsl_m⟩ := hcore.2 (x := x₀) (y := y)
    (by linarith [min_le_left x₀ y]) (by linarith [le_max_left x₀ y])
    (by linarith [min_le_right x₀ y]) (by linarith [le_max_right x₀ y]) hs_mem hsl_x
  exact ⟨_, hu_mem, hm_I, hsl_m⟩

private lemma hasZeroRightSlope_all_of_exists {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_open : IsOpen I) {L : ℝ → ℝ}
    (hmid : ∀ x ∈ I, ∀ y ∈ I, HasZeroRightSlope L I x → HasZeroRightSlope L I ((x + y) / 2))
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hz₀ : HasZeroRightSlope L I x₀) :
    ∀ w ∈ I, HasZeroRightSlope L I w := by
  intro w hw
  obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hI_conv hI_open
    (min_rec' (· ∈ I) hx₀ hw) (max_rec' (· ∈ I) hx₀ hw) 1 zero_lt_one
  simp only [one_mul] at hsub
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * |w - x₀| / r)
  set M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hstep_le : |w - x₀| / M ≤ r / 2 := by
    rw [div_le_div_iff₀ hM_pos zero_lt_two]
    linarith [(div_lt_iff₀ hr).mp (hN_gt.trans_le (show (N : ℝ) ≤ M by dsimp only [M]; linarith))]
  let z : ℕ → ℝ := fun k ↦ x₀ + (k : ℝ) / M * (w - x₀)
  have hz_ab : ∀ k ≤ N + 1, z k ∈ Icc (min x₀ w) (max x₀ w) := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hk
    have hkM : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hM_pos).mpr hk_le⟩
    rw [show z k = (1 - (k : ℝ) / M) * x₀ + ((k : ℝ) / M) * w by dsimp only [z]; ring]
    exact (convex_Icc _ _) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      (sub_nonneg.mpr hkM.2) hkM.1 (sub_add_cancel _ _)
  have hind : ∀ k ≤ N + 1, HasZeroRightSlope L I (z k) := by
    intro k hk; induction k with
    | zero => simpa only [z, Nat.cast_zero, zero_div, zero_mul, add_zero] using hz₀
    | succ k ih =>
      have hk_le := Nat.le_of_succ_le hk
      have hdiff : |z (k + 1) - z k| ≤ r / 2 := by
        rw [show z (k + 1) - z k = (w - x₀) / M by dsimp only [z]; push_cast; ring,
          abs_div, abs_of_pos hM_pos]
        exact hstep_le
      have hz1 := hz_ab (k + 1) hk; have habs := abs_le.mp hdiff
      rw [show z (k + 1) = (z k + (2 * z (k + 1) - z k)) / 2 by ring]
      exact hmid (z k) (hsub ⟨by linarith [(hz_ab k hk_le).1], by linarith [(hz_ab k hk_le).2]⟩)
        (2 * z (k + 1) - z k)
        (hsub ⟨by linarith [hz1.1, habs.1], by linarith [hz1.2, habs.2]⟩) (ih hk_le)
  have hzM : z (N + 1) = w := by
    dsimp only [z]; push_cast
    rw [show (N : ℝ) + 1 = M from rfl, div_self hM_pos.ne', one_mul, add_sub_cancel]
  exact hzM ▸ hind (N + 1) le_rfl

private lemma eq_on_of_hasZeroRightSlope {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {L : ℝ → ℝ} (hL_mono : MonotoneOn L I) (hL_loc : LocallyLipschitzOn I L)
    (hz : ∀ w ∈ I, HasZeroRightSlope L I w) :
    ∀ a ∈ I, ∀ b ∈ I, L a = L b := by
  intro a ha b hb
  obtain ⟨_, hAC⟩ := exists_lipschitzOnWith_and_ac hI_conv hL_loc ha hb
  have hsub : uIcc a b ⊆ I :=
    hI_conv.ordConnected.out (min_rec' (· ∈ I) ha hb) (max_rec' (· ∈ I) ha hb)
  have hae_zero : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt L 0 x := by
    filter_upwards [hAC.ae_differentiableAt] with x hx hx_mem
    have hxI : x ∈ I := hsub hx_mem
    have hd : HasDerivAt L (deriv L x) x := (hx hx_mem).hasDerivAt
    have hsl : Tendsto (fun s ↦ (L (x + s) - L x) / s) (𝓝[>] 0) (𝓝 (deriv L x)) := by
      simpa only [one_mul] using tendsto_right_slope_of_hasDerivAt zero_lt_one hd
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI_open x hxI
    have hnn : 0 ≤ deriv L x := ge_of_tendsto hsl <| by
      filter_upwards [Ioo_mem_nhdsGT hr] with s ⟨hs_pos, hs_lt⟩
      exact div_nonneg (sub_nonneg.mpr (hL_mono hxI
        (hball (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith⟩)) (by linarith)))
        hs_pos.le
    have hnp : deriv L x ≤ 0 := by
      by_contra! hpos
      have hev := hsl.eventually (Ioi_mem_nhds (half_lt_self hpos))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_gt⟩ := hev
      obtain ⟨s, ⟨hs_pos, hs_lt⟩, _, hs_lt_eps⟩ := hz x hxI (deriv L x / 2) (half_pos hpos) δ hδ
      linarith [hδ_gt (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt) hs_pos]
    rwa [le_antisymm hnp hnn] at hd
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hae_zero
  exact (hC a left_mem_uIcc).trans (hC b right_mem_uIcc).symm

/-! ### 3. Nonconstant Branch: Uniform Lower Slope Bound, Steklov Concavity, and `C^2` Upgrade -/

private def HasNonconstReg (I : Set ℝ) (F : ℝ → ℝ) : Prop :=
  HasFirstOrderReg I F ∧ ∀ z ∈ I, ¬ HasZeroRightSlope (logD F) I z

private lemma exists_pos_lower_bound_right_slope {I : Set ℝ} {F : ℝ → ℝ} (hN : HasNonconstReg I F)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ I) (hb : b ∈ I) :
    ∃ c > 0, ∃ δ > 0, ∀ x ∈ Icc a b, ∀ s ∈ Ioo 0 δ,
      c ≤ (logD F (x + s) - logD F x) / s := by
  obtain ⟨hR, hno_zero⟩ := hN
  obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hR.1 hR.2.1 ha hb 2 (by norm_num)
  have hab_lt : a - 2 * r < b + 2 * r := by linarith
  obtain ⟨⟨K, hK_u⟩, _⟩ := exists_lipschitzOnWith_and_ac hR.1 (locallyLipschitzOn_logD hR)
    (hsub ⟨le_rfl, hab_lt.le⟩) (hsub ⟨hab_lt.le, le_rfl⟩)
  rw [uIcc_of_le hab_lt.le] at hK_u
  have hloc : ∀ z ∈ Icc a b, ∃ cz > (0 : ℝ), ∃ δz > (0 : ℝ),
      ∀ x ∈ ball z r, ∀ s ∈ Ioo 0 δz, cz ≤ (logD F (x + s) - logD F x) / s := fun z hz ↦ by
    have hnz := hno_zero z (hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    simp only [HasZeroRightSlope, gt_iff_lt, not_forall, not_exists, not_and, not_lt] at hnz
    obtain ⟨εz, hεz, δ₀, hδ₀, hge_z⟩ := hnz
    have hcore := midpoint_right_slope_lt_of_slope_lt hR hr hsub hK_u hεz hδ₀
    obtain ⟨hα, hδ₁⟩ := hcore.1 hab_lt
    refine ⟨_, div_pos zero_lt_one (sq_pos_of_pos hα), _, hδ₁, fun x hx_ball s hs ↦ ?_⟩
    by_contra! hsl_lt
    rw [Real.ball_eq_Ioo] at hx_ball
    obtain ⟨hu_mem, hm_I, hsl_m⟩ := hcore.2 (x := x) (y := 2 * z - x)
      (by linarith [hz.1, hx_ball.1]) (by linarith [hz.2, hx_ball.2])
      (by linarith [hz.1, hx_ball.2]) (by linarith [hz.2, hx_ball.1]) hs hsl_lt
    rw [show (x + (2 * z - x)) / 2 = z by ring] at hm_I hsl_m
    linarith [hge_z _ hu_mem hm_I]
  choose! cz hcz δz hδz hbound using hloc
  obtain ⟨T, hT_sub, hT_cov⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc a b) (fun z ↦ ball z r)
    (fun z _ ↦ ball_mem_nhds z hr)
  obtain ⟨z₀, hz₀T, _⟩ := mem_iUnion₂.mp (hT_cov ⟨le_rfl, hab⟩)
  have hT_ne : T.Nonempty := ⟨z₀, hz₀T⟩
  refine ⟨T.inf' hT_ne cz, (Finset.lt_inf'_iff hT_ne).mpr fun z hz ↦ hcz z (hT_sub z hz),
    T.inf' hT_ne δz, (Finset.lt_inf'_iff hT_ne).mpr fun z hz ↦ hδz z (hT_sub z hz),
    fun x hx s hs ↦ ?_⟩
  obtain ⟨z, hzT, hx_ball⟩ := mem_iUnion₂.mp (hT_cov hx)
  exact (Finset.inf'_le cz hzT).trans
    (hbound z (hT_sub z hzT) x hx_ball s ⟨hs.1, hs.2.trans_le (Finset.inf'_le δz hzT)⟩)

private lemma subinterval_deriv_logD_bounds {I : Set ℝ} {F : ℝ → ℝ} (hN : HasNonconstReg I F)
    {a' b' : ℝ} (hab' : a' < b') (hsub : Icc a' b' ⊆ I) :
    ∃ c > 0, ∃ K : ℝ≥0, 0 < (K : ℝ) ∧ LipschitzOnWith K (logD F) (Icc a' b') ∧
      AbsolutelyContinuousOnInterval (logD F) a' b' ∧
      (∀ z ∈ Ioo a' b', DifferentiableAt ℝ (logD F) z →
        c ≤ deriv (logD F) z ∧ deriv (logD F) z ≤ K) ∧
      (∀ z ∈ Ioo a' b', 0 ≤ (deriv (logD F) z)⁻¹ ∧ (deriv (logD F) z)⁻¹ ≤ c⁻¹) := by
  obtain ⟨c, hc, δ, hδ, hlow⟩ := exists_pos_lower_bound_right_slope hN hab'.le
    (hsub ⟨le_rfl, hab'.le⟩) (hsub ⟨hab'.le, le_rfl⟩)
  obtain ⟨⟨K, hK_u⟩, hAC⟩ := exists_lipschitzOnWith_and_ac hN.1.1 (locallyLipschitzOn_logD hN.1)
    (hsub ⟨le_rfl, hab'.le⟩) (hsub ⟨hab'.le, le_rfl⟩)
  rw [uIcc_of_le hab'.le] at hK_u
  have hK_pos : 0 < (K : ℝ) := by
    let s := min (δ / 2) ((b' - a') / 2)
    have hs : 0 < s := lt_min (half_pos hδ) (by linarith)
    have hsl := hlow a' ⟨le_rfl, hab'.le⟩ s ⟨hs, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
    have hd := hK_u.le_add_mul (x := a' + s)
      ⟨by linarith, by linarith [min_le_right (δ / 2) ((b' - a') / 2)]⟩ (y := a') ⟨le_rfl, hab'.le⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs] at hd
    exact hc.trans_le (hsl.trans ((div_le_iff₀ hs).mpr (by linarith)))
  have hdiff : ∀ z ∈ Ioo a' b', DifferentiableAt ℝ (logD F) z →
      c ≤ deriv (logD F) z ∧ deriv (logD F) z ≤ K := fun z hz hdz ↦ by
    have hsl : Tendsto (fun s ↦ (logD F (z + s) - logD F z) / s) (𝓝[>] 0)
        (𝓝 (deriv (logD F) z)) := by
      simpa only [one_mul] using tendsto_right_slope_of_hasDerivAt zero_lt_one hdz.hasDerivAt
    have hη : 0 < min δ (b' - z) := lt_min hδ (sub_pos.mpr hz.2)
    refine ⟨ge_of_tendsto hsl ?_, le_of_tendsto hsl ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hη] with s ⟨hs_pos, hs_lt⟩
      exact hlow z ⟨hz.1.le, hz.2.le⟩ s ⟨hs_pos, hs_lt.trans_le (min_le_left _ _)⟩
    · filter_upwards [Ioo_mem_nhdsGT hη] with s ⟨hs_pos, hs_lt⟩
      have hd := hK_u.le_add_mul (x := z + s)
        ⟨by linarith [hz.1], by linarith [hs_lt.trans_le (min_le_right _ _)]⟩
        (y := z) ⟨hz.1.le, hz.2.le⟩
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hs_pos] at hd
      exact (div_le_iff₀ hs_pos).mpr (by linarith)
  refine ⟨c, hc, K, hK_pos, hK_u, hAC, hdiff, fun z hz ↦ ?_⟩
  by_cases hdz : DifferentiableAt ℝ (logD F) z
  · exact ⟨inv_nonneg.mpr (hc.le.trans (hdiff z hz hdz).1), inv_anti₀ hc (hdiff z hz hdz).1⟩
  · rw [deriv_zero_of_not_differentiableAt hdz, inv_zero]; exact ⟨le_rfl, inv_nonneg.mpr hc.le⟩

private lemma intervalIntegrable_inv_deriv_logD {I : Set ℝ} {F : ℝ → ℝ} (hN : HasNonconstReg I F)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    IntervalIntegrable (fun z ↦ (deriv (logD F) z)⁻¹) volume u v := by
  obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hN.1.1 hN.1.2.1
    (min_rec' (· ∈ I) hu hv) (max_rec' (· ∈ I) hu hv) 1 zero_lt_one
  simp only [one_mul] at hsub
  obtain ⟨c, _, _, _, _, _, _, hbds⟩ := subinterval_deriv_logD_bounds hN
    (by linarith [min_le_max (a := u) (b := v)]) hsub
  rw [intervalIntegrable_iff]
  refine (intervalIntegrable_iff.mp (intervalIntegrable_const (c := c⁻¹) (a := u) (b := v))).mono'
    (measurable_deriv (logD F)).inv.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_uIoc fun z hz ↦ ?_
  have hzu := uIoc_subset_uIcc hz
  obtain ⟨h0, hle⟩ := hbds z ⟨by linarith [hzu.1], by linarith [hzu.2]⟩
  rwa [Real.norm_of_nonneg h0]

private lemma midpoint_le_inv_deriv_logD_of_diff {I : Set ℝ} {F : ℝ → ℝ} (hN : HasNonconstReg I F)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hdx : DifferentiableAt ℝ (logD F) x)
    (hdy : DifferentiableAt ℝ (logD F) y) (hdm : DifferentiableAt ℝ (logD F) ((x + y) / 2)) :
    ((deriv (logD F) x)⁻¹ + (deriv (logD F) y)⁻¹) / 2 ≤ (deriv (logD F) ((x + y) / 2))⁻¹ := by
  have hR := hN.1
  let m := (x + y) / 2
  have hm : m ∈ I := avg_mem_convex hR.1 hx hy
  have hpos_d : ∀ z ∈ I, DifferentiableAt ℝ (logD F) z → 0 < deriv (logD F) z := fun z hz hdz ↦ by
    obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hR.1 hR.2.1 hz hz 1 zero_lt_one
    simp only [one_mul] at hsub
    obtain ⟨c, hc, _, _, _, _, hdiff, _⟩ := subinterval_deriv_logD_bounds hN (by linarith) hsub
    exact hc.trans_le (hdiff z ⟨by linarith, by linarith⟩ hdz).1
  have hlx := hpos_d x hx hdx; have hly := hpos_d y hy hdy; have hlm := hpos_d m hm hdm
  set α := (deriv (logD F) x)⁻¹; set β := (deriv (logD F) y)⁻¹; set γ := (α + β) / 2
  have hα : 0 < α := inv_pos.mpr hlx; have hβ : 0 < β := inv_pos.mpr hly
  have hγ : 0 < γ := by positivity
  have hq_lim : ∀ {z c : ℝ}, z ∈ I → 0 < c →
      Tendsto (fun t ↦ (F (z + c * t) - F z) / (deriv F z * t)) (𝓝[>] 0) (𝓝 c) := by
    intro z c hz hc
    have hdF : DifferentiableAt ℝ F z :=
      (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hR.2.1).mp hR.2.2.2.1).1 z hz)
        |>.differentiableAt (hR.2.1.mem_nhds hz)
    have h1 := (tendsto_right_slope_of_hasDerivAt hc hdF.hasDerivAt).const_mul (c / deriv F z)
    rw [div_mul_cancel₀ _ (hR.2.2.2.2.1 z hz).ne'] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    field_simp [(hR.2.2.2.2.1 z hz).ne', hc.ne', ht.ne']
  obtain ⟨rx, hrx, hbx⟩ := Metric.isOpen_iff.mp hR.2.1 x hx
  obtain ⟨ry, hry, hby⟩ := Metric.isOpen_iff.mp hR.2.1 y hy
  have hlim_ineq : (α + β) * γ * deriv (logD F) m ≤
      α * α * deriv (logD F) x + β * β * deriv (logD F) y := by
    refine le_of_tendsto_of_tendsto
      ((((hq_lim hx hα).add (hq_lim hy hβ)).mul_const γ).mul
        (tendsto_right_slope_of_hasDerivAt hγ hdm.hasDerivAt))
      ((((hq_lim hx hα).mul_const α).mul (tendsto_right_slope_of_hasDerivAt hα hdx.hasDerivAt)).add
        (((hq_lim hy hβ).mul_const β).mul (tendsto_right_slope_of_hasDerivAt hβ hdy.hasDerivAt))) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hrx hα) (div_pos hry hβ))] with t ⟨ht_p, ht_lt⟩
    exact master_logD_diff_le hR hx hy hα hβ ht_p
      (hbx (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [mul_pos hα ht_p],
        by linarith [(lt_div_iff₀' hα).mp (ht_lt.trans_le (min_le_left _ _))]⟩))
      (hby (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [mul_pos hβ ht_p],
        by linarith [(lt_div_iff₀' hβ).mp (ht_lt.trans_le (min_le_right _ _))]⟩))
  rw [show α * α * deriv (logD F) x + β * β * deriv (logD F) y = α + β by
    dsimp only [α, β]; field_simp [hlx.ne', hly.ne']] at hlim_ineq
  rw [inv_eq_one_div, le_div_iff₀ hlm]
  exact le_of_mul_le_mul_left (by linarith : (α + β) * (γ * deriv (logD F) m) ≤ (α + β) * 1)
    (by positivity)

private noncomputable def steklovAvg (ρ : ℝ → ℝ) (δ z : ℝ) : ℝ :=
  δ⁻¹ * ∫ u in z..(z + δ), ρ u

private lemma steklovAvg_concaveOn {I : Set ℝ} {F : ℝ → ℝ} (hN : HasNonconstReg I F)
    {δ : ℝ} (hδ : 0 < δ) :
    ConcaveOn ℝ {z ∈ I | z + δ ∈ I} (steklovAvg (fun z ↦ (deriv (logD F) z)⁻¹) δ) := by
  let ρ := fun z ↦ (deriv (logD F) z)⁻¹
  let Iδ := {z ∈ I | z + δ ∈ I}
  have hIδ_conv : Convex ℝ Iδ := fun x hx y hy a b ha hb hab ↦
    ⟨hN.1.1 hx.1 hy.1 ha hb hab, by
      rw [show a • x + b • y + δ = a • (x + δ) + b • (y + δ) by
        simp only [smul_eq_mul]; linear_combination δ * hab.symm]
      exact hN.1.1 hx.2 hy.2 ha hb hab⟩
  have hρ_int : ∀ u ∈ I, ∀ v ∈ I, IntervalIntegrable ρ volume u v :=
    fun _ hu _ hv ↦ intervalIntegrable_inv_deriv_logD hN hu hv
  have hcont : ContinuousOn (steklovAvg ρ δ) Iδ := fun z₀ hz₀ ↦ by
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hN.1.1 hN.1.2.1 hz₀.1 hz₀.2 1 zero_lt_one
    simp only [one_mul] at hsub
    have hab' : z₀ - r ≤ z₀ + δ + r := by linarith
    have ha' : z₀ - r ∈ I := hsub ⟨le_rfl, hab'⟩
    let G : ℝ → ℝ := fun w ↦ ∫ u in (z₀ - r)..w, ρ u
    have hG_cont : ContinuousOn G (Icc (z₀ - r) (z₀ + δ + r)) := by
      have hint := hρ_int _ ha' _ (hsub ⟨hab', le_rfl⟩)
      have hc := (hint.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_of_le hab']; exact ⟨le_rfl, hab'⟩)).continuousOn
      rwa [uIcc_of_le hab'] at hc
    have hG_at : ∀ w : ℝ, z₀ - r < w → w < z₀ + δ + r → ContinuousAt G w := fun w hw1 hw2 ↦
      (hG_cont w ⟨hw1.le, hw2.le⟩).continuousAt (Icc_mem_nhds hw1 hw2)
    have hG_z₀δ : ContinuousAt (fun z ↦ G (z + δ)) z₀ :=
      (hG_at (z₀ + δ) (by linarith) (by linarith)).comp (f := fun z ↦ z + δ)
        (Continuous.continuousAt (by fun_prop))
    have hdiff_at : ContinuousAt (fun z ↦ δ⁻¹ * (G (z + δ) - G z)) z₀ :=
      (continuousAt_const (y := δ⁻¹)).mul (hG_z₀δ.sub (hG_at z₀ (by linarith) (by linarith)))
    refine hdiff_at.congr ?_
    filter_upwards [Ioo_mem_nhds (show z₀ - r < z₀ by linarith)
      (show z₀ < z₀ + r by linarith)] with z hz
    simp only [steklovAvg, G, intervalIntegral.integral_interval_sub_left
      (hρ_int _ ha' (z + δ) (hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩))
      (hρ_int _ ha' z (hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩))]
  suffices hneg : ConvexOn ℝ Iδ (fun z ↦ -steklovAvg ρ δ z) from
    hneg.neg.congr fun z _ ↦ neg_neg _
  refine TauCeti.convexOn_of_midpoint hIδ_conv hcont.neg.upperSemicontinuousOn fun x hx y hy ↦ ?_
  let m := (x + y) / 2
  rw [show midpoint ℝ x y = m by rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]; ring]
  have hm : m ∈ Iδ := ⟨avg_mem_convex hN.1.1 hx.1 hy.1, by
    rw [show m + δ = (x + δ + (y + δ)) / 2 by dsimp only [m]; ring]
    exact avg_mem_convex hN.1.1 hx.2 hy.2⟩
  have hae_shift : ∀ z ∈ Iδ, ∀ᵐ s, s ∈ Icc 0 δ → DifferentiableAt ℝ (logD F) (z + s) := by
    intro z hz
    obtain ⟨⟨K, hK⟩, _⟩ := exists_lipschitzOnWith_and_ac hN.1.1 (locallyLipschitzOn_logD hN.1)
      hz.1 hz.2
    rw [uIcc_of_le (by linarith)] at hK
    have hK_sh : LipschitzOnWith K (fun s ↦ logD F (z + s)) (uIcc 0 δ) := by
      rw [uIcc_of_le hδ.le]
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
      simpa only [dist_add_left] using hK.dist_le_mul (z + s₁)
        ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩ (z + s₂)
        ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
    filter_upwards [hK_sh.absolutelyContinuousOnInterval.ae_differentiableAt] with s hs hs_mem
    have hds : DifferentiableAt ℝ (fun t ↦ logD F (z + t)) ((z + s) - z) := by
      simpa only [add_sub_cancel_left] using hs (by rwa [uIcc_of_le hδ.le])
    have hcomp := hds.comp (z + s) (differentiableAt_id.sub_const z)
    have hfun : ((fun t ↦ logD F (z + t)) ∘ fun y ↦ id y - z) = logD F := by
      ext u; simp [add_sub_cancel]
    rwa [hfun] at hcomp
  have hint_sh : ∀ z ∈ Iδ, IntervalIntegrable (fun s ↦ ρ (z + s)) volume 0 δ := fun z hz ↦ by
    simpa only [sub_self, add_sub_cancel_left] using (hρ_int z hz.1 (z + δ) hz.2).comp_add_left z
  have hae_mid : (fun s ↦ (ρ (x + s) + ρ (y + s)) / 2) ≤ᵐ[volume.restrict (Icc 0 δ)]
      fun s ↦ ρ (m + s) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_shift x hx, hae_shift y hy, hae_shift m hm] with s hsx hsy hsm hs_mem
    have hm_s_eq : (x + s + (y + s)) / 2 = m + s := by dsimp only [m]; ring
    simpa only [ρ, hm_s_eq] using midpoint_le_inv_deriv_logD_of_diff hN
      (hN.1.1.ordConnected.out hx.1 hx.2 ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩)
      (hN.1.1.ordConnected.out hy.1 hy.2 ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩)
      (hsx hs_mem) (hsy hs_mem) (hm_s_eq.symm ▸ hsm hs_mem)
  have hint_le := intervalIntegral.integral_mono_ae_restrict hδ.le
    (((hint_sh x hx).add (hint_sh y hy)).div_const 2) (hint_sh m hm) hae_mid
  have hrew : ∀ z : ℝ, ∫ u in z..(z + δ), ρ u = ∫ s in (0 : ℝ)..δ, ρ (z + s) := fun z ↦ by
    simpa only [add_zero] using (intervalIntegral.integral_comp_add_left ρ z (a := 0) (b := δ)).symm
  rw [show ∫ s in (0 : ℝ)..δ, (ρ (x + s) + ρ (y + s)) / 2 =
      ((∫ s in (0 : ℝ)..δ, ρ (x + s)) + ∫ s in (0 : ℝ)..δ, ρ (y + s)) / 2 by
    simp only [div_eq_inv_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint_sh x hx) (hint_sh y hy)],
    ← hrew x, ← hrew y, ← hrew m] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hδ.le)
  simp only [steklovAvg] at hmul ⊢; linarith

private lemma steklovAvg_bounds_and_lipschitz {I : Set ℝ} {F : ℝ → ℝ} (hN : HasNonconstReg I F)
    {z₀ : ℝ} (hz₀ : z₀ ∈ I) :
    let ρ := fun z ↦ (deriv (logD F) z)⁻¹
    ∃ r > 0, ∃ lo > 0, ∃ K_lip : ℝ≥0,
      Icc (z₀ - 3 * r) (z₀ + 3 * r) ⊆ I ∧
      ∀ δ ∈ Ioo 0 r,
        (∀ z ∈ Ioo (z₀ - 2 * r) (z₀ + 2 * r), lo ≤ steklovAvg ρ δ z) ∧
        LipschitzOnWith K_lip (steklovAvg ρ δ) (Ioo (z₀ - r) (z₀ + r)) := by
  intro ρ
  obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hN.1.1 hN.1.2.1 hz₀ hz₀ 3 (by norm_num)
  have hab' : z₀ - 3 * r < z₀ + 3 * r := by linarith
  obtain ⟨c, hc, K, hK_pos, _, hAC, hdiff, hbds_all⟩ := subinterval_deriv_logD_bounds hN hab' hsub
  refine ⟨r, hr, (K : ℝ)⁻¹, inv_pos.mpr hK_pos, (2 * c⁻¹ / r).toNNReal, hsub, fun δ hδ ↦ ?_⟩
  have hbds_δ : ∀ z ∈ Ioo (z₀ - 2 * r) (z₀ + 2 * r),
      (K : ℝ)⁻¹ ≤ steklovAvg ρ δ z ∧ steklovAvg ρ δ z ≤ c⁻¹ := fun z hz ↦ by
    have hint := intervalIntegrable_inv_deriv_logD hN (u := z) (v := z + δ)
      (hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (hsub ⟨by linarith [hz.1, hδ.1], by linarith [hz.2, hδ.2]⟩)
    have h_up := intervalIntegral.integral_mono_on (by linarith [hδ.1]) hint
      (intervalIntegrable_const (c := c⁻¹))
      fun u hu ↦ (hbds_all u ⟨by linarith [hz.1, hu.1], by linarith [hz.2, hδ.2, hu.2]⟩).2
    have h_lo : ∫ _ in z..(z + δ), (K : ℝ)⁻¹ ≤ ∫ u in z..(z + δ), ρ u := by
      refine intervalIntegral.integral_mono_ae_restrict (by linarith [hδ.1])
        intervalIntegrable_const hint ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hAC.ae_differentiableAt] with u hu hu_mem
      have hu_ioo : u ∈ Ioo (z₀ - 3 * r) (z₀ + 3 * r) :=
        ⟨by linarith [hz.1, hu_mem.1], by linarith [hz.2, hδ.2, hu_mem.2]⟩
      have hu_u : u ∈ uIcc (z₀ - 3 * r) (z₀ + 3 * r) := by
        rw [uIcc_of_le hab'.le]; exact Ioo_subset_Icc_self hu_ioo
      exact inv_anti₀ (hc.trans_le (hdiff u hu_ioo (hu hu_u)).1) (hdiff u hu_ioo (hu hu_u)).2
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h_up h_lo
    exact ⟨by simpa only [steklovAvg, inv_mul_cancel_left₀ hδ.1.ne'] using
        mul_le_mul_of_nonneg_left h_lo (inv_nonneg.mpr hδ.1.le),
      by simpa only [steklovAvg, inv_mul_cancel_left₀ hδ.1.ne'] using
        mul_le_mul_of_nonneg_left h_up (inv_nonneg.mpr hδ.1.le)⟩
  refine ⟨fun z hz ↦ (hbds_δ z hz).1, ?_⟩
  have hconc_ball : ConcaveOn ℝ (ball z₀ (2 * r)) (steklovAvg ρ δ) :=
    (steklovAvg_concaveOn hN hδ.1).subset (Real.ball_eq_Ioo z₀ (2 * r) ▸ fun z hz ↦
      ⟨hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        hsub ⟨by linarith [hz.1, hδ.1], by linarith [hz.2, hδ.2]⟩⟩) (convex_ball _ _)
  have hlip := hconc_ball.lipschitzOnWith_of_abs_le hr (M := c⁻¹) fun z hz ↦ by
    obtain ⟨_, hhi⟩ := hbds_δ z (Real.ball_eq_Ioo z₀ (2 * r) ▸ mem_ball.mp hz)
    exact abs_le.mpr ⟨by linarith [inv_pos.mpr hK_pos, inv_pos.mpr hc], hhi⟩
  rwa [show 2 * r - r = r by ring, Real.ball_eq_Ioo] at hlip

private lemma ae_tendsto_steklovAvg {I : Set ℝ} {F : ℝ → ℝ} (hN : HasNonconstReg I F)
    {a' b' r : ℝ} (hab' : a' ≤ b') (hr : 0 < r) (hsub : Icc a' b' ⊆ I) :
    let ρ := fun z ↦ (deriv (logD F) z)⁻¹
    ∀ᵐ w, w ∈ Icc a' (b' - r) → Tendsto (fun δ ↦ steklovAvg ρ δ w) (𝓝[>] 0) (𝓝 (ρ w)) := by
  intro ρ
  have hρ_int : ∀ u ∈ Icc a' b', ∀ v ∈ Icc a' b', IntervalIntegrable ρ volume u v :=
    fun _ hu _ hv ↦ intervalIntegrable_inv_deriv_logD hN (hsub hu) (hsub hv)
  filter_upwards [(hρ_int a' ⟨le_rfl, hab'⟩ b' ⟨hab', le_rfl⟩).ae_hasDerivAt_integral] with w hw hm
  have hw_u : w ∈ uIcc a' b' := by rw [uIcc_of_le hab']; exact ⟨hm.1, by linarith [hm.2]⟩
  have ha_u : a' ∈ uIcc a' b' := by rw [uIcc_of_le hab']; exact ⟨le_rfl, hab'⟩
  refine (tendsto_right_slope_of_hasDerivAt zero_lt_one (hw hw_u a' ha_u)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with δ ⟨_, hδ_lt⟩
  simp only [one_mul, steklovAvg, div_eq_inv_mul,
    intervalIntegral.integral_interval_sub_left
      (hρ_int a' ⟨le_rfl, hab'⟩ (w + δ) ⟨by linarith [hm.1], by linarith [hm.2]⟩)
      (hρ_int a' ⟨le_rfl, hab'⟩ w ⟨hm.1, by linarith [hm.2]⟩)]

private lemma exists_tendsto_steklovAvg_everywhere {I : Set ℝ} {F : ℝ → ℝ}
    (hN : HasNonconstReg I F) :
    let ρ := fun z ↦ (deriv (logD F) z)⁻¹
    ∃ ρtilde : ℝ → ℝ,
      (∀ z ∈ I, Tendsto (fun δ ↦ steklovAvg ρ δ z) (𝓝[>] 0) (𝓝 (ρtilde z))) ∧
      (∀ z ∈ I, 0 < ρtilde z) ∧ ConcaveOn ℝ I ρtilde ∧ ContinuousOn ρtilde I := by
  intro ρ
  have hex_lim : ∀ z ∈ I, ∃ l, Tendsto (fun δ ↦ steklovAvg ρ δ z) (𝓝[>] 0) (𝓝 l) := fun z hz ↦ by
    obtain ⟨r, hr, _, _, K_lip, hsub, hδ_props⟩ := steklovAvg_bounds_and_lipschitz hN hz
    have hae := ae_tendsto_steklovAvg hN (a' := z - 3 * r) (b' := z + 3 * r) (by linarith) hr hsub
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε ↦ ?_⟩
    set η := min (r / 2) (ε / (4 * ((K_lip : ℝ) + 1)))
    have hη : 0 < η := lt_min (half_pos hr) (by positivity)
    have hη_le_r2 : η ≤ r / 2 := min_le_left _ _
    have hex_w : ∃ w ∈ Ioo (z - η) (z + η),
        Tendsto (fun δ ↦ steklovAvg ρ δ w) (𝓝[>] 0) (𝓝 (ρ w)) := by
      by_contra! hnone
      apply (show volume (Ioo (z - η) (z + η)) ≠ 0 by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne')
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with w hw hw_mem
      exact hnone w hw_mem (hw ⟨by linarith [hw_mem.1], by linarith [hw_mem.2]⟩)
    obtain ⟨w, hw_mem, hw_lim⟩ := hex_w
    have hev := hw_lim.eventually (ball_mem_nhds (ρ w) (by positivity : 0 < ε / 4))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := hev
    let δ₀ := min r δ₁
    refine ⟨(fun δ ↦ steklovAvg ρ δ z) '' Ioo 0 δ₀, image_mem_map (Ioo_mem_nhdsGT (lt_min hr hδ₁)),
      ?_⟩
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    have hzw_dist : dist z w < η := by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hw_mem.1], by linarith [hw_mem.2]⟩
    have hlip_bound : ∀ d ∈ Ioo 0 δ₀, dist (steklovAvg ρ d z) (steklovAvg ρ d w) < ε / 4 := by
      intro d hd
      have hlip := (hδ_props d ⟨hd.1, hd.2.trans_le (min_le_left _ _)⟩).2
      have hK1_pos : (0 : ℝ) < (K_lip : ℝ) + 1 := by positivity
      calc dist (steklovAvg ρ d z) (steklovAvg ρ d w)
          ≤ K_lip * dist z w := hlip.dist_le_mul z ⟨by linarith, by linarith⟩
              w ⟨by linarith [hw_mem.1], by linarith [hw_mem.2]⟩
        _ ≤ K_lip * η := mul_le_mul_of_nonneg_left hzw_dist.le K_lip.val_nonneg
        _ < ((K_lip : ℝ) + 1) * η := by nlinarith
        _ ≤ ((K_lip : ℝ) + 1) * (ε / (4 * ((K_lip : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hK1_pos.le
        _ = ε / 4 := by field_simp [hK1_pos.ne']
    have hw_bound : ∀ d ∈ Ioo 0 δ₀, dist (steklovAvg ρ d w) (ρ w) < ε / 4 := fun d hd ↦
      mem_ball.mp (hδ₁_ball (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hd.1]
        exact hd.2.trans_le (min_le_right _ _)) hd.1)
    have h1 := hlip_bound d₁ hd₁; have h2 := hw_bound d₁ hd₁
    have h3 : dist (ρ w) (steklovAvg ρ d₂ w) < ε / 4 := dist_comm (ρ w) _ ▸ hw_bound d₂ hd₂
    have h4 : dist (steklovAvg ρ d₂ w) (steklovAvg ρ d₂ z) < ε / 4 :=
      dist_comm _ (steklovAvg ρ d₂ z) ▸ hlip_bound d₂ hd₂
    linarith [dist_triangle (steklovAvg ρ d₁ z) (steklovAvg ρ d₁ w) (steklovAvg ρ d₂ z),
      dist_triangle (steklovAvg ρ d₁ w) (ρ w) (steklovAvg ρ d₂ z),
      dist_triangle (ρ w) (steklovAvg ρ d₂ w) (steklovAvg ρ d₂ z)]
  classical
  let ρtilde : ℝ → ℝ := fun z ↦ if hz : z ∈ I then (hex_lim z hz).choose else 0
  have hlim : ∀ z ∈ I, Tendsto (fun δ ↦ steklovAvg ρ δ z) (𝓝[>] 0) (𝓝 (ρtilde z)) := fun z hz ↦ by
    simp only [ρtilde, hz, ↓reduceDIte]; exact (hex_lim z hz).choose_spec
  refine ⟨ρtilde, hlim, fun z hz ↦ ?_, ⟨hN.1.1, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun z₀ hz₀ ↦ ?_⟩
  · obtain ⟨r, hr, lo, hlo_pos, _, _, hδ_props⟩ := steklovAvg_bounds_and_lipschitz hN hz
    refine hlo_pos.trans_le (ge_of_tendsto (hlim z hz) ?_)
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    exact (hδ_props δ hδ).1 z ⟨by linarith, by linarith⟩
  · obtain ⟨rx, hrx, hbx⟩ := Metric.isOpen_iff.mp hN.1.2.1 x hx
    obtain ⟨ry, hry, hby⟩ := Metric.isOpen_iff.mp hN.1.2.1 y hy
    refine le_of_tendsto_of_tendsto (((hlim x hx).const_smul a).add ((hlim y hy).const_smul b))
      (hlim (a • x + b • y) (hN.1.1 hx hy ha hb hab)) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hrx hry)] with δ ⟨hδ_pos, hδ_lt⟩
    exact (steklovAvg_concaveOn hN hδ_pos).2
      ⟨hx, hbx (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith,
        by linarith [hδ_lt.trans_le (min_le_left _ _)]⟩)⟩
      ⟨hy, hby (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith,
        by linarith [hδ_lt.trans_le (min_le_right _ _)]⟩)⟩ ha hb hab
  · refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨r, hr, _, _, K_lip, hsub, hδ_props⟩ := steklovAvg_bounds_and_lipschitz hN hz₀
    refine continuousAt_of_locally_lipschitz hr K_lip fun y hy ↦ ?_
    have hy_ioo : y ∈ Ioo (z₀ - r) (z₀ + r) := by rwa [← Real.ball_eq_Ioo]
    refine le_of_tendsto ((hlim y (hsub ⟨by linarith [hy_ioo.1], by linarith [hy_ioo.2]⟩)).dist
      (hlim z₀ hz₀)) ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    exact (hδ_props δ hδ).2.dist_le_mul y hy_ioo z₀ ⟨by linarith, by linarith⟩

private lemma contDiffOn_two_of_nonconstant_logD {I : Set ℝ} {F : ℝ → ℝ} (hN : HasNonconstReg I F)
    (hI_ne : I.Nonempty) :
    ContDiffOn ℝ 2 F I ∧ (∀ x ∈ I, 0 < deriv F x) ∧
      ((∀ x ∈ I, 0 < deriv (deriv F) x) ∧
        ConcaveOn ℝ I (fun x ↦ deriv F x / deriv (deriv F) x)) := by
  have ⟨⟨hI_conv, hI_open, _, hF_c1, hF_pos, _, _⟩, _⟩ := hN
  obtain ⟨ρtilde, hlim, hρ_pos, hρ_conc, hρ_cont⟩ := exists_tendsto_steklovAvg_everywhere hN
  obtain ⟨x₀, hx₀⟩ := hI_ne
  let g : ℝ → ℝ := fun w ↦ (ρtilde w)⁻¹
  have hg_cont : ContinuousOn g I := hρ_cont.inv₀ fun w hw ↦ (hρ_pos w hw).ne'
  have hL_ftc : ∀ u ∈ I, logD F u = logD F x₀ + ∫ w in x₀..u, g w := fun u hu ↦ by
    obtain ⟨_, hAC⟩ := exists_lipschitzOnWith_and_ac hI_conv (locallyLipschitzOn_logD hN.1) hx₀ hu
    have hftc_raw : ∫ w in x₀..u, deriv (logD F) w = logD F u - logD F x₀ :=
      hAC.integral_deriv_eq_sub
    obtain ⟨r, hr, hsub⟩ := exists_thickened_Icc_subset hI_conv hI_open
      (min_rec' (· ∈ I) hx₀ hu) (max_rec' (· ∈ I) hx₀ hu) 2 (by norm_num)
    have hab' : min x₀ u - 2 * r < max x₀ u + 2 * r := by linarith [min_le_max (a := x₀) (b := u)]
    obtain ⟨_, _, _, _, _, hAC', _, _⟩ := subinterval_deriv_logD_bounds hN hab' hsub
    have hae_eq : ∀ᵐ w, w ∈ uIoc x₀ u → deriv (logD F) w = g w := by
      filter_upwards [hAC'.ae_differentiableAt, ae_tendsto_steklovAvg hN hab'.le hr hsub]
        with w _ hsw hw_ioc
      have hw_u := uIoc_subset_uIcc hw_ioc
      have hρ_eq := tendsto_nhds_unique (hlim w (hsub ⟨by linarith [hw_u.1], by linarith [hw_u.2]⟩))
        (hsw ⟨by linarith [hw_u.1], by linarith [hw_u.2]⟩)
      simp only [g, hρ_eq, inv_inv]
    linarith [intervalIntegral.integral_congr_ae hae_eq]
  have hL_deriv : ∀ x ∈ I, HasDerivAt (logD F) (g x) x := fun x hx ↦ by
    have hsub_u : uIcc x₀ x ⊆ I :=
      hI_conv.ordConnected.out (min_rec' (· ∈ I) hx₀ hx) (max_rec' (· ∈ I) hx₀ hx)
    exact ((intervalIntegral.integral_hasDerivAt_right (hg_cont.mono hsub_u).intervalIntegrable
      (hg_cont.stronglyMeasurableAtFilter hI_open x hx)
      ((hg_cont x hx).continuousAt (hI_open.mem_nhds hx))).const_add (logD F x₀))
      |>.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) fun u hu ↦ hL_ftc u hu)
  have hd2_eq : ∀ x ∈ I, deriv (deriv F) x = deriv F x / ρtilde x := fun x hx ↦ by
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (logD F u)) (deriv F x / ρtilde x) x := by
      simpa only [logD, g, Real.exp_log (hF_pos x hx), div_eq_mul_inv] using (hL_deriv x hx).exp
    exact (hexp_d.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx)
      fun u hu ↦ (Real.exp_log (hF_pos u hu)).symm)).deriv
  have hL_c1 : ContDiffOn ℝ 1 (logD F) I :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hI_open).mpr
      ⟨fun x hx ↦ (hL_deriv x hx).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.mpr (hg_cont.congr fun x hx ↦ (hL_deriv x hx).deriv)⟩
  refine ⟨(contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hI_open).mpr
    ⟨((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hI_open).mp hF_c1).1, by simp,
      hL_c1.exp.congr fun x hx ↦ (Real.exp_log (hF_pos x hx)).symm⟩,
    hF_pos, fun x hx ↦ by rw [hd2_eq x hx]; exact div_pos (hF_pos x hx) (hρ_pos x hx),
    hρ_conc.congr fun x hx ↦ by
      rw [hd2_eq x hx]; field_simp [(hF_pos x hx).ne', (hρ_pos x hx).ne']⟩

end Real

@[expose] public section

namespace Real

/-! ### 4. Main Smoothness Necessity, Full `C^2` Equivalence, and Power Generators -/

/-- Matkowski–Páles–Pasteczka smoothness necessity theorem: if `I ⊆ ℝ` is convex and open,
`F : ℝ → ℝ` is strictly increasing and continuous on `I`, and `midpointInvComp F I` is concave on
`(F '' I) ×ˢ (F '' I)`, then `F` is `C^2` on `I` with `0 < deriv F` on `I` and either
`deriv (deriv F) = 0` on `I` or `0 < deriv (deriv F)` on `I` with `deriv F / deriv (deriv F)`
concave on `I`. -/
theorem contDiffOn_two_of_concaveOn_midpointInvComp
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I)
    {F : ℝ → ℝ} (hF_mono : StrictMonoOn F I) (hF_cont : ContinuousOn F I)
    (hΨ_conc : ConcaveOn ℝ ((F '' I) ×ˢ (F '' I)) (midpointInvComp F I)) :
    ContDiffOn ℝ 2 F I ∧ (∀ x ∈ I, 0 < deriv F x) ∧
      ((∀ x ∈ I, deriv (deriv F) x = 0) ∨
        ((∀ x ∈ I, 0 < deriv (deriv F) x) ∧
          ConcaveOn ℝ I (fun x ↦ deriv F x / deriv (deriv F) x))) := by
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · exact ⟨contDiffOn_empty, fun _ hx ↦ False.elim hx, Or.inl fun _ hx ↦ False.elim hx⟩
  obtain ⟨_, hF_c1, hF_pos, hF_mono_deriv, hchord⟩ :=
    contDiffOn_one_and_deriv_midpoint_mul_le_of_concaveOn_midpointInvComp
      hI_conv hI_open hF_mono hF_cont hΨ_conc
  have hR : HasFirstOrderReg I F :=
    ⟨hI_conv, hI_open, hF_mono, hF_c1, hF_pos, hF_mono_deriv, hchord⟩
  by_cases hex_zero : ∃ x₀ ∈ I, HasZeroRightSlope (logD F) I x₀
  · obtain ⟨x₀, hx₀, hz₀⟩ := hex_zero
    have hall := hasZeroRightSlope_all_of_exists hI_conv hI_open
      (fun _ hx _ hy hzx ↦ hasZeroRightSlope_midpoint hR hx hy hzx) hx₀ hz₀
    have hL_const := eq_on_of_hasZeroRightSlope hI_conv hI_open hR.monotoneOn_logD
      (locallyLipschitzOn_logD hR) hall
    have hdF_const : ∀ x ∈ I, deriv F x = deriv F x₀ := fun x hx ↦ by
      simpa only [logD, Real.exp_log (hF_pos x hx), Real.exp_log (hF_pos x₀ hx₀)] using
        congrArg Real.exp (hL_const x hx x₀ hx₀)
    refine ⟨(contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hI_open).mpr
      ⟨((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hI_open).mp hF_c1).1, by simp,
        contDiffOn_const.congr fun x hx ↦ hdF_const x hx⟩, hF_pos, Or.inl fun x hx ↦ ?_⟩
    rw [(Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) fun u hu ↦ hdF_const u hu).deriv_eq,
      deriv_const]
  · push Not at hex_zero
    obtain ⟨hF_c2, _, hd2_pos, hquot_conc⟩ :=
      contDiffOn_two_of_nonconstant_logD ⟨hR, hex_zero⟩ hI_ne
    exact ⟨hF_c2, hF_pos, Or.inr ⟨hd2_pos, hquot_conc⟩⟩

/-- Full `C^2` characterization of concave midpoint compositions on an open convex set `I ⊆ ℝ`:
`F` is strictly increasing and continuous on `I` with `midpointInvComp F I` concave on
`(F '' I) ×ˢ (F '' I)` if and only if `F` is `C^2` on `I` with `0 < deriv F` on `I` and either
`deriv (deriv F) = 0` on `I` or `0 < deriv (deriv F)` on `I` with `deriv F / deriv (deriv F)`
concave on `I`. -/
theorem concaveOn_midpointInvComp_iff
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_open : IsOpen I) {F : ℝ → ℝ} :
    (StrictMonoOn F I ∧ ContinuousOn F I ∧
      ConcaveOn ℝ ((F '' I) ×ˢ (F '' I)) (midpointInvComp F I)) ↔
    (ContDiffOn ℝ 2 F I ∧ (∀ x ∈ I, 0 < deriv F x) ∧
      ((∀ x ∈ I, deriv (deriv F) x = 0) ∨
        ((∀ x ∈ I, 0 < deriv (deriv F) x) ∧
          ConcaveOn ℝ I (fun x ↦ deriv F x / deriv (deriv F) x)))) :=
  ⟨fun ⟨hmono, hcont, hconc⟩ ↦
    contDiffOn_two_of_concaveOn_midpointInvComp hI_conv hI_open hmono hcont hconc,
   fun ⟨hc2, hpos, hd2⟩ ↦
    concaveOn_midpointInvComp_of_contDiffOn hI_conv hI_open hc2 hpos hd2⟩

/-- For `0 < p`, the power generator `x ↦ x ^ p` on `Set.Ioi 0` has concave midpoint composition on
`((fun x ↦ x ^ p) '' Set.Ioi 0) ×ˢ ((fun x ↦ x ^ p) '' Set.Ioi 0)` if and only if `1 ≤ p`. -/
theorem concaveOn_midpointInvComp_rpow_iff {p : ℝ} (hp : 0 < p) :
    ConcaveOn ℝ (((fun x : ℝ ↦ x ^ p) '' Set.Ioi 0) ×ˢ ((fun x : ℝ ↦ x ^ p) '' Set.Ioi 0))
      (midpointInvComp (fun x : ℝ ↦ x ^ p) (Set.Ioi 0)) ↔ 1 ≤ p := by
  let F : ℝ → ℝ := fun x ↦ x ^ p
  have hmono : StrictMonoOn F (Set.Ioi 0) := fun x hx _ _ hxy ↦ Real.rpow_lt_rpow hx.le hxy hp
  have hcont : ContinuousOn F (Set.Ioi 0) :=
    fun x hx ↦ (Real.continuousAt_rpow_const x p (Or.inl hx.ne')).continuousWithinAt
  have hd1 : deriv F = fun x ↦ p * x ^ (p - 1) := Real.deriv_rpow_const' p
  have hd2 : deriv (deriv F) = fun x ↦ p * ((p - 1) * x ^ (p - 2)) := by
    rw [hd1]; ext x
    rw [deriv_const_mul_field, Real.deriv_rpow_const, show p - 1 - 1 = p - 2 by ring]
  refine ⟨fun hconc ↦ ?_, fun hp1 ↦ ?_⟩
  · obtain ⟨_, _, hd2_cases⟩ :=
      contDiffOn_two_of_concaveOn_midpointInvComp (convex_Ioi 0) isOpen_Ioi hmono hcont hconc
    by_contra! hp_lt
    have hneg : deriv (deriv F) 1 < 0 := by
      rw [hd2]; simp only [Real.one_rpow, mul_one]
      exact mul_neg_of_pos_of_neg hp (sub_neg.mpr hp_lt)
    rcases hd2_cases with hzero | ⟨hpos, _⟩
    · linarith [hzero 1 (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)]
    · linarith [hpos 1 (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)]
  · have hc2 : ContDiffOn ℝ 2 F (Set.Ioi 0) :=
      fun x hx ↦ (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt
    have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv F x := fun x hx ↦ by
      rw [hd1]; exact mul_pos hp (Real.rpow_pos_of_pos hx (p - 1))
    rcases hp1.eq_or_lt with rfl | hp_gt
    · exact (concaveOn_midpointInvComp_of_contDiffOn (convex_Ioi 0) isOpen_Ioi hc2 hpos
        (Or.inl fun x _ ↦ by rw [hd2]; ring)).2.2
    · refine (concaveOn_midpointInvComp_of_contDiffOn (convex_Ioi 0) isOpen_Ioi hc2 hpos
        (Or.inr ⟨fun x hx ↦ ?_, ?_⟩)).2.2
      · rw [hd2]
        exact mul_pos hp (mul_pos (sub_pos.mpr hp_gt) (Real.rpow_pos_of_pos hx (p - 2)))
      · have haff : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (p - 1)⁻¹ * x) :=
          ⟨convex_Ioi 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
        refine haff.congr fun x hx ↦ ?_
        rw [hd2, hd1]; dsimp only
        rw [show x ^ (p - 1) = x ^ (p - 2) * x by
          rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]]
        field_simp [hp.ne', (sub_pos.mpr hp_gt).ne', (Real.rpow_pos_of_pos hx (p - 2)).ne']

/-! ### 5. Canonical Subtype-Generator Extension and `C^2` Characterization Bridge -/

/-- Canonical extension of a subtype generator `f : I → ℝ` (`I ⊆ ℝ`) to `ℝ → ℝ`, taking value
`f x` on `I` and `0` outside `I`. -/
noncomputable def extendFromSubtype {I : Set ℝ} (f : I → ℝ) : ℝ → ℝ :=
  Function.extend Subtype.val f 0

/-- Explicit definitional unfolding of `Real.extendFromSubtype`. -/
theorem extendFromSubtype_def {I : Set ℝ} (f : I → ℝ) :
    extendFromSubtype f = Function.extend Subtype.val f 0 := rfl

@[simp, grind =] theorem extendFromSubtype_coe {I : Set ℝ} (f : I → ℝ) (x : I) :
    extendFromSubtype f x = f x :=
  Subtype.coe_injective.extend_apply f 0 x

/-- Pointwise evaluation of `Real.extendFromSubtype` at `x ∈ I`. -/
theorem extendFromSubtype_apply_mem {I : Set ℝ} (f : I → ℝ) {x : ℝ} (hx : x ∈ I) :
    extendFromSubtype f x = f ⟨x, hx⟩ :=
  extendFromSubtype_coe f ⟨x, hx⟩

@[simp] theorem domRestrict_extendFromSubtype {I : Set ℝ} (f : I → ℝ) :
    I.domRestrict (extendFromSubtype f) = f := by
  ext x; exact extendFromSubtype_coe f x

@[simp, grind =] theorem image_extendFromSubtype {I : Set ℝ} (f : I → ℝ) :
    extendFromSubtype f '' I = Set.range f := by
  ext y; simp only [mem_image, mem_range]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, (extendFromSubtype_apply_mem f hx).symm.trans h⟩,
    fun ⟨x, h⟩ ↦ ⟨x.val, x.property, (extendFromSubtype_coe f x).trans h⟩⟩

@[simp, grind =] theorem strictMonoOn_extendFromSubtype_iff {I : Set ℝ} {f : I → ℝ} :
    StrictMonoOn (extendFromSubtype f) I ↔ StrictMono f :=
  ⟨fun h a b hab ↦ by simpa only [extendFromSubtype_coe] using h a.property b.property hab,
   fun h a ha b hb hab ↦ by
     simpa only [extendFromSubtype_apply_mem f ha, extendFromSubtype_apply_mem f hb] using
       h (show (⟨a, ha⟩ : I) < ⟨b, hb⟩ from hab)⟩

@[simp, grind =] theorem continuousOn_extendFromSubtype_iff {I : Set ℝ} {f : I → ℝ} :
    ContinuousOn (extendFromSubtype f) I ↔ Continuous f := by
  rw [continuousOn_iff_continuous_domRestrict, domRestrict_extendFromSubtype]

/-- Extension-independence of `ContDiffOn ℝ n _ I` for any `G : ℝ → ℝ` agreeing with `f : I → ℝ` on
`I`. -/
theorem contDiffOn_iff_extendFromSubtype {I : Set ℝ} {n : WithTop ℕ∞} {f : I → ℝ} {G : ℝ → ℝ}
    (hG : ∀ x : I, G x = f x) :
    ContDiffOn ℝ n G I ↔ ContDiffOn ℝ n (extendFromSubtype f) I :=
  contDiffOn_congr fun x hx ↦ (hG ⟨x, hx⟩).trans (extendFromSubtype_apply_mem f hx).symm

/-- Extension-independence of `deriv` on an open set `I ⊆ ℝ` for any `G : ℝ → ℝ` agreeing with
`f : I → ℝ` on `I`. -/
theorem deriv_eq_deriv_extendFromSubtype {I : Set ℝ} (hI_open : IsOpen I) {f : I → ℝ} {G : ℝ → ℝ}
    (hG : ∀ x : I, G x = f x) {x : ℝ} (hx : x ∈ I) :
    deriv G x = deriv (extendFromSubtype f) x :=
  (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) fun z hz ↦
    (hG ⟨z, hz⟩).trans (extendFromSubtype_apply_mem f hz).symm).deriv_eq

/-- Extension-independence of `deriv (deriv _)` on an open set `I ⊆ ℝ` for any `G : ℝ → ℝ` agreeing
with `f : I → ℝ` on `I`. -/
theorem deriv_deriv_eq_deriv_deriv_extendFromSubtype {I : Set ℝ} (hI_open : IsOpen I)
    {f : I → ℝ} {G : ℝ → ℝ} (hG : ∀ x : I, G x = f x) {x : ℝ} (hx : x ∈ I) :
    deriv (deriv G) x = deriv (deriv (extendFromSubtype f)) x :=
  (Filter.eventuallyEq_of_mem (hI_open.mem_nhds hx) fun _ hz ↦
    deriv_eq_deriv_extendFromSubtype hI_open hG hz).deriv_eq

/-- On `Set.range f`, `Function.invFunOn (extendFromSubtype f) I` agrees with
`Function.invFun f` coerced to `ℝ` whenever `f : I → ℝ` is strictly increasing on nonempty `I`. -/
theorem invFunOn_extendFromSubtype_eq_coe_invFun {I : Set ℝ} [Nonempty I] {f : I → ℝ}
    (hf : StrictMono f) {u : ℝ} (hu : u ∈ Set.range f) :
    Function.invFunOn (extendFromSubtype f) I u = ((Function.invFun f u : I) : ℝ) := by
  obtain ⟨x, rfl⟩ := hu
  have hmono : StrictMonoOn (extendFromSubtype f) I := strictMonoOn_extendFromSubtype_iff.mpr hf
  rw [← extendFromSubtype_coe f x, hmono.injOn.leftInvOn_invFunOn x.property, extendFromSubtype_coe,
    Function.leftInverse_invFun hf.injective x]

/-- On `Set.range f`, `Function.invFunOn (extendFromSubtype f) I` agrees with `(genInv f · : ℝ)`
whenever `f : I → ℝ` is strictly increasing on a nonempty interval `I`. -/
theorem invFunOn_extendFromSubtype_eq_coe_genInv {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictMono f) {u : ℝ} (hu : u ∈ Set.range f) :
    Function.invFunOn (extendFromSubtype f) I u = (genInv f u : ℝ) := by
  obtain ⟨x, rfl⟩ := hu
  have hmono : StrictMonoOn (extendFromSubtype f) I := strictMonoOn_extendFromSubtype_iff.mpr hf
  rw [← extendFromSubtype_coe f x, hmono.injOn.leftInvOn_invFunOn x.property, extendFromSubtype_coe,
    genInv_apply hf x]

/-- Midpoint of two elements of an order-connected set `I ⊆ ℝ` belongs to `I`. -/
theorem avg_mem_of_ordConnected {I : Set ℝ} [I.OrdConnected] {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (x + y) / 2 ∈ I :=
  avg_mem_convex (convex_iff_ordConnected.mpr ‹I.OrdConnected›) hx hy

/-- Explicit formula for `midpointInvComp (extendFromSubtype f) I (u, v)` on
`Set.range f ×ˢ Set.range f` in terms of `Function.invFun f`. -/
theorem midpointInvComp_extendFromSubtype_apply_mem {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictMono f) {u v : ℝ} (hu : u ∈ Set.range f) (hv : v ∈ Set.range f) :
    midpointInvComp (extendFromSubtype f) I (u, v) =
      f ⟨(((Function.invFun f u : I) : ℝ) + ((Function.invFun f v : I) : ℝ)) / 2,
        avg_mem_of_ordConnected (Function.invFun f u).property (Function.invFun f v).property⟩ := by
  obtain ⟨xu, rfl⟩ := hu; obtain ⟨xv, rfl⟩ := hv
  have hmono : StrictMonoOn (extendFromSubtype f) I := strictMonoOn_extendFromSubtype_iff.mpr hf
  have hmem : ((xu : ℝ) + (xv : ℝ)) / 2 ∈ I := avg_mem_of_ordConnected xu.property xv.property
  rw [← extendFromSubtype_coe f xu, ← extendFromSubtype_coe f xv,
    midpointInvComp_apply_image hmono xu.property xv.property, extendFromSubtype_apply_mem f hmem]
  congr 1; ext
  simp [extendFromSubtype_coe, Function.leftInverse_invFun hf.injective xu,
    Function.leftInverse_invFun hf.injective xv]

/-- Subtype-generator `C^2` characterization on `(Set.range f) ×ˢ (Set.range f)` for an open
interval `I ⊆ ℝ`. -/
theorem concaveOn_midpointInvComp_extendFromSubtype_iff
    {I : Set ℝ} [I.OrdConnected] (hI_open : IsOpen I) {f : I → ℝ} :
    (StrictMono f ∧ Continuous f ∧
      ConcaveOn ℝ (Set.range f ×ˢ Set.range f)
        (midpointInvComp (extendFromSubtype f) I)) ↔
    (ContDiffOn ℝ 2 (extendFromSubtype f) I ∧
      (∀ x ∈ I, 0 < deriv (extendFromSubtype f) x) ∧
      ((∀ x ∈ I, deriv (deriv (extendFromSubtype f)) x = 0) ∨
        ((∀ x ∈ I, 0 < deriv (deriv (extendFromSubtype f)) x) ∧
          ConcaveOn ℝ I (fun x ↦
            deriv (extendFromSubtype f) x / deriv (deriv (extendFromSubtype f)) x)))) := by
  have hI_conv : Convex ℝ I := convex_iff_ordConnected.mpr ‹I.OrdConnected›
  simpa only [strictMonoOn_extendFromSubtype_iff, continuousOn_extendFromSubtype_iff,
    image_extendFromSubtype] using
    concaveOn_midpointInvComp_iff hI_conv hI_open (F := extendFromSubtype f)

/-- Subtype-generator `C^2` characterization on `Set.univ.pi fun _ : Fin 2 ↦ Set.range f` for a
strictly increasing generator `f : I → ℝ` on an open interval `I ⊆ ℝ`. -/
theorem concaveOn_pi_fin_two_midpoint_extendFromSubtype_iff
    {I : Set ℝ} [I.OrdConnected] (hI_open : IsOpen I) {f : I → ℝ} (hf : StrictMono f) :
    (Continuous f ∧
      ConcaveOn ℝ (Set.univ.pi fun _ : Fin 2 ↦ Set.range f)
        (fun u : Fin 2 → ℝ ↦ midpointInvComp (extendFromSubtype f) I (u 0, u 1))) ↔
    (ContDiffOn ℝ 2 (extendFromSubtype f) I ∧
      (∀ x ∈ I, 0 < deriv (extendFromSubtype f) x) ∧
      ((∀ x ∈ I, deriv (deriv (extendFromSubtype f)) x = 0) ∨
        ((∀ x ∈ I, 0 < deriv (deriv (extendFromSubtype f)) x) ∧
          ConcaveOn ℝ I (fun x ↦
            deriv (extendFromSubtype f) x / deriv (deriv (extendFromSubtype f)) x)))) := by
  rw [← concaveOn_midpointInvComp_extendFromSubtype_iff hI_open (f := f)]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  let toFin : ℝ × ℝ → Fin 2 → ℝ := fun p i ↦ if i = 0 then p.1 else p.2
  have hmem : ∀ {p : ℝ × ℝ}, p ∈ Set.range f ×ˢ Set.range f →
      toFin p ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.range f := fun hp i _ ↦ by
    fin_cases i <;> [exact hp.1; exact hp.2]
  refine ⟨fun ⟨hcont, hconc⟩ ↦ ⟨hf, hcont, ?_, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩,
    fun ⟨_, hcont, hconc⟩ ↦ ⟨hcont, ?_⟩⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    have hcomb := hconc.1 (hmem hp₁) (hmem hp₂) ha hb hab
    exact ⟨by simpa only [toFin, Pi.add_apply, Pi.smul_apply, ↓reduceIte,
        Prod.fst_add, Prod.smul_fst] using hcomb 0 trivial,
      by simpa only [toFin, Pi.add_apply, Pi.smul_apply, h10, ↓reduceIte,
        Prod.snd_add, Prod.smul_snd] using hcomb 1 trivial⟩
  · have hpt : (a • p₁.1 + b • p₂.1, a • p₁.2 + b • p₂.2) = a • p₁ + b • p₂ := by ext <;> simp
    simpa only [toFin, Pi.add_apply, Pi.smul_apply, h10, ↓reduceIte, Prod.mk.eta, hpt] using
      hconc.2 (hmem hp₁) (hmem hp₂) ha hb hab
  · have hconv_range : Convex ℝ (Set.range f) := by
      rw [← image_extendFromSubtype f]
      exact convex_iff_ordConnected.mpr
        (((convex_iff_ordConnected.mpr ‹I.OrdConnected›).isPreconnected.image
          (extendFromSubtype f) (continuousOn_extendFromSubtype_iff.mpr hcont)).ordConnected)
    exact ⟨convex_pi fun _ _ ↦ hconv_range, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦
      hconc.2 ⟨hu₁ 0 trivial, hu₁ 1 trivial⟩ ⟨hu₂ 0 trivial, hu₂ 1 trivial⟩ ha hb hab⟩

end Real
