module

public import PaperLib.Analysis.Nevanlinna.FourValue
public import PaperLib.Analysis.Nevanlinna.HyperbolicLogDeriv

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Nevanlinna Uniqueness Theory: Four-Value Theorem and Fang's 1-CM Deficiency Theorem

This module establishes Fang's 1-CM truncated-deficiency uniqueness theorem and re-exports the
hyperbolic logarithmic-derivative API (`PaperLib.Analysis.Nevanlinna.HyperbolicLogDeriv`)
and Nevanlinna's Four-Value Theorem (`PaperLib.Analysis.Nevanlinna.FourValue`):

1. **Fang's 1-CM + `δ₂`-sum Uniqueness Theorem**:
   `ValueDistribution.uniqueness_of_share_one_cm_of_sum_truncatedDeficiency_gt_three`.
2. **Canonical and sharpness benchmarks**:
   - `Complex.exp` vs `fun z ↦ (Complex.exp z)⁻¹` sharing `{0, 1, -1, ⊤}` CM and satisfying
     `δ₂(0, exp) + δ₂(0, exp⁻¹) + δ₂(⊤, exp) + δ₂(⊤, exp⁻¹) = 4 > 3`;
   - Sharpness witness `Complex.exp` vs `fun z ↦ 2 - Complex.exp z` sharing `1` CM with
     `δ₂`-sum equal to `3` while neither `f * g = 1` nor `f = g` holds.

## Main declarations

* `ValueDistribution.uniqueness_of_share_one_cm_of_sum_truncatedDeficiency_gt_three`
* `ValueDistribution.shareValueWithWeight_exp_inv_exp`,
  `ValueDistribution.exp_and_inv_exp_satisfy_fang_uniqueness`,
  `ValueDistribution.exp_and_inv_exp_four_value_moebius`,
  `ValueDistribution.fang_uniqueness_sharpness_exp_sub`

## References

* Molla Basir Ahamed, *On uniqueness of two meromorphic functions sharing three sets with finite
  weights*, arXiv:2005.05780 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Function MeromorphicOn Metric Real Set Topology

namespace ValueDistribution

/-! ### Section 1: Fang's 1-CM + Truncated-Deficiency Uniqueness Theorem -/

section FangUniqueness

private lemma truncatedLogCounting_add_reduced_ge_two (f : ℂ → ℂ) (a : WithTop ℂ) (r : ℝ) :
    truncatedLogCounting f a r + reducedFilteredLogCounting f a (2 ≤ ·) r =
      kTruncatedLogCounting f a 2 r := by
  have h1 := truncatedLogCounting_eq_filtered_le_one_add_reduced_ge_two f a r
  have h2 := kTruncatedLogCounting_two f a r
  have hfilt : filteredLogCounting f a (· ≤ 1) r = filteredLogCounting f a (· = 1) r :=
    congrFun (filteredLogCounting_congr_pred f a fun _ _ ↦ by omega) r
  linarith

private lemma smt_three_values_contra_of_delta_sum_gt_three {f g : ℂ → ℂ}
    (hg : Meromorphic g) (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    {α β γ δ : ℂ} (hΔ : α * δ - β * γ ≠ 0)
    (hfg : f =ᶠ[codiscrete ℂ] moebiusFun α β γ δ g)
    {v : ℂ} (hv0 : v ≠ 0) {b : WithTop ℂ} (hb : b = 0 ∨ b = ⊤)
    (hmap : moebiusVal α β γ δ (v : WithTop ℂ) = b)
    (hdelta : 3 < truncatedDeficiency f 0 2 + truncatedDeficiency g 0 2 +
      truncatedDeficiency f ⊤ 2 + truncatedDeficiency g ⊤ 2) : False := by
  obtain ⟨C_M, _, hC_M⟩ := exists_characteristic_moebius_bound hg hΔ
  have hsum3 : 2 < truncatedDeficiency f b 2 + truncatedDeficiency g 0 2 +
      truncatedDeficiency g ⊤ 2 := by
    rcases hb with rfl | rfl
    · linarith [truncatedDeficiency_le_one f ⊤ 2]
    · linarith [truncatedDeficiency_le_one f 0 2]
  let η : ℝ := (truncatedDeficiency f b 2 + truncatedDeficiency g 0 2 +
    truncatedDeficiency g ⊤ 2 - 2) / 6
  have hη : 0 < η := by positivity
  let s : Finset (WithTop ℂ) := {(0 : WithTop ℂ), (v : WithTop ℂ), ⊤}
  have hs_1 : (0 : WithTop ℂ) ∉ ({(v : WithTop ℂ), ⊤} : Finset (WithTop ℂ)) := by simp [hv0]
  have hs_2 : (v : WithTop ℂ) ∉ ({⊤} : Finset (WithTop ℂ)) := by simp
  have hs_card : s.card = 3 := by
    rw [Finset.card_insert_of_notMem hs_1, Finset.card_insert_of_notMem hs_2, Finset.card_singleton]
  have hs_sum : ∀ r, ∑ a ∈ s, truncatedLogCounting g a r =
      truncatedLogCounting g 0 r + truncatedLogCounting g (v : WithTop ℂ) r +
        truncatedLogCounting g ⊤ r := fun _ ↦ by
    simp [s, Finset.sum_insert hs_1, Finset.sum_insert hs_2, add_assoc]
  obtain ⟨S_g, hS_g, hbound_g⟩ := second_main_theorem_meromorphic hg hng s
  obtain ⟨Eg, hEg, hSg⟩ := (isSmallError_def g S_g).mp hS_g
  have hT_lim := tendsto_characteristic_top_atTop hg hng
  have hC_M_ev : ∀ᶠ r in atTop,
      (1 - truncatedDeficiency f b 2 + η) * C_M ≤ η * characteristic g ⊤ r :=
    (hT_lim.eventually_ge_atTop ((1 - truncatedDeficiency f b 2 + η) * C_M / η)).mono fun r hr ↦ by
      rwa [div_le_iff₀ hη, mul_comm _ η] at hr
  have hev : ∀ᶠ r in atTop,
      1 ≤ r ∧ 0 < characteristic g ⊤ r ∧
        |characteristic (moebiusFun α β γ δ g) ⊤ r - characteristic g ⊤ r| ≤ C_M ∧
        kTruncatedLogCounting g 0 2 r ≤ (1 - truncatedDeficiency g 0 2 + η) * characteristic g ⊤ r ∧
        kTruncatedLogCounting g ⊤ 2 r ≤ (1 - truncatedDeficiency g ⊤ 2 + η) * characteristic g ⊤ r ∧
        kTruncatedLogCounting f b 2 r ≤ (1 - truncatedDeficiency f b 2 + η) * characteristic f ⊤ r ∧
        (1 - truncatedDeficiency f b 2 + η) * C_M ≤ η * characteristic g ⊤ r :=
    eventually_ge_atTop (1 : ℝ) |>.and <| hT_lim.eventually_gt_atTop 0 |>.and <|
      (hC_M.mono fun _ hr ↦ by rwa [abs_sub_comm]) |>.and <|
      kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add g 0 2 hη |>.and <|
      kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add g ⊤ 2 hη |>.and <|
      kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add f b 2 hη |>.and hC_M_ev
  obtain ⟨r, ⟨⟨hr1, hTg_pos, hCMr, hg0_le, hgt_le, hfb_le, hC_eta⟩, hrS⟩, hrEg⟩ :=
    ((hev.and (hSg η hη)).and_frequently hEg.frequently_notMem).exists
  have hfg_T : characteristic f ⊤ r ≤ characteristic g ⊤ r + C_M := by
    rw [characteristic_congr_codiscrete hfg (by linarith)]; linarith [(abs_le.mp hCMr).2]
  have hfb_le' : kTruncatedLogCounting f b 2 r ≤
      (1 - truncatedDeficiency f b 2 + η) * characteristic g ⊤ r + η * characteristic g ⊤ r := by
    have hcoeff : 0 ≤ 1 - truncatedDeficiency f b 2 + η :=
      by linarith [truncatedDeficiency_le_one f b 2]
    nlinarith [mul_le_mul_of_nonneg_left hfg_T hcoeff]
  have hv_eq : truncatedLogCounting g (v : WithTop ℂ) r = truncatedLogCounting f b r := by
    rw [← truncatedLogCounting_moebiusFun hg hng hΔ (v : WithTop ℂ) r, hmap,
      truncatedLogCounting_congr_codiscrete hfg.symm]
  have htrunc_le : ∀ (u : ℂ → ℂ) (a : WithTop ℂ),
      truncatedLogCounting u a r ≤ kTruncatedLogCounting u a 2 r := fun u a ↦ by
    rw [← kTruncatedLogCounting_one]
    exact kTruncatedLogCounting_mono_p u a (by decide : 1 ≤ 2) hr1
  have hsmt := hbound_g r hr1; rw [hs_card, hs_sum r, hv_eq] at hsmt
  have hS_abs : S_g r ≤ η * characteristic g ⊤ r := (abs_le.mp (hrS hrEg)).2
  have hfin : characteristic g ⊤ r ≤
      (3 - (truncatedDeficiency f b 2 + truncatedDeficiency g 0 2 + truncatedDeficiency g ⊤ 2) +
        5 * η) * characteristic g ⊤ r := by
    have h1 := htrunc_le g 0; have h2 := htrunc_le f b; have h3 := htrunc_le g ⊤
    norm_num at hsmt; linarith
  have hcoeff_lt : 3 - (truncatedDeficiency f b 2 + truncatedDeficiency g 0 2 +
      truncatedDeficiency g ⊤ 2) + 5 * η < 1 := by dsimp only [η]; linarith
  nlinarith

/-- **Fang's (1999) 1-CM + `δ₂`-sum Uniqueness Theorem**: if two non-codiscretely-constant
meromorphic functions `f, g : ℂ → ℂ` share `1` CM (`ShareValueWithWeight f g 1 ⊤`) and satisfy
`δ₂(0, f) + δ₂(0, g) + δ₂(⊤, f) + δ₂(⊤, g) > 3`, then either `f * g = 1` or `f = g`
codiscretely. -/
theorem uniqueness_of_share_one_cm_of_sum_truncatedDeficiency_gt_three
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hshare : ShareValueWithWeight f g (1 : ℂ) ⊤)
    (hdelta : 3 < truncatedDeficiency f 0 2 + truncatedDeficiency g 0 2 +
      truncatedDeficiency f ⊤ 2 + truncatedDeficiency g ⊤ 2) :
    (∀ᶠ z in codiscrete ℂ, f z * g z = 1) ∨ (f =ᶠ[codiscrete ℂ] g) := by
  let H := hyperbolicLogDerivDiff f g
  by_cases hH0 : H =ᶠ[codiscrete ℂ] 0
  · obtain ⟨A, B, hA0, hrel⟩ := mobius_relation_of_hyperbolicDiff_eq_zero hf hg hnf hng hH0
    let α := B + 1; let β := A - B - 1; let γ := B; let δ := A - B
    have hΔ : α * δ - β * γ ≠ 0 := by
      rw [show α * δ - β * γ = A by dsimp [α, β, γ, δ]; ring]; exact hA0
    have hfg : f =ᶠ[codiscrete ℂ] moebiusFun α β γ δ g := by
      filter_upwards [hrel, ne_const_codiscrete_of_not_const hf hnf 1,
        ne_const_codiscrete_of_not_const hg hng 1,
        moebiusFun_denom_ne_zero_codiscrete hg hng hΔ] with z hz _ hg1 hden
      have hrec : (f z - 1)⁻¹ = (B * g z + (A - B)) / (g z - 1) := by
        rw [hz]; field_simp [sub_ne_zero.mpr hg1]; ring
      have hfz1 : f z - 1 = (g z - 1) / (B * g z + (A - B)) := by
        rw [← inv_inv (f z - 1), hrec, inv_div]
      simp only [moebiusFun_apply] at hden ⊢
      have hmul : (f z - 1) * (B * g z + (A - B)) = g z - 1 := by rw [hfz1, div_mul_cancel₀ _ hden]
      rw [eq_div_iff hden]; linear_combination hmul
    by_cases hB0 : B = 0 ∧ A = 1
    · right; exact hfg.mono fun z hz ↦ by
        simpa [moebiusFun_apply, α, β, γ, δ, hB0.1, hB0.2] using hz
    · by_cases hBm1 : B = -1 ∧ A = -1
      · left; filter_upwards [hfg, ne_const_codiscrete_of_not_const hg hng 0] with z hz hg0
        dsimp only [α, β, γ, δ] at hz; simp only [moebiusFun_apply, hBm1.1, hBm1.2] at hz
        rw [hz]; field_simp [hg0]; ring
      · exfalso
        have hΔ_inv : δ * α - (-β) * (-γ) ≠ 0 := fun h ↦ hΔ (by linear_combination h)
        let v₀ := moebiusVal δ (-β) (-γ) α ((0 : ℂ) : WithTop ℂ)
        let v_top := moebiusVal δ (-β) (-γ) α ⊤
        have hv_ne : v₀ ≠ v_top := fun h ↦ WithTop.zero_ne_top (moebiusVal_injective hΔ_inv h)
        have hnot_0top : ¬ (v₀ = 0 ∧ v_top = ⊤) := by
          rintro ⟨h0, ht⟩
          have hB : B = 0 := by
            dsimp [v_top] at ht; rw [moebiusVal_top] at ht
            split_ifs at ht with h
            · exact neg_eq_zero.mp h
            · exact absurd ht WithTop.coe_ne_top
          have hA : A = 1 := by
            dsimp [v₀] at h0; rw [show (0 : WithTop ℂ) = ((0 : ℂ) : WithTop ℂ) from rfl,
              moebiusVal_coe] at h0
            have hα1 : α = 1 := by dsimp [α]; rw [hB, zero_add]
            simp only [γ, hB, neg_zero, zero_mul, zero_add, hα1, one_ne_zero, ↓reduceIte,
              div_one] at h0
            have h0' : -β = 0 := by simpa [mul_zero, zero_add] using WithTop.coe_eq_coe.mp h0
            dsimp [β] at h0'; rw [hB, sub_zero] at h0'; linear_combination -h0'
          exact hB0 ⟨hB, hA⟩
        have hnot_top0 : ¬ (v₀ = ⊤ ∧ v_top = 0) := by
          rintro ⟨ht, h0⟩
          have hB : B = -1 := by
            dsimp [v₀] at ht; rw [show (0 : WithTop ℂ) = ((0 : ℂ) : WithTop ℂ) from rfl,
              moebiusVal_coe] at ht
            split_ifs at ht with h
            · simp only [mul_zero, zero_add] at h; dsimp [α] at h; linear_combination h
            · exact absurd ht WithTop.coe_ne_top
          have hA : A = -1 := by
            dsimp [v_top] at h0; rw [moebiusVal_top] at h0
            simp only [γ, hB, neg_neg, one_ne_zero, ↓reduceIte, div_one] at h0
            have h0' : δ = 0 := WithTop.coe_eq_coe.mp h0
            dsimp [δ] at h0'; rw [hB] at h0'; linear_combination h0'
          exact hBm1 ⟨hB, hA⟩
        have hex : ∃ (v : ℂ) (b : WithTop ℂ), v ≠ 0 ∧ (b = 0 ∨ b = ⊤) ∧
            moebiusVal α β γ δ (v : WithTop ℂ) = b := by
          by_cases hv0_top : v₀ = ⊤
          · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (fun ht ↦ hv_ne (hv0_top.trans ht.symm))
            refine ⟨v, ⊤, fun h ↦ hnot_top0 ⟨hv0_top, by rw [← hv, h]; rfl⟩, Or.inr rfl, ?_⟩
            rw [hv]; dsimp only [v_top]; simpa only [neg_neg] using moebiusVal_inv_cancel hΔ_inv ⊤
          · by_cases hv0_0 : v₀ = 0
            · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (fun ht ↦ hnot_0top ⟨hv0_0, ht⟩)
              refine ⟨v, ⊤, fun h ↦ hv_ne (hv0_0.trans (by rw [← hv, h]; rfl)), Or.inr rfl, ?_⟩
              rw [hv]; dsimp only [v_top]; simpa only [neg_neg] using moebiusVal_inv_cancel hΔ_inv ⊤
            · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hv0_top
              refine ⟨v, 0, fun h ↦ hv0_0 (by rw [← hv, h]; rfl), Or.inl rfl, ?_⟩
              rw [hv]; dsimp only [v₀]
              have hc := moebiusVal_inv_cancel hΔ_inv ((0 : ℂ) : WithTop ℂ)
              simp only [neg_neg] at hc; exact hc
        obtain ⟨v, b, hv0, hb, hmap⟩ := hex
        exact smt_three_values_contra_of_delta_sum_gt_three hg hng hΔ hfg hv0 hb hmap hdelta
  · exfalso
    have hH := meromorphic_hyperbolicLogDerivDiff hf hg
    have hntop : ∀ z : ℂ, meromorphicOrderAt H z ≠ ⊤ := fun z htop ↦
      hH0 (hH.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
    have hdiv_simple :
        filterDivisor (valueDivisor f (1 : ℂ)) (fun _ y ↦ 0 < y ∧ y.toNat = 1) ≤
          (divisor H univ)⁺ :=
      fun z ↦ by
        rw [filterDivisor_valueDivisor_apply (P := (· = 1))]
        split_ifs with h1
        · have hg1 : valueMultiplicity g (1 : ℂ) z = 1 := by
            have h := shareValueWithWeight_iff.mp hshare z; simp only [top_add, min_top_right] at h
            have h' : (valueMultiplicity f (1 : ℂ) z : ℕ∞) =
                (valueMultiplicity g (1 : ℂ) z : ℕ∞) := h
            rw [Nat.cast_inj] at h'; exact h1.2 ▸ h'.symm
          have hpos := meromorphicOrderAt_hyperbolicLogDerivDiff_pos_of_simple_one h1.2 hg1
          rw [Function.locallyFinsuppWithin.posPart_apply,
            divisor_apply hH.meromorphicOn (mem_univ z)]
          cases ho : meromorphicOrderAt H z with
          | top => exact absurd ho (hntop z)
          | coe n =>
            have hn := WithTop.coe_lt_coe.mp (ho ▸ hpos)
            have hn1 : (1 : ℤ) ≤ n := by omega
            rw [h1.2, Nat.cast_one, WithTop.untop₀_coe]
            exact le_trans hn1 (le_posPart n)
        · rw [Function.locallyFinsuppWithin.posPart_apply]; exact posPart_nonneg _
    obtain ⟨CH, _, hCH⟩ := exists_logCounting_le_characteristic_add_const hH 0
    obtain ⟨Cf1, hCf1_nn, hCf1⟩ := exists_logCounting_le_characteristic_add_const hf (1 : ℂ)
    obtain ⟨Cg1, hCg1_nn, hCg1⟩ := exists_logCounting_le_characteristic_add_const hg (1 : ℂ)
    let s : Finset (WithTop ℂ) := {(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ⊤}
    obtain ⟨Sf, hSf, hbf⟩ := second_main_theorem_meromorphic_ramified hf hnf s
    obtain ⟨Sg, hSg, hbg⟩ := second_main_theorem_meromorphic_ramified hg hng s
    obtain ⟨SH1, SH2, hSH1, hSH2, hHprox⟩ :=
      proximity_hyperbolicLogDerivDiff_le_isSmallError hf hg hnf hng
    have hs_1 : (0 : WithTop ℂ) ∉ ({((1 : ℂ) : WithTop ℂ), ⊤} : Finset (WithTop ℂ)) := by simp
    have hs_2 : ((1 : ℂ) : WithTop ℂ) ∉ ({⊤} : Finset (WithTop ℂ)) := by simp
    have hcard : s.card = 3 := by
      rw [Finset.card_insert_of_notMem hs_1, Finset.card_insert_of_notMem hs_2,
        Finset.card_singleton]
    have hsum_s : ∀ (u : ℂ → ℂ) (r : ℝ), ∑ a ∈ s, truncatedLogCounting u a r =
        truncatedLogCounting u 0 r + truncatedLogCounting u (1 : ℂ) r +
          truncatedLogCounting u ⊤ r := fun u r ↦ by
      change ∑ a ∈ insert (0 : WithTop ℂ) (insert ((1 : ℂ) : WithTop ℂ) {⊤}),
          truncatedLogCounting u a r = _
      rw [Finset.sum_insert hs_1, Finset.sum_insert hs_2, Finset.sum_singleton]; ring
    have h1_eq : truncatedLogCounting g (1 : ℂ) = truncatedLogCounting f (1 : ℂ) :=
      (truncatedLogCounting_eq_of_shareValueWithWeight hshare).symm
    have hmult1_eq : ∀ z, valueMultiplicity f ((1 : ℂ) : WithTop ℂ) z =
        valueMultiplicity g ((1 : ℂ) : WithTop ℂ) z := fun z ↦ by
      have h := shareValueWithWeight_iff.mp hshare z; simp only [top_add, min_top_right] at h
      exact_mod_cast h
    have hred1_eq : ∀ r, reducedFilteredLogCounting g ((1 : ℂ) : WithTop ℂ) (2 ≤ ·) r =
        reducedFilteredLogCounting f ((1 : ℂ) : WithTop ℂ) (2 ≤ ·) r := fun r ↦ by
      have hdiv : reducedFilterDivisor (valueDivisor g ((1 : ℂ) : WithTop ℂ)) (2 ≤ ·) =
          reducedFilterDivisor (valueDivisor f ((1 : ℂ) : WithTop ℂ)) (2 ≤ ·) := by
        ext z; rw [reducedFilterDivisor_valueDivisor_apply, reducedFilterDivisor_valueDivisor_apply,
          hmult1_eq z]
      simp only [reducedFilteredLogCounting_def]; rw [hdiv]
    have hfil1_eq : ∀ r, filteredLogCounting g ((1 : ℂ) : WithTop ℂ) (· = 1) r =
        filteredLogCounting f ((1 : ℂ) : WithTop ℂ) (· = 1) r := fun r ↦ by
      have hdiv :
          filterDivisor (valueDivisor g ((1 : ℂ) : WithTop ℂ)) (fun _ y ↦ 0 < y ∧ y.toNat = 1) =
            filterDivisor (valueDivisor f ((1 : ℂ) : WithTop ℂ))
              (fun _ y ↦ 0 < y ∧ y.toNat = 1) := by
        ext z
        rw [filterDivisor_valueDivisor_apply (P := (· = 1)),
          filterDivisor_valueDivisor_apply (P := (· = 1)), hmult1_eq z]
      rw [filteredLogCounting_def, filteredLogCounting_def, hdiv]
    have hmax_le : ∀ r : ℝ, 1 ≤ r →
        max (characteristic f ⊤ r) (characteristic g ⊤ r) ≤
          kTruncatedLogCounting f 0 2 r + kTruncatedLogCounting g 0 2 r +
            kTruncatedLogCounting f ⊤ 2 r + kTruncatedLogCounting g ⊤ 2 r +
            (Sf r + SH1 r + CH + Cf1 + Cg1) + (Sg r + SH2 r) := fun r hr1 ↦ by
      have hsf := hbf r hr1; have hsg := hbg r hr1
      rw [hcard, hsum_s f r] at hsf; rw [hcard, hsum_s g r] at hsg
      dsimp only [s] at hsf hsg
      have hsimple : filteredLogCounting f (1 : ℂ) (· = 1) r ≤ logCounting H 0 r := by
        simpa [filteredLogCounting_def, ← logCounting_zero] using
          Function.locallyFinsuppWithin.logCounting_le hdiv_simple hr1
      have hH_le := hCH r hr1
      have hHp := hHprox r
      dsimp only [H] at hsimple hH_le hHp
      change logCounting (hyperbolicLogDerivDiff f g) 0 r ≤
        proximity (hyperbolicLogDerivDiff f g) ⊤ r +
          logCounting (hyperbolicLogDerivDiff f g) ⊤ r + CH at hH_le
      have hHN := logCounting_hyperbolicLogDerivDiff_top_le hf hg hshare hr1
      have heq1 : truncatedLogCounting g (1 : ℂ) r = truncatedLogCounting f (1 : ℂ) r := by
        rw [h1_eq]
      have h1f_le : truncatedLogCounting f (1 : ℂ) r + truncatedLogCounting g (1 : ℂ) r ≤
          filteredLogCounting f (1 : ℂ) (· = 1) r + characteristic f ⊤ r + Cf1 := by
        have hk2 := kTruncatedLogCounting_two f (1 : ℂ) r
        have htrunc := truncatedLogCounting_add_reduced_ge_two f (1 : ℂ) r
        have hleN := (kTruncatedLogCounting_le_logCounting f (1 : ℂ) 2 hr1).trans (hCf1 r hr1)
        linarith
      have h1g_le : truncatedLogCounting f (1 : ℂ) r + truncatedLogCounting g (1 : ℂ) r ≤
          filteredLogCounting f (1 : ℂ) (· = 1) r + characteristic g ⊤ r + Cg1 := by
        have hk2 := kTruncatedLogCounting_two g (1 : ℂ) r
        have htrunc := truncatedLogCounting_add_reduced_ge_two g (1 : ℂ) r
        have hleN := (kTruncatedLogCounting_le_logCounting g (1 : ℂ) 2 hr1).trans (hCg1 r hr1)
        rw [hred1_eq r, hfil1_eq r] at hk2
        rw [hred1_eq r, heq1] at htrunc
        linarith
      have hf0 := truncatedLogCounting_add_reduced_ge_two f 0 r
      have hg0 := truncatedLogCounting_add_reduced_ge_two g 0 r
      have hft := truncatedLogCounting_add_reduced_ge_two f ⊤ r
      have hgt := truncatedLogCounting_add_reduced_ge_two g ⊤ r
      rw [show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num, one_mul] at hsf hsg
      exact max_le (by linarith [characteristic_nonneg hr1 (f := f) (a := ⊤), hCf1_nn, hCg1_nn])
        (by linarith [characteristic_nonneg hr1 (f := g) (a := ⊤), hCf1_nn, hCg1_nn])
    let Sf_tot : ℝ → ℝ := fun r ↦ Sf r + SH1 r + CH + Cf1 + Cg1
    let Sg_tot : ℝ → ℝ := fun r ↦ Sg r + SH2 r
    have hSf_tot : IsSmallError f Sf_tot :=
      (((hSf.add hSH1).add (IsSmallError.of_const_of_not_const hf hnf CH)).add
        (IsSmallError.of_const_of_not_const hf hnf Cf1)).add
        (IsSmallError.of_const_of_not_const hf hnf Cg1)
    have hSg_tot : IsSmallError g Sg_tot := hSg.add hSH2
    obtain ⟨E₁, hE₁, hS1⟩ := (isSmallError_def f Sf_tot).mp hSf_tot
    obtain ⟨E₂, hE₂, hS2⟩ := (isSmallError_def g Sg_tot).mp hSg_tot
    let η : ℝ := (truncatedDeficiency f 0 2 + truncatedDeficiency g 0 2 +
      truncatedDeficiency f ⊤ 2 + truncatedDeficiency g ⊤ 2 - 3) / 7
    have hη : 0 < η := by positivity
    have hev : ∀ᶠ r in atTop,
        1 ≤ r ∧ 0 < max (characteristic f ⊤ r) (characteristic g ⊤ r) ∧
          kTruncatedLogCounting f 0 2 r ≤
            (1 - truncatedDeficiency f 0 2 + η) * characteristic f ⊤ r ∧
          kTruncatedLogCounting g 0 2 r ≤
            (1 - truncatedDeficiency g 0 2 + η) * characteristic g ⊤ r ∧
          kTruncatedLogCounting f ⊤ 2 r ≤
            (1 - truncatedDeficiency f ⊤ 2 + η) * characteristic f ⊤ r ∧
          kTruncatedLogCounting g ⊤ 2 r ≤
            (1 - truncatedDeficiency g ⊤ 2 + η) * characteristic g ⊤ r :=
      eventually_ge_atTop (1 : ℝ) |>.and <|
        ((tendsto_characteristic_top_atTop hf hnf).eventually_gt_atTop 0 |>.mono fun r hr ↦
          lt_of_lt_of_le hr (le_max_left _ _)) |>.and <|
        kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add f 0 2 hη |>.and <|
        kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add g 0 2 hη |>.and <|
        kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add f ⊤ 2 hη |>.and <|
        kTruncatedLogCounting_le_one_sub_truncatedDeficiency_add g ⊤ 2 hη
    obtain ⟨r, ⟨⟨hr1, hM_pos, hf0_le, hg0_le, hft_le, hgt_le⟩, hbd1, hbd2⟩, hrE⟩ :=
      ((hev.and ((hS1 η hη).and (hS2 η hη))).and_frequently
        (hasZeroUpperDensity_union hE₁ hE₂).frequently_notMem).exists
    have hm1 := mul_le_mul_of_nonneg_left
      (le_max_left (characteristic f ⊤ r) (characteristic g ⊤ r))
      (by linarith [truncatedDeficiency_le_one f 0 2] : 0 ≤ 1 - truncatedDeficiency f 0 2 + η)
    have hm2 := mul_le_mul_of_nonneg_left
      (le_max_right (characteristic f ⊤ r) (characteristic g ⊤ r))
      (by linarith [truncatedDeficiency_le_one g 0 2] : 0 ≤ 1 - truncatedDeficiency g 0 2 + η)
    have hm3 := mul_le_mul_of_nonneg_left
      (le_max_left (characteristic f ⊤ r) (characteristic g ⊤ r))
      (by linarith [truncatedDeficiency_le_one f ⊤ 2] : 0 ≤ 1 - truncatedDeficiency f ⊤ 2 + η)
    have hm4 := mul_le_mul_of_nonneg_left
      (le_max_right (characteristic f ⊤ r) (characteristic g ⊤ r))
      (by linarith [truncatedDeficiency_le_one g ⊤ 2] : 0 ≤ 1 - truncatedDeficiency g ⊤ 2 + η)
    have hs1_le : Sf_tot r ≤ η * max (characteristic f ⊤ r) (characteristic g ⊤ r) :=
      ((abs_le.mp (hbd1 fun h ↦ hrE (Or.inl h))).2).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le)
    have hs2_le : Sg_tot r ≤ η * max (characteristic f ⊤ r) (characteristic g ⊤ r) :=
      ((abs_le.mp (hbd2 fun h ↦ hrE (Or.inr h))).2).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le)
    have hM_le := hmax_le r hr1
    have hfin : max (characteristic f ⊤ r) (characteristic g ⊤ r) ≤
        (4 - (truncatedDeficiency f 0 2 + truncatedDeficiency g 0 2 +
          truncatedDeficiency f ⊤ 2 + truncatedDeficiency g ⊤ 2) + 6 * η) *
          max (characteristic f ⊤ r) (characteristic g ⊤ r) := by linarith
    have hcoeff_lt : 4 - (truncatedDeficiency f 0 2 + truncatedDeficiency g 0 2 +
        truncatedDeficiency f ⊤ 2 + truncatedDeficiency g ⊤ 2) + 6 * η < 1 := by
      dsimp only [η]; linarith
    nlinarith

end FangUniqueness

/-! ### Section 2: Benchmarks and Sharpness (`Complex.exp`) -/

section Benchmarks

private lemma not_eventuallyEq_codiscrete_const_inv_exp :
    ¬ ∃ w : ℂ, (fun z ↦ (Complex.exp z)⁻¹) =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  exact isTranscendental_exp.not_eventuallyEq_codiscrete_const
    ⟨w⁻¹, hw.mono fun z hz ↦ by dsimp only at hz; rw [← hz, inv_inv]⟩

private lemma valueMultiplicity_exp_zero_top (z : ℂ) :
    valueMultiplicity Complex.exp 0 z = 0 ∧ valueMultiplicity Complex.exp ⊤ z = 0 := by
  have hm : Meromorphic Complex.exp := fun w ↦
    (Complex.differentiable_exp.analyticAt w).meromorphicAt
  refine ⟨?_, ?_⟩
  · rw [valueMultiplicity_zero, divisor_apply hm.meromorphicOn (mem_univ z),
      (Complex.differentiable_exp.analyticAt z).meromorphicOrderAt_eq,
      (Complex.differentiable_exp.analyticAt z).analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero z)]
    simp
  · rw [valueMultiplicity_top, divisor_apply hm.meromorphicOn (mem_univ z),
      (Complex.differentiable_exp.analyticAt z).meromorphicOrderAt_eq]
    simp

private lemma valueMultiplicity_inv_exp_zero_top (z : ℂ) :
    valueMultiplicity (fun w ↦ (Complex.exp w)⁻¹) 0 z = 0 ∧
      valueMultiplicity (fun w ↦ (Complex.exp w)⁻¹) ⊤ z = 0 := by
  have hm : Meromorphic (fun w ↦ (Complex.exp w)⁻¹) :=
    Meromorphic.inv fun w ↦ (Complex.differentiable_exp.analyticAt w).meromorphicAt
  have han : AnalyticAt ℂ (fun w ↦ (Complex.exp w)⁻¹) z :=
    (Complex.differentiable_exp.analyticAt z).inv (Complex.exp_ne_zero z)
  have hord : meromorphicOrderAt (fun w ↦ (Complex.exp w)⁻¹) z = 0 := by
    rw [han.meromorphicOrderAt_eq,
      han.analyticOrderAt_eq_zero.mpr (inv_ne_zero (Complex.exp_ne_zero z))]
    simp
  exact ⟨by rw [valueMultiplicity_zero, divisor_apply hm.meromorphicOn (mem_univ z), hord]; simp,
    by rw [valueMultiplicity_top, divisor_apply hm.meromorphicOn (mem_univ z), hord]; simp⟩

/-- `Complex.exp` and `fun z ↦ (Complex.exp z)⁻¹` share `0`, `1`, `-1`, and `⊤` CM
(`ShareValueWithWeight · · a ⊤`). -/
theorem shareValueWithWeight_exp_inv_exp {a : WithTop ℂ}
    (ha : a ∈ ({(0 : WithTop ℂ), ((1 : ℂ) : WithTop ℂ), ((-1 : ℂ) : WithTop ℂ), ⊤} :
      Finset (WithTop ℂ))) :
    ShareValueWithWeight Complex.exp (fun z ↦ (Complex.exp z)⁻¹) a ⊤ := by
  have hexp_m : Meromorphic Complex.exp := fun z ↦
    (Complex.differentiable_exp.analyticAt z).meromorphicAt
  have hinv_m : Meromorphic (fun z ↦ (Complex.exp z)⁻¹) := hexp_m.inv
  rw [shareValueWithWeight_iff]; intro z
  simp only [top_add, min_top_right, Nat.cast_inj]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · rw [(valueMultiplicity_exp_zero_top z).1, (valueMultiplicity_inv_exp_zero_top z).1]
  · have hrel : (fun w ↦ Complex.exp w - 1) = (-Complex.exp) * fun w ↦ (Complex.exp w)⁻¹ - 1 := by
      ext w; simp only [Pi.mul_apply, Pi.neg_apply]; field_simp [Complex.exp_ne_zero w]; ring
    have hord := meromorphicOrderAt_mul_of_ne_zero (f := fun w ↦ (Complex.exp w)⁻¹ - 1)
      (Complex.differentiable_exp.analyticAt z).neg (neg_ne_zero.mpr (Complex.exp_ne_zero z))
    rw [← hrel] at hord
    rw [valueMultiplicity_coe, valueMultiplicity_coe,
      divisor_apply (hexp_m.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
      divisor_apply (hinv_m.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z), hord]
  · have hrel : (fun w ↦ Complex.exp w - (-1)) =
        Complex.exp * fun w ↦ (Complex.exp w)⁻¹ - (-1) := by
      ext w; simp only [Pi.mul_apply]; field_simp [Complex.exp_ne_zero w]; ring
    have hord := meromorphicOrderAt_mul_of_ne_zero (f := fun w ↦ (Complex.exp w)⁻¹ - (-1))
      (Complex.differentiable_exp.analyticAt z) (Complex.exp_ne_zero z)
    rw [← hrel] at hord
    rw [valueMultiplicity_coe, valueMultiplicity_coe,
      divisor_apply (hexp_m.fun_sub (Meromorphic.const (-1))).meromorphicOn (mem_univ z),
      divisor_apply (hinv_m.fun_sub (Meromorphic.const (-1))).meromorphicOn (mem_univ z), hord]
  · rw [(valueMultiplicity_exp_zero_top z).2, (valueMultiplicity_inv_exp_zero_top z).2]

/-- Benchmark 1: `Complex.exp` and `fun z ↦ (Complex.exp z)⁻¹` satisfy Fang's 1-CM +
`δ₂`-sum > 3 theorem (`δ₂`-sum = `4 > 3`) and satisfy `f * g = 1`. -/
theorem exp_and_inv_exp_satisfy_fang_uniqueness :
    (3 < truncatedDeficiency Complex.exp 0 2 +
      truncatedDeficiency (fun z ↦ (Complex.exp z)⁻¹) 0 2 +
      truncatedDeficiency Complex.exp ⊤ 2 +
      truncatedDeficiency (fun z ↦ (Complex.exp z)⁻¹) ⊤ 2) ∧
    ((∀ᶠ z in codiscrete ℂ, Complex.exp z * (Complex.exp z)⁻¹ = 1) ∨
      (Complex.exp =ᶠ[codiscrete ℂ] fun z ↦ (Complex.exp z)⁻¹)) := by
  have hexp_m : Meromorphic Complex.exp := fun z ↦
    (Complex.differentiable_exp.analyticAt z).meromorphicAt
  have h01 := truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero
    (fun z ↦ (valueMultiplicity_exp_zero_top z).1) 2
  have h02 := truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero
    (fun z ↦ (valueMultiplicity_inv_exp_zero_top z).1) 2
  have ht1 := truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero
    (fun z ↦ (valueMultiplicity_exp_zero_top z).2) 2
  have ht2 := truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero
    (fun z ↦ (valueMultiplicity_inv_exp_zero_top z).2) 2
  have hdelta : 3 < truncatedDeficiency Complex.exp 0 2 +
      truncatedDeficiency (fun z ↦ (Complex.exp z)⁻¹) 0 2 +
      truncatedDeficiency Complex.exp ⊤ 2 +
      truncatedDeficiency (fun z ↦ (Complex.exp z)⁻¹) ⊤ 2 := by rw [h01, h02, ht1, ht2]; norm_num
  refine ⟨hdelta, uniqueness_of_share_one_cm_of_sum_truncatedDeficiency_gt_three hexp_m hexp_m.inv
    isTranscendental_exp.not_eventuallyEq_codiscrete_const not_eventuallyEq_codiscrete_const_inv_exp
    (shareValueWithWeight_exp_inv_exp (by simp)) hdelta⟩

/-- Benchmark 2: `Complex.exp` and `fun z ↦ (Complex.exp z)⁻¹` satisfy Nevanlinna's Four-Value
Theorem on `{0, 1, -1, ⊤}`. -/
theorem exp_and_inv_exp_four_value_moebius :
    ∃ α β γ δ : ℂ, α * δ - β * γ ≠ 0 ∧
      ∀ᶠ z in codiscrete ℂ, Complex.exp z =
        (α * (Complex.exp z)⁻¹ + β) / (γ * (Complex.exp z)⁻¹ + δ) :=
  nevanlinna_four_value_theorem' (fun z ↦ (Complex.differentiable_exp.analyticAt z).meromorphicAt)
    (fun z ↦ ((Complex.differentiable_exp.analyticAt z).meromorphicAt).inv)
    isTranscendental_exp.not_eventuallyEq_codiscrete_const not_eventuallyEq_codiscrete_const_inv_exp
    ((0 : ℂ) : WithTop ℂ) ((1 : ℂ) : WithTop ℂ) ((-1 : ℂ) : WithTop ℂ) ⊤
    (by intro h; exact absurd (WithTop.coe_eq_coe.mp h) (by norm_num))
    (by intro h; exact absurd (WithTop.coe_eq_coe.mp h) (by norm_num)) WithTop.coe_ne_top
    (by intro h; exact absurd (WithTop.coe_eq_coe.mp h) (by norm_num))
    WithTop.coe_ne_top WithTop.coe_ne_top
    (shareValueWithWeight_exp_inv_exp (by simp)) (shareValueWithWeight_exp_inv_exp (by simp))
    (shareValueWithWeight_exp_inv_exp (by simp)) (shareValueWithWeight_exp_inv_exp (by simp))

/-- Sharpness benchmark for Fang's theorem: `f(z) = exp z` and `g(z) = 2 - exp z` share `1` CM,
have `δ₂(0, f) + δ₂(0, g) + δ₂(⊤, f) + δ₂(⊤, g) = 3`, and satisfy neither `f * g = 1` nor
`f = g` codiscretely. -/
theorem fang_uniqueness_sharpness_exp_sub :
    ShareValueWithWeight Complex.exp (fun z ↦ 2 - Complex.exp z) (1 : ℂ) ⊤ ∧
      truncatedDeficiency Complex.exp 0 2 +
        truncatedDeficiency (fun z ↦ 2 - Complex.exp z) 0 2 +
        truncatedDeficiency Complex.exp ⊤ 2 +
        truncatedDeficiency (fun z ↦ 2 - Complex.exp z) ⊤ 2 = 3 ∧
      ¬ (∀ᶠ z in codiscrete ℂ, Complex.exp z * (2 - Complex.exp z) = 1) ∧
      ¬ (Complex.exp =ᶠ[codiscrete ℂ] fun z ↦ 2 - Complex.exp z) := by
  let g : ℂ → ℂ := fun z ↦ 2 - Complex.exp z
  have hexp_m : Meromorphic Complex.exp := fun z ↦
    (Complex.differentiable_exp.analyticAt z).meromorphicAt
  have hg_m : Meromorphic g := (Meromorphic.const 2).fun_sub hexp_m
  have hng : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w := by
    rintro ⟨w, hw⟩
    exact isTranscendental_exp.not_eventuallyEq_codiscrete_const
      ⟨2 - w, hw.mono fun z hz ↦ by dsimp only [g] at hz; linear_combination -hz⟩
  have hshare : ShareValueWithWeight Complex.exp g (1 : ℂ) ⊤ := by
    rw [shareValueWithWeight_iff]; intro z; simp only [top_add, min_top_right, Nat.cast_inj]
    rw [valueMultiplicity_coe, valueMultiplicity_coe]
    have hsub : (fun w ↦ g w - (1 : ℂ)) = -(fun w ↦ Complex.exp w - (1 : ℂ)) := by
      ext w; dsimp only [g]; simp only [Pi.neg_apply]; ring
    rw [divisor_apply (hexp_m.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
      divisor_apply (hg_m.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
      hsub, ← meromorphicOrderAt_neg]
  have h01 := truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero
    (fun z ↦ (valueMultiplicity_exp_zero_top z).1) 2
  have ht1 := truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero
    (fun z ↦ (valueMultiplicity_exp_zero_top z).2) 2
  have ht2 : truncatedDeficiency g ⊤ 2 = 1 :=
    truncatedDeficiency_eq_one_of_forall_valueMultiplicity_eq_zero (fun z ↦ by
      rw [valueMultiplicity_top, divisor_apply hg_m.meromorphicOn (mem_univ z)]
      have hord : 0 ≤ meromorphicOrderAt g z :=
        ((analyticAt_const (v := (2 : ℂ))).sub
          (Complex.differentiable_exp.analyticAt z)).meromorphicOrderAt_nonneg
      cases ho : meromorphicOrderAt g z with
      | top => simp
      | coe n =>
        have hn := WithTop.coe_le_coe.mp (ho ▸ hord)
        rw [WithTop.untop₀_coe]; omega) 2
  have hg0 : truncatedDeficiency g 0 2 = 0 := by
    refine le_antisymm ?_ (truncatedDeficiency_nonneg g 0 2)
    have hlim_ge : 1 ≤ Filter.limsup
        (fun r ↦ kTruncatedLogCounting g 0 2 r / characteristic g ⊤ r) atTop := by
      let s : Finset (WithTop ℂ) := {(0 : WithTop ℂ), ((2 : ℂ) : WithTop ℂ), ⊤}
      obtain ⟨S, hS, hbound⟩ := second_main_theorem_meromorphic hexp_m
        isTranscendental_exp.not_eventuallyEq_codiscrete_const s
      obtain ⟨E, hE, hSE⟩ := (isSmallError_def Complex.exp S).mp hS
      have h0_eq : truncatedLogCounting g 0 = truncatedLogCounting Complex.exp (2 : ℂ) := by
        have hdiv : (valueDivisor g 0).truncate₁ =
            (valueDivisor Complex.exp (2 : ℂ)).truncate₁ := by
          ext z
          have hsub : g = -(fun w ↦ Complex.exp w - (2 : ℂ)) := by
            ext w; dsimp only [g]; simp only [Pi.neg_apply]; ring
          rw [Function.locallyFinsuppWithin.truncate_apply,
            Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply, valueDivisor_apply,
            valueMultiplicity_zero, valueMultiplicity_coe,
            divisor_apply hg_m.meromorphicOn (mem_univ z),
            divisor_apply (hexp_m.fun_sub (Meromorphic.const 2)).meromorphicOn (mem_univ z),
            hsub, ← meromorphicOrderAt_neg]
        ext r; rw [← logCounting_valueDivisor_truncate₁, hdiv, logCounting_valueDivisor_truncate₁]
      have hsmt_r : ∀ r : ℝ, 1 ≤ r →
          characteristic Complex.exp ⊤ r ≤ kTruncatedLogCounting g 0 2 r + S r := fun r hr1 ↦ by
        have hb := hbound r hr1
        have hs1 : (0 : WithTop ℂ) ∉ ({((2 : ℂ) : WithTop ℂ), ⊤} : Finset (WithTop ℂ)) := by simp
        have hs2 : ((2 : ℂ) : WithTop ℂ) ∉ ({⊤} : Finset (WithTop ℂ)) := by simp
        have hcard : s.card = 3 := by
          rw [Finset.card_insert_of_notMem hs1, Finset.card_insert_of_notMem hs2,
            Finset.card_singleton]
        have hsum : ∑ a ∈ s, truncatedLogCounting Complex.exp a r =
            truncatedLogCounting Complex.exp 0 r + truncatedLogCounting Complex.exp (2 : ℂ) r +
              truncatedLogCounting Complex.exp ⊤ r := by
          change ∑ a ∈ insert (0 : WithTop ℂ) (insert ((2 : ℂ) : WithTop ℂ) {⊤}),
              truncatedLogCounting Complex.exp a r = _
          rw [Finset.sum_insert hs1, Finset.sum_insert hs2, Finset.sum_singleton]; ring
        have h0_z : truncatedLogCounting Complex.exp 0 r = 0 := by
          have hd : (valueDivisor Complex.exp 0).truncate₁ = 0 := by
            ext z
            simp only [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply,
              (valueMultiplicity_exp_zero_top z).1]
            simp
          rw [← logCounting_valueDivisor_truncate₁, hd, map_zero]; rfl
        have ht_z : truncatedLogCounting Complex.exp ⊤ r = 0 := by
          have hd : (valueDivisor Complex.exp ⊤).truncate₁ = 0 := by
            ext z
            simp only [Function.locallyFinsuppWithin.truncate_apply, valueDivisor_apply,
              (valueMultiplicity_exp_zero_top z).2]
            simp
          rw [← logCounting_valueDivisor_truncate₁, hd, map_zero]; rfl
        have hle2 : truncatedLogCounting g 0 r ≤ kTruncatedLogCounting g 0 2 r := by
          rw [← kTruncatedLogCounting_one]
          exact kTruncatedLogCounting_mono_p g 0 (by decide : 1 ≤ 2) hr1
        rw [hcard, hsum, h0_z, ht_z, ← h0_eq] at hb; norm_num at hb; linarith
      let C := Real.posLog ‖(-2 : ℂ)‖ + Real.log 2
      have hT_g : ∀ r : ℝ, characteristic g ⊤ r ≤ characteristic Complex.exp ⊤ r + C := fun r ↦ by
        have hneg : characteristic (-Complex.exp) ⊤ r = characteristic Complex.exp ⊤ r := by
          have hdiv : divisor (-Complex.exp) univ = divisor Complex.exp univ := by
            ext z; rw [divisor_apply hexp_m.neg.meromorphicOn (mem_univ z),
              divisor_apply hexp_m.meromorphicOn (mem_univ z), ← meromorphicOrderAt_neg]
          simp [characteristic, proximity_top, logCounting_top, hdiv]
        have hg_sh : (fun w ↦ (-Complex.exp) w - (-2 : ℂ)) = g := by
          ext w; dsimp only [g]; simp only [Pi.neg_apply]; ring
        have hsh := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := (-2 : ℂ))
          (r := r) hexp_m.neg)).1
        rw [hg_sh, hneg] at hsh; dsimp only [C]; linarith
      have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop
          (fun r ↦ kTruncatedLogCounting g 0 2 r / characteristic g ⊤ r) := by
        obtain ⟨C_g, _, hCg⟩ := exists_logCounting_le_characteristic_add_const hg_m 0
        refine ⟨1 + C_g, Filter.eventually_map.mpr ?_⟩
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          (tendsto_characteristic_top_atTop hg_m hng).eventually_ge_atTop 1] with r hr1 hT1
        have hN := (kTruncatedLogCounting_le_logCounting g 0 2 hr1).trans (hCg r hr1)
        rw [div_le_iff₀ (zero_lt_one.trans_le hT1)]; nlinarith
      by_contra! hlt
      let ε : ℝ := min ((1 - Filter.limsup
          (fun r ↦ kTruncatedLogCounting g 0 2 r / characteristic g ⊤ r) atTop) / 2) (1 / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε_lt : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
      let δ : ℝ := ε / 2
      have hδ_pos : 0 < δ := by positivity
      have hev : ∀ᶠ r in atTop, 1 ≤ r ∧ 0 < characteristic Complex.exp ⊤ r ∧
          0 < characteristic g ⊤ r ∧ C ≤ δ * characteristic Complex.exp ⊤ r :=
        eventually_ge_atTop (1 : ℝ) |>.and <|
          (tendsto_characteristic_top_atTop hexp_m
            isTranscendental_exp.not_eventuallyEq_codiscrete_const).eventually_gt_atTop 0 |>.and <|
          (tendsto_characteristic_top_atTop hg_m hng).eventually_gt_atTop 0 |>.and <|
          ((tendsto_characteristic_top_atTop hexp_m
            isTranscendental_exp.not_eventuallyEq_codiscrete_const).eventually_ge_atTop
            (C / δ)).mono fun r hr ↦ by rwa [div_le_iff₀ hδ_pos, mul_comm _ δ] at hr
      have hfreq : ∃ᶠ r in atTop,
          1 - ε ≤ kTruncatedLogCounting g 0 2 r / characteristic g ⊤ r :=
        ((hev.and (hSE δ hδ_pos)).and_frequently hE.frequently_notMem).mono fun r ⟨⟨⟨hr1, hTe, hTg,
            hC_le⟩, hSr⟩, hrE⟩ ↦ by
          have hS_abs : |S r| ≤ δ * characteristic Complex.exp ⊤ r := hSr hrE
          have hlow : (1 - δ) * characteristic Complex.exp ⊤ r ≤ kTruncatedLogCounting g 0 2 r := by
            linarith [hsmt_r r hr1, (abs_le.mp hS_abs).2]
          have hupp : characteristic g ⊤ r ≤ (1 + δ) * characteristic Complex.exp ⊤ r := by
            linarith [hT_g r]
          have hnum : (1 - ε) * characteristic g ⊤ r ≤ kTruncatedLogCounting g 0 2 r := by
            have h1e : 0 ≤ 1 - ε := by linarith
            have hpoly : (1 - ε) * (1 + δ) ≤ 1 - δ := by
              have hε_eq : ε = 2 * δ := by ring
              rw [hε_eq]; nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hupp h1e,
              mul_le_mul_of_nonneg_right hpoly hTe.le]
          exact (le_div_iff₀ hTg).mpr hnum
      have hle_lim := Filter.le_limsup_of_frequently_le hfreq hbdd
      have : ε ≤ (1 - Filter.limsup
          (fun r ↦ kTruncatedLogCounting g 0 2 r / characteristic g ⊤ r) atTop) / 2 :=
        min_le_left _ _
      linarith
    rw [truncatedDeficiency_def]; linarith
  refine ⟨hshare, by rw [h01, hg0, ht1, ht2]; norm_num, fun hprod ↦ ?_, fun heq ↦ ?_⟩
  · exact isTranscendental_exp.not_eventuallyEq_codiscrete_const
      ⟨1, hprod.mono fun z hz ↦ by
        have hsq : (Complex.exp z - 1) ^ 2 = 0 := by linear_combination -hz
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)⟩
  · exact isTranscendental_exp.not_eventuallyEq_codiscrete_const
      ⟨1, heq.mono fun z hz ↦ by dsimp only [g] at hz; linear_combination (1 / 2 : ℂ) * hz⟩

end Benchmarks

end ValueDistribution
