module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroCountBound
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TopLineVerify
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroTableA
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroTableB

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight
import TauCeti.NumberTheory.LFunctions.Zeros.Divisor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HardyZ

/-!
# Verification of the Riemann Hypothesis up to $T = 4005/2 = 2002.5$

This module bridges the weighted zero count `zetaZeroCountPos` to
`ExplicitPrimeAbundancy.zetaZeroCount` (`ZetaZeroCount`) and combines `ZeroTableA`/`ZeroTableB`
with `TopLineVerify` and `ZetaFiniteHeight.riemannHypothesis_9019` to prove:
1. `zetaZeroCountPos_top`: `zetaZeroCountPos (4005 / 2) = 1519`.
2. `riemannHypothesis_up_to_top`: every nontrivial zero $\rho$ of $\zeta$ with
   $|\mathrm{Im}\,\rho| \le 4005/2$ lies on the critical line $\mathrm{Re}\,\rho = 1/2$
   and satisfies $27/2 < |\mathrm{Im}\,\rho|$.
3. `abs_im_gt_of_zetaZeroSupport`: every nontrivial zero $\rho$ of $\zeta$ satisfies
   $27/2 < |\mathrm{Im}\,\rho|$.
-/

open Real Complex
open scoped ComplexConjugate

namespace Nat.ExplicitPrimeAbundancy

public section

private noncomputable abbrev ξ : ℂ → ℂ := TauCeti.LFunctions.zetaEntireCompletion

/-! ### Bridging `zetaZeroCountPos` to `ZetaZeroCount` and upper bound at `T = 4005 / 2` -/

private lemma zetaZeroCountPos_eq_zetaZeroCount (T : ℝ) :
    zetaZeroCountPos T = _root_.ExplicitPrimeAbundancy.zetaZeroCount T := by
  classical
  rw [zetaZeroCountPos, _root_.ExplicitPrimeAbundancy.zetaZeroCount_eq]
  set f : ℂ → ℕ := fun ρ ↦
    if 0 < ρ.im ∧ ρ.im ≤ T then analyticOrderNatAt ξ ρ else 0
  have hsupp_cond : ∀ ρ ∈ Function.support f, ξ ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T := by
    intro ρ hρ
    simp only [f, Function.mem_support, ne_eq] at hρ
    split_ifs at hρ with him
    · refine ⟨?_, him⟩
      by_contra hne
      have hana : AnalyticAt ℂ ξ ρ :=
        TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
      have h0 : analyticOrderAt ξ ρ = 0 := hana.analyticOrderAt_eq_zero.mpr hne
      exact hρ (by simp [analyticOrderNatAt, h0])
    · exact absurd rfl hρ
  have hsupp : Function.support f ⊆ ((zetaZeroFinset T).image Subtype.val : Set ℂ) := by
    intro ρ hρ
    obtain ⟨hξ0, him⟩ := hsupp_cond ρ hρ
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_zetaZeroFinset_iff]
    exact ⟨⟨ρ, mem_zetaZeroSupport_iff.mpr hξ0⟩, him, rfl⟩
  rw [finsum_eq_sum_of_support_subset f hsupp,
    Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  have hmem := mem_zetaZeroFinset_iff.mp hρ
  simp only [f, hmem]
  have h1 := TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
    |>.toNat_divisor_entireCompletion ρ
  have h2 := TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation
    |>.analyticOrderNatAt_entireCompletion_eq_toNat_divisor_completed ρ
  rw [TauCeti.LFunctions.riemannZetaData_entireCompletion] at h1 h2
  exact h1.trans h2.symm

private lemma theta_top_lt :
    _root_.ExplicitPrimeAbundancy.riemannSiegelTheta (4005 / 2) < 4770 := by
  have hble : Nat.ble (thetaFix 2002500).2 4769950000000 = true := rfl
  have hle : (thetaFix 2002500).2 ≤ 4769950000000 := Nat.ble_eq.mp hble
  have hsd := thetaFix_sound (m := 2002500) (by omega) (by omega)
  have hm_eq : ((2002500 : ℕ) : ℝ) / 1000 = 4005 / 2 := by norm_num
  rw [hm_eq] at hsd
  have hfx_le : fxVal (thetaFix 2002500) ≤ 4769.95 := by
    have h1 : fxVal (thetaFix 2002500) ≤ ((thetaFix 2002500).2 : ℝ) / 1000000000 := by
      rcases thetaFix 2002500 with ⟨b, n⟩
      cases b with
      | true => simp [fxVal_true]
      | false =>
        simp only [fxVal_false]
        linarith [show (0 : ℝ) ≤ (n : ℝ) / 1000000000 by positivity]
    have h2 : ((thetaFix 2002500).2 : ℝ) ≤ 4769950000000 := by exact_mod_cast hle
    linarith
  have herr : (((200000 * 1000000000) / (2002500 * 2002500) +
      (3 * 2002500) / 1000 + 10 : ℕ) : ℝ) / 1000000000 < 0.01 := by norm_num
  have hlt_st : riemannSiegelTheta (4005 / 2) < 4770 := by
    linarith [(abs_le.mp hsd).1]
  rw [_root_.ExplicitPrimeAbundancy.riemannSiegelTheta_eq]
  simpa [riemannSiegelTheta] using hlt_st

private lemma zetaZeroCountPos_top_le : zetaZeroCountPos (4005 / 2) ≤ 1519 := by
  rw [zetaZeroCountPos_eq_zetaZeroCount]
  have hcnt := _root_.ExplicitPrimeAbundancy.abs_zetaZeroCount_sub_lt_half_of_re_pos
    (T := 4005 / 2) (by norm_num) fun σ h1 h2 ↦ re_riemannZeta_topLine_pos σ ⟨h1, h2⟩
  have hdiv : _root_.ExplicitPrimeAbundancy.riemannSiegelTheta (4005 / 2) / Real.pi <
      1518.5 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [theta_top_lt, Real.pi_gt_d4]
  have hlt : (_root_.ExplicitPrimeAbundancy.zetaZeroCount (4005 / 2) : ℝ) < 1520 := by
    linarith [(abs_lt.mp hcnt).2]
  have : _root_.ExplicitPrimeAbundancy.zetaZeroCount (4005 / 2) < 1520 := by exact_mod_cast hlt
  omega

/-! ### Combining the 1,519 critical-line zeros with the zero-count upper bound -/

private lemma half_add_im_mem_zetaZeroSupport_of_hardyZ_eq_zero {t : ℝ} (ht : hardyZ t = 0) :
    (1 / 2 : ℂ) + (t : ℂ) * I ∈ zetaZeroSupport := by
  rw [mem_zetaZeroSupport_iff, TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff]
  exact ⟨(hardyZ_eq_zero_iff t).mp ht, by simp⟩

private lemma exists_criticalLine_finset_top :
    ∃ zs : Finset zetaZeroSupport,
      zs.card = 1519 ∧
      zs ⊆ zetaZeroFinset (4005 / 2) ∧
      ∀ ρ ∈ zs, (ρ : ℂ).re = 1 / 2 ∧ (27 / 2 : ℝ) < (ρ : ℂ).im := by
  classical
  obtain ⟨zA, hcardA, hmemA⟩ := tableA_hardyZ_zeros
  obtain ⟨zB, hcardB, hmemB⟩ := tableB_hardyZ_zeros
  have hdisj : Disjoint zA zB := by
    rw [Finset.disjoint_left]
    intro t htA htB
    linarith [(hmemA t htA).2.1, (hmemB t htB).1]
  set zAB : Finset ℝ := zA ∪ zB
  have hcardAB : zAB.card = 1519 := by
    rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
  have hmemAB : ∀ t ∈ zAB, (27 / 2 : ℝ) < t ∧ t < 4005 / 2 ∧ hardyZ t = 0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with hA | hB
    · have h := hmemA t hA; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
    · have h := hmemB t hB; exact ⟨by linarith [h.1], h.2.1, h.2.2⟩
  set f : {t : ℝ // t ∈ zAB} → zetaZeroSupport := fun t ↦
    ⟨(1 / 2 : ℂ) + (t.val : ℂ) * I,
      half_add_im_mem_zetaZeroSupport_of_hardyZ_eq_zero (hmemAB t.val t.property).2.2⟩
  set zs : Finset zetaZeroSupport := zAB.attach.image f
  have hcard_zs : zs.card = 1519 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, hcardAB]
    · intro a b hab
      have him := congrArg (fun x : zetaZeroSupport ↦ (x : ℂ).im) hab
      simp only [f, add_im, div_ofNat_im, one_im, zero_div, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, mul_zero, mul_one, add_zero, zero_add] at him
      exact Subtype.ext him
  refine ⟨zs, hcard_zs, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hρ
    rw [mem_zetaZeroFinset_iff]
    have ht := hmemAB t.val t.property
    have him : ((f t : zetaZeroSupport) : ℂ).im = t.val := by simp [f]
    rw [him]
    exact ⟨by linarith [ht.1], ht.2.1.le⟩
  · intro ρ hρ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hρ
    have ht := hmemAB t.val t.property
    have hre : ((f t : zetaZeroSupport) : ℂ).re = 1 / 2 := by simp [f]
    have him : ((f t : zetaZeroSupport) : ℂ).im = t.val := by simp [f]
    exact ⟨hre, by rw [him]; exact ht.1⟩

private lemma one_le_toNat_divisor_xi (ρ : zetaZeroSupport) :
    1 ≤ (MeromorphicOn.divisor ξ Set.univ (ρ : ℂ)).toNat := by
  have hne : MeromorphicOn.divisor ξ Set.univ (ρ : ℂ) ≠ 0 := ρ.property
  have hnonneg : 0 ≤ MeromorphicOn.divisor ξ Set.univ (ρ : ℂ) := by
    simpa [ξ, TauCeti.LFunctions.riemannZetaData_entireCompletion] using
      TauCeti.LFunctions.riemannZetaData_hasMeromorphicContinuation.divisor_entireCompletion_nonneg
        Set.univ (ρ : ℂ)
  omega

/-- Exact count of nontrivial zeros of $\zeta$ in the upper half-plane up to height $4005/2$:
there are precisely `1519` zeros (counted with multiplicity) with
$0 < \mathrm{Im}\,\rho \le 4005/2$. -/
theorem zetaZeroCountPos_top : zetaZeroCountPos (4005 / 2) = 1519 := by
  obtain ⟨zs, hcard, hsub, _⟩ := exists_criticalLine_finset_top
  have hge : 1519 ≤ zetaZeroCountPos (4005 / 2) := by
    calc 1519 = ∑ _ρ ∈ zs, (1 : ℕ) := by simp [hcard]
      _ ≤ ∑ ρ ∈ zs, (MeromorphicOn.divisor ξ Set.univ (ρ : ℂ)).toNat :=
          Finset.sum_le_sum fun ρ _ ↦ one_le_toNat_divisor_xi ρ
      _ ≤ ∑ ρ ∈ zetaZeroFinset (4005 / 2), (MeromorphicOn.divisor ξ Set.univ (ρ : ℂ)).toNat :=
          Finset.sum_le_sum_of_subset hsub
      _ = zetaZeroCountPos (4005 / 2) := rfl
  exact le_antisymm zetaZeroCountPos_top_le hge

/-- **Riemann Hypothesis up to height $4005/2 = 2002.5$**: every nontrivial zero $\rho$ of
$\zeta$ with $|\mathrm{Im}\,\rho| \le 4005/2$ lies on the critical line $\mathrm{Re}\,\rho = 1/2$,
and satisfies $27/2 < |\mathrm{Im}\,\rho|$. -/
theorem riemannHypothesis_up_to_top {ρ : zetaZeroSupport} (hρ : |(ρ : ℂ).im| ≤ 4005 / 2) :
    (ρ : ℂ).re = 1 / 2 ∧ (27 / 2 : ℝ) < |(ρ : ℂ).im| := by
  have hξ0 : ξ (ρ : ℂ) = 0 := mem_zetaZeroSupport_iff.mp ρ.property
  obtain ⟨hζ0, hre0⟩ := TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff.mp hξ0
  have hre : (ρ : ℂ).re = 1 / 2 :=
    (_root_.ExplicitPrimeAbundancy.riemannHypothesis_9019
      hζ0 hre0 (by linarith [hρ])).1
  obtain ⟨zs, hcard, hsub, hcrit⟩ := exists_criticalLine_finset_top
  have htop : zetaZeroCountPos (4005 / 2) = 1519 := zetaZeroCountPos_top
  have hpos_gt : ∀ ρ' : zetaZeroSupport, 0 < (ρ' : ℂ).im → (ρ' : ℂ).im ≤ 4005 / 2 →
      (27 / 2 : ℝ) < (ρ' : ℂ).im := by
    intro ρ' him_pos him_le
    have hmem_all : ρ' ∈ zetaZeroFinset (4005 / 2) :=
      mem_zetaZeroFinset_iff.mpr ⟨him_pos, him_le⟩
    have hmem_zs : ρ' ∈ zs := by
      by_contra hnot
      have hsub' : insert ρ' zs ⊆ zetaZeroFinset (4005 / 2) :=
        Finset.insert_subset hmem_all hsub
      have hgt : 1519 < zetaZeroCountPos (4005 / 2) := by
        calc 1519 < 1519 + 1 := by omega
          _ = (insert ρ' zs).card := by rw [Finset.card_insert_of_notMem hnot, hcard]
          _ = ∑ _x ∈ insert ρ' zs, (1 : ℕ) := by simp
          _ ≤ ∑ x ∈ insert ρ' zs, (MeromorphicOn.divisor ξ Set.univ (x : ℂ)).toNat :=
              Finset.sum_le_sum fun x _ ↦ one_le_toNat_divisor_xi x
          _ ≤ zetaZeroCountPos (4005 / 2) := Finset.sum_le_sum_of_subset hsub'
      omega
    exact (hcrit ρ' hmem_zs).2
  have him_ne : (ρ : ℂ).im ≠ 0 := fun him ↦
    TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_im_eq_zero him hξ0
  refine ⟨hre, ?_⟩
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · set ρ' : zetaZeroSupport := conjEquivZetaZeros ρ
    have him' : (ρ' : ℂ).im = -(ρ : ℂ).im := by
      change (conj (ρ : ℂ)).im = -(ρ : ℂ).im
      exact Complex.conj_im _
    have h := hpos_gt ρ' (by linarith) (by rw [him']; linarith [(abs_le.mp hρ).1])
    rw [abs_of_neg him_neg]
    linarith
  · rw [abs_of_pos him_pos]
    exact hpos_gt ρ him_pos (by linarith [(abs_le.mp hρ).2])

/-- Every nontrivial zero of $\zeta$ has imaginary part strictly greater than $27/2 = 13.5$ in
absolute value. -/
theorem abs_im_gt_of_zetaZeroSupport (ρ : zetaZeroSupport) : (27 / 2 : ℝ) < |(ρ : ℂ).im| := by
  by_cases h : |(ρ : ℂ).im| ≤ 4005 / 2
  · exact (riemannHypothesis_up_to_top h).2
  · push Not at h
    linarith

end

end Nat.ExplicitPrimeAbundancy
