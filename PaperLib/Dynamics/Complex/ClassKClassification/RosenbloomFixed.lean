module

public import PaperLib.Analysis.Complex.PicardMontel

import PaperLib.Analysis.Nevanlinna.CartanConvexity
import PaperLib.Analysis.Nevanlinna.CompositionGrowth
import PaperLib.Analysis.Nevanlinna.MeromorphicSMT
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Rosenbloom's Second-Iterate Fixed-Point Theorem for Transcendental Entire Functions

This module proves that every transcendental entire function $G \colon \mathbb{C} \to \mathbb{C}$
is non-injective, closed under composition with another transcendental entire function, and admits
infinitely many periodic points of period dividing $2$ (`{z : ℂ | G (G z) = z}.Infinite`). The
proof combines Clunie's radial-band composition counting bound, Cartan convexity of
$t \mapsto T(\mathrm{e}^t, G)$, and Nevanlinna's Second Main Theorem applied to the auxiliary
quotient $q(z) = (G(G(z)) - z) / (G(z) - z)$ at $\{\infty, 0, 1\}$.

## Main declarations

* `Complex.IsTranscendentalEntire.not_injective`
* `Complex.IsTranscendentalEntire.comp`
* `Complex.IsTranscendentalEntire.infinite_fixedPts_iterate_two`
-/

@[expose] public section

/-! ### Section 1: Rosenbloom's Theorem ($k = 2$) for Transcendental Entire Functions -/

namespace Complex

open Asymptotics Filter Function MeasureTheory MeromorphicOn Metric Polynomial Real Set Topology
  ValueDistribution
open scoped ENNReal

section Rosenbloom

private lemma meromorphic_of_differentiable {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Meromorphic g :=
  fun z ↦ (hg.analyticAt z).meromorphicAt

private lemma meromorphicOrderAt_const_ne_top {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    meromorphicOrderAt (fun _ : ℂ ↦ c) z ≠ ⊤ := by
  intro htop
  have hcod := ((Meromorphic.const c).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
    ⟨z, htop⟩
  have hnhds : (fun _ : ℂ ↦ c) =ᶠ[𝓝[≠] (0 : ℂ)] 0 :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod 0
  have hc0 : c = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hnhds.symm)
  exact hc hc0

private lemma meromorphicOrderAt_id_ne_top (z : ℂ) :
    meromorphicOrderAt (id : ℂ → ℂ) z ≠ ⊤ := by
  intro htop
  have hid_mero : Meromorphic (id : ℂ → ℂ) := meromorphic_of_differentiable differentiable_id
  have hcod := (hid_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
  have hnhds : (id : ℂ → ℂ) =ᶠ[𝓝[≠] (1 : ℂ)] 0 :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod 1
  have h10 : (1 : ℂ) = 0 := tendsto_nhds_unique
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hnhds.symm)
  exact one_ne_zero h10

private lemma characteristic_polynomial_isBigO_log (p : ℂ[X]) :
    characteristic p.eval ⊤ =O[atTop] Real.log := by
  have heq : p.eval = evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) p) :=
    funext fun z ↦ (evalRatFunc_algebraMap p z).symm
  rw [heq]
  exact isBigO_characteristic_evalRatFunc_log (algebraMap ℂ[X] (RatFunc ℂ) p)

private lemma characteristic_linear_le_log (a b : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, Real.exp 1 ≤ r →
      characteristic (fun z : ℂ ↦ a * z + b) ⊤ r ≤ 2 * Real.log r + C := by
  have hC_nn : 0 ≤ posLog ‖a‖ + posLog ‖b‖ + Real.log 2 :=
    add_nonneg (add_nonneg posLog_nonneg posLog_nonneg) (Real.log_nonneg one_le_two)
  refine ⟨posLog ‖a‖ + posLog ‖b‖ + Real.log 2, hC_nn, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hlog1 : 1 ≤ Real.log r := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
  have hid_mero : Meromorphic (id : ℂ → ℂ) := meromorphic_of_differentiable differentiable_id
  have ha_mero : Meromorphic (fun _ : ℂ ↦ a) := Meromorphic.const a
  have hb_mero : Meromorphic (fun _ : ℂ ↦ b) := Meromorphic.const b
  have hid_char : characteristic (id : ℂ → ℂ) ⊤ r ≤ Real.log r := by
    have hcnt : logCounting (id : ℂ → ℂ) ⊤ r = 0 := by
      have hdiv : (divisor (id : ℂ → ℂ) univ)⁻ = 0 := by
        ext z
        have hnn : 0 ≤ divisor (id : ℂ → ℂ) univ z := by
          rw [divisor_apply hid_mero.meromorphicOn (mem_univ z)]
          exact WithTop.untop₀_nonneg.mpr analyticAt_id.meromorphicOrderAt_nonneg
        exact negPart_eq_zero.mpr hnn
      rw [logCounting_top, hdiv, map_zero, Pi.zero_apply]
    have hprox : proximity (id : ℂ → ℂ) ⊤ r ≤ Real.log r := by
      rw [proximity_top]
      have hpt : ∀ z ∈ sphere (0 : ℂ) |r|, posLog ‖z‖ ≤ Real.log r := fun z hz ↦ by
        have hzn : ‖z‖ = r := by simpa [abs_of_pos hr0] using mem_sphere_zero_iff_norm.mp hz
        have h1 : 1 ≤ |r| := by
          rw [abs_of_pos hr0]
          exact hr1
        rw [hzn, posLog_eq_log h1]
      exact (circleAverage_mono hid_mero.meromorphicOn.circleIntegrable_posLog_norm
        (circleIntegrable_const (Real.log r) 0 r) hpt).trans_eq (circleAverage_const _ _ _)
    change proximity (id : ℂ → ℂ) ⊤ r + logCounting (id : ℂ → ℂ) ⊤ r ≤ Real.log r
    linarith
  by_cases ha0 : a = 0
  · subst ha0
    have heq : (fun z : ℂ ↦ (0 : ℂ) * z + b) = fun _ ↦ b := funext fun _ ↦ by simp
    rw [heq, characteristic_const]
    linarith [posLog_nonneg (x := ‖(0 : ℂ)‖), Real.log_pos one_lt_two]
  · have ha_ntop : ∀ z : ℂ, meromorphicOrderAt (fun _ : ℂ ↦ a) z ≠ ⊤ :=
      meromorphicOrderAt_const_ne_top ha0
    have hmul := characteristic_mul_top_le hr1 ha_mero ha_ntop hid_mero meromorphicOrderAt_id_ne_top
    have hadd := characteristic_add_top_le (ha_mero.mul hid_mero) hb_mero hr1
    have hfun : (fun z : ℂ ↦ a * z + b) = (fun _ : ℂ ↦ a) * id + fun _ : ℂ ↦ b := rfl
    rw [hfun]
    simp only [characteristic_const, Pi.add_apply] at hmul hadd
    linarith

private lemma logCounting_le_card_mul_log_of_support_subset {D : Function.locallyFinsupp ℂ ℤ}
    (hD1 : ∀ z : ℂ, D z ≤ 1) {F : Finset ℂ} (hsupp : ∀ z : ℂ, z ∉ F → D z = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1 ≤ r →
      D.logCounting r ≤ ((F.card + 1 : ℕ) : ℝ) * Real.log r + B := by
  let B : ℝ := ∑ z ∈ F, |Real.log ‖z‖|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨B, hB0, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have habs : |r| = r := abs_of_pos hr0
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr
  have hsub : Function.support
      (fun z : ℂ ↦ (D.toClosedBall r z : ℝ) * Real.log (r * ‖z‖⁻¹)) ⊆ F := by
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hzF
    by_cases hzb : z ∈ closedBall (0 : ℂ) |r|
    · rw [Function.locallyFinsuppWithin.toClosedBall_eval_within D hzb, hsupp z hzF] at hz
      simp at hz
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzb] at hz
      simp at hz
  rw [Function.locallyFinsuppWithin.logCounting, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    finsum_eq_sum_of_support_subset _ hsub]
  have hsum_le : (∑ z ∈ F, (D.toClosedBall r z : ℝ) * Real.log (r * ‖z‖⁻¹)) ≤
      ∑ z ∈ F, (Real.log r + |Real.log ‖z‖|) := by
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0
      simp only [norm_zero, inv_zero, mul_zero, Real.log_zero]
      exact add_nonneg hlog_nn (abs_nonneg _)
    · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      by_cases hzb : z ∈ closedBall (0 : ℂ) |r|
      · rw [Function.locallyFinsuppWithin.toClosedBall_eval_within D hzb]
        have hzr : ‖z‖ ≤ r := by rwa [mem_closedBall_zero_iff, habs] at hzb
        have hlog_pos : 0 ≤ Real.log (r * ‖z‖⁻¹) := by
          rw [← div_eq_mul_inv]
          exact Real.log_nonneg ((one_le_div hzn_pos).mpr hzr)
        have hDz_le : (D z : ℝ) ≤ 1 := by exact_mod_cast hD1 z
        calc (D z : ℝ) * Real.log (r * ‖z‖⁻¹)
            ≤ 1 * Real.log (r * ‖z‖⁻¹) := mul_le_mul_of_nonneg_right hDz_le hlog_pos
          _ = Real.log r - Real.log ‖z‖ := by
              rw [one_mul, Real.log_mul hr0.ne' (inv_ne_zero hzn_pos.ne'), Real.log_inv,
                sub_eq_add_neg]
          _ ≤ Real.log r + |Real.log ‖z‖| := by linarith [neg_le_abs (Real.log ‖z‖)]
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzb]
        simp only [Int.cast_zero, zero_mul]
        exact add_nonneg hlog_nn (abs_nonneg _)
  have hD0_le : (D 0 : ℝ) * Real.log r ≤ Real.log r := by
    have h1 : (D 0 : ℝ) ≤ 1 := by exact_mod_cast hD1 0
    exact (mul_le_mul_of_nonneg_right h1 hlog_nn).trans_eq (one_mul _)
  have hsum_eval : (∑ z ∈ F, (Real.log r + |Real.log ‖z‖|)) =
      (F.card : ℝ) * Real.log r + B := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  push_cast
  linarith

private lemma zeroMultiplicity_self_comp_eq_mul {G : ℂ → ℂ} (hG : IsTranscendentalEntire G)
    {a ω z : ℂ} (hz : G z = ω) (hω_pos : 0 < zeroMultiplicity (fun w ↦ G w - a) ω) :
    zeroMultiplicity (fun u ↦ G (G u) - a) z =
      zeroMultiplicity (fun w ↦ G w - a) ω * zeroMultiplicity (fun u ↦ G u - ω) z := by
  have hg_diff : Differentiable ℂ G := ((isTranscendentalEntire_def G).mp hG).1
  have hy : IsTranscendental G := hG.isTranscendental
  have hg_an : AnalyticAt ℂ G z := hg_diff.analyticAt z
  have hg_nc : ¬ EventuallyConst G (𝓝 z) := by
    intro hconst
    obtain ⟨c, hc⟩ := eventuallyConst_iff_exists_eventuallyEq.mp hconst
    have heq := (hg_diff.differentiableOn.analyticOnNhd isOpen_univ
      ).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ z) hc
    exact ((isTranscendentalEntire_def G).mp hG).2 (Polynomial.C c)
      (funext fun w ↦ by simpa using heq (mem_univ w))
  have hf_mero : MeromorphicAt (fun w ↦ G w - a) ω :=
    (hy.meromorphic ω).sub (MeromorphicAt.const a ω)
  have hf_ne_top : meromorphicOrderAt (fun w ↦ G w - a) ω ≠ ⊤ := by
    intro htop
    have hm : Meromorphic (fun w ↦ G w - a) :=
      fun w ↦ (hy.meromorphic w).sub (MeromorphicAt.const a w)
    have hcod := (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hm).mp ⟨ω, htop⟩
    exact hy.not_eventuallyEq_codiscrete_const ⟨a, hcod.mono fun _ hw ↦ sub_eq_zero.mp hw⟩
  have hf_pos : 0 < meromorphicOrderAt (fun w ↦ G w - a) ω := by
    rw [zeroMultiplicity_def] at hω_pos
    have hdiv_pos : 0 < divisor (fun w ↦ G w - a) univ ω := by omega
    have hm_sub : Meromorphic (fun w ↦ G w - a) := fun w ↦
      (hy.meromorphic w).sub (MeromorphicAt.const a w)
    rw [divisor_apply hm_sub.meromorphicOn (mem_univ ω)] at hdiv_pos
    rcases eq_or_ne (meromorphicOrderAt (fun w ↦ G w - a) ω) ⊤ with htop | hne
    · exact absurd htop hf_ne_top
    · rw [← WithTop.coe_untop₀_of_ne_top hne] at hdiv_pos ⊢
      simpa using hdiv_pos
  have hg_sub_ne_top : analyticOrderAt (fun u ↦ G u - ω) z ≠ ⊤ := by
    intro htop
    rw [← hz, analyticOrderAt_eq_top] at htop
    exact hg_nc (eventuallyConst_iff_exists_eventuallyEq.mpr
      ⟨G z, htop.mono fun _ hu ↦ sub_eq_zero.mp hu⟩)
  set m := (meromorphicOrderAt (fun w ↦ G w - a) ω).untop₀
  set k := (analyticOrderAt (fun u ↦ G u - ω) z).untop₀
  have hm_eq : meromorphicOrderAt (fun w ↦ G w - a) ω = (m : WithTop ℤ) :=
    (WithTop.coe_untop₀_of_ne_top hf_ne_top).symm
  have hk_eq : analyticOrderAt (fun u ↦ G u - ω) z = (k : ENat) :=
    (WithTop.coe_untop₀_of_ne_top hg_sub_ne_top).symm
  have hcomp_ord :
      meromorphicOrderAt (fun u ↦ G (G u) - a) z = ((m * (k : ℤ) : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt ((fun w ↦ G w - a) ∘ G) z = _
    rw [MeromorphicAt.meromorphicOrderAt_comp (by simpa [hz] using hf_mero) hg_an hg_nc,
      hz, hm_eq, hk_eq]
    simp
  have hm_sub : Meromorphic (fun w ↦ G w - a) := fun w ↦
    (hy.meromorphic w).sub (MeromorphicAt.const a w)
  have hm_comp : Meromorphic (fun u ↦ G (G u) - a) :=
    meromorphic_comp_differentiable hm_sub hg_diff
  have hg_sub_an : AnalyticOnNhd ℂ (fun u ↦ G u - ω) univ :=
    (hg_diff.sub (differentiable_const ω)).differentiableOn.analyticOnNhd isOpen_univ
  rw [zeroMultiplicity_def, zeroMultiplicity_def, zeroMultiplicity_def,
    divisor_apply hm_comp.meromorphicOn (mem_univ z),
    divisor_apply hm_sub.meromorphicOn (mem_univ ω),
    hg_sub_an.divisor_apply (mem_univ z), hcomp_ord, hm_eq, hk_eq]
  simp only [WithTop.untop₀_coe]
  have hm_nonneg : 0 ≤ m := by
    have hlt : (0 : WithTop ℤ) < (m : WithTop ℤ) := hm_eq ▸ hf_pos
    exact_mod_cast (WithTop.coe_lt_coe.mp hlt).le
  rw [(Int.toNat_of_nonneg hm_nonneg).symm]
  norm_cast

private lemma finite_poles_closedBall (f : ℂ → ℂ) (r : ℝ) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z}.Finite := by
  refine (Function.locallyFinsuppWithin.finiteSupport ((divisor f univ).toClosedBall r)
    (isCompact_closedBall (0 : ℂ) |r|)).subset fun z hz ↦ ?_
  have hzr : z ∈ closedBall (0 : ℂ) |r| :=
    closedBall_subset_closedBall (le_abs_self r) hz.1
  rw [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr]
  intro h0
  have hpm : poleMultiplicity f z = 0 := by simp [poleMultiplicity_def, h0]
  linarith [hz.2]

private lemma unintegratedCounting_eq_sum_poles (f : ℂ → ℂ) (r : ℝ) {S : Finset ℂ}
    (hS : {z : ℂ | z ∈ closedBall (0 : ℂ) r ∧ 0 < poleMultiplicity f z} ⊆ (S : Set ℂ)) :
    unintegratedCounting f r =
      ∑ z ∈ S, (closedBall (0 : ℂ) r).indicator (fun w ↦ (poleMultiplicity f w : ℝ)) z := by
  classical
  rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset
    (fun w ↦ (poleMultiplicity f w : ℝ)) (t := S.filter (· ∈ closedBall (0 : ℂ) r))
    (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨hS ⟨hz.1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (Function.mem_support.mp hz.2))⟩, hz.1⟩))
    (fun z hz ↦ (Finset.mem_filter.mp hz).2), Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hmem : z ∈ closedBall (0 : ℂ) r
  · simp [Set.indicator, hmem]
  · simp [Set.indicator, hmem]

private lemma logCounting_self_comp_band_lower {G : ℂ → ℂ} (hG : IsTranscendentalEntire G)
    {K' R₀ : ℝ} (hK' : 0 ≤ K') (hR₀_pos : 0 < R₀) {R : ℕ → ℝ} (hR_ge : ∀ n : ℕ, R₀ ≤ R n)
    (hband : ∀ n : ℕ, ∀ r ∈ Set.Icc (R n) ((R n) ^ 2), ∀ ω : ℂ,
      R₀ ≤ ‖ω‖ → ‖ω‖ ≤ r → K' < unintegratedCounting (fun z ↦ (G z - ω)⁻¹) r)
    {n : ℕ} (hRn1 : 1 ≤ R n) {r : ℝ} (hr : r ∈ Set.Icc (R n) ((R n) ^ 2)) (a : ℂ) :
    K' * (logCounting G (a : WithTop ℂ) r - logCounting G (a : WithTop ℂ) (R n)) -
        2 * K' * (logCounting G (a : WithTop ℂ) (2 * R₀) - logCounting G (a : WithTop ℂ) R₀) *
          Real.log r ≤
      logCounting (fun z ↦ G (G z)) (a : WithTop ℂ) r := by
  classical
  have hRn_pos : 0 < R n := zero_lt_one.trans_le hRn1
  have hr_pos : 0 < r := hRn_pos.trans_le hr.1
  have hsub_eq : ∀ (h : ℂ → ℂ) (t : ℝ),
      logCounting h (a : WithTop ℂ) t = logCounting (fun w ↦ (h w - a)⁻¹) ⊤ t := fun h t ↦ by
    rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]
    rfl
  have hunint_pt : ∀ t ∈ Set.Icc (R n) r,
      K' * (unintegratedCounting (fun w ↦ (G w - a)⁻¹) t -
          unintegratedCounting (fun w ↦ (G w - a)⁻¹) R₀) ≤
        unintegratedCounting (fun z ↦ (G (G z) - a)⁻¹) t := by
    intro t ht
    have ht_band : t ∈ Set.Icc (R n) ((R n) ^ 2) := ⟨ht.1, ht.2.trans hr.2⟩
    have hR₀t : R₀ ≤ t := (hR_ge n).trans ht.1
    let f_a : ℂ → ℂ := fun w ↦ G w - a
    let f_c : ℂ → ℂ := fun z ↦ G (G z) - a
    have hfin_y := finite_poles_closedBall (fun w ↦ (f_a w)⁻¹) t
    let F : Finset ℂ := hfin_y.toFinset
    let W : Finset ℂ := F.filter fun ω ↦ R₀ < ‖ω‖
    have hsub_diff : unintegratedCounting (fun w ↦ (f_a w)⁻¹) t -
        unintegratedCounting (fun w ↦ (f_a w)⁻¹) R₀ = ∑ ω ∈ W, (zeroMultiplicity f_a ω : ℝ) := by
      have hsub_R₀ : {ω : ℂ | ω ∈ closedBall 0 R₀ ∧ 0 < poleMultiplicity (fun w ↦ (f_a w)⁻¹) ω} ⊆
          (F : Set ℂ) := fun ω ⟨h1, h2⟩ ↦
        Finset.mem_coe.mpr (hfin_y.mem_toFinset.mpr ⟨closedBall_subset_closedBall hR₀t h1, h2⟩)
      rw [unintegratedCounting_eq_sum_poles _ t
          (fun ω hω ↦ Finset.mem_coe.mpr (hfin_y.mem_toFinset.mpr hω)),
        unintegratedCounting_eq_sum_poles _ R₀ hsub_R₀, ← Finset.sum_sub_distrib,
        ← Finset.sum_filter_of_ne (p := fun ω ↦ R₀ < ‖ω‖) fun ω hωF hne ↦ by
          by_contra hle
          push Not at hle
          have hω_t : ω ∈ closedBall 0 t := (hfin_y.mem_toFinset.mp hωF).1
          have hω_R₀ : ω ∈ closedBall 0 R₀ := mem_closedBall_zero_iff.mpr hle
          rw [Set.indicator_of_mem hω_t, Set.indicator_of_mem hω_R₀, sub_self] at hne
          exact hne rfl]
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      have hω_t : ω ∈ closedBall 0 t := (hfin_y.mem_toFinset.mp (Finset.mem_filter.mp hω).1).1
      have hω_not : ω ∉ closedBall 0 R₀ := by
        rw [mem_closedBall_zero_iff]
        linarith [(Finset.mem_filter.mp hω).2]
      rw [Set.indicator_of_mem hω_t, Set.indicator_of_notMem hω_not, sub_zero]
      change (poleMultiplicity (f_a⁻¹) ω : ℝ) = _
      rw [poleMultiplicity_inv_eq_zeroMultiplicity]
    let S : ℂ → Finset ℂ := fun ω ↦
      (finite_poles_closedBall (fun z ↦ (G z - ω)⁻¹) t).toFinset
    have hS_mem : ∀ ω : ℂ, ∀ z ∈ S ω, z ∈ closedBall 0 t ∧ G z = ω := fun ω z hz ↦ by
      have hz' := (finite_poles_closedBall (fun z ↦ (G z - ω)⁻¹) t).mem_toFinset.mp hz
      have hz_pm : 0 < zeroMultiplicity (fun u ↦ G u - ω) z := by
        have hz2 : 0 < poleMultiplicity (fun u ↦ G u - ω)⁻¹ z := hz'.2
        rwa [poleMultiplicity_inv_eq_zeroMultiplicity] at hz2
      have hgz_eq : G z = ω := by
        by_contra hne
        have han : AnalyticOnNhd ℂ (fun u ↦ G u - ω) univ :=
          (((isTranscendentalEntire_def G).mp hG).1.sub
            (differentiable_const ω)).differentiableOn.analyticOnNhd isOpen_univ
        have hord0 : analyticOrderAt (fun u ↦ G u - ω) z = 0 :=
          (han z (mem_univ z)).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne)
        rw [zeroMultiplicity_def, han.divisor_apply (mem_univ z), hord0] at hz_pm
        simp at hz_pm
      exact ⟨hz'.1, hgz_eq⟩
    have hS_disj : (W : Set ℂ).PairwiseDisjoint S := fun ω₁ _ ω₂ _ hne ↦
      Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
        hne ((hS_mem ω₁ z hz₁).2.symm.trans (hS_mem ω₂ z hz₂).2)
    have hS_count : ∀ ω : ℂ, unintegratedCounting (fun z ↦ (G z - ω)⁻¹) t =
        ∑ z ∈ S ω, (zeroMultiplicity (fun u ↦ G u - ω) z : ℝ) := fun ω ↦ by
      rw [unintegratedCounting_eq_sum_poles _ t fun z hz ↦ Finset.mem_coe.mpr
        ((finite_poles_closedBall (fun z ↦ (G z - ω)⁻¹) t).mem_toFinset.mpr hz)]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [Set.indicator_of_mem (hS_mem ω z hz).1]
      change (poleMultiplicity ((fun z ↦ G z - ω)⁻¹) z : ℝ) = _
      rw [poleMultiplicity_inv_eq_zeroMultiplicity]
    have hfin_c := finite_poles_closedBall (fun z ↦ (f_c z)⁻¹) t
    let A : Finset ℂ := W.biUnion S ∪ hfin_c.toFinset
    have hc_sum : unintegratedCounting (fun z ↦ (f_c z)⁻¹) t =
        ∑ z ∈ A, (closedBall (0 : ℂ) t).indicator (fun z ↦ (zeroMultiplicity f_c z : ℝ)) z := by
      rw [unintegratedCounting_eq_sum_poles _ t fun z hz ↦
        Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_c.mem_toFinset.mpr hz))]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hmem : z ∈ closedBall (0 : ℂ) t
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        change (poleMultiplicity (f_c⁻¹) z : ℝ) = _
        rw [poleMultiplicity_inv_eq_zeroMultiplicity]
      · simp [Set.indicator, hmem]
    rw [hsub_diff, Finset.mul_sum]
    calc ∑ ω ∈ W, K' * (zeroMultiplicity f_a ω : ℝ)
        ≤ ∑ ω ∈ W, unintegratedCounting (fun z ↦ (G z - ω)⁻¹) t *
            (zeroMultiplicity f_a ω : ℝ) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          have hω_gt : R₀ < ‖ω‖ := (Finset.mem_filter.mp hω).2
          have hω_le : ‖ω‖ ≤ t :=
            mem_closedBall_zero_iff.mp (hfin_y.mem_toFinset.mp (Finset.mem_filter.mp hω).1).1
          exact mul_le_mul_of_nonneg_right (hband n t ht_band ω hω_gt.le hω_le).le
            (Nat.cast_nonneg _)
      _ = ∑ ω ∈ W, ∑ z ∈ S ω, (zeroMultiplicity f_c z : ℝ) := by
          refine Finset.sum_congr rfl fun ω hω ↦ ?_
          have hω_pos : 0 < zeroMultiplicity f_a ω := by
            have hω2 : 0 < poleMultiplicity f_a⁻¹ ω :=
              (hfin_y.mem_toFinset.mp (Finset.mem_filter.mp hω).1).2
            rwa [poleMultiplicity_inv_eq_zeroMultiplicity] at hω2
          rw [hS_count ω, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have heq := zeroMultiplicity_self_comp_eq_mul hG (hS_mem ω z hz).2 hω_pos
          dsimp only [f_a, f_c] at heq ⊢
          rw [heq]
          push_cast
          ring
      _ = ∑ z ∈ W.biUnion S,
            (closedBall (0 : ℂ) t).indicator (fun z ↦ (zeroMultiplicity f_c z : ℝ)) z := by
          rw [← Finset.sum_biUnion hS_disj]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          obtain ⟨ω, _, hzS⟩ := Finset.mem_biUnion.mp hz
          rw [Set.indicator_of_mem (hS_mem ω z hzS).1]
      _ ≤ unintegratedCounting (fun z ↦ (f_c z)⁻¹) t := by
          rw [hc_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) _
  simp_rw [hsub_eq]
  let fc : ℝ → ℝ := fun t ↦ unintegratedCounting (fun w ↦ (G w - a)⁻¹) t
  have hint_fc : IntervalIntegrable (fun t : ℝ ↦ fc t / t) volume (R n) r := by
    simp_rw [div_eq_mul_inv]
    refine ((unintegratedCounting_mono _).monotoneOn
      (uIcc (R n) r)).intervalIntegrable.mul_continuousOn fun x hx ↦ ?_
    rw [uIcc_of_le hr.1] at hx
    exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (R n) r := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [uIcc_of_le hr.1] at hx
    exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
  have hrew : (fun t : ℝ ↦ K' * (fc t - fc R₀) / t) =
      fun t : ℝ ↦ K' * (fc t / t) - (K' * fc R₀) * t⁻¹ := by
    ext t
    ring
  have hintL : IntervalIntegrable (fun t : ℝ ↦ K' * (fc t - fc R₀) / t) volume (R n) r := by
    rw [hrew]
    exact (hint_fc.const_mul K').sub (hint_inv.const_mul _)
  have hintR : IntervalIntegrable
      (fun t : ℝ ↦ unintegratedCounting (fun z ↦ (G (G z) - a)⁻¹) t / t) volume (R n) r := by
    simp_rw [div_eq_mul_inv]
    refine ((unintegratedCounting_mono _).monotoneOn
      (uIcc (R n) r)).intervalIntegrable.mul_continuousOn fun x hx ↦ ?_
    rw [uIcc_of_le hr.1] at hx
    exact (continuousAt_inv₀ (by linarith [hx.1])).continuousWithinAt
  have h_int_le := intervalIntegral.integral_mono_on hr.1 hintL hintR fun t ht ↦
    div_le_div_of_nonneg_right (hunint_pt t ht) (hRn_pos.trans_le ht.1).le
  rw [hrew, intervalIntegral.integral_sub (hint_fc.const_mul K') (hint_inv.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_unintegratedCounting_div_eq_logCounting_sub _ hRn_pos hr.1,
    integral_unintegratedCounting_div_eq_logCounting_sub _ hRn_pos hr.1,
    integral_inv_of_pos hRn_pos hr_pos, Real.log_div hr_pos.ne' hRn_pos.ne'] at h_int_le
  have hnR₀ := unintegratedCounting_le_mul_logCounting_sub (fun w ↦ (G w - a)⁻¹) hR₀_pos
    (show R₀ < 2 * R₀ by linarith)
  have hmul2 : (2 * R₀ / (2 * R₀ - R₀)) = 2 := by
    rw [show 2 * R₀ - R₀ = R₀ by ring]
    field_simp [hR₀_pos.ne']
  rw [hmul2] at hnR₀
  have hlog_nn : 0 ≤ Real.log r - Real.log (R n) := by
    rw [← Real.log_div hr_pos.ne' hRn_pos.ne']
    exact Real.log_nonneg ((one_le_div hRn_pos).mpr hr.1)
  have hlog_le : Real.log r - Real.log (R n) ≤ Real.log r := by
    linarith [Real.log_nonneg hRn1]
  have hdiff_nn : 0 ≤ logCounting (fun w ↦ (G w - a)⁻¹) ⊤ (2 * R₀) -
      logCounting (fun w ↦ (G w - a)⁻¹) ⊤ R₀ := by
    have hfc_nn : 0 ≤ fc R₀ := unintegratedCounting_nonneg _ R₀
    linarith
  have herr1 : K' * fc R₀ * (Real.log r - Real.log (R n)) ≤
      2 * K' * (logCounting (fun w ↦ (G w - a)⁻¹) ⊤ (2 * R₀) -
        logCounting (fun w ↦ (G w - a)⁻¹) ⊤ R₀) * Real.log r := by
    calc K' * fc R₀ * (Real.log r - Real.log (R n))
        ≤ K' * (2 * (logCounting (fun w ↦ (G w - a)⁻¹) ⊤ (2 * R₀) -
            logCounting (fun w ↦ (G w - a)⁻¹) ⊤ R₀)) * (Real.log r - Real.log (R n)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnR₀ hK') hlog_nn
      _ ≤ K' * (2 * (logCounting (fun w ↦ (G w - a)⁻¹) ⊤ (2 * R₀) -
            logCounting (fun w ↦ (G w - a)⁻¹) ⊤ R₀)) * Real.log r :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 2 * K' * (logCounting (fun w ↦ (G w - a)⁻¹) ⊤ (2 * R₀) -
            logCounting (fun w ↦ (G w - a)⁻¹) ⊤ R₀) * Real.log r := by ring
  have hN_Rn_nn : 0 ≤ logCounting (fun z ↦ (G (G z) - a)⁻¹) ⊤ (R n) := logCounting_nonneg hRn1
  linarith

/-- No transcendental entire function `G : ℂ → ℂ` is injective. -/
theorem IsTranscendentalEntire.not_injective {G : ℂ → ℂ} (hG : IsTranscendentalEntire G) :
    ¬ Function.Injective G := by
  intro hinj
  obtain ⟨hdiff, hnp⟩ := (isTranscendentalEntire_def G).mp hG
  have hne : G 0 ≠ G 1 := hinj.ne zero_ne_one
  obtain ⟨p, hp⟩ := exists_eq_polynomial_eval_of_omits_two_exterior hdiff hne (R := 2)
    fun z hz ↦ ⟨fun h0 ↦ by
        have hz0 : z = 0 := hinj h0
        rw [hz0, norm_zero] at hz
        linarith,
      fun h1 ↦ by
        have hz1 : z = 1 := hinj h1
        rw [hz1, norm_one] at hz
        linarith⟩
  exact hnp p hp

/-- The composition of two transcendental entire functions is transcendental entire. -/
theorem IsTranscendentalEntire.comp {F G : ℂ → ℂ} (hF : IsTranscendentalEntire F)
    (hG : IsTranscendentalEntire G) : IsTranscendentalEntire (F ∘ G) := by
  have hF_diff : Differentiable ℂ F := ((isTranscendentalEntire_def F).mp hF).1
  have hG_diff : Differentiable ℂ G := ((isTranscendentalEntire_def G).mp hG).1
  rw [isTranscendentalEntire_iff]
  refine ⟨hF_diff.comp hG_diff, ?_⟩
  intro p hp
  obtain ⟨C, _, hC⟩ := (characteristic_polynomial_isBigO_log p).exists_pos
  have hF_lim := tendsto_characteristic_div_log_atTop_of_isTranscendental hF.isTranscendental
  have hfreq := clunie_characteristic_comp_frequently_ge hF.isTranscendental hG 1
  obtain ⟨r, ⟨_, hFG_ge⟩, hr_gt1, hp_le, hF_gt⟩ := (hfreq.and_eventually
    ((eventually_gt_atTop (1 : ℝ)).and
      (hC.bound.and (hF_lim.eventually_gt_atTop (C + 1))))).exists
  have hlog_pos : 0 < Real.log r := Real.log_pos hr_gt1
  have hFG_eq : characteristic (fun z ↦ F (G z)) ⊤ r = characteristic p.eval ⊤ r := by
    change characteristic (F ∘ G) ⊤ r = _
    rw [hp]
  rw [Real.norm_of_nonneg (characteristic_nonneg hr_gt1.le),
    Real.norm_of_nonneg hlog_pos.le, ← hFG_eq] at hp_le
  have hF_gt' : (C + 1) * Real.log r < characteristic F ⊤ r := (lt_div_iff₀ hlog_pos).mp hF_gt
  linarith

private noncomputable def fmtShiftConst (f : ℂ → ℂ) (a : ℂ) : ℝ :=
  posLog ‖a‖ + Real.log 2 +
    max |Real.log ‖f 0 - a‖| |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - a) 0‖|

private lemma logCounting_coe_le_characteristic_add_fmtShiftConst {f : ℂ → ℂ} (hf : Meromorphic f)
    (a : ℂ) (r : ℝ) :
    logCounting f (a : WithTop ℂ) r ≤ characteristic f ⊤ r + fmtShiftConst f a := by
  have hm_a : Meromorphic (fun z ↦ f z - a) := hf.fun_sub (Meromorphic.const a)
  have hsh : characteristic (fun z ↦ f z - a) ⊤ r ≤
      characteristic f ⊤ r + (posLog ‖a‖ + Real.log 2) := by
    linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le
      (a₀ := a) (r := r) hf)).1]
  have hinv : characteristic (fun z ↦ f z - a)⁻¹ ⊤ r ≤
      characteristic (fun z ↦ f z - a) ⊤ r +
        max |Real.log ‖f 0 - a‖|
          |Real.log ‖meromorphicTrailingCoeffAt (fun z ↦ f z - a) 0‖| := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hm_a (R := r))).1]
  have hN_eq : logCounting f (a : WithTop ℂ) r = logCounting (fun z ↦ f z - a)⁻¹ ⊤ r := by
    rw [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]
    rfl
  have hprox_nn : 0 ≤ proximity (fun z ↦ f z - a)⁻¹ ⊤ r := proximity_nonneg r
  have hdef : characteristic (fun z ↦ f z - a)⁻¹ ⊤ r =
      proximity (fun z ↦ f z - a)⁻¹ ⊤ r + logCounting (fun z ↦ f z - a)⁻¹ ⊤ r := rfl
  dsimp only [fmtShiftConst]
  linarith

private lemma characteristic_self_comp_le_of_finite_fixedPts {G : ℂ → ℂ}
    (hG : IsTranscendentalEntire G) (hfin2 : {z : ℂ | G (G z) = z}.Finite) :
    ∃ (E_q : Set ℝ) (M : ℝ), HasZeroUpperDensity E_q ∧ 0 ≤ M ∧
      ∀ᶠ r : ℝ in atTop, r ∉ E_q →
        characteristic (fun z ↦ G (G z)) ⊤ r ≤ M * characteristic G ⊤ r := by
  classical
  have hfin1 : {z : ℂ | G z = z}.Finite := hfin2.subset fun z hz ↦ by
    have hz' : G z = z := hz
    change G (G z) = z
    rw [hz', hz']
  let S₁ : Finset ℂ := hfin1.toFinset
  let S₂ : Finset ℂ := hfin2.toFinset
  have hS₁_sub : S₁ ⊆ S₂ := fun z hz ↦ by
    have hz1 : G z = z := hfin1.mem_toFinset.mp hz
    exact hfin2.mem_toFinset.mpr (show G (G z) = z by rw [hz1, hz1])
  have hg_diff : Differentiable ℂ G := ((isTranscendentalEntire_def G).mp hG).1
  have hg_tr : IsTranscendental G := hG.isTranscendental
  have hnum_diff : Differentiable ℂ (fun z ↦ G (G z) - z) :=
    (hg_diff.comp hg_diff).sub differentiable_id
  have hden_diff : Differentiable ℂ (fun z ↦ G z - z) := hg_diff.sub differentiable_id
  have hnum_mero : Meromorphic (fun z ↦ G (G z) - z) := meromorphic_of_differentiable hnum_diff
  have hden_mero : Meromorphic (fun z ↦ G z - z) := meromorphic_of_differentiable hden_diff
  let q : ℂ → ℂ := fun z ↦ (G (G z) - z) / (G z - z)
  have hq_mero : Meromorphic q := hnum_mero.div hden_mero
  have hden_ne_zero : ¬ ((fun z ↦ G z - z) =ᶠ[codiscrete ℂ] 0) := by
    intro hcod
    have heq : G = Polynomial.X.eval := funext fun z ↦ by
      have hnhds : (fun w ↦ G w - w) =ᶠ[𝓝[≠] z] 0 :=
        mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z
      have h0 : G z - z = 0 := tendsto_nhds_unique
        (hden_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hnhds.symm)
      simp [sub_eq_zero.mp h0]
    exact ((isTranscendentalEntire_def G).mp hG).2 Polynomial.X heq
  have hq_not_const : ¬ ∃ c : ℂ, q =ᶠ[codiscrete ℂ] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have hlin : ∀ z : ℂ, G (G z) = c * G z + (1 - c) * z := fun z ↦ by
      by_cases hgz : G z = z
      · rw [hgz, hgz]
        ring
      · have hsub_ne : G z - z ≠ 0 := sub_ne_zero.mpr hgz
        have hcont : ContinuousAt q z :=
          hnum_diff.continuous.continuousAt.div hden_diff.continuous.continuousAt hsub_ne
        have hnhds : q =ᶠ[𝓝[≠] z] fun _ ↦ c := mem_codiscrete_iff_forall_mem_nhdsNE.mp hc z
        have hqz : q z = c := tendsto_nhds_unique
          (hcont.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hnhds.symm)
        have hmul : G (G z) - z = c * (G z - z) := (div_eq_iff hsub_ne).mp hqz
        linear_combination hmul
    by_cases hc0 : c = 0
    · subst hc0
      exact Set.infinite_univ (hfin2.subset fun z _ ↦ by simpa using hlin z)
    · obtain ⟨C_l, hCl_nn, hlin_bd⟩ := characteristic_linear_le_log (1 - c) 0
      have hc_mero : Meromorphic (fun _ : ℂ ↦ c) := Meromorphic.const c
      have hc_ntop : ∀ z : ℂ, meromorphicOrderAt (fun _ : ℂ ↦ c) z ≠ ⊤ :=
        meromorphicOrderAt_const_ne_top hc0
      have hg_ntop : ∀ z : ℂ, meromorphicOrderAt G z ≠ ⊤ := fun z htop ↦
        hg_tr.not_eventuallyEq_codiscrete_const
          ⟨0, (hg_tr.meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩⟩
      have hfreq := clunie_characteristic_comp_frequently_ge hg_tr hG 3
      have hT_lim := tendsto_characteristic_div_log_atTop_of_isTranscendental hg_tr
      obtain ⟨r, ⟨_, hcl⟩, hr_exp, hT_big⟩ := (hfreq.and_eventually
        ((eventually_ge_atTop (Real.exp 1)).and
          (hT_lim.eventually_gt_atTop (posLog ‖c‖ + C_l + 6)))).exists
      have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr_exp
      have hlog_ge1 : 1 ≤ Real.log r := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr_exp
      have hT_gt : (posLog ‖c‖ + C_l + 6) * Real.log r < characteristic G ⊤ r :=
        (lt_div_iff₀ (zero_lt_one.trans_le hlog_ge1)).mp hT_big
      have hfun_eq : (fun z ↦ G (G z)) =
          ((fun _ ↦ c) * G) + fun z ↦ (1 - c) * z + 0 := funext fun z ↦ by
        simp [hlin z]
      have hl_diff : Differentiable ℂ (fun z : ℂ ↦ (1 - c) * z + 0) :=
        (differentiable_id.const_mul (1 - c)).add (differentiable_const (0 : ℂ))
      have hl_mero : Meromorphic (fun z : ℂ ↦ (1 - c) * z + 0) :=
        meromorphic_of_differentiable hl_diff
      have hadd := characteristic_add_top_le (hc_mero.mul hg_tr.meromorphic) hl_mero hr1
      have hmul := characteristic_mul_top_le hr1 hc_mero hc_ntop hg_tr.meromorphic hg_ntop
      rw [← hfun_eq] at hadd
      simp only [characteristic_const, Pi.add_apply] at hmul
      have hlog2_le : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa [Real.log_exp] using Real.log_le_log zero_lt_two h2e
      have hconst_le : posLog ‖c‖ + C_l ≤ (posLog ‖c‖ + C_l) * Real.log r :=
        le_mul_of_one_le_right (add_nonneg posLog_nonneg hCl_nn) hlog_ge1
      have hexp_T : (posLog ‖c‖ + C_l + 6) * Real.log r =
          (posLog ‖c‖ + C_l) * Real.log r + 6 * Real.log r := by ring
      rw [hexp_T] at hT_gt
      linarith [hlin_bd r hr_exp]
  let z0 : WithTop ℂ := ((0 : ℂ) : WithTop ℂ)
  let z1 : WithTop ℂ := ((1 : ℂ) : WithTop ℂ)
  have h0_ne_top : z0 ≠ ⊤ := WithTop.coe_ne_top
  have h1_ne_top : z1 ≠ ⊤ := WithTop.coe_ne_top
  have h01 : z0 ≠ z1 := fun h ↦ zero_ne_one (WithTop.coe_inj.mp h)
  let T_set : Finset (WithTop ℂ) := {⊤, z0, z1}
  have hT_card : T_set.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h0_ne_top.symm, h1_ne_top.symm]),
      Finset.card_insert_of_notMem (by simp [h01]), Finset.card_singleton]
  obtain ⟨S_q, ⟨E_q, hE_q, hS_q_err⟩, hsmt_q⟩ :=
    second_main_theorem_meromorphic hq_mero hq_not_const T_set
  let D_top := (divisor q univ)⁻.truncate₁
  let D_zero := (divisor (fun w ↦ q w - 0) univ)⁺.truncate₁
  let D_one := (divisor (fun w ↦ q w - 1) univ)⁺.truncate₁
  have hsupp_top : ∀ z : ℂ, z ∉ S₁ → D_top z = 0 := fun z hz ↦ by
    have hgz : G z ≠ z := fun h ↦ hz (hfin1.mem_toFinset.mpr h)
    have han : AnalyticAt ℂ q z :=
      (hnum_diff.analyticAt z).div (hden_diff.analyticAt z) (sub_ne_zero.mpr hgz)
    have hnn : 0 ≤ divisor q univ z := by
      rw [divisor_apply hq_mero.meromorphicOn (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr han.meromorphicOrderAt_nonneg
    change min ((divisor q univ)⁻ z) 1 = 0
    simp [negPart_eq_zero.mpr hnn]
  have hsupp_zero : ∀ z : ℂ, z ∉ S₂ → D_zero z = 0 := fun z hz ↦ by
    have hggz : G (G z) ≠ z := fun h ↦ hz (hfin2.mem_toFinset.mpr h)
    have hgz : G z ≠ z := fun h ↦ hz (hS₁_sub (hfin1.mem_toFinset.mpr h))
    have han : AnalyticAt ℂ (fun w ↦ q w - 0) z :=
      ((hnum_diff.analyticAt z).div (hden_diff.analyticAt z) (sub_ne_zero.mpr hgz)).sub
        analyticAt_const
    have hqz_ne : q z - 0 ≠ 0 := by
      simp only [q, sub_zero]
      exact div_ne_zero (sub_ne_zero.mpr hggz) (sub_ne_zero.mpr hgz)
    have hord0 : meromorphicOrderAt (fun w ↦ q w - 0) z = 0 := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hqz_ne]
      rfl
    have hdiv0 : divisor (fun w ↦ q w - 0) univ z = 0 := by
      rw [divisor_apply (hq_mero.fun_sub (Meromorphic.const 0)).meromorphicOn (mem_univ z), hord0]
      rfl
    change min ((divisor (fun w ↦ q w - 0) univ)⁺ z) 1 = 0
    rw [Function.locallyFinsuppWithin.posPart_apply, posPart_eq_zero.mpr hdiv0.le]
    exact min_eq_left zero_le_one
  let D_S₂ : Function.locallyFinsupp ℂ ℤ :=
    filterDivisor ((divisor (fun w ↦ q w - 1) univ)⁺.truncate₁) fun z _ ↦ z ∈ S₂
  have hD_S₂_le1 : ∀ z : ℂ, D_S₂ z ≤ 1 := fun z ↦ by
    rw [filterDivisor_apply]
    split_ifs
    · exact min_le_right _ _
    · exact zero_le_one
  have hD_S₂_supp : ∀ z : ℂ, z ∉ S₂ → D_S₂ z = 0 := fun _ hz ↦
    filterDivisor_apply_of_neg fun h ↦ hz h
  have htrunc_nn : ∀ b : ℂ, ∀ w : ℂ, 0 ≤ ((divisor (fun u ↦ G u - b) univ)⁺.truncate₁) w :=
    fun b w ↦ by
      change 0 ≤ min ((divisor (fun u ↦ G u - b) univ)⁺ w) 1
      rw [Function.locallyFinsuppWithin.posPart_apply]
      exact le_min (posPart_nonneg _) zero_le_one
  have hD_one_le : D_one ≤ D_S₂ + ∑ a ∈ S₁, (divisor (fun w ↦ G w - a) univ)⁺.truncate₁ := by
    intro z
    simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, Finset.sum_apply,
      Function.locallyFinsuppWithin.coe_sum]
    have hsum_nn : 0 ≤ ∑ b ∈ S₁, ((divisor (fun w ↦ G w - b) univ)⁺.truncate₁ z) :=
      Finset.sum_nonneg fun b _ ↦ htrunc_nn b z
    by_cases hzS₂ : z ∈ S₂
    · rw [filterDivisor_apply_of_pos hzS₂]
      linarith
    · rw [filterDivisor_apply_of_neg hzS₂, zero_add]
      by_cases hex_a : ∃ a ∈ S₁, G z = a
      · obtain ⟨a, haS₁, hgza⟩ := hex_a
        have han_a : AnalyticAt ℂ (fun w ↦ G w - a) z :=
          (hg_diff.sub (differentiable_const a)).analyticAt z
        have hntop_a : meromorphicOrderAt (fun w ↦ G w - a) z ≠ ⊤ := by
          intro htop
          have hm_a : Meromorphic (fun w ↦ G w - a) :=
            hg_tr.meromorphic.fun_sub (Meromorphic.const a)
          have hcod :=
            (hm_a.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
          exact hg_tr.not_eventuallyEq_codiscrete_const ⟨a, hcod.mono fun _ hw ↦ sub_eq_zero.mp hw⟩
        have hpos_a : 0 < meromorphicOrderAt (fun w ↦ G w - a) z := by
          rw [han_a.meromorphicOrderAt_eq]
          refine lt_of_le_of_ne (by simp) fun h0 ↦ ?_
          have han0 : analyticOrderAt (fun w ↦ G w - a) z = 0 :=
            ENat.map_natCast_eq_zero.mp h0.symm
          exact (han_a.analyticOrderAt_eq_zero.mp han0) (sub_eq_zero.mpr hgza)
        have hdiv_ge1 : 1 ≤ divisor (fun w ↦ G w - a) univ z := by
          rw [divisor_apply (hg_tr.meromorphic.fun_sub (Meromorphic.const a)).meromorphicOn
            (mem_univ z)]
          lift meromorphicOrderAt (fun w ↦ G w - a) z to ℤ using hntop_a with k hk
          rw [WithTop.untop₀_coe]
          have hk0 : 0 < k := WithTop.coe_lt_coe.mp (hk ▸ hpos_a)
          omega
        have hdiv_nn : 0 ≤ divisor (fun w ↦ G w - a) univ z := by linarith
        have hterm1 : 1 ≤ ((divisor (fun w ↦ G w - a) univ)⁺.truncate₁) z := by
          change 1 ≤ min ((divisor (fun w ↦ G w - a) univ)⁺ z) 1
          rw [Function.locallyFinsuppWithin.posPart_apply, posPart_eq_self.mpr hdiv_nn,
            min_eq_right hdiv_ge1]
        have hle_sum : ((divisor (fun w ↦ G w - a) univ)⁺.truncate₁) z ≤
            ∑ b ∈ S₁, ((divisor (fun w ↦ G w - b) univ)⁺.truncate₁) z :=
          Finset.single_le_sum
            (f := fun b : ℂ ↦ ((divisor (fun w ↦ G w - b) univ)⁺.truncate₁) z)
            (fun b _ ↦ htrunc_nn b z) haS₁
        have hD1_le1 : D_one z ≤ 1 := min_le_right _ _
        linarith
      · push Not at hex_a
        have hgz : G z ≠ z := fun h ↦ hzS₂ (hS₁_sub (hfin1.mem_toFinset.mpr h))
        have hggz_gz : G (G z) ≠ G z := fun h ↦ hex_a (G z) (hfin1.mem_toFinset.mpr h) rfl
        have han : AnalyticAt ℂ (fun w ↦ q w - 1) z :=
          ((hnum_diff.analyticAt z).div (hden_diff.analyticAt z) (sub_ne_zero.mpr hgz)).sub
            analyticAt_const
        have hq1_ne : q z - 1 ≠ 0 := by
          intro h0
          have heq := (div_eq_one_iff_eq (sub_ne_zero.mpr hgz)).mp (sub_eq_zero.mp h0)
          exact hggz_gz (by linear_combination heq)
        have hord0 : meromorphicOrderAt (fun w ↦ q w - 1) z = 0 := by
          rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hq1_ne]
          rfl
        have hdiv0 : divisor (fun w ↦ q w - 1) univ z = 0 := by
          rw [divisor_apply (hq_mero.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z),
            hord0]
          rfl
        have hD1_0 : D_one z = 0 := by
          change min ((divisor (fun w ↦ q w - 1) univ)⁺ z) 1 = 0
          rw [Function.locallyFinsuppWithin.posPart_apply, posPart_eq_zero.mpr hdiv0.le]
          exact min_eq_left zero_le_one
        linarith
  obtain ⟨B_top, _, hB_top⟩ :=
    logCounting_le_card_mul_log_of_support_subset (fun _ ↦ min_le_right _ _) hsupp_top
  obtain ⟨B_zero, _, hB_zero⟩ :=
    logCounting_le_card_mul_log_of_support_subset (fun _ ↦ min_le_right _ _) hsupp_zero
  obtain ⟨B_one, _, hB_one⟩ :=
    logCounting_le_card_mul_log_of_support_subset hD_S₂_le1 hD_S₂_supp
  obtain ⟨C_id1, hCid1_nn, hid1_bd⟩ := characteristic_linear_le_log (-1) 0
  obtain ⟨C_id2, hCid2_nn, hid2_bd⟩ := characteristic_linear_le_log 1 0
  have hGG_cod : (fun z ↦ G (G z)) =ᶠ[codiscrete ℂ]
      (q * (G + fun z : ℂ ↦ (-1 : ℂ) * z + 0)) + fun z : ℂ ↦ (1 : ℂ) * z + 0 := by
    have hS₁_cod : ∀ᶠ z : ℂ in codiscrete ℂ, z ∉ (S₁ : Set ℂ) := by
      rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
      intro z
      have hopen : IsOpen ((S₁ : Set ℂ) \ {z})ᶜ :=
        (S₁.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl
      exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
        fun _ ⟨hne, hc⟩ hmem ↦ hc ⟨hmem, hne⟩
    filter_upwards [hS₁_cod] with z hz
    have hgz : G z - z ≠ 0 := sub_ne_zero.mpr fun h ↦ hz (hfin1.mem_toFinset.mpr h)
    simp only [Pi.add_apply, Pi.mul_apply, q]
    have h1 : G z + ((-1 : ℂ) * z + 0) = G z - z := by ring
    rw [h1, div_mul_cancel₀ _ hgz]
    ring
  have hq_ntop : ∀ z : ℂ, meromorphicOrderAt q z ≠ ⊤ := fun z htop ↦
    hq_not_const ⟨0, (hq_mero.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩⟩
  have hm1 : Meromorphic (fun z : ℂ ↦ (-1 : ℂ) * z + 0) :=
    meromorphic_of_differentiable
      ((differentiable_id.const_mul (-1 : ℂ)).add (differentiable_const (0 : ℂ)))
  have hm2 : Meromorphic (fun z : ℂ ↦ (1 : ℂ) * z + 0) :=
    meromorphic_of_differentiable
      ((differentiable_id.const_mul (1 : ℂ)).add (differentiable_const (0 : ℂ)))
  have hden_ntop : ∀ z : ℂ, meromorphicOrderAt (G + fun w : ℂ ↦ (-1 : ℂ) * w + 0) z ≠ ⊤ := by
    intro z htop
    have hm_d : Meromorphic (G + fun w : ℂ ↦ (-1 : ℂ) * w + 0) := hg_tr.meromorphic.add hm1
    have hcod := (hm_d.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp ⟨z, htop⟩
    exact hden_ne_zero (hcod.mono fun w hw ↦ by
      simp only [Pi.add_apply, Pi.zero_apply] at hw ⊢
      linear_combination hw)
  let M : ℝ := 2 * (S₁.card : ℝ) + 4
  refine ⟨E_q, M, hE_q, by positivity, ?_⟩
  let C_log : ℝ := ((S₁.card + 1 : ℕ) : ℝ) + 2 * ((S₂.card + 1 : ℕ) : ℝ)
  let C_const : ℝ :=
    B_top + B_zero + B_one + ∑ a ∈ S₁, fmtShiftConst G a + C_id1 + C_id2 + 2 * Real.log 2
  have hT_lim := tendsto_characteristic_div_log_atTop_of_isTranscendental hg_tr
  filter_upwards [eventually_ge_atTop (Real.exp 1), hS_q_err (1 / 2) (by norm_num),
    hT_lim.eventually_gt_atTop (2 * C_log + 2 * |C_const| + 10)] with r hr_exp hSq_le hT_big hrE
  have hr1 : 1 ≤ r := (Real.one_le_exp zero_le_one).trans hr_exp
  have hr_ne0 : r ≠ 0 := by linarith
  have hlog1 : 1 ≤ Real.log r := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr_exp
  have hlog_pos : 0 < Real.log r := zero_lt_one.trans_le hlog1
  have hsmt := hsmt_q r hr1
  rw [hT_card] at hsmt
  have hsum_T : ∑ a ∈ T_set, truncatedLogCounting q a r =
      D_top.logCounting r + D_zero.logCounting r + D_one.logCounting r := by
    rw [show T_set = insert ⊤ (insert z0 {z1}) from rfl,
      Finset.sum_insert (by simp [h0_ne_top.symm, h1_ne_top.symm]),
      Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
    have ht0 : truncatedLogCounting q z0 r = D_zero.logCounting r := rfl
    have ht1 : truncatedLogCounting q z1 r = D_one.logCounting r := rfl
    have htt : truncatedLogCounting q ⊤ r = D_top.logCounting r := rfl
    rw [htt, ht0, ht1]
    ring
  have hD1_cnt : D_one.logCounting r ≤
      D_S₂.logCounting r + ∑ a ∈ S₁, logCounting G (a : WithTop ℂ) r := by
    have h1 := Function.locallyFinsuppWithin.logCounting_le hD_one_le hr1
    rw [map_add, Pi.add_apply, map_sum, Finset.sum_apply] at h1
    have h2 : ∑ a ∈ S₁, ((divisor (fun w ↦ G w - a) univ)⁺.truncate₁).logCounting r ≤
        ∑ a ∈ S₁, logCounting G (a : WithTop ℂ) r :=
      Finset.sum_le_sum fun a _ ↦ truncatedLogCounting_le (f := G) (a := (a : WithTop ℂ)) hr1
    linarith
  have hS₁_sum : ∑ a ∈ S₁, logCounting G (a : WithTop ℂ) r ≤
      (S₁.card : ℝ) * characteristic G ⊤ r + ∑ a ∈ S₁, fmtShiftConst G a := by
    calc ∑ a ∈ S₁, logCounting G (a : WithTop ℂ) r
        ≤ ∑ a ∈ S₁, (characteristic G ⊤ r + fmtShiftConst G a) :=
          Finset.sum_le_sum fun a _ ↦
            logCounting_coe_le_characteristic_add_fmtShiftConst hg_tr.meromorphic a r
      _ = (S₁.card : ℝ) * characteristic G ⊤ r + ∑ a ∈ S₁, fmtShiftConst G a := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hSq_bound : S_q r ≤ (1 / 2) * characteristic q ⊤ r :=
    (le_abs_self (S_q r)).trans (hSq_le hrE)
  have hTq_le : characteristic q ⊤ r ≤
      2 * (S₁.card : ℝ) * characteristic G ⊤ r + 2 * C_log * Real.log r +
        2 * (B_top + B_zero + B_one + ∑ a ∈ S₁, fmtShiftConst G a) := by
    rw [hsum_T] at hsmt
    norm_num at hsmt
    dsimp only [C_log]
    linarith [hB_top r hr1, hB_zero r hr1, hB_one r hr1]
  have hGG_le1 : characteristic (fun z ↦ G (G z)) ⊤ r ≤
      characteristic q ⊤ r + characteristic G ⊤ r + 4 * Real.log r +
        (C_id1 + C_id2 + 2 * Real.log 2) := by
    rw [characteristic_congr_codiscrete hGG_cod hr_ne0]
    have ha1 := characteristic_add_top_le (hq_mero.mul (hg_tr.meromorphic.add hm1)) hm2 hr1
    have hm_q := characteristic_mul_top_le hr1 hq_mero hq_ntop
      (hg_tr.meromorphic.add hm1) hden_ntop
    have ha2 := characteristic_add_top_le hg_tr.meromorphic hm1 hr1
    simp only [Pi.add_apply] at hm_q
    linarith [hid1_bd r hr_exp, hid2_bd r hr_exp]
  have hT_gt : (2 * C_log + 2 * |C_const| + 10) * Real.log r < characteristic G ⊤ r :=
    (lt_div_iff₀ hlog_pos).mp hT_big
  have hC_const_le : C_const ≤ |C_const| * Real.log r :=
    (le_abs_self C_const).trans (le_mul_of_one_le_right (abs_nonneg _) hlog1)
  have hexp_T2 : (2 * C_log + 2 * |C_const| + 10) * Real.log r =
      2 * C_log * Real.log r + 2 * (|C_const| * Real.log r) + 10 * Real.log r := by ring
  rw [hexp_T2] at hT_gt
  have h2C_le : 2 * (B_top + B_zero + B_one + ∑ a ∈ S₁, fmtShiftConst G a) +
      (C_id1 + C_id2 + 2 * Real.log 2) ≤ 2 * C_const := by
    dsimp only [C_const]
    linarith [Real.log_nonneg one_le_two]
  have hM_def : M * characteristic G ⊤ r =
      2 * (S₁.card : ℝ) * characteristic G ⊤ r + 4 * characteristic G ⊤ r := by
    dsimp only [M]
    ring
  rw [hM_def]
  have hTr_nn : 0 ≤ characteristic G ⊤ r := characteristic_nonneg hr1
  linarith [mul_nonneg (show (0 : ℝ) ≤ C_log by positivity) hlog_pos.le]

/-- **Rosenbloom's Theorem ($k = 2$)**: every transcendental entire function `G : ℂ → ℂ` has
infinitely many periodic points of period dividing $2$, i.e. `{z : ℂ | G (G z) = z}.Infinite`. -/
theorem IsTranscendentalEntire.infinite_fixedPts_iterate_two {G : ℂ → ℂ}
    (hG : IsTranscendentalEntire G) : {z : ℂ | G (G z) = z}.Infinite := by
  by_contra hfin2_not
  have hfin2 : {z : ℂ | G (G z) = z}.Finite := Set.not_infinite.mp hfin2_not
  have hg_diff : Differentiable ℂ G := ((isTranscendentalEntire_def G).mp hG).1
  have hg_tr : IsTranscendental G := hG.isTranscendental
  obtain ⟨E_q, M, hE_q, hM_nn, hGG_upper_ev⟩ :=
    characteristic_self_comp_le_of_finite_fixedPts hG hfin2
  let A₆ : Finset ℂ := (Finset.range 6).image Nat.cast
  have hA₆_card : A₆.card = 6 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨S_G, ⟨E_G, hE_G, hS_G_err⟩, hsmt_G⟩ :=
    second_main_theorem_entire_coe hg_diff hg_tr A₆
  let K' : ℝ := 24 * (M + 2)
  have hK'_pos : 0 < K' := by
    dsimp only [K']
    positivity
  obtain ⟨R₀, hR₀_pos, R, _, hR_tend, hR_ge, hband⟩ :=
    clunie_unintegratedCounting_comp_band hG K'
  let C_R₀ : ℝ := ∑ a ∈ A₆,
    |logCounting G (a : WithTop ℂ) (2 * R₀) - logCounting G (a : WithTop ℂ) R₀|
  let C_fmt_G2 : ℝ := ∑ a ∈ A₆, fmtShiftConst (fun z ↦ G (G z)) a
  have hN_GG_le : ∀ r : ℝ,
      ∑ a ∈ A₆, logCounting (fun z ↦ G (G z)) (a : WithTop ℂ) r ≤
        6 * characteristic (fun z ↦ G (G z)) ⊤ r + C_fmt_G2 := by
    intro r
    have hGG_mero : Meromorphic (fun z ↦ G (G z)) :=
      meromorphic_comp_differentiable hg_tr.meromorphic hg_diff
    calc ∑ a ∈ A₆, logCounting (fun z ↦ G (G z)) (a : WithTop ℂ) r
        ≤ ∑ a ∈ A₆, (characteristic (fun z ↦ G (G z)) ⊤ r +
            fmtShiftConst (fun z ↦ G (G z)) a) :=
          Finset.sum_le_sum fun a _ ↦
            logCounting_coe_le_characteristic_add_fmtShiftConst hGG_mero a r
      _ = 6 * characteristic (fun z ↦ G (G z)) ⊤ r + C_fmt_G2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hA₆_card, nsmul_eq_mul]
          push_cast
          ring
  have hconv_exp : ConvexOn ℝ (Set.Ici 0) (fun t ↦ characteristic G ⊤ (Real.exp t)) :=
    convexOn_characteristic_comp_exp hg_tr.meromorphic
  let E_tot : Set ℝ := E_q ∪ E_G
  have hE_tot : HasZeroUpperDensity E_tot := hasZeroUpperDensity_union hE_q hE_G
  obtain ⟨r_ev, hr_ev⟩ := eventually_atTop.mp (hGG_upper_ev.and
    ((hS_G_err (1 / 2) (by norm_num)).and
      ((tendsto_characteristic_div_log_atTop_of_isTranscendental hg_tr).eventually_gt_atTop
        (16 * (2 * K' * C_R₀ + |C_fmt_G2| + 1) + 1) |>.and
        (hg_tr.tendsto_characteristic_top_atTop.eventually_gt_atTop
          (16 * (6 * |characteristic G ⊤ 1| + ∑ a ∈ A₆, |fmtShiftConst G a| +
            |C_fmt_G2| + 1))))))
  obtain ⟨R_dens, hR_dens⟩ := (Metric.tendsto_atTop.mp hE_tot) (1 / 4) (by norm_num)
  have hR2_tend : Tendsto (fun n : ℕ ↦ (R n) ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hR_tend).atTop_div_const (by norm_num)
  obtain ⟨n, hRn4, hR2_ev, hRsq_dens⟩ := ((hR_tend.eventually_ge_atTop 4).and
    ((hR2_tend.eventually_ge_atTop (max r_ev 2)).and
      (((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hR_tend).eventually_ge_atTop R_dens))).exists
  let I_n : Set ℝ := Set.Icc ((R n) ^ 2 / 2) ((R n) ^ 2)
  have hex_r : ∃ r ∈ I_n, r ∉ E_tot := by
    by_contra hsub
    push Not at hsub
    have hRsq_pos : 0 < (R n) ^ 2 := by positivity
    have hd := hR_dens ((R n) ^ 2) hRsq_dens
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hRsq_pos.le)] at hd
    have hI_sub : I_n ⊆ E_tot ∩ Set.Icc 0 ((R n) ^ 2) := fun x hx ↦
      ⟨hsub x hx, ⟨by linarith [hx.1, hRsq_pos], hx.2⟩⟩
    have hfin_vol : volume (E_tot ∩ Set.Icc 0 ((R n) ^ 2)) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt
        (by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_lt_top)).ne
    have hmeas := ENNReal.toReal_mono hfin_vol (measure_mono hI_sub)
    rw [Real.volume_Icc, show (R n) ^ 2 - (R n) ^ 2 / 2 = (R n) ^ 2 / 2 by ring,
      ENNReal.toReal_ofReal (by positivity)] at hmeas
    have hdiv_ge : 1 / 2 ≤ (volume (E_tot ∩ Set.Icc 0 ((R n) ^ 2))).toReal / (R n) ^ 2 :=
      (le_div_iff₀ hRsq_pos).mpr (by linarith)
    linarith
  obtain ⟨r, hr_In, hr_not_Etot⟩ := hex_r
  have hr_ge_ev : r_ev ≤ r := (le_max_left r_ev 2).trans (hR2_ev.trans hr_In.1)
  have hr_ge2 : 2 ≤ r := (le_max_right r_ev 2).trans (hR2_ev.trans hr_In.1)
  have hr1 : 1 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  obtain ⟨hup_r, hSG_r, hTlog_r, hTbig_r⟩ := hr_ev r hr_ge_ev
  have hGG_le_M : characteristic (fun z ↦ G (G z)) ⊤ r ≤ M * characteristic G ⊤ r :=
    hup_r fun h ↦ hr_not_Etot (Or.inl h)
  have hRn_pos : 0 < R n := by linarith
  set u : ℝ := Real.log (R n)
  set v : ℝ := Real.log r
  have hu_pos : 0 < u := Real.log_pos (by linarith)
  have hv_ge : (3 / 2 : ℝ) * u ≤ v := by
    have h1 : Real.log ((R n) ^ 2 / 2) ≤ v := Real.log_le_log (by positivity) hr_In.1
    have h2 : Real.log ((R n) ^ 2 / 2) = 2 * u - Real.log 2 := by
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow]
      push_cast
      rfl
    have h3 : Real.log 2 ≤ (1 / 2 : ℝ) * u := by
      have hlog4 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ u :=
        Real.log_le_log (by norm_num) (by linarith)
      rw [Real.log_pow, Nat.cast_ofNat] at hlog4
      linarith
    linarith
  have hv_pos : 0 < v := by linarith
  have hu_div_le : u / v ≤ 2 / 3 := (div_le_iff₀ hv_pos).mpr (by linarith)
  have hu_div_nn : 0 ≤ u / v := div_nonneg hu_pos.le hv_pos.le
  have hTRn_le : characteristic G ⊤ (R n) ≤
      (2 / 3) * characteristic G ⊤ r + |characteristic G ⊤ 1| := by
    have hcv := hconv_exp.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv_pos.le)
      (sub_nonneg.mpr (hu_div_le.trans (by norm_num))) hu_div_nn (sub_add_cancel 1 (u / v))
    have hexp_u : Real.exp u = R n := Real.exp_log hRn_pos
    have hexp_v : Real.exp v = r := Real.exp_log hr_pos
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
      show u / v * v = u from div_mul_cancel₀ u hv_pos.ne'] at hcv
    rw [hexp_u, hexp_v] at hcv
    have hTr_nn : 0 ≤ characteristic G ⊤ r := characteristic_nonneg hr1
    have h1_le : (1 - u / v) * characteristic G ⊤ 1 ≤ |characteristic G ⊤ 1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
        ((mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans_eq (one_mul _))
    have h2_le : u / v * characteristic G ⊤ r ≤ (2 / 3) * characteristic G ⊤ r :=
      mul_le_mul_of_nonneg_right hu_div_le hTr_nn
    linarith
  have hNRn_sum : ∑ a ∈ A₆, logCounting G (a : WithTop ℂ) (R n) ≤
      4 * characteristic G ⊤ r + 6 * |characteristic G ⊤ 1| + ∑ a ∈ A₆, |fmtShiftConst G a| := by
    calc ∑ a ∈ A₆, logCounting G (a : WithTop ℂ) (R n)
        ≤ ∑ a ∈ A₆, (characteristic G ⊤ (R n) + |fmtShiftConst G a|) :=
          Finset.sum_le_sum fun a _ ↦
            (logCounting_coe_le_characteristic_add_fmtShiftConst hg_tr.meromorphic a
              (R n)).trans (add_le_add_right (le_abs_self _) _)
      _ = 6 * characteristic G ⊤ (R n) + ∑ a ∈ A₆, |fmtShiftConst G a| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hA₆_card, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 4 * characteristic G ⊤ r + 6 * |characteristic G ⊤ 1| +
            ∑ a ∈ A₆, |fmtShiftConst G a| := by
          linarith
  have hNr_sum : (9 / 2 : ℝ) * characteristic G ⊤ r ≤
      ∑ a ∈ A₆, logCounting G (a : WithTop ℂ) r := by
    have hsmt := hsmt_G r hr1
    rw [hA₆_card] at hsmt
    have hd_nn : 0 ≤ logCounting (deriv G) 0 r := logCounting_nonneg hr1
    have hSG_le : S_G r ≤ (1 / 2) * characteristic G ⊤ r :=
      (le_abs_self (S_G r)).trans (hSG_r fun h ↦ hr_not_Etot (Or.inr h))
    norm_num at hsmt
    linarith
  have hr_band : r ∈ Set.Icc (R n) ((R n) ^ 2) :=
    ⟨(by nlinarith : R n ≤ (R n) ^ 2 / 2).trans hr_In.1, hr_In.2⟩
  have hclunie_sum : K' * ∑ a ∈ A₆,
        (logCounting G (a : WithTop ℂ) r - logCounting G (a : WithTop ℂ) (R n)) -
      2 * K' * C_R₀ * Real.log r ≤
      6 * characteristic (fun z ↦ G (G z)) ⊤ r + C_fmt_G2 := by
    have hsum_band := Finset.sum_le_sum fun a (_ : a ∈ A₆) ↦
      logCounting_self_comp_band_lower hG hK'_pos.le hR₀_pos hR_ge hband (by linarith) hr_band a
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_band
    have herr_sum : ∑ a ∈ A₆,
        2 * K' * (logCounting G (a : WithTop ℂ) (2 * R₀) - logCounting G (a : WithTop ℂ) R₀) *
          Real.log r ≤ 2 * K' * C_R₀ * Real.log r := by
      calc ∑ a ∈ A₆,
            2 * K' * (logCounting G (a : WithTop ℂ) (2 * R₀) -
              logCounting G (a : WithTop ℂ) R₀) * Real.log r
          ≤ ∑ a ∈ A₆,
              2 * K' * |logCounting G (a : WithTop ℂ) (2 * R₀) -
                logCounting G (a : WithTop ℂ) R₀| * Real.log r :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) hv_pos.le
        _ = 2 * K' * C_R₀ * Real.log r := by
            dsimp only [C_R₀]
            rw [Finset.mul_sum, Finset.sum_mul]
    linarith [hN_GG_le r]
  have hdiff_ge : (1 / 4 : ℝ) * characteristic G ⊤ r ≤
      ∑ a ∈ A₆, (logCounting G (a : WithTop ℂ) r - logCounting G (a : WithTop ℂ) (R n)) := by
    rw [Finset.sum_sub_distrib]
    linarith [abs_nonneg (characteristic G ⊤ 1),
      show 0 ≤ ∑ a ∈ A₆, |fmtShiftConst G a| from Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      abs_nonneg C_fmt_G2]
  have hlog_err : 2 * K' * C_R₀ * Real.log r + |C_fmt_G2| ≤ characteristic G ⊤ r := by
    have h1 : (16 * (2 * K' * C_R₀ + |C_fmt_G2| + 1) + 1) * v < characteristic G ⊤ r :=
      (lt_div_iff₀ hv_pos).mp hTlog_r
    have hv_ge_half : (1 / 2 : ℝ) ≤ v := by
      have hlog2 : Real.log 2 ≤ v := Real.log_le_log zero_lt_two hr_ge2
      have h2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have hexp_half : Real.exp (1 / 2) ≤ 2 := by
          have hm := mul_le_mul_of_nonneg_right hhalf (Real.exp_pos (1 / 2)).le
          rw [← Real.exp_add] at hm
          norm_num at hm
          linarith
        have hexp_lt : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℕ) := by
          have h1eq : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
          rw [h1eq, Real.exp_add]
          norm_num
          exact (mul_le_mul hexp_half hexp_half (Real.exp_pos _).le zero_le_two).trans_eq
            (by norm_num)
        have hlog4 := Real.log_le_log (Real.exp_pos 1) hexp_lt
        rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hlog4
        linarith
      linarith
    have hCR0_nn : 0 ≤ C_R₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hKCR0_nn : 0 ≤ K' * C_R₀ := mul_nonneg hK'_pos.le hCR0_nn
    have hCF_nn : 0 ≤ |C_fmt_G2| := abs_nonneg C_fmt_G2
    have hCF_le : |C_fmt_G2| * (1 / 2) ≤ |C_fmt_G2| * v :=
      mul_le_mul_of_nonneg_left hv_ge_half hCF_nn
    have h1_le : (1 : ℝ) * (1 / 2) ≤ 1 * v :=
      mul_le_mul_of_nonneg_left hv_ge_half zero_le_one
    have hKR_nn : 0 ≤ K' * C_R₀ * v := mul_nonneg hKCR0_nn hv_pos.le
    change 2 * K' * C_R₀ * v + |C_fmt_G2| ≤ characteristic G ⊤ r
    linarith
  have hGG_ge : M * characteristic G ⊤ r + characteristic G ⊤ r ≤
      characteristic (fun z ↦ G (G z)) ⊤ r := by
    have hmul_diff : K' * ((1 / 4 : ℝ) * characteristic G ⊤ r) ≤
        K' * ∑ a ∈ A₆,
          (logCounting G (a : WithTop ℂ) r - logCounting G (a : WithTop ℂ) (R n)) :=
      mul_le_mul_of_nonneg_left hdiff_ge hK'_pos.le
    have hK'_eq : K' * ((1 / 4 : ℝ) * characteristic G ⊤ r) =
        6 * (M * characteristic G ⊤ r) + 12 * characteristic G ⊤ r := by
      dsimp only [K']
      ring
    rw [hK'_eq] at hmul_diff
    have hTr_nn : 0 ≤ characteristic G ⊤ r := characteristic_nonneg hr1
    have hMT_nn : 0 ≤ M * characteristic G ⊤ r := mul_nonneg hM_nn hTr_nn
    linarith [le_abs_self C_fmt_G2]
  have hT_pos : 0 < characteristic G ⊤ r := by
    linarith [abs_nonneg (characteristic G ⊤ 1),
      show 0 ≤ ∑ a ∈ A₆, |fmtShiftConst G a| from Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      abs_nonneg C_fmt_G2]
  linarith

end Rosenbloom

end Complex
