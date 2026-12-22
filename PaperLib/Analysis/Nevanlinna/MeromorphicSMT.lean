module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RamifiedSecondMain
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.Milloux
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Nevanlinna's Second Main Theorem for Meromorphic Functions

This module extends the value-distribution framework from entire functions to arbitrary
non-codiscretely-constant meromorphic functions `f : ℂ → ℂ`, covering both transcendental
meromorphic functions and non-constant rational functions:

1. **Rational-vs-transcendental dichotomy**:
   `ValueDistribution.exists_evalRatFunc_of_not_isTranscendental` and
   `ValueDistribution.isTranscendental_iff_not_exists_evalRatFunc`.
2. **Unconditional small error terms and logarithmic derivative bounds**:
   `ValueDistribution.IsSmallError.of_isBigO_one_of_not_const`,
   `ValueDistribution.IsSmallError.of_const_of_not_const`,
   `ValueDistribution.IsSmallError.of_characteristic_le_mul`,
   `ValueDistribution.proximity_deriv_div_sub_const_isSmallError_of_not_const`, and
   `ValueDistribution.proximity_deriv_deriv_div_deriv_isSmallError_of_not_const`
   (building on `ValueDistribution.proximity_deriv_div_isSmallError_of_not_const` and
   `ValueDistribution.proximity_iteratedDeriv_div_isSmallError_of_not_const` from
   `PaperLib.Analysis.Nevanlinna.RamifiedSecondMain`).
3. **Ramification divisor and Nevanlinna's Second Main Theorem for meromorphic functions**:
   `ValueDistribution.ramificationDivisor`, `ValueDistribution.ramificationCounting`,
   `ValueDistribution.second_main_theorem_meromorphic_finset_ramified`,
   `ValueDistribution.second_main_theorem_meromorphic_ramified`, and
   `ValueDistribution.second_main_theorem_meromorphic`.
4. **Picard's Little Theorem for meromorphic functions and sharpness witnesses**:
   `ValueDistribution.not_isSmallError_characteristic_of_not_const`,
   `ValueDistribution.card_le_two_of_truncatedLogCounting_eq_zero`,
   `ValueDistribution.card_le_two_of_nonpos_meromorphicOrderAt`,
   `ValueDistribution.card_le_one_of_nonpos_meromorphicOrderAt_of_no_poles`, and
   sharpness via `Complex.tan` omitting `{Complex.I, -Complex.I}`.

## Main declarations

* `ValueDistribution.exists_evalRatFunc_of_not_isTranscendental`,
  `ValueDistribution.isTranscendental_iff_not_exists_evalRatFunc`
* `ValueDistribution.IsSmallError.of_isBigO_one_of_not_const`,
  `ValueDistribution.IsSmallError.of_const_of_not_const`,
  `ValueDistribution.IsSmallError.of_characteristic_le_mul`
* `ValueDistribution.proximity_deriv_div_sub_const_isSmallError_of_not_const`,
  `ValueDistribution.proximity_deriv_deriv_div_deriv_isSmallError_of_not_const`
* `ValueDistribution.ramificationDivisor`, `ValueDistribution.ramificationCounting`,
  `ValueDistribution.second_main_theorem_meromorphic_finset_ramified`,
  `ValueDistribution.second_main_theorem_meromorphic_ramified`,
  `ValueDistribution.second_main_theorem_meromorphic`
* `ValueDistribution.not_isSmallError_characteristic_of_not_const`,
  `ValueDistribution.card_le_two_of_truncatedLogCounting_eq_zero`,
  `ValueDistribution.card_le_two_of_nonpos_meromorphicOrderAt`,
  `ValueDistribution.card_le_one_of_nonpos_meromorphicOrderAt_of_no_poles`,
  `ValueDistribution.not_eventuallyEq_codiscrete_const_tan`,
  `ValueDistribution.tan_ne_I`, `ValueDistribution.tan_ne_neg_I`

## References

* Molla Basir Ahamed, *On uniqueness of two meromorphic functions sharing three sets with finite
  weights*, arXiv:2005.05780 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Function MeromorphicOn Metric Polynomial Real Set Topology
open PaperLib.ValueDistribution

namespace ValueDistribution

/-! ### Private Utilities -/

private lemma finite_poly_roots' {p : ℂ[X]} (hp : p ≠ 0) : {z : ℂ | p.eval z = 0}.Finite :=
  p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp]; exact hz

private lemma poly_eval_ne_zero_codiscrete' {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, p.eval z ≠ 0 := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]; intro z
  have hopen : IsOpen ({w : ℂ | p.eval w = 0} \ {z})ᶜ :=
    ((finite_poly_roots' hp).subset sdiff_subset).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun _ ⟨hne, hc⟩ h0 ↦ hc ⟨h0, hne⟩

private lemma meromorphicOrderAt_ne_top_of_not_codiscrete_zero' {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ (f =ᶠ[codiscrete ℂ] 0)) (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hne ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨z, htop⟩)

private lemma deriv_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) :
    deriv f =ᶠ[codiscrete ℂ] deriv g := by
  rw [Filter.EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at hfg ⊢
  intro z
  have hz : f =ᶠ[𝓝[≠] z] g := hfg z
  exact hz.nhdsNE_deriv

/-! ### Section 1: Rational-vs-Transcendental Meromorphic Dichotomy -/

section RationalTranscendental

private lemma frequently_characteristic_le_mul_log_of_not_isTranscendental {f : ℂ → ℂ}
    (hf : Meromorphic f) (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hnt : ¬ IsTranscendental f) :
    ∃ M : ℝ, 0 < M ∧ ∀ R₀ : ℝ, ∃ R ≥ R₀, 2 ≤ R ∧ characteristic f ⊤ R ≤ M * log R := by
  have hlim : Tendsto (characteristic f ⊤) atTop atTop := tendsto_characteristic_top_atTop hf hne
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < characteristic f ⊤ r := hlim.eventually_gt_atTop 0
  have hnot_lim : ¬ Tendsto (fun r : ℝ ↦ log r / characteristic f ⊤ r) atTop (𝓝 0) :=
    fun h ↦ hnt ((isTranscendental_def f).mpr ⟨hf, hpos, h⟩)
  rw [Metric.tendsto_atTop] at hnot_lim
  push Not at hnot_lim
  obtain ⟨ε, hε, hfreq⟩ := hnot_lim
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hpos
  refine ⟨ε⁻¹, inv_pos.mpr hε, fun R₀ ↦ ?_⟩
  obtain ⟨R, hR_ge, hdist⟩ := hfreq (max R₀ (max R₁ 2))
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge
  have hRR₁ : R₁ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR_ge
  have hR2 : 2 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR_ge
  have hT_pos : 0 < characteristic f ⊤ R := hR₁ R hRR₁
  have hlog_nn : 0 ≤ log R := log_nonneg (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hT_pos.le),
    le_div_iff₀ hT_pos] at hdist
  exact ⟨R, hR₀, hR2, (le_inv_mul_iff₀ hε).mpr (by linarith)⟩

private lemma unintegratedCounting_bounded_of_frequently_characteristic_le_mul_log (f : ℂ → ℂ)
    {M : ℝ}
    (hfreq : ∀ R₀ : ℝ, ∃ R ≥ R₀, 2 ≤ R ∧ characteristic f ⊤ R ≤ M * log R) :
    ∀ r : ℝ, 1 ≤ r → unintegratedCounting f r ≤ 2 * M := by
  intro r hr1
  obtain ⟨R, hR_ge, hR2, hTR⟩ := hfreq (max (r ^ 2 + 1) 2)
  have hr_sq_lt : r ^ 2 < R := by linarith [le_max_left (r ^ 2 + 1) 2]
  have hr_lt_R : r < R := by nlinarith [hr_sq_lt]
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hR_pos : 0 < R := zero_lt_one.trans_le (by linarith)
  have hlogR_pos : 0 < log R := log_pos (by linarith)
  have hlog_sq : 2 * log r ≤ log R := by
    have h1 := log_le_log (sq_pos_of_pos hr_pos) hr_sq_lt.le
    rwa [log_pow, Nat.cast_ofNat] at h1
  have hlog_div : (1 / 2 : ℝ) * log R ≤ log (R / r) := by
    rw [log_div hR_pos.ne' hr_pos.ne']; linarith
  have hcnt := unintegratedCounting_mul_log_div_le_logCounting_sub f hr_pos hr_lt_R.le
  have hN_r : 0 ≤ logCounting f ⊤ r := logCounting_nonneg hr1
  have hm_R : 0 ≤ proximity f ⊤ R := proximity_nonneg R
  have hT_def : characteristic f ⊤ R = proximity f ⊤ R + logCounting f ⊤ R := rfl
  have hn_nn : 0 ≤ unintegratedCounting f r := unintegratedCounting_nonneg f r
  have hmul_le : unintegratedCounting f r * ((1 / 2 : ℝ) * log R) ≤ M * log R :=
    (mul_le_mul_of_nonneg_left hlog_div hn_nn).trans (by linarith)
  have hdiv_le : unintegratedCounting f r * (1 / 2 : ℝ) ≤ M := by
    nlinarith [hlogR_pos]
  linarith

private lemma finite_poles_of_unintegratedCounting_bounded {f : ℂ → ℂ}
    (hbd : ∃ B : ℝ, ∀ r : ℝ, 1 ≤ r → unintegratedCounting f r ≤ B) :
    {z : ℂ | 0 < poleMultiplicity f z}.Finite := by
  classical
  obtain ⟨B, hB⟩ := hbd
  obtain ⟨N, hN⟩ := exists_nat_gt B
  by_contra hinf
  have hinf' : {z : ℂ | 0 < poleMultiplicity f z}.Infinite := hinf
  obtain ⟨t, ht_sub, ht_card⟩ := hinf'.exists_subset_card_eq N
  obtain ⟨r₀, hr₀⟩ := t.finite_toSet.isBounded.exists_norm_le
  set r : ℝ := max r₀ 1
  have hr1 : 1 ≤ r := le_max_right r₀ 1
  have ht_ball : (↑t : Set ℂ) ⊆ closedBall (0 : ℂ) r := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact (hr₀ z hz).trans (le_max_left r₀ 1)
  let D := (divisor f univ).toClosedBall r
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 |r|)
  let s : Finset ℂ := hD_fin.toFinset.filter (· ∈ closedBall (0 : ℂ) r) ∪ t
  have hs_sub : (↑s : Set ℂ) ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    simp only [s, Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_sep_iff,
      Set.Finite.mem_toFinset, Finset.mem_coe] at hz
    rcases hz with ⟨_, hzr⟩ | hzt
    · exact hzr
    · exact ht_ball hzt
  have hsupp_sub : closedBall (0 : ℂ) r ∩ Function.support (fun z ↦ (poleMultiplicity f z : ℝ)) ⊆
      (↑s : Set ℂ) := by
    intro z ⟨hzr, hpm⟩
    refine Finset.mem_coe.mpr (Finset.mem_union_left t
      (Finset.mem_filter.mpr ⟨hD_fin.mem_toFinset.mpr ?_, hzr⟩))
    have hpm_ne : poleMultiplicity f z ≠ 0 := fun h0 ↦ hpm (by simp [h0])
    have hdiv_ne : divisor f univ z ≠ 0 := fun h0 ↦ by
      apply hpm_ne; rw [poleMultiplicity_def, h0]; simp
    have hzr' : z ∈ closedBall (0 : ℂ) |r| := by
      rw [mem_closedBall_zero_iff, abs_of_nonneg (zero_le_one.trans hr1)]
      exact mem_closedBall_zero_iff.mp hzr
    rwa [Function.mem_support, Function.locallyFinsuppWithin.toClosedBall_eval_within _ hzr']
  have hunint_eq : unintegratedCounting f r = ∑ z ∈ s, (poleMultiplicity f z : ℝ) := by
    rw [unintegratedCounting_def]
    exact finsum_mem_eq_sum_of_subset _ hsupp_sub hs_sub
  have hsum_ge : (N : ℝ) ≤ unintegratedCounting f r := by
    rw [hunint_eq]
    calc (N : ℝ) = ∑ _ ∈ t, (1 : ℝ) := by simp [ht_card]
      _ ≤ ∑ z ∈ t, (poleMultiplicity f z : ℝ) := Finset.sum_le_sum fun z hz ↦ by
          have hz_pos : 0 < poleMultiplicity f z := ht_sub hz
          exact_mod_cast hz_pos
      _ ≤ ∑ z ∈ s, (poleMultiplicity f z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
            fun _ _ _ ↦ Nat.cast_nonneg _
  linarith [hB r hr1]

/-- **Rational-vs-transcendental dichotomy**: every meromorphic function `f : ℂ → ℂ` that is not
transcendental agrees outside a discrete set with `evalRatFunc r` for some `r : RatFunc ℂ`. -/
theorem exists_evalRatFunc_of_not_isTranscendental {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnt : ¬ IsTranscendental f) : ∃ r : RatFunc ℂ, f =ᶠ[codiscrete ℂ] evalRatFunc r := by
  classical
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    exact ⟨RatFunc.C w, hw.mono fun z hz ↦ by simpa [evalRatFunc_C] using hz⟩
  · obtain ⟨M, _, hfreq⟩ :=
      frequently_characteristic_le_mul_log_of_not_isTranscendental hf hconst hnt
    have hpoles_fin : {z : ℂ | 0 < poleMultiplicity f z}.Finite :=
      finite_poles_of_unintegratedCounting_bounded
        ⟨2 * M, unintegratedCounting_bounded_of_frequently_characteristic_le_mul_log f hfreq⟩
    let poles : Finset ℂ := hpoles_fin.toFinset
    let Q : ℂ[X] := ∏ w ∈ poles, (X - C w) ^ poleMultiplicity f w
    have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero w)
    let g₀ : ℂ → ℂ := fun u ↦ Q.eval u * f u
    have hg₀_mero : Meromorphic g₀ :=
      fun z ↦ ((Polynomial.differentiable Q).analyticAt z).meromorphicAt.fun_mul (hf z)
    have hQ_ord : ∀ z : ℂ, meromorphicOrderAt (fun u ↦ Q.eval u) z =
        (poleMultiplicity f z : WithTop ℤ) := fun z ↦ by
      have hQ_eq : (fun u ↦ Q.eval u) =
          fun u ↦ ∏ w ∈ poles, (u - w) ^ poleMultiplicity f w := by
        ext u; simp [Q, Polynomial.eval_prod]
      rw [hQ_eq, meromorphicOrderAt_fun_prod
        (fun w _ ↦ ((analyticAt_id.sub analyticAt_const).pow _).meromorphicAt)]
      have hterm : ∀ w ∈ poles,
          meromorphicOrderAt (fun u ↦ (u - w) ^ poleMultiplicity f w) z =
            if w = z then (poleMultiplicity f z : WithTop ℤ) else 0 := fun w _ ↦ by
        split_ifs with hwz
        · subst hwz
          exact meromorphicOrderAt_pow_id_sub_const
        · have han : AnalyticAt ℂ (fun u ↦ (u - w) ^ poleMultiplicity f w) z := by fun_prop
          have hne : (z - w) ^ poleMultiplicity f w ≠ 0 :=
            pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hwz))
          rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hne]; simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs with hzp
      · rfl
      · have hpm0 : poleMultiplicity f z = 0 := by
          by_contra hne0
          exact hzp (hpoles_fin.mem_toFinset.mpr (Nat.pos_of_ne_zero hne0))
        simp [hpm0]
    have hg₀_ord_nn : ∀ z : ℂ, 0 ≤ meromorphicOrderAt g₀ z := fun z ↦ by
      have hmul := meromorphicOrderAt_mul
        ((Polynomial.differentiable Q).analyticAt z).meromorphicAt (hf z)
      change meromorphicOrderAt g₀ z =
        meromorphicOrderAt (fun u ↦ Q.eval u) z + meromorphicOrderAt f z at hmul
      rw [hmul, hQ_ord z]
      cases hfz : meromorphicOrderAt f z with
      | top => simp
      | coe n =>
        have hdiv : divisor f univ z = n := by
          rw [divisor_apply hf.meromorphicOn (mem_univ z), hfz]; rfl
        have hsum_nn : (0 : ℤ) ≤ (poleMultiplicity f z : ℤ) + n := by
          rw [poleMultiplicity_def, hdiv]; omega
        exact_mod_cast hsum_nn
    let g : ℂ → ℂ := toMeromorphicNFOn g₀ univ
    have hg_eq : g₀ =ᶠ[codiscrete ℂ] g :=
      toMeromorphicNFOn_eqOn_codiscrete hg₀_mero.meromorphicOn
    have hg_nf : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn g₀ univ
    have hg_diff : Differentiable ℂ g := fun z ↦ by
      have hord : 0 ≤ meromorphicOrderAt g z := by
        rw [meromorphicOrderAt_toMeromorphicNFOn hg₀_mero.meromorphicOn (mem_univ z)]
        exact hg₀_ord_nn z
      exact ((hg_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord).differentiableAt
    have hf_ntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ :=
      meromorphicOrderAt_ne_top_of_not_codiscrete_zero' hf
        fun h0 ↦ hconst ⟨0, h0⟩
    have hQ_ntop : ∀ z : ℂ, meromorphicOrderAt (fun u ↦ Q.eval u) z ≠ ⊤ := fun z ↦ by
      rw [hQ_ord z]; exact WithTop.coe_ne_top
    have hQ_log : characteristic (fun u ↦ Q.eval u) ⊤ =O[atTop] log := by
      have h1 := isBigO_characteristic_evalRatFunc_log (algebraMap ℂ[X] (RatFunc ℂ) Q)
      rwa [show evalRatFunc (algebraMap ℂ[X] (RatFunc ℂ) Q) = fun u ↦ Q.eval u from
        funext (evalRatFunc_algebraMap Q)] at h1
    obtain ⟨CQ, _, hCQ⟩ := hQ_log.exists_pos
    obtain ⟨RQ, hRQ⟩ := eventually_atTop.mp hCQ.bound
    have hg_not_tr : ¬ IsTranscendental g := by
      intro hg_tr
      obtain ⟨Rg, hRg⟩ := (Metric.tendsto_atTop.mp hg_tr.2.2) (1 / (CQ + M + 1)) (by positivity)
      obtain ⟨Rpos, hRpos⟩ := eventually_atTop.mp hg_tr.2.1
      obtain ⟨R, hR_ge, hR2, hTR⟩ := hfreq (max (max RQ Rg) Rpos)
      have hR_RQ : RQ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR_ge
      have hR_Rg : Rg ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR_ge
      have hR_Rpos : Rpos ≤ R := (le_max_right _ _).trans hR_ge
      have hR1 : 1 ≤ R := by linarith
      have hlog_pos : 0 < log R := log_pos (by linarith)
      have hQR := hRQ R hR_RQ
      rw [Real.norm_of_nonneg (characteristic_nonneg hR1), Real.norm_of_nonneg hlog_pos.le] at hQR
      have hTg_le : characteristic g ⊤ R ≤ (CQ + M) * log R := by
        rw [characteristic_congr_codiscrete hg_eq.symm (by linarith)]
        have hmul := characteristic_mul_top_le hR1
          (fun z ↦ ((Polynomial.differentiable Q).analyticAt z).meromorphicAt) hQ_ntop hf hf_ntop
        change characteristic g₀ ⊤ R ≤ characteristic (fun u ↦ Q.eval u) ⊤ R +
          characteristic f ⊤ R at hmul
        nlinarith
      have hTg_pos : 0 < characteristic g ⊤ R := hRpos R hR_Rpos
      have hdist := hRg R hR_Rg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_pos.le hTg_pos.le),
        div_lt_iff₀ hTg_pos] at hdist
      have hcontr : (CQ + M + 1) * log R < characteristic g ⊤ R := by
        have hm := mul_lt_mul_of_pos_left hdist (by positivity : 0 < CQ + M + 1)
        have hinv : (CQ + M + 1) * (1 / (CQ + M + 1)) = 1 :=
          mul_one_div_cancel (by positivity)
        nlinarith
      linarith
    obtain ⟨P, hP⟩ :=
      (exists_eq_polynomial_eval_or_isTranscendental hg_diff).resolve_right hg_not_tr
    refine ⟨algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q, ?_⟩
    filter_upwards [hg_eq, evalRatFunc_eq_div_eventuallyEq hQ0 rfl,
      poly_eval_ne_zero_codiscrete' hQ0] with z hzg hrat hQz
    have hmul : Q.eval z * f z = P.eval z := by simpa [g₀, hP] using hzg
    rw [hrat, eq_div_iff hQz, mul_comm, hmul]

/-- **Characterization of transcendental meromorphic functions**: a meromorphic function `f : ℂ → ℂ`
is transcendental (`ValueDistribution.IsTranscendental f`) if and only if it does not agree outside
a discrete set with any complex rational function `evalRatFunc r`. -/
theorem isTranscendental_iff_not_exists_evalRatFunc {f : ℂ → ℂ} (hf : Meromorphic f) :
    IsTranscendental f ↔ ¬ ∃ r : RatFunc ℂ, f =ᶠ[codiscrete ℂ] evalRatFunc r := by
  refine ⟨fun ht ⟨r, hr⟩ ↦ ?_, fun hnr ↦ ?_⟩
  · have hO : characteristic f ⊤ =O[atTop] log := by
      refine (isBigO_characteristic_evalRatFunc_log r).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact characteristic_congr_codiscrete hr.symm (by linarith)
    exact not_isTranscendental_of_isBigO_log hO ht
  · by_contra hnt
    exact hnr (exists_evalRatFunc_of_not_isTranscendental hf hnt)

end RationalTranscendental

/-! ### Section 2: Unconditional Small Error Terms and Logarithmic Derivative Estimates -/

section UnconditionalSmallError

/-- For any meromorphic function `f : ℂ → ℂ` that is not codiscretely constant, every `O(1)`
function is a small error term `IsSmallError f`. -/
theorem IsSmallError.of_isBigO_one_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {S : ℝ → ℝ}
    (hO : S =O[atTop] (1 : ℝ → ℝ)) : IsSmallError f S := by
  obtain ⟨C, _, hC⟩ := hO.exists_pos
  have hlim : Tendsto (characteristic f ⊤) atTop atTop := tendsto_characteristic_top_atTop hf hne
  refine ⟨∅, hasZeroUpperDensity_empty, fun ε hε ↦ ?_⟩
  filter_upwards [hC.bound, hlim.eventually_ge_atTop (C / ε)] with r hrC hrT _
  rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hrC
  exact hrC.trans ((div_le_iff₀' hε).mp hrT)

/-- For any meromorphic function `f : ℂ → ℂ` that is not codiscretely constant, every real
constant function is a small error term `IsSmallError f`. -/
theorem IsSmallError.of_const_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (c : ℝ) :
    IsSmallError f (fun _ ↦ c) :=
  IsSmallError.of_isBigO_one_of_not_const hf hne
    (IsBigO.of_bound |c| (Eventually.of_forall fun _ ↦ by simp))

/-- Characteristic-comparison transfer for `IsSmallError`: if `T(r, g) ≤ C * T(r, f)` eventually
outside a set of zero upper density, then every `IsSmallError g S` is also `IsSmallError f S`. -/
theorem IsSmallError.of_characteristic_le_mul {f g : ℂ → ℂ} {C : ℝ} (hC : 0 < C)
    (hbd : ∃ E₀ : Set ℝ, HasZeroUpperDensity E₀ ∧
      ∀ᶠ r in atTop, r ∉ E₀ → characteristic g ⊤ r ≤ C * characteristic f ⊤ r)
    {S : ℝ → ℝ} (hS : IsSmallError g S) : IsSmallError f S := by
  obtain ⟨E₀, hE₀, hle⟩ := hbd
  obtain ⟨E₁, hE₁, hS₁⟩ := (isSmallError_def g S).mp hS
  refine (isSmallError_def f S).mpr ⟨E₀ ∪ E₁, hasZeroUpperDensity_union hE₀ hE₁, fun ε hε ↦ ?_⟩
  filter_upwards [hle, hS₁ (ε / C) (div_pos hε hC)] with r hr_bd hr_S hrE
  have h1 := hr_S fun h ↦ hrE (Or.inr h)
  have h2 := hr_bd fun h ↦ hrE (Or.inl h)
  have hmul := mul_le_mul_of_nonneg_left h2 (div_pos hε hC).le
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne'] at hmul
  exact h1.trans hmul

/-- **Shifted logarithmic derivative lemma**: for every non-codiscretely-constant meromorphic
function `f : ℂ → ℂ` and every `a : ℂ`, `m(r, f' / (f - a)) = S(r, f)`. -/
theorem proximity_deriv_div_sub_const_isSmallError_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (a : ℂ) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r) := by
  let g : ℂ → ℂ := fun z ↦ f z - a
  have hg : Meromorphic g := hf.fun_sub (Meromorphic.const a)
  have hne_g : ¬ ∃ w : ℂ, g =ᶠ[codiscrete ℂ] fun _ ↦ w := fun ⟨w, hw⟩ ↦
    hne ⟨w + a, hw.mono fun z hz ↦ by dsimp [g] at hz; linear_combination hz⟩
  have hlim : Tendsto (characteristic f ⊤) atTop atTop := tendsto_characteristic_top_atTop hf hne
  have hbd : ∃ E₀ : Set ℝ, HasZeroUpperDensity E₀ ∧
      ∀ᶠ r in atTop, r ∉ E₀ → characteristic g ⊤ r ≤ 2 * characteristic f ⊤ r := by
    refine ⟨∅, hasZeroUpperDensity_empty, ?_⟩
    filter_upwards [hlim.eventually_ge_atTop (posLog ‖a‖ + log 2)] with r hr _
    have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r)
      hf)).1
    dsimp only [g] at *
    linarith
  have hS_g := proximity_deriv_div_isSmallError_of_not_const hg hne_g
  have hder_g : deriv g = deriv f := funext fun z ↦ by dsimp [g]; rw [deriv_sub_const]
  rw [hder_g] at hS_g
  exact IsSmallError.of_characteristic_le_mul (C := 2) two_pos hbd hS_g

/-- **Second-derivative logarithmic derivative lemma**: for every non-codiscretely-constant
meromorphic function `f : ℂ → ℂ`, `m(r, f'' / f') = S(r, f)`. -/
theorem proximity_deriv_deriv_div_deriv_isSmallError_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsSmallError f (fun r ↦ proximity (fun z ↦ iteratedDeriv 2 f z / deriv f z) ⊤ r) := by
  have heq : (fun z ↦ iteratedDeriv 2 f z / deriv f z) =
      fun z ↦ deriv (deriv f) z / deriv f z := by
    ext z; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq]
  by_cases hne_df : ∃ w : ℂ, deriv f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hne_df
    have hd2 : deriv (deriv f) =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) :=
      (deriv_congr_codiscrete hw).mono fun z hz ↦ by simpa [deriv_const] using hz
    have hzero : (fun z ↦ deriv (deriv f) z / deriv f z) =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
      hd2.mono fun z hz ↦ by simp [hz]
    refine IsSmallError.congr_eventually ?_ (IsSmallError.zero f)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [proximity_congr_codiscrete hzero (by linarith), proximity_const]; simp
  · obtain ⟨E₀, hE₀, hprox⟩ :=
      (isSmallError_def f _).mp (proximity_deriv_div_isSmallError_of_not_const hf hne)
    have hbd : ∃ E₁ : Set ℝ, HasZeroUpperDensity E₁ ∧
        ∀ᶠ r in atTop, r ∉ E₁ → characteristic (deriv f) ⊤ r ≤ 3 * characteristic f ⊤ r := by
      refine ⟨E₀, hE₀, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ), hprox 1 zero_lt_one] with r hr1 hp hrE
      have h1 := characteristic_deriv_le_two_mul_add_proximity hf hr1
      have h2 := (le_abs_self _).trans (hp hrE)
      linarith
    exact IsSmallError.of_characteristic_le_mul (C := 3) (by norm_num) hbd
      (proximity_deriv_div_isSmallError_of_not_const hf.deriv hne_df)

end UnconditionalSmallError

/-! ### Section 3: Ramification Divisor and General Meromorphic Second Main Theorem -/

section SecondMainTheoremMero

/-- The ramification divisor `N₀`-divisor for `f : ℂ → ℂ` relative to a finite target set
`s : Finset (WithTop ℂ)`: at `z : ℂ`, it takes value `(divisor (deriv f) Set.univ)⁺ z` whenever
`f` has no pole at `z` and takes none of the finite values in `s` at `z`, and `0` otherwise. -/
noncomputable def ramificationDivisor (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) :
    Function.locallyFinsupp ℂ ℤ where
  toFun z :=
    let _ := Classical.propDecidable (0 ≤ divisor f univ z ∧
      ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0)
    if 0 ≤ divisor f univ z ∧
        ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0
      then (divisor (deriv f) univ)⁺ z else 0
  supportWithinDomain' _ _ := mem_univ _
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨t, ht, hfin⟩ := (divisor (deriv f) univ)⁺.supportLocallyFiniteWithinDomain z hz
    refine ⟨t, ht, hfin.subset fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, ?_⟩⟩
    intro h0
    apply hw2
    dsimp only
    split_ifs <;> simp [h0]

/-- Definitional formula for `ValueDistribution.ramificationDivisor`. -/
theorem ramificationDivisor_def (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) (z : ℂ) :
    ramificationDivisor f s z =
      let _ := Classical.propDecidable (0 ≤ divisor f univ z ∧
        ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0)
      if 0 ≤ divisor f univ z ∧
          ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0
        then (divisor (deriv f) univ)⁺ z else 0 := rfl

/-- Evaluation of `ramificationDivisor f s z` when `f` has neither a pole nor a target value in `s`
at `z`. -/
theorem ramificationDivisor_apply_pos {f : ℂ → ℂ} {s : Finset (WithTop ℂ)} {z : ℂ}
    (hf : 0 ≤ divisor f univ z)
    (hs : ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0) :
    ramificationDivisor f s z = (divisor (deriv f) univ)⁺ z := by
  rw [ramificationDivisor_def, ite_eq_left ⟨hf, hs⟩]

/-- Evaluation of `ramificationDivisor f s z` to `0` when `f` has a pole or hits a target value in
`s` at `z`. -/
theorem ramificationDivisor_apply_eq_zero {f : ℂ → ℂ} {s : Finset (WithTop ℂ)} {z : ℂ}
    (h : ¬ (0 ≤ divisor f univ z ∧
      ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0)) :
    ramificationDivisor f s z = 0 := by
  rw [ramificationDivisor_def, ite_eq_right h]

/-- `ramificationDivisor f s` is pointwise nonnegative. -/
theorem ramificationDivisor_nonneg (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) :
    0 ≤ ramificationDivisor f s := fun z ↦ by
  rw [ramificationDivisor_def]
  split_ifs
  · exact posPart_nonneg (divisor (deriv f) univ) z
  · exact le_rfl

/-- `ramificationDivisor f s` is bounded above by the zero divisor of `deriv f`. -/
theorem ramificationDivisor_le_posPart_deriv (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) :
    ramificationDivisor f s ≤ (divisor (deriv f) univ)⁺ := fun z ↦ by
  rw [ramificationDivisor_def]
  split_ifs
  · exact le_rfl
  · exact posPart_nonneg (divisor (deriv f) univ) z

/-- Inserting `⊤` into `s` does not change `ramificationDivisor f s`. -/
@[simp]
theorem ramificationDivisor_insert_top (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) :
    ramificationDivisor f (insert ⊤ s) = ramificationDivisor f s := by
  ext z
  rw [ramificationDivisor_def, ramificationDivisor_def]
  have hiff : (∀ a ∈ insert ⊤ s,
      ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0) ↔
      (∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0) :=
    ⟨fun h a ha ↦ h a (Finset.mem_insert_of_mem ha), fun h a ha a₀ ha₀ ↦ by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact absurd ha₀ WithTop.top_ne_coe
      · exact h a ha a₀ ha₀⟩
  by_cases h : 0 ≤ divisor f univ z ∧
      ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0
  · rw [ite_eq_left ⟨h.1, hiff.mpr h.2⟩, ite_eq_left h]
  · rw [ite_eq_right (fun ⟨h1, h2⟩ ↦ h ⟨h1, hiff.mp h2⟩), ite_eq_right h]

/-- `ramificationDivisor f` is antitone in the target set `s`. -/
theorem ramificationDivisor_antitone (f : ℂ → ℂ) {s₁ s₂ : Finset (WithTop ℂ)} (h : s₁ ⊆ s₂) :
    ramificationDivisor f s₂ ≤ ramificationDivisor f s₁ := fun z ↦ by
  rw [ramificationDivisor_def, ramificationDivisor_def]
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact absurd ⟨h2.1, fun a ha ↦ h2.2 a (h ha)⟩ h1
  · exact posPart_nonneg (divisor (deriv f) univ) z
  · exact le_rfl

/-- `ramificationDivisor` is invariant under codiscrete congruence. -/
theorem ramificationDivisor_congr_codiscrete {f g : ℂ → ℂ} (s : Finset (WithTop ℂ))
    (hfg : f =ᶠ[codiscrete ℂ] g) :
    ramificationDivisor f s = ramificationDivisor g s := by
  have hd_eq : divisor f univ = divisor g univ := divisor_congr_codiscreteWithin hfg isOpen_univ
  have hsub_eq : ∀ a₀ : ℂ, divisor (fun w ↦ f w - a₀) univ = divisor (fun w ↦ g w - a₀) univ :=
    fun a₀ ↦ divisor_congr_codiscreteWithin (hfg.mono fun w hw ↦ by simp [hw]) isOpen_univ
  have hd'_eq : divisor (deriv f) univ = divisor (deriv g) univ :=
    divisor_congr_codiscreteWithin (deriv_congr_codiscrete hfg) isOpen_univ
  ext z
  rw [ramificationDivisor_def, ramificationDivisor_def]
  by_cases hf : 0 ≤ divisor f univ z ∧
      ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ f w - a₀) univ z ≤ 0
  · have hg : 0 ≤ divisor g univ z ∧
        ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ g w - a₀) univ z ≤ 0 := by
      simpa only [hd_eq, hsub_eq] using hf
    rw [ite_eq_left hf, ite_eq_left hg, hd'_eq]
  · have hg : ¬ (0 ≤ divisor g univ z ∧
        ∀ a ∈ s, ∀ a₀ : ℂ, a = (a₀ : WithTop ℂ) → divisor (fun w ↦ g w - a₀) univ z ≤ 0) := by
      simpa only [hd_eq, hsub_eq] using hf
    rw [ite_eq_right hf, ite_eq_right hg]

/-- The ramification counting function `N₀(r, f, s)` associated to `ramificationDivisor f s`. -/
noncomputable def ramificationCounting (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) (r : ℝ) : ℝ :=
  (ramificationDivisor f s).logCounting r

/-- Definitional formula for `ValueDistribution.ramificationCounting`. -/
theorem ramificationCounting_def (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) (r : ℝ) :
    ramificationCounting f s r = (ramificationDivisor f s).logCounting r := rfl

/-- Evaluation of `ramificationCounting` at `0` yields `0`. -/
@[simp]
theorem ramificationCounting_eval_zero (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) :
    ramificationCounting f s 0 = 0 := by
  simp [ramificationCounting]

/-- `ramificationCounting f s` is an even function of `r`. -/
theorem ramificationCounting_even (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) :
    (ramificationCounting f s).Even :=
  Function.locallyFinsuppWithin.logCounting_even (ramificationDivisor f s)

/-- For `1 ≤ r`, `ramificationCounting f s r` is nonnegative. -/
theorem ramificationCounting_nonneg (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ ramificationCounting f s r :=
  Function.locallyFinsuppWithin.logCounting_nonneg (ramificationDivisor_nonneg f s) hr

/-- `ramificationCounting f s` is monotone on `(0, ∞)`. -/
theorem ramificationCounting_mono (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) :
    MonotoneOn (ramificationCounting f s) (Ioi 0) :=
  Function.locallyFinsuppWithin.logCounting_mono (ramificationDivisor_nonneg f s)

/-- Inserting `⊤` into `s` does not change `ramificationCounting f s`. -/
@[simp]
theorem ramificationCounting_insert_top (f : ℂ → ℂ) (s : Finset (WithTop ℂ)) (r : ℝ) :
    ramificationCounting f (insert ⊤ s) r = ramificationCounting f s r := by
  rw [ramificationCounting, ramificationCounting, ramificationDivisor_insert_top]

/-- `ramificationCounting f` is antitone in the target set `s` for `1 ≤ r`. -/
theorem ramificationCounting_antitone (f : ℂ → ℂ) {s₁ s₂ : Finset (WithTop ℂ)} (h : s₁ ⊆ s₂)
    {r : ℝ} (hr : 1 ≤ r) : ramificationCounting f s₂ r ≤ ramificationCounting f s₁ r :=
  Function.locallyFinsuppWithin.logCounting_le (ramificationDivisor_antitone f h) hr

/-- `ramificationCounting` is invariant under codiscrete congruence. -/
theorem ramificationCounting_congr_codiscrete {f g : ℂ → ℂ} (s : Finset (WithTop ℂ))
    (hfg : f =ᶠ[codiscrete ℂ] g) :
    ramificationCounting f s = ramificationCounting g s := by
  ext r; rw [ramificationCounting, ramificationCounting, ramificationDivisor_congr_codiscrete s hfg]

/-- For `1 ≤ r`, `ramificationCounting f s r ≤ logCounting (deriv f) 0 r`. -/
theorem ramificationCounting_le_logCounting_deriv_zero (f : ℂ → ℂ) (s : Finset (WithTop ℂ))
    {r : ℝ} (hr : 1 ≤ r) :
    ramificationCounting f s r ≤ logCounting (deriv f) 0 r := by
  rw [ramificationCounting, logCounting_zero]
  exact Function.locallyFinsuppWithin.logCounting_le (ramificationDivisor_le_posPart_deriv f s) hr

private lemma deriv_ne_zero_codiscrete_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ∀ᶠ z in codiscrete ℂ, deriv f z ≠ 0 := by
  have hntop : ∀ z : ℂ, meromorphicOrderAt (deriv f) z ≠ ⊤ := fun z htop ↦ by
    have hcod0 : deriv f =ᶠ[codiscrete ℂ] 0 :=
      (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf.deriv).mp ⟨z, htop⟩
    let f₀ := toMeromorphicNFOn f univ
    have hf₀_eq : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
    have hf₀_nf : MeromorphicNFOn f₀ univ := meromorphicNFOn_toMeromorphicNFOn f univ
    have hd₀_0 : deriv f₀ =ᶠ[codiscrete ℂ] 0 := (deriv_congr_codiscrete hf₀_eq.symm).trans hcod0
    have hf₀_nn : ∀ w : ℂ, 0 ≤ meromorphicOrderAt f₀ w := fun w ↦ by
      by_contra! hneg
      lift meromorphicOrderAt f₀ w to ℤ using hneg.ne_top with n hn
      have hn_neg : n < 0 := by simpa [← hn] using hneg
      have hd_ord := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hn.symm
      have hd_top : meromorphicOrderAt (deriv f₀) w = ⊤ :=
        meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hd₀_0 w)
      rw [hd_ord] at hd_top
      exact WithTop.coe_ne_top hd_top
    have hf₀_an : AnalyticOnNhd ℂ f₀ univ := fun w _ ↦
      (hf₀_nf (mem_univ w)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hf₀_nn w)
    have hf₀_diff : Differentiable ℂ f₀ := fun w ↦ (hf₀_an w (mem_univ w)).differentiableAt
    have hd₀_cont : Continuous (deriv f₀) :=
      continuous_iff_continuousAt.mpr fun w ↦ (hf₀_an w (mem_univ w)).deriv.continuousAt
    have hall0 : ∀ w : ℂ, deriv f₀ w = 0 := fun w ↦ by
      have hnhds : deriv f₀ =ᶠ[𝓝[≠] w] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp hd₀_0 w
      exact tendsto_nhds_unique (hd₀_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hnhds.symm)
    exact hne ⟨f₀ 0, hf₀_eq.mono fun w hw ↦
      hw.trans (is_const_of_deriv_eq_zero hf₀_diff hall0 w 0)⟩
  exact hf.deriv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u

private lemma sum_posPart_sub_posPart_deriv_eq {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (s : Finset ℂ) :
    ∑ a ∈ s, (divisor (fun w ↦ f w - a) univ)⁺ - (divisor (deriv f) univ)⁺ =
      ∑ a ∈ s, (divisor (fun w ↦ f w - a) univ)⁺.truncate₁ -
        ramificationDivisor f (insert ⊤ (s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)))) := by
  classical
  have hfa_ntop : ∀ a z : ℂ, meromorphicOrderAt (fun w ↦ f w - a) z ≠ ⊤ := fun a z ↦
    meromorphicOrderAt_ne_top_of_not_codiscrete_zero' (hf.fun_sub (Meromorphic.const a))
      (fun h0 ↦ hne ⟨a, h0.mono fun w hw ↦ sub_eq_zero.mp hw⟩) z
  ext z
  simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_sum,
    Pi.sub_apply, Finset.sum_apply, Function.locallyFinsuppWithin.posPart_apply,
    Function.locallyFinsuppWithin.truncate_apply]
  rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
  · lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hneg
    have hdiv_neg : divisor f univ z < 0 := by
      rw [divisor_apply hf.meromorphicOn (mem_univ z), ← hn, WithTop.untop₀_coe]
      exact hn_neg
    have hd_ord : meromorphicOrderAt (deriv f) z = ((n - 1 : ℤ) : WithTop ℤ) :=
      meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hn.symm
    have hd_pos0 : (divisor (deriv f) univ z)⁺ = 0 := by
      rw [divisor_apply hf.deriv.meromorphicOn (mem_univ z), hd_ord, WithTop.untop₀_coe,
        posPart_eq_zero]
      omega
    have hfa_pos0 : ∀ a : ℂ, (divisor (fun w ↦ f w - a) univ z)⁺ = 0 := fun a ↦ by
      have hord_a : meromorphicOrderAt (fun w ↦ f w - a) z = (n : WithTop ℤ) := by
        have hadd : (fun w ↦ f w - a) = f + fun _ ↦ -a := funext fun w ↦ sub_eq_add_neg _ _
        have hlt : meromorphicOrderAt f z < meromorphicOrderAt (fun _ : ℂ ↦ -a) z :=
          (hn ▸ hneg).trans_le analyticAt_const.meromorphicOrderAt_nonneg
        rw [hadd]
        exact (meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-a) z) hlt).trans hn.symm
      rw [divisor_apply (hf.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z), hord_a,
        WithTop.untop₀_coe, posPart_eq_zero]
      exact hn_neg.le
    have hram0 : ramificationDivisor f (insert ⊤ (s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)))) z = 0 :=
      ramificationDivisor_apply_eq_zero fun ⟨h, _⟩ ↦ hdiv_neg.not_ge h
    simp only [hfa_pos0, hd_pos0, hram0]
    norm_num
  · let f₀ := toMeromorphicNFOn f univ
    have hf₀_eq : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
    have hf₀_nf : MeromorphicNFOn f₀ univ := meromorphicNFOn_toMeromorphicNFOn f univ
    have hord_f₀ : 0 ≤ meromorphicOrderAt f₀ z := by
      rwa [meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (mem_univ z)]
    have hf₀_an : AnalyticAt ℂ f₀ z :=
      (hf₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord_f₀
    have hf_nn : 0 ≤ divisor f univ z := by
      rw [divisor_apply hf.meromorphicOn (mem_univ z)]
      exact WithTop.untop₀_nonneg.mpr hnn
    set c : ℂ := f₀ z
    have hfa_ne : ∀ a : ℂ, a ≠ c → divisor (fun w ↦ f w - a) univ z = 0 := fun a hne_c ↦ by
      have hcod_a : (fun w ↦ f w - a) =ᶠ[codiscrete ℂ] fun w ↦ f₀ w - a :=
        hf₀_eq.mono fun w hw ↦ by simp [hw]
      have han_a : AnalyticAt ℂ (fun w ↦ f₀ w - a) z := hf₀_an.sub analyticAt_const
      have hord0 : meromorphicOrderAt (fun w ↦ f w - a) z = 0 := by
        rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod_a z),
          han_a.meromorphicOrderAt_eq,
          han_a.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_c.symm)]
        simp
      rw [divisor_apply (hf.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z), hord0]; rfl
    by_cases hcs : c ∈ s
    · have hcod_c : (fun w ↦ f w - c) =ᶠ[codiscrete ℂ] fun w ↦ f₀ w - c :=
        hf₀_eq.mono fun w hw ↦ by simp [hw]
      have han_c : AnalyticAt ℂ (fun w ↦ f₀ w - c) z := hf₀_an.sub analyticAt_const
      have hfc_pos : 0 < meromorphicOrderAt (fun w ↦ f w - c) z := by
        rw [meromorphicOrderAt_congr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod_c z),
          han_c.meromorphicOrderAt_eq]
        refine lt_of_le_of_ne (by simp) fun h0 ↦ ?_
        have han0 : analyticOrderAt (fun w ↦ f₀ w - c) z = 0 :=
          ENat.map_natCast_eq_zero.mp h0.symm
        exact (han_c.analyticOrderAt_eq_zero.mp han0) (sub_self c)
      lift meromorphicOrderAt (fun w ↦ f w - c) z to ℤ using hfa_ntop c z with m hm
      have hm_ge1 : 1 ≤ m := by
        have hlt : 0 < m := WithTop.coe_lt_coe.mp (hm ▸ hfc_pos)
        omega
      have hd_ord : meromorphicOrderAt (deriv f) z = ((m - 1 : ℤ) : WithTop ℤ) := by
        have h1 := meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr (by omega)) hm.symm
        rwa [show deriv (fun w ↦ f w - c) = deriv f from
          funext fun w ↦ deriv_sub_const c] at h1
      have hdiv_c : divisor (fun w ↦ f w - c) univ z = m := by
        rw [divisor_apply (hf.fun_sub (Meromorphic.const c)).meromorphicOn (mem_univ z), ← hm]
        rfl
      have hsum1 : ∑ a ∈ s, (divisor (fun w ↦ f w - a) univ z)⁺ = m := by
        rw [Finset.sum_eq_single c
          (fun a _ ha ↦ by rw [hfa_ne a ha, posPart_zero])
          (fun h ↦ absurd hcs h), hdiv_c, posPart_eq_self.mpr (by omega)]
      have hsum2 : ∑ a ∈ s, min (divisor (fun w ↦ f w - a) univ z)⁺ 1 = 1 := by
        rw [Finset.sum_eq_single c
          (fun a _ ha ↦ by rw [hfa_ne a ha, posPart_zero, min_eq_left zero_le_one])
          (fun h ↦ absurd hcs h), hdiv_c, posPart_eq_self.mpr (by omega), min_eq_right hm_ge1]
      have hd_pos : (divisor (deriv f) univ z)⁺ = m - 1 := by
        rw [divisor_apply hf.deriv.meromorphicOn (mem_univ z), hd_ord, WithTop.untop₀_coe,
          posPart_eq_self.mpr (by omega)]
      have hram0 :
          ramificationDivisor f (insert ⊤ (s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)))) z = 0 := by
        refine ramificationDivisor_apply_eq_zero fun ⟨_, hs_le⟩ ↦ ?_
        have hmem : (c : WithTop ℂ) ∈ insert ⊤ (s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ))) :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, hcs, rfl⟩)
        have hle := hs_le (c : WithTop ℂ) hmem c rfl
        omega
      rw [hsum1, hsum2, hd_pos, hram0]; omega
    · have hfa_s : ∀ a ∈ s, divisor (fun w ↦ f w - a) univ z = 0 := fun a ha ↦
        hfa_ne a fun heq ↦ hcs (heq ▸ ha)
      have hsum1 : ∑ a ∈ s, (divisor (fun w ↦ f w - a) univ z)⁺ = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by rw [hfa_s a ha, posPart_zero]
      have hsum2 : ∑ a ∈ s, min (divisor (fun w ↦ f w - a) univ z)⁺ 1 = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by rw [hfa_s a ha, posPart_zero, min_eq_left zero_le_one]
      have hram : ramificationDivisor f (insert ⊤ (s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)))) z =
          (divisor (deriv f) univ)⁺ z := by
        refine ramificationDivisor_apply_pos hf_nn fun a ha a₀ ha₀ ↦ ?_
        rcases Finset.mem_insert.mp ha with rfl | himg
        · exact absurd ha₀ WithTop.top_ne_coe
        · obtain ⟨b, hbs, hba⟩ := Finset.mem_image.mp himg
          have hb_eq : b = a₀ := WithTop.coe_eq_coe.mp (hba.trans ha₀)
          rw [← hb_eq, hfa_s b hbs]
      rw [hsum1, hsum2, hram]
      rfl

/-- **Nevanlinna's Second Main Theorem (meromorphic finite-target form with ramification)**:
for every non-codiscretely-constant meromorphic function `f : ℂ → ℂ` and every finite set
`s : Finset ℂ`, there exists a small error term `S` (`ValueDistribution.IsSmallError f S`) such
that for all `1 ≤ r`,
`((s.card : ℝ) - 1) * T(r, f) ≤ (∑ a ∈ s, N̄(r, f, a)) + N̄(r, f, ⊤) - N₀(r) + S r`. -/
theorem second_main_theorem_meromorphic_finset_ramified {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (s : Finset ℂ) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ r : ℝ, 1 ≤ r →
      ((s.card : ℝ) - 1) * characteristic f ⊤ r ≤
        (∑ a ∈ s, truncatedLogCounting f (a : WithTop ℂ) r) +
          truncatedLogCounting f ⊤ r -
          ramificationCounting f (insert ⊤ (s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)))) r + S r := by
  obtain ⟨C_sep, hsep⟩ := Real.exists_sum_posLog_inv_norm_sub_le s
  let g (a : ℂ) : ℂ → ℂ := fun z ↦ f z - a
  have hg_mero (a : ℂ) : Meromorphic (g a) := hf.fun_sub (Meromorphic.const a)
  let C_inv (a : ℂ) : ℝ :=
    max |log ‖g a 0‖| |log ‖meromorphicTrailingCoeffAt (g a) 0‖|
  let C_1 : ℝ := ∑ a ∈ s, (posLog ‖a‖ + log 2 + C_inv a)
  let C_d : ℝ := max |log ‖deriv f 0‖| |log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  let S (r : ℝ) : ℝ :=
    proximity (fun z ↦ deriv f z / f z) ⊤ r +
      ∑ a ∈ s, proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r +
      (C_1 + C_sep + C_d + log (s.card : ℝ))
  have hS : IsSmallError f S :=
    ((proximity_deriv_div_isSmallError_of_not_const hf hne).add
      (IsSmallError.sum s fun a _ ↦
        proximity_deriv_div_sub_const_isSmallError_of_not_const hf hne a)).add
      (IsSmallError.of_const_of_not_const hf hne (C_1 + C_sep + C_d + log (s.card : ℝ)))
  refine ⟨S, hS, fun r hr ↦ ?_⟩
  let F : ℂ → ℂ := ∑ a ∈ s, (g a)⁻¹
  let G : ℂ → ℂ := ∑ a ∈ s, fun z ↦ deriv f z / (f z - a)
  have hF_mero : Meromorphic F := Meromorphic.sum fun a _ ↦ (hg_mero a).inv
  have hG_mero : Meromorphic G := Meromorphic.sum fun a _ ↦ hf.deriv.div (hg_mero a)
  have hfmt_sum : (s.card : ℝ) * characteristic f ⊤ r ≤
      ∑ a ∈ s, proximity (g a)⁻¹ ⊤ r + ∑ a ∈ s, logCounting (g a)⁻¹ ⊤ r + C_1 := by
    have hterm : ∀ a ∈ s, characteristic f ⊤ r ≤
        (proximity (g a)⁻¹ ⊤ r + logCounting (g a)⁻¹ ⊤ r) +
          (posLog ‖a‖ + log 2 + C_inv a) := fun a _ ↦ by
      have hsh : characteristic f ⊤ r ≤ characteristic (g a) ⊤ r + (posLog ‖a‖ + log 2) := by
        linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le
          (a₀ := a) (r := r) hf)).2]
      have hinv : characteristic (g a) ⊤ r ≤ characteristic (g a)⁻¹ ⊤ r + C_inv a := by
        linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le (hg_mero a) (R := r))).2]
      change _ ≤ _ at hinv
      have hdef : characteristic (g a)⁻¹ ⊤ r =
          proximity (g a)⁻¹ ⊤ r + logCounting (g a)⁻¹ ⊤ r := rfl
      linarith
    have hsum := Finset.sum_le_sum hterm
    dsimp only [C_1]
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at hsum ⊢
    linarith
  have hsep_prox : ∑ a ∈ s, proximity (g a)⁻¹ ⊤ r ≤ proximity F ⊤ r + C_sep := by
    have hint_a : ∀ a ∈ s, CircleIntegrable (fun z ↦ posLog ‖(g a)⁻¹ z‖) 0 r :=
      fun a _ ↦ (hg_mero a).inv.meromorphicOn.circleIntegrable_posLog_norm
    have hint_lhs : CircleIntegrable (fun z ↦ ∑ a ∈ s, posLog ‖(g a)⁻¹ z‖) 0 r := by
      have hfun : (fun z ↦ ∑ a ∈ s, posLog ‖(g a)⁻¹ z‖) =
          ∑ a ∈ s, fun z ↦ posLog ‖(g a)⁻¹ z‖ := by ext z; simp
      rw [hfun]
      exact CircleIntegrable.sum s hint_a
    have hint_rhs : CircleIntegrable (fun z ↦ posLog ‖F z‖ + C_sep) 0 r :=
      hF_mero.meromorphicOn.circleIntegrable_posLog_norm.add (circleIntegrable_const C_sep 0 r)
    have hpt : ∀ z ∈ sphere (0 : ℂ) |r|,
        (∑ a ∈ s, posLog ‖(g a)⁻¹ z‖) ≤ posLog ‖F z‖ + C_sep := fun z _ ↦ by
      simpa [F, g, Finset.sum_apply, norm_inv] using hsep (f z)
    have havg := circleAverage_mono hint_lhs hint_rhs hpt
    have hlhs_eq : circleAverage (fun z ↦ ∑ a ∈ s, posLog ‖(g a)⁻¹ z‖) 0 r =
        ∑ a ∈ s, proximity (g a)⁻¹ ⊤ r := by
      simp only [proximity_top]
      exact circleAverage_fun_sum hint_a
    have hrhs_eq : circleAverage (fun z ↦ posLog ‖F z‖ + C_sep) 0 r =
        proximity F ⊤ r + C_sep := by
      rw [circleAverage_fun_add hF_mero.meromorphicOn.circleIntegrable_posLog_norm
        (circleIntegrable_const C_sep 0 r), circleAverage_const, proximity_top]
    linarith
  have hF_fac : F =ᶠ[codiscrete ℂ] (deriv f)⁻¹ * G :=
    (deriv_ne_zero_codiscrete_of_not_const hf hne).mono fun z hz ↦ by
      simp only [F, G, g, Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [div_eq_mul_inv, inv_mul_cancel_left₀ hz]
  have hF_prox : proximity F ⊤ r ≤ proximity (deriv f)⁻¹ ⊤ r + proximity G ⊤ r := by
    rw [proximity_congr_codiscrete hF_fac (by linarith)]
    exact proximity_mul_top_le hf.deriv.inv hG_mero r
  have hG_prox : proximity G ⊤ r ≤
      ∑ a ∈ s, proximity (fun z ↦ deriv f z / (f z - a)) ⊤ r + log (s.card : ℝ) := by
    simpa [G, Finset.sum_apply] using
      proximity_sum_top_le s (fun a z ↦ deriv f z / (f z - a))
        (fun a _ ↦ hf.deriv.div (hg_mero a)) r
  have hf_ntop : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ :=
    meromorphicOrderAt_ne_top_of_not_codiscrete_zero' hf fun h0 ↦ hne ⟨0, h0⟩
  have hderiv_prox : proximity (deriv f) ⊤ r ≤
      proximity (fun z ↦ deriv f z / f z) ⊤ r + proximity f ⊤ r := by
    have hfac : deriv f =ᶠ[codiscrete ℂ] (fun z ↦ deriv f z / f z) * f :=
      (hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hf_ntop u).mono
        fun _ hz ↦ by simp [Pi.mul_apply, div_mul_cancel₀ _ hz]
    rw [proximity_congr_codiscrete hfac (by linarith)]
    exact proximity_mul_top_le (hf.deriv.div hf) hf r
  have hdf_inv : proximity (deriv f)⁻¹ ⊤ r + logCounting (deriv f)⁻¹ ⊤ r ≤
      characteristic f ⊤ r + truncatedLogCounting f ⊤ r +
        proximity (fun z ↦ deriv f z / f z) ⊤ r + C_d := by
    have hinv : characteristic (deriv f)⁻¹ ⊤ r ≤ characteristic (deriv f) ⊤ r + C_d := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf.deriv (R := r))).1]
    have hT_df : characteristic (deriv f) ⊤ r =
        proximity (deriv f) ⊤ r + logCounting (deriv f) ⊤ r := rfl
    have hT_f : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
    have hN_df := logCounting_deriv_top_eq hf r
    have hdef : characteristic (deriv f)⁻¹ ⊤ r =
        proximity (deriv f)⁻¹ ⊤ r + logCounting (deriv f)⁻¹ ⊤ r := rfl
    linarith
  have hdiv_eval :
      ∑ a ∈ s, logCounting (g a)⁻¹ ⊤ r - logCounting (deriv f)⁻¹ ⊤ r =
        ∑ a ∈ s, truncatedLogCounting f (a : WithTop ℂ) r -
          ramificationCounting f
            (insert ⊤ (s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)))) r := by
    have ha_eq : ∀ a : ℂ,
        logCounting (g a)⁻¹ ⊤ r = (divisor (fun w ↦ f w - a) univ)⁺.logCounting r :=
      fun a ↦ by
        rw [show (g a)⁻¹ = (f - fun _ ↦ a)⁻¹ from rfl, logCounting_inv,
          ← logCounting_coe_eq_logCounting_sub_const_zero, logCounting_coe]
    have hd_eq : logCounting (deriv f)⁻¹ ⊤ r = (divisor (deriv f) univ)⁺.logCounting r := by
      rw [logCounting_inv, logCounting_zero]
    have hta_eq : ∀ a : ℂ, truncatedLogCounting f (a : WithTop ℂ) r =
        (divisor (fun w ↦ f w - a) univ)⁺.truncate₁.logCounting r := fun a ↦ by
      rw [truncatedLogCounting_coe]
    simp_rw [ha_eq, hd_eq, hta_eq, ramificationCounting_def]
    have hcongr := congr_arg (fun D ↦ D.logCounting r) (sum_posPart_sub_posPart_deriv_eq hf hne s)
    simpa [map_sub, map_sum, Finset.sum_apply, Pi.sub_apply] using hcongr
  dsimp only [S]
  linarith

/-- **Nevanlinna's Second Main Theorem (general meromorphic form with ramification `N₀`)**:
for every non-codiscretely-constant meromorphic function `f : ℂ → ℂ` and every finite target set
`s : Finset (WithTop ℂ)`, there exists a small error term `S` (`ValueDistribution.IsSmallError f S`)
such that for all `1 ≤ r`,
`((s.card : ℝ) - 2) * T(r, f) ≤ (∑ a ∈ s, N̄(r, f, a)) - N₀(r, f, s) + S r`. -/
theorem second_main_theorem_meromorphic_ramified {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (s : Finset (WithTop ℂ)) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ r : ℝ, 1 ≤ r →
      ((s.card : ℝ) - 2) * characteristic f ⊤ r ≤
        (∑ a ∈ s, truncatedLogCounting f a r) - ramificationCounting f s r + S r := by
  let s₀ : Finset ℂ := s.preimage (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ))
    fun _ _ _ _ h ↦ WithTop.coe_eq_coe.mp h
  have hs₀_img : s₀.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)) = s.erase ⊤ := by
    ext a
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨a₀, ha₀, rfl⟩
      exact ⟨WithTop.coe_ne_top, Finset.mem_preimage.mp ha₀⟩
    · rintro ⟨hne_top, ha⟩
      obtain ⟨a₀, rfl⟩ := WithTop.ne_top_iff_exists.mp hne_top
      exact ⟨a₀, Finset.mem_preimage.mpr ha, rfl⟩
  have hs₀_card : s₀.card = (s.erase ⊤).card := by
    rw [← hs₀_img, Finset.card_image_of_injective _ fun _ _ h ↦ WithTop.coe_eq_coe.mp h]
  obtain ⟨S, hS, hbound⟩ := second_main_theorem_meromorphic_finset_ramified hf hne s₀
  refine ⟨S, hS, fun r hr ↦ ?_⟩
  have hb := hbound r hr
  have hsum_eq : ∑ a₀ ∈ s₀, truncatedLogCounting f (a₀ : WithTop ℂ) r =
      ∑ a ∈ s.erase ⊤, truncatedLogCounting f a r := by
    rw [← hs₀_img, Finset.sum_image]
    intro _ _ _ _ h
    exact WithTop.coe_eq_coe.mp h
  by_cases htop : (⊤ : WithTop ℂ) ∈ s
  · have hcard : s.card = s₀.card + 1 := by
      rw [hs₀_card, ← Finset.card_erase_add_one htop]
    have hsum : ∑ a ∈ s, truncatedLogCounting f a r =
        (∑ a₀ ∈ s₀, truncatedLogCounting f (a₀ : WithTop ℂ) r) +
          truncatedLogCounting f ⊤ r := by
      rw [hsum_eq, ← Finset.sum_erase_add _ _ htop]
    have hs_eq : insert ⊤ (s₀.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ))) = s := by
      rw [hs₀_img, Finset.insert_erase htop]
    rw [hs_eq] at hb
    rw [hcard, hsum]
    push_cast
    linarith
  · have herase : s.erase ⊤ = s := Finset.erase_eq_of_notMem htop
    have hcard : s.card = s₀.card := by rw [hs₀_card, herase]
    have hsum : ∑ a ∈ s, truncatedLogCounting f a r =
        ∑ a₀ ∈ s₀, truncatedLogCounting f (a₀ : WithTop ℂ) r := by
      rw [hsum_eq, herase]
    have hs_eq : insert ⊤ (s₀.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ))) = insert ⊤ s := by
      rw [hs₀_img, herase]
    have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr
    have htrunc_le : truncatedLogCounting f ⊤ r ≤ characteristic f ⊤ r :=
      (truncatedLogCounting_le hr).trans (le_add_of_nonneg_left (proximity_nonneg r))
    rw [hcard, hsum]
    rw [hs_eq, ramificationCounting_insert_top] at hb
    linarith

/-- **Nevanlinna's Second Main Theorem (general meromorphic form)**: for every
non-codiscretely-constant meromorphic function `f : ℂ → ℂ` and every finite target set
`s : Finset (WithTop ℂ)`, there exists a small error term `S` (`ValueDistribution.IsSmallError f S`)
such that for all `1 ≤ r`,
`((s.card : ℝ) - 2) * T(r, f) ≤ (∑ a ∈ s, N̄(r, f, a)) + S r`. -/
theorem second_main_theorem_meromorphic {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (s : Finset (WithTop ℂ)) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ r : ℝ, 1 ≤ r →
      ((s.card : ℝ) - 2) * characteristic f ⊤ r ≤
        (∑ a ∈ s, truncatedLogCounting f a r) + S r := by
  obtain ⟨S, hS, hbound⟩ := second_main_theorem_meromorphic_ramified hf hne s
  refine ⟨S, hS, fun r hr ↦ ?_⟩
  linarith [hbound r hr, ramificationCounting_nonneg f s hr]

end SecondMainTheoremMero

/-! ### Section 4: Picard's Little Theorem for Meromorphic Functions and Sharpness Benchmarks -/

section PicardMeromorphic

/-- For any non-codiscretely-constant meromorphic function `f : ℂ → ℂ`, `characteristic f ⊤` is
not a small error term `IsSmallError f`. -/
theorem not_isSmallError_characteristic_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ¬ IsSmallError f (characteristic f ⊤) := by
  rintro ⟨E, hE, hS⟩
  have hpos := (tendsto_characteristic_top_atTop hf hne).eventually_gt_atTop 0
  obtain ⟨r, hrE, hT_pos, hr_le⟩ :=
    (hE.frequently_notMem.and_eventually (hpos.and (hS (1 / 2) (by norm_num)))).exists
  have h1 := hr_le hrE
  rw [abs_of_pos hT_pos] at h1
  linarith

/-- A non-codiscretely-constant meromorphic function `f : ℂ → ℂ` can have vanishing truncated
counting function for at most `2` targets in `WithTop ℂ`. -/
theorem card_le_two_of_truncatedLogCounting_eq_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {s : Finset (WithTop ℂ)}
    (hzero : ∀ a ∈ s, ∀ r : ℝ, 1 ≤ r → truncatedLogCounting f a r = 0) :
    s.card ≤ 2 := by
  by_contra! hgt2
  have hcard3 : (3 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hgt2
  obtain ⟨S, hS, hsmt⟩ := second_main_theorem_meromorphic hf hne s
  have hchar_small : IsSmallError f (characteristic f ⊤) := by
    refine IsSmallError.of_abs_le ?_ hS
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hb := hsmt r hr
    rw [Finset.sum_eq_zero fun a ha ↦ hzero a ha r hr, zero_add] at hb
    have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr
    rw [abs_of_nonneg hT_nn]
    nlinarith [le_abs_self (S r)]
  exact not_isSmallError_characteristic_of_not_const hf hne hchar_small

/-- **Picard's Little Theorem for meromorphic functions**: a non-codiscretely-constant meromorphic
function `f : ℂ → ℂ` omits at most `2` finite complex values (in the sense that
`meromorphicOrderAt (fun w ↦ f w - a) z ≤ 0` for all `z`). -/
theorem card_le_two_of_nonpos_meromorphicOrderAt {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) {s : Finset ℂ}
    (hzero : ∀ a ∈ s, ∀ z : ℂ, meromorphicOrderAt (fun w ↦ f w - a) z ≤ 0) :
    s.card ≤ 2 := by
  let t : Finset (WithTop ℂ) := s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ))
  have hcard : t.card = s.card :=
    Finset.card_image_of_injective s fun _ _ h ↦ WithTop.coe_eq_coe.mp h
  rw [← hcard]
  refine card_le_two_of_truncatedLogCounting_eq_zero hf hne fun a ha r _ ↦ ?_
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
  have hdiv_zero : (divisor (fun w ↦ f w - a₀) univ)⁺.truncate₁ = 0 := by
    ext z
    have hz : divisor (fun w ↦ f w - a₀) univ z ≤ 0 := by
      rw [divisor_apply (hf.fun_sub (Meromorphic.const a₀)).meromorphicOn (mem_univ z)]
      exact WithTop.untop₀_le_untop₀ WithTop.zero_ne_top (hzero a₀ ha₀ z)
    simp [posPart_eq_zero.mpr hz]
  rw [truncatedLogCounting_coe, hdiv_zero, map_zero, Pi.zero_apply]

/-- A non-codiscretely-constant meromorphic function without poles (`0 ≤ meromorphicOrderAt f z`
everywhere) omits at most `1` finite complex value. -/
theorem card_le_one_of_nonpos_meromorphicOrderAt_of_no_poles {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hnopole : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z) {s : Finset ℂ}
    (hzero : ∀ a ∈ s, ∀ z : ℂ, meromorphicOrderAt (fun w ↦ f w - a) z ≤ 0) :
    s.card ≤ 1 := by
  let t : Finset (WithTop ℂ) := insert ⊤ (s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)))
  have htop_notMem : (⊤ : WithTop ℂ) ∉ s.image (fun a₀ : ℂ ↦ (a₀ : WithTop ℂ)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun _ _ ↦ WithTop.coe_ne_top
  have hcard : t.card = s.card + 1 := by
    rw [Finset.card_insert_of_notMem htop_notMem,
      Finset.card_image_of_injective s fun _ _ h ↦ WithTop.coe_eq_coe.mp h]
  have hle2 : t.card ≤ 2 := by
    refine card_le_two_of_truncatedLogCounting_eq_zero hf hne fun a ha r _ ↦ ?_
    rcases Finset.mem_insert.mp ha with rfl | himg
    · have hdiv_zero : (divisor f univ)⁻.truncate₁ = 0 := by
        ext z
        have hz : 0 ≤ divisor f univ z := by
          rw [divisor_apply hf.meromorphicOn (mem_univ z)]
          exact WithTop.untop₀_nonneg.mpr (hnopole z)
        simp [negPart_eq_zero.mpr hz]
      rw [truncatedLogCounting_top, hdiv_zero, map_zero, Pi.zero_apply]
    · obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp himg
      have hdiv_zero : (divisor (fun w ↦ f w - a₀) univ)⁺.truncate₁ = 0 := by
        ext z
        have hz : divisor (fun w ↦ f w - a₀) univ z ≤ 0 := by
          rw [divisor_apply (hf.fun_sub (Meromorphic.const a₀)).meromorphicOn (mem_univ z)]
          exact WithTop.untop₀_le_untop₀ WithTop.zero_ne_top (hzero a₀ ha₀ z)
        simp [posPart_eq_zero.mpr hz]
      rw [truncatedLogCounting_coe, hdiv_zero, map_zero, Pi.zero_apply]
  omega

/-- `Complex.tan` is not codiscretely constant on `ℂ`. -/
theorem not_eventuallyEq_codiscrete_const_tan :
    ¬ ∃ w : ℂ, Complex.tan =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  have hcont_at : ∀ z : ℂ, Complex.cos z ≠ 0 → ContinuousAt Complex.tan z := fun z hcz ↦ by
    rw [show Complex.tan = fun u ↦ Complex.sin u / Complex.cos u from
      funext Complex.tan_eq_sin_div_cos]
    exact Complex.continuous_sin.continuousAt.div Complex.continuous_cos.continuousAt hcz
  have hval : ∀ z : ℂ, Complex.cos z ≠ 0 → Complex.tan z = w := fun z hcz ↦ by
    have hnhds : Complex.tan =ᶠ[𝓝[≠] z] fun _ ↦ w :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hw z
    exact tendsto_nhds_unique ((hcont_at z hcz).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' hnhds.symm)
  have h0 : Complex.tan 0 = w := hval 0 (by simp)
  have h1 : Complex.tan (Real.pi / 4) = w := by
    refine hval (Real.pi / 4) ?_
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
      Real.cos_pi_div_four]
    norm_num
  have htan0 : Complex.tan 0 = 0 := by simp [Complex.tan_eq_sin_div_cos]
  have htan1 : Complex.tan (Real.pi / 4) = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_tan,
      Real.tan_pi_div_four]
    norm_num
  rw [htan0] at h0
  rw [htan1] at h1
  norm_num [← h0, h1] at *

/-- `Complex.tan` omits `Complex.I` everywhere on `ℂ`. -/
theorem tan_ne_I (z : ℂ) : Complex.tan z ≠ Complex.I := by
  intro h
  rw [Complex.tan_eq_sin_div_cos] at h
  by_cases hc : Complex.cos z = 0
  · rw [hc, div_zero] at h
    have him := congr_arg Complex.im h
    norm_num at him
  · have hs : Complex.sin z = Complex.I * Complex.cos z := (div_eq_iff hc).mp h
    have hid := Complex.sin_sq_add_cos_sq z
    rw [hs, mul_pow, Complex.I_sq] at hid
    ring_nf at hid
    norm_num at hid

/-- `Complex.tan` omits `-Complex.I` everywhere on `ℂ`. -/
theorem tan_ne_neg_I (z : ℂ) : Complex.tan z ≠ -Complex.I := by
  intro h
  rw [Complex.tan_eq_sin_div_cos] at h
  by_cases hc : Complex.cos z = 0
  · rw [hc, div_zero] at h
    have him := congr_arg Complex.im h
    norm_num at him
  · have hs : Complex.sin z = -Complex.I * Complex.cos z := (div_eq_iff hc).mp h
    have hid := Complex.sin_sq_add_cos_sq z
    rw [hs, mul_pow, neg_sq, Complex.I_sq] at hid
    ring_nf at hid
    norm_num at hid

private lemma meromorphicOrderAt_tan_sub_nonpos {a : ℂ} (h_om : ∀ w : ℂ, Complex.tan w ≠ a)
    (z : ℂ) : meromorphicOrderAt (fun w ↦ Complex.tan w - a) z ≤ 0 := by
  by_contra! hpos
  have htend : Tendsto (fun w ↦ Complex.tan w - a) (𝓝[≠] z) (𝓝 0) :=
    tendsto_zero_of_meromorphicOrderAt_pos hpos
  have htend_tan : Tendsto Complex.tan (𝓝[≠] z) (𝓝 a) := by
    simpa using htend.add (tendsto_const_nhds (x := a))
  by_cases hc : Complex.cos z = 0
  · have hsin_sq : Complex.sin z ^ 2 = 1 := by
      have hid := Complex.sin_sq_add_cos_sq z; rw [hc] at hid; simpa using hid
    have hcos_nz : ∀ᶠ w in 𝓝[≠] z, Complex.cos w ≠ 0 := by
      have hcos_an := Complex.differentiable_cos.analyticAt z
      rw [← meromorphicOrderAt_ne_top_iff_eventually_ne_zero hcos_an.meromorphicAt]
      exact meromorphicOrderAt_ne_top_of_not_codiscrete_zero'
        (fun u ↦ (Complex.differentiable_cos.analyticAt u).meromorphicAt)
        (fun h0 ↦ by
          have hnhds : Complex.cos =ᶠ[𝓝[≠] 0] 0 := mem_codiscrete_iff_forall_mem_nhdsNE.mp h0 0
          have hcos0 : Complex.cos 0 = 0 := tendsto_nhds_unique
            (Complex.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (tendsto_const_nhds.congr' hnhds.symm)
          simp at hcos0) z
    have hsin_eq : (fun w ↦ Complex.tan w * Complex.cos w) =ᶠ[𝓝[≠] z] Complex.sin :=
      hcos_nz.mono fun w hw ↦ by dsimp only; rw [Complex.tan_eq_sin_div_cos, div_mul_cancel₀ _ hw]
    have hcos_lim : Tendsto Complex.cos (𝓝[≠] z) (𝓝 0) := by
      rw [← hc]; exact Complex.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsin_lim : Tendsto Complex.sin (𝓝[≠] z) (𝓝 (a * 0)) :=
      (htend_tan.mul hcos_lim).congr' hsin_eq
    have hsin_lim' : Tendsto Complex.sin (𝓝[≠] z) (𝓝 (Complex.sin z)) :=
      Complex.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hsin0 : Complex.sin z = 0 := by
      simpa using tendsto_nhds_unique hsin_lim' hsin_lim
    rw [hsin0] at hsin_sq
    norm_num at hsin_sq
  · have hcont : ContinuousAt Complex.tan z := by
      rw [show Complex.tan = fun u ↦ Complex.sin u / Complex.cos u from
        funext Complex.tan_eq_sin_div_cos]
      exact Complex.continuous_sin.continuousAt.div Complex.continuous_cos.continuousAt hc
    have heq : Complex.tan z = a :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) htend_tan
    exact h_om z heq

/-- Sharpness witness for `card_le_two_of_nonpos_meromorphicOrderAt`: `{Complex.I, -Complex.I}`
achieves cardinality `2` for the meromorphic function `Complex.tan`. -/
theorem tan_omits_two_values :
    ({Complex.I, -Complex.I} : Finset ℂ).card = 2 ∧
      ∀ a ∈ ({Complex.I, -Complex.I} : Finset ℂ), ∀ z : ℂ,
        meromorphicOrderAt (fun w ↦ Complex.tan w - a) z ≤ 0 := by
  refine ⟨Finset.card_pair (by intro h; have := congr_arg Complex.im h; norm_num at this),
    fun a ha z ↦ ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · exact meromorphicOrderAt_tan_sub_nonpos tan_ne_I z
  · rw [Finset.mem_singleton.mp ha']
    exact meromorphicOrderAt_tan_sub_nonpos tan_ne_neg_I z

end PicardMeromorphic

end ValueDistribution
