module

public import PaperLib.Analysis.Nevanlinna.Counting
public import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Truncated

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.LogDeriv
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Nevanlinna's Second Main Theorem and Milloux's Inequality

This module establishes Nevanlinna's Second Main Theorem with explicit ramification and truncated
counting functions, together with the three-small-function variant and Milloux's inequality:

1. **Transcendence non-degeneracy for higher derivatives**: finite meromorphic order everywhere and
   non-constancy / non-vanishing of `iteratedDeriv m f` for any transcendental meromorphic `f`.
2. **Exact pole-divisor and ramification identities**: exact formulas for
   `(divisor (deriv f) univ)⁻`, `(divisor (iteratedDeriv k f) univ)⁻`, `logCounting (deriv f) ⊤ r`,
   invariance of `truncatedLogCounting (iteratedDeriv k f) ⊤ r`, the pointwise zero-ramification
   divisor bound `sum_divisor_sub_truncate_le_divisor_deriv`, and the counting inequality
   `∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r) ≤ logCounting (deriv f) 0 r`.
3. **Nevanlinna's Second Main Theorem**: finite-measure exceptional-set (`volume E < ⊤`) and
   `IsSmallError f` forms in proximity-sum, ramification-counting, and truncated formulations, the
   `{0, 1, ⊤}` specialization, and the three-small-function theorem for `{0, ∞, α}` without
   subnormality.
4. **Milloux's inequality**: finite-measure exceptional-set and `IsSmallError f` bounds relating
   `characteristic f ⊤ r` to `truncatedLogCounting f ⊤ r`, `logCounting f 0 r`,
   `logCounting (fun z ↦ iteratedDeriv k f z - 1) 0 r`, and
   `- logCounting (iteratedDeriv (k + 1) f) 0 r`.

## Main declarations

* `ValueDistribution.IsTranscendental.meromorphicOrderAt_ne_top`,
  `ValueDistribution.IsTranscendental.not_iteratedDeriv_eventuallyEq_const`,
  `ValueDistribution.IsTranscendental.not_iteratedDeriv_eventuallyEq_zero`,
  `ValueDistribution.IsTranscendental.meromorphicOrderAt_iteratedDeriv_ne_top`
* `ValueDistribution.divisor_deriv_negPart_eq`,
  `ValueDistribution.divisor_iteratedDeriv_negPart_eq`,
  `ValueDistribution.logCounting_deriv_top_eq`,
  `ValueDistribution.truncatedLogCounting_iteratedDeriv_top_eq`,
  `ValueDistribution.sum_divisor_sub_truncate_le_divisor_deriv`,
  `ValueDistribution.sum_sub_truncatedLogCounting_le_logCounting_deriv_zero`
* `ValueDistribution.secondMainTheorem_proximity_volume_lt_top`,
  `ValueDistribution.secondMainTheorem_proximity_truncated_volume_lt_top`,
  `ValueDistribution.secondMainTheorem_ramification_volume_lt_top`,
  `ValueDistribution.secondMainTheorem_volume_lt_top`,
  `ValueDistribution.secondMainTheorem_proximity_isSmallError`,
  `ValueDistribution.secondMainTheorem_proximity_truncated_isSmallError`,
  `ValueDistribution.secondMainTheorem_ramification_isSmallError`,
  `ValueDistribution.secondMainTheorem_isSmallError`,
  `ValueDistribution.secondMainTheorem_zero_one_top_isSmallError`,
  `ValueDistribution.secondMainTheorem_zero_top_smallFun_isSmallError`
* `ValueDistribution.milloux_inequality_volume_lt_top`,
  `ValueDistribution.milloux_inequality_isSmallError`

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *A note on Hayman's conjecture*, arXiv:2003.08846 (2020)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal Finset
open PaperLib.ValueDistribution

namespace ValueDistribution

/-! ### Section 1: Transcendence and Higher-Derivative Non-Degeneracy -/

section TranscendenceHelpers

private lemma meromorphicOrderAt_iteratedDeriv_of_lt_zero {f : ℂ → ℂ}
    {z : ℂ} (hneg : meromorphicOrderAt f z < 0) (k : ℕ) :
    ∃ n : ℤ, n < 0 ∧ meromorphicOrderAt f z = n ∧
      meromorphicOrderAt (iteratedDeriv k f) z = ((n - (k : ℤ) : ℤ) : WithTop ℤ) := by
  have hne := hneg.ne_top
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
  have hn_neg : n < 0 := by simpa [← hn] using hneg
  refine ⟨n, hn_neg, hn.symm, ?_⟩
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hn.symm
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hne0 : ((n - (k : ℤ) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    simpa [sub_sub, Nat.cast_add, Nat.cast_one, add_assoc] using
      meromorphicOrderAt_deriv_eq_sub_one hne0 ih

private lemma meromorphicOrderAt_iteratedDeriv_nonneg {f : ℂ → ℂ} (hf : Meromorphic f)
    {z : ℂ} (hnn : 0 ≤ meromorphicOrderAt f z) (k : ℕ) :
    0 ≤ meromorphicOrderAt (iteratedDeriv k f) z := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hnn
  | succ k ih =>
    rw [iteratedDeriv_succ]
    obtain ⟨G, hG_an, hG_eq⟩ :=
      ((meromorphic_iteratedDeriv hf k z).meromorphicOrderAt_nonneg_iff).mp ih
    rw [meromorphicOrderAt_congr hG_eq.nhdsNE_deriv]
    exact hG_an.deriv.meromorphicOrderAt_nonneg

private lemma iteratedDeriv_congr_codiscrete {f g : ℂ → ℂ} (hfg : f =ᶠ[codiscrete ℂ] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[codiscrete ℂ] iteratedDeriv k g := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hfg
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    rw [EventuallyEq, Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
    intro z
    have h_nhds : iteratedDeriv k f =ᶠ[𝓝[≠] z] iteratedDeriv k g :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp ih z
    exact h_nhds.nhdsNE_deriv

private lemma differentiable_toMeromorphicNFOn_of_iteratedDeriv_eventuallyEq_const {f : ℂ → ℂ}
    (hf : Meromorphic f) {m : ℕ} {c : ℂ}
    (hc : iteratedDeriv m f =ᶠ[codiscrete ℂ] fun _ ↦ c) :
    let f₀ := toMeromorphicNFOn f univ
    f =ᶠ[codiscrete ℂ] f₀ ∧ Differentiable ℂ f₀ ∧ ∀ z : ℂ, iteratedDeriv m f₀ z = c := by
  have hnonneg : ∀ z : ℂ, 0 ≤ meromorphicOrderAt f z := fun z ↦ by
    by_contra! hneg
    obtain ⟨n, hn_neg, _, hord⟩ := meromorphicOrderAt_iteratedDeriv_of_lt_zero hneg m
    have hcod : iteratedDeriv m f =ᶠ[𝓝[≠] z] fun _ ↦ c :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hc z
    have hord_c : meromorphicOrderAt (iteratedDeriv m f) z = meromorphicOrderAt (fun _ ↦ c) z :=
      meromorphicOrderAt_congr hcod
    have hnn_c : 0 ≤ meromorphicOrderAt (fun _ : ℂ ↦ c) z :=
      (analyticAt_const : AnalyticAt ℂ (fun _ ↦ c) z).meromorphicOrderAt_nonneg
    rw [← hord_c, hord] at hnn_c
    have hbad : (0 : ℤ) ≤ n - m := by exact_mod_cast hnn_c
    omega
  set f₀ := toMeromorphicNFOn f univ
  have hf_eq : f =ᶠ[codiscrete ℂ] f₀ := toMeromorphicNFOn_eqOn_codiscrete hf.meromorphicOn
  have hf₀_nf : MeromorphicNFOn f₀ univ := meromorphicNFOn_toMeromorphicNFOn f univ
  have hf₀_an : ∀ z : ℂ, AnalyticAt ℂ f₀ z := fun z ↦ by
    rw [← (hf₀_nf (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn (mem_univ z)]
    exact hnonneg z
  have hf₀_diff : Differentiable ℂ f₀ := fun z ↦ (hf₀_an z).differentiableAt
  have hderiv_diff : Differentiable ℂ (iteratedDeriv m f₀) := by
    have h_an : ∀ k (z : ℂ), AnalyticAt ℂ (iteratedDeriv k f₀) z := fun k ↦ by
      induction k with
      | zero => simpa [iteratedDeriv_zero] using hf₀_an
      | succ k ih =>
        intro z; rw [iteratedDeriv_succ]; exact (ih z).deriv
    exact fun z ↦ (h_an m z).differentiableAt
  have hcod_eq : iteratedDeriv m f₀ =ᶠ[codiscrete ℂ] fun _ ↦ c :=
    (iteratedDeriv_congr_codiscrete hf_eq.symm m).trans hc
  have h_all : ∀ z : ℂ, iteratedDeriv m f₀ z = c := fun z ↦ by
    have h_nhds : iteratedDeriv m f₀ =ᶠ[𝓝[≠] z] fun _ ↦ c :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod_eq z
    have hlim1 : Tendsto (iteratedDeriv m f₀) (𝓝[≠] z) (𝓝 (iteratedDeriv m f₀ z)) :=
      (hderiv_diff z).continuousAt.continuousWithinAt.tendsto
    have hlim2 : Tendsto (iteratedDeriv m f₀) (𝓝[≠] z) (𝓝 c) :=
      tendsto_const_nhds.congr' h_nhds.symm
    exact tendsto_nhds_unique hlim1 hlim2
  exact ⟨hf_eq, hf₀_diff, h_all⟩

private lemma exists_norm_le_of_differentiable_iteratedDeriv_const {m : ℕ} {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {c : ℂ} (hc : ∀ z : ℂ, iteratedDeriv m g z = c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖g z‖ ≤ C * (1 + ‖z‖) ^ m := by
  induction m generalizing g with
  | zero =>
    refine ⟨‖c‖, norm_nonneg c, fun z ↦ ?_⟩
    simpa [iteratedDeriv_zero] using (hc z ▸ le_rfl : ‖g z‖ ≤ ‖c‖)
  | succ m ih =>
    have hdg_diff : Differentiable ℂ (deriv g) :=
      fun z ↦ ((hg.differentiableOn.analyticOnNhd isOpen_univ z trivial).deriv).differentiableAt
    have hdg_const : ∀ z : ℂ, iteratedDeriv m (deriv g) z = c := fun z ↦ by
      rw [← iteratedDeriv_succ']; exact hc z
    obtain ⟨C, hC0, hC⟩ := ih hdg_diff hdg_const
    refine ⟨‖g 0‖ + C, add_nonneg (norm_nonneg _) hC0, fun z ↦ ?_⟩
    have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hball_bd : ∀ w ∈ closedBall (0 : ℂ) ‖z‖, ‖deriv g w‖ ≤ C * (1 + ‖z‖) ^ m :=
      fun w hw ↦ by
      have hwz : ‖w‖ ≤ ‖z‖ := by simpa using hw
      exact (hC w).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) m) hC0)
    have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) ‖z‖ :=
      mem_closedBall_zero_iff.mpr (by simp [norm_nonneg z])
    have hmvt := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ hg w) hball_bd h0_mem (mem_closedBall_zero_iff.mpr le_rfl)
    rw [sub_zero] at hmvt
    have hstep : ‖g z - g 0‖ ≤ C * (1 + ‖z‖) ^ (m + 1) := by
      calc ‖g z - g 0‖ ≤ C * (1 + ‖z‖) ^ m * ‖z‖ := hmvt
        _ ≤ C * (1 + ‖z‖) ^ m * (1 + ‖z‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = C * (1 + ‖z‖) ^ (m + 1) := by rw [pow_succ]; ring
    have htri := norm_add_le (g 0) (g z - g 0)
    rw [add_sub_cancel] at htri
    calc ‖g z‖ ≤ ‖g 0‖ + ‖g z - g 0‖ := htri
      _ ≤ ‖g 0‖ * (1 + ‖z‖) ^ (m + 1) + C * (1 + ‖z‖) ^ (m + 1) :=
        add_le_add (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ h1z)) hstep
      _ = (‖g 0‖ + C) * (1 + ‖z‖) ^ (m + 1) := by ring

private lemma not_deriv_eventuallyEq_zero_of_not_const {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) : ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := by
  intro hd0
  have h1 : iteratedDeriv 1 f =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) := by
    simpa [iteratedDeriv_one, Pi.zero_def] using hd0
  obtain ⟨hf_eq, hf₀_diff, h_all⟩ :=
    differentiable_toMeromorphicNFOn_of_iteratedDeriv_eventuallyEq_const hf h1
  have hconst := is_const_of_deriv_eq_zero hf₀_diff
    fun z ↦ by simpa [iteratedDeriv_one] using h_all z
  exact hne ⟨toMeromorphicNFOn f univ 0, hf_eq.mono fun z hz ↦ hz.trans (hconst z 0)⟩

/-- A transcendental meromorphic function has finite meromorphic order at every point of `ℂ`. -/
theorem IsTranscendental.meromorphicOrderAt_ne_top {f : ℂ → ℂ} (hf : IsTranscendental f)
    (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := fun htop ↦
  hf.not_eventuallyEq_codiscrete_const
    ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      hf.meromorphic).mp ⟨z, htop⟩⟩

/-- No iterated derivative of a transcendental meromorphic function is codiscretely constant. -/
theorem IsTranscendental.not_iteratedDeriv_eventuallyEq_const {f : ℂ → ℂ} (hf : IsTranscendental f)
    (m : ℕ) : ¬ ∃ c : ℂ, iteratedDeriv m f =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  obtain ⟨hf_eq, hf₀_diff, h_all⟩ :=
    differentiable_toMeromorphicNFOn_of_iteratedDeriv_eventuallyEq_const hf.meromorphic hc
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_differentiable_iteratedDeriv_const hf₀_diff h_all
  set f₀ := toMeromorphicNFOn f univ
  set A : ℝ := log⁺ C + (m : ℝ) * log 2
  have hA0 : 0 ≤ A :=
    add_nonneg posLog_nonneg (mul_nonneg (Nat.cast_nonneg m) (log_nonneg one_le_two))
  have hT_le : ∀ r : ℝ, 1 ≤ r → characteristic f ⊤ r ≤ A + (m : ℝ) * log r := fun r hr ↦ by
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    rw [characteristic_congr_codiscrete hf_eq hr0.ne',
      characteristic_top_eq_proximity_of_differentiable hf₀_diff r, proximity_top]
    have h_int : CircleIntegrable (fun w ↦ log⁺ ‖f₀ w‖) 0 r :=
      ((hf₀_diff.differentiableOn.analyticOnNhd isOpen_univ).mono
        (subset_univ _)).meromorphicOn.circleIntegrable_posLog_norm
    refine circleAverage_mono_on_of_le_circle h_int fun w hw ↦ ?_
    have hwn : ‖w‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr0] using hw
    have hpow : (1 + ‖w‖) ^ m ≤ (2 * r) ^ m := by
      rw [hwn]; exact pow_le_pow_left₀ (by linarith) (by linarith) m
    have hbd : ‖f₀ w‖ ≤ C * (2 * r) ^ m := (hC w).trans (mul_le_mul_of_nonneg_left hpow hC0)
    have hpl := (posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) hbd).trans posLog_mul
    have h2r_eq : log⁺ (2 * r) = log 2 + log r := by
      rw [posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; linarith),
        log_mul two_ne_zero hr0.ne']
    rw [posLog_pow, h2r_eq] at hpl
    calc log⁺ ‖f₀ w‖ ≤ log⁺ C + (m : ℝ) * (log 2 + log r) := hpl
      _ = A + (m : ℝ) * log r := by dsimp [A]; ring
  set K : ℝ := A + (m : ℝ) + 1
  have hK : 0 < K := by positivity
  have h_ev : ∀ᶠ r : ℝ in atTop, K⁻¹ ≤ log r / characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), hf.2.1] with r hr hT_pos
    have hr1 : 1 ≤ r := (one_le_exp zero_le_one).trans hr
    have hlog1 : 1 ≤ log r := by simpa [log_exp] using log_le_log (Real.exp_pos 1) hr
    have hlog_pos : 0 < log r := zero_lt_one.trans_le hlog1
    have hT_bd : characteristic f ⊤ r ≤ K * log r := by
      have h1 := hT_le r hr1
      dsimp only [K]; nlinarith
    rw [le_div_iff₀ hT_pos, inv_mul_le_iff₀ hK]
    linarith
  obtain ⟨r, hge, hlt⟩ :=
    (h_ev.and (hf.2.2.eventually (Iio_mem_nhds (inv_pos.mpr hK)))).exists
  linarith

/-- No iterated derivative of a transcendental meromorphic function vanishes codiscretely. -/
theorem IsTranscendental.not_iteratedDeriv_eventuallyEq_zero {f : ℂ → ℂ} (hf : IsTranscendental f)
    (m : ℕ) : ¬ (iteratedDeriv m f =ᶠ[codiscrete ℂ] 0) := fun h0 ↦
  hf.not_iteratedDeriv_eventuallyEq_const m ⟨0, h0⟩

/-- Every iterated derivative of a transcendental meromorphic function has finite meromorphic order
at every point of `ℂ`. -/
theorem IsTranscendental.meromorphicOrderAt_iteratedDeriv_ne_top {f : ℂ → ℂ}
    (hf : IsTranscendental f) (m : ℕ) (z : ℂ) :
    meromorphicOrderAt (iteratedDeriv m f) z ≠ ⊤ := fun htop ↦
  hf.not_iteratedDeriv_eventuallyEq_zero m (by
    exact (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      (meromorphic_iteratedDeriv hf.meromorphic m)).mp ⟨z, htop⟩)

end TranscendenceHelpers

/-! ### Section 2: Exact Divisor and Ramification Identities -/

section DivisorIdentities

/-- Exact pole-divisor formula for the derivative of a meromorphic function:
`(divisor (deriv f) univ)⁻ = (divisor f univ)⁻ + (divisor f univ)⁻.truncate₁`. -/
theorem divisor_deriv_negPart_eq {f : ℂ → ℂ} (hf : Meromorphic f) :
    (divisor (deriv f) univ)⁻ = (divisor f univ)⁻ + (divisor f univ)⁻.truncate₁ := by
  ext z
  simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.negPart_apply,
    Function.locallyFinsuppWithin.truncate_apply, Pi.add_apply]
  rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnn
  · lift meromorphicOrderAt f z to ℤ using hneg.ne_top with n hn
    have hn_neg : n < 0 := by simpa [← hn] using hneg
    have hdord := meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr hn_neg.ne)
      hn.symm
    rw [divisor_apply hf.meromorphicOn (mem_univ z),
      divisor_apply hf.deriv.meromorphicOn (mem_univ z), ← hn, hdord]
    simp only [WithTop.untop₀_coe, negPart_def]
    omega
  · have hdnn : 0 ≤ meromorphicOrderAt (deriv f) z := by
      simpa [iteratedDeriv_one] using meromorphicOrderAt_iteratedDeriv_nonneg hf hnn 1
    have h1 : 0 ≤ divisor f univ z := by
      rw [divisor_apply hf.meromorphicOn (mem_univ z)]; exact WithTop.untop₀_nonneg.mpr hnn
    have h2 : 0 ≤ divisor (deriv f) univ z := by
      rw [divisor_apply hf.deriv.meromorphicOn (mem_univ z)]; exact WithTop.untop₀_nonneg.mpr hdnn
    simp only [negPart_def]; omega

private lemma truncate_add_nsmul_eq_truncate {d : ℤ} (hd : 0 ≤ d) (k : ℕ) :
    min (d + (k : ℤ) * min d 1) 1 = min d 1 := by
  rcases hd.eq_or_lt with rfl | hdpos
  · simp
  · have hd1 : 1 ≤ d := hdpos
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    rw [min_eq_right hd1, mul_one, min_eq_right (by linarith)]

/-- Exact pole-divisor formula for the `k`-th iterated derivative of a meromorphic function:
`(divisor (iteratedDeriv k f) univ)⁻ = (divisor f univ)⁻ + k • (divisor f univ)⁻.truncate₁`. -/
theorem divisor_iteratedDeriv_negPart_eq {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    (divisor (iteratedDeriv k f) univ)⁻ =
      (divisor f univ)⁻ + k • (divisor f univ)⁻.truncate₁ := by
  induction k with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have htr : (divisor (iteratedDeriv k f) univ)⁻.truncate₁ = (divisor f univ)⁻.truncate₁ := by
      ext z
      have ih_z := congrArg (fun d : Function.locallyFinsupp ℂ ℤ ↦ d z) ih
      simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_nsmul,
        Pi.add_apply, nsmul_eq_mul, Function.locallyFinsuppWithin.truncate_apply] at ih_z ⊢
      rw [ih_z]
      exact truncate_add_nsmul_eq_truncate (negPart_nonneg (divisor f univ) z) k
    rw [iteratedDeriv_succ, divisor_deriv_negPart_eq (meromorphic_iteratedDeriv hf k), htr, ih,
      add_assoc, ← succ_nsmul]

/-- Exact pole-counting identity for the derivative of a meromorphic function:
`logCounting (deriv f) ⊤ r = logCounting f ⊤ r + truncatedLogCounting f ⊤ r`. -/
theorem logCounting_deriv_top_eq {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    logCounting (deriv f) ⊤ r = logCounting f ⊤ r + truncatedLogCounting f ⊤ r := by
  simp only [logCounting_top, truncatedLogCounting_top, divisor_deriv_negPart_eq hf, map_add,
    Pi.add_apply]

/-- Truncated pole counting at `⊤` is invariant under arbitrary iterated differentiation:
`truncatedLogCounting (iteratedDeriv k f) ⊤ r = truncatedLogCounting f ⊤ r`. -/
theorem truncatedLogCounting_iteratedDeriv_top_eq {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ)
    (r : ℝ) : truncatedLogCounting (iteratedDeriv k f) ⊤ r = truncatedLogCounting f ⊤ r := by
  have htr : (divisor (iteratedDeriv k f) univ)⁻.truncate₁ = (divisor f univ)⁻.truncate₁ := by
    ext z
    have heq := congrArg (fun d : Function.locallyFinsupp ℂ ℤ ↦ d z)
      (divisor_iteratedDeriv_negPart_eq hf k)
    simp only [Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_nsmul,
      Pi.add_apply, nsmul_eq_mul, Function.locallyFinsuppWithin.truncate_apply] at heq ⊢
    rw [heq]
    exact truncate_add_nsmul_eq_truncate (negPart_nonneg (divisor f univ) z) k
  simp only [truncatedLogCounting_top, htr]

/-- Pointwise zero-ramification divisor inequality: for any meromorphic `f : ℂ → ℂ` and
`S : Finset ℂ`, the sum of excess zero multiplicities `(divisor (f - a) univ)⁺ - truncate₁` over
`a ∈ S` is bounded pointwise by `(divisor (deriv f) univ)⁺`. -/
theorem sum_divisor_sub_truncate_le_divisor_deriv {f : ℂ → ℂ} (hf : Meromorphic f)
    (S : Finset ℂ) :
    ∑ a ∈ S,
        ((divisor (fun w ↦ f w - a) univ)⁺ - (divisor (fun w ↦ f w - a) univ)⁺.truncate₁) ≤
      (divisor (deriv f) univ)⁺ := by
  classical
  let D : ℂ → Function.locallyFinsupp ℂ ℤ := fun a ↦ (divisor (fun w ↦ f w - a) univ)⁺
  intro z
  simp only [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply,
    Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.truncate_apply,
    Pi.sub_apply]
  by_cases hex : ∃ a ∈ S, D a z ≠ 0
  · obtain ⟨a₀, ha₀, ha₀_ne⟩ := hex
    have ha₀_pos : 0 < D a₀ z :=
      lt_of_le_of_ne (posPart_nonneg (divisor (fun w ↦ f w - a₀) univ) z) ha₀_ne.symm
    set g := fun w ↦ f w - a₀
    have hg : Meromorphic g := hf.fun_sub (Meromorphic.const a₀)
    have hdiv_pos : 0 < divisor g univ z := by
      change 0 < (divisor g univ)⁺ z at ha₀_pos
      rw [Function.locallyFinsuppWithin.posPart_apply, posPart_def] at ha₀_pos
      omega
    have hord_ne_top : meromorphicOrderAt g z ≠ ⊤ := fun htop ↦ by
      rw [divisor_apply hg.meromorphicOn (mem_univ z), htop, WithTop.untop₀_top] at hdiv_pos
      exact lt_irrefl _ hdiv_pos
    have hord_pos : 0 < meromorphicOrderAt g z := by
      rw [divisor_apply hg.meromorphicOn (mem_univ z)] at hdiv_pos
      lift meromorphicOrderAt g z to ℤ using hord_ne_top with m hm
      exact_mod_cast (by simpa [← hm] using hdiv_pos : (0 : ℤ) < m)
    lift meromorphicOrderAt g z to ℤ using hord_ne_top with m hm
    have hm1 : 1 ≤ m := by
      have hm0 : (0 : WithTop ℤ) < (m : WithTop ℤ) := by simpa [← hm] using hord_pos
      have : 0 < m := by exact_mod_cast hm0
      omega
    have hother : ∀ a ∈ S, a ≠ a₀ → D a z - min (D a z) 1 = 0 := fun a _ hne ↦ by
      have hsum : (fun w ↦ f w - a) = g + fun _ ↦ a₀ - a := by ext w; simp [g]
      have hord_c : meromorphicOrderAt (fun _ : ℂ ↦ a₀ - a) z = 0 := by
        rw [meromorphicOrderAt_const, ite_eq_right (sub_ne_zero.mpr hne.symm)]
      have hord_a : meromorphicOrderAt (fun w ↦ f w - a) z = 0 := by
        rw [hsum, meromorphicOrderAt_add_eq_right_of_lt (hg z)
          (by rw [hord_c, ← hm]; exact_mod_cast (by omega : 0 < m)), hord_c]
      have hdiv0 : divisor (fun w ↦ f w - a) univ z = 0 := by
        rw [divisor_apply (hf.fun_sub (Meromorphic.const a)).meromorphicOn (mem_univ z),
          hord_a, WithTop.untop₀_zero]
      simp [D, Function.locallyFinsuppWithin.posPart_apply, hdiv0]
    rw [Finset.sum_eq_single a₀ (fun a ha hne ↦ hother a ha hne) (fun hnot ↦ absurd ha₀ hnot)]
    have hDa₀ : D a₀ z = m := by
      change (divisor g univ)⁺ z = m
      rw [Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply hg.meromorphicOn (mem_univ z), ← hm, WithTop.untop₀_coe, posPart_def]
      omega
    have hdg_eq : deriv g =ᶠ[𝓝[≠] z] deriv f := by
      filter_upwards [(hf z).eventually_analyticAt] with w _
      exact deriv_sub_const a₀
    have hdg_ord : meromorphicOrderAt (deriv f) z = ((m - 1 : ℤ) : WithTop ℤ) := by
      rw [← meromorphicOrderAt_congr hdg_eq]
      exact meromorphicOrderAt_deriv_eq_sub_one (𝕜 := ℂ) (Int.cast_ne_zero.mpr (by omega)) hm.symm
    have hdf_pos : (divisor (deriv f) univ)⁺ z = m - 1 := by
      rw [Function.locallyFinsuppWithin.posPart_apply,
        divisor_apply hf.deriv.meromorphicOn (mem_univ z), hdg_ord,
        WithTop.untop₀_coe, posPart_def]
      omega
    rw [hDa₀, hdf_pos]; omega
  · push Not at hex
    rw [Finset.sum_eq_zero fun a ha ↦ by rw [hex a ha]; simp]
    exact posPart_nonneg (divisor (deriv f) univ) z

/-- Ramification counting inequality: for any meromorphic `f : ℂ → ℂ`, `S : Finset ℂ`, and
`1 ≤ r`, `∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r) ≤ logCounting (deriv f) 0 r`. -/
theorem sum_sub_truncatedLogCounting_le_logCounting_deriv_zero {f : ℂ → ℂ} (hf : Meromorphic f)
    (S : Finset ℂ) {r : ℝ} (hr : 1 ≤ r) :
    ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r) ≤ logCounting (deriv f) 0 r := by
  have hle := Function.locallyFinsuppWithin.logCounting_le
    (sum_divisor_sub_truncate_le_divisor_deriv hf S) hr
  rw [map_sum] at hle
  simp only [Finset.sum_apply, map_sub, Pi.sub_apply] at hle
  simpa only [logCounting_coe, truncatedLogCounting_coe, logCounting_zero] using hle

end DivisorIdentities

/-! ### Section 3: Nevanlinna's Second Main Theorem -/

section SecondMainTheorem

private lemma secondMainTheorem_proximity_core {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (S : Finset ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
      proximity f ⊤ r + ∑ a ∈ S, proximity f a r ≤
        2 * characteristic f ⊤ r -
          (2 * logCounting f ⊤ r - logCounting (deriv f) ⊤ r + logCounting (deriv f) 0 r) +
          proximity (logDeriv f) ⊤ r +
          ∑ a ∈ S, proximity (logDeriv (fun z ↦ f z - a)) ⊤ r + C := by
  classical
  have hderiv_nz : ¬ (deriv f =ᶠ[codiscrete ℂ] 0) := not_deriv_eventuallyEq_zero_of_not_const hf hne
  have hderiv_ntop : ∀ z, meromorphicOrderAt (deriv f) z ≠ ⊤ := fun z htop ↦
    hderiv_nz ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      hf.deriv).mp ⟨z, htop⟩)
  let F : ℂ → ℂ := fun z ↦ ∑ a ∈ S, (f z - a)⁻¹
  have hF : Meromorphic F := Meromorphic.fun_sum fun a _ ↦ (hf.fun_sub (Meromorphic.const a)).inv
  obtain ⟨C₁, hC₁⟩ := Real.exists_sum_posLog_inv_norm_sub_le (𝕜 := ℂ) S
  set C₁' := max C₁ 0
  have hC₁'_nn : 0 ≤ C₁' := le_max_right C₁ 0
  have hC₁' : ∀ w : ℂ, ∑ a ∈ S, log⁺ ‖w - a‖⁻¹ ≤ log⁺ ‖∑ a ∈ S, (w - a)⁻¹‖ + C₁' := fun w ↦
    (hC₁ w).trans (add_le_add_right (le_max_left C₁ 0) _)
  have hF_fac : F =ᶠ[codiscrete ℂ] (deriv f)⁻¹ * ∑ a ∈ S, logDeriv (fun w ↦ f w - a) := by
    filter_upwards [hf.meromorphicOn.analyticAt_mem_codiscreteWithin,
      hf.deriv.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hderiv_ntop z]
      with z _ hdz
    simp only [F, Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, logDeriv_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hda : deriv (fun w ↦ f w - a) z = deriv f z := deriv_sub_const a
    rw [hda, div_eq_mul_inv, inv_mul_cancel_left₀ hdz]
  set C_df := max |Real.log ‖deriv f 0‖| |Real.log ‖meromorphicTrailingCoeffAt (deriv f) 0‖|
  have hC_df_nn : 0 ≤ C_df := (abs_nonneg _).trans (le_max_left _ _)
  have hlog_card_nn : 0 ≤ Real.log (#S : ℝ) := by
    by_cases hS : S = ∅
    · simp [hS]
    · exact Real.log_nonneg (by exact_mod_cast (Finset.ne_empty_iff_nonempty.mp hS).card_pos)
  refine ⟨C₁' + C_df + Real.log (#S : ℝ),
    add_nonneg (add_nonneg hC₁'_nn hC_df_nn) hlog_card_nn, fun r hr1 ↦ ?_⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have h_sum_prox : ∑ a ∈ S, proximity f a r ≤ proximity F ⊤ r + C₁' := by
    have hint_a : ∀ a ∈ S, CircleIntegrable (fun z ↦ log⁺ ‖f z - a‖⁻¹) 0 r := fun a _ ↦ by
      have hm := ((hf.fun_sub (Meromorphic.const a)).fun_inv
        ).meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := r)
      simpa only [norm_inv] using hm
    have hint_F : CircleIntegrable (fun z ↦ log⁺ ‖F z‖) 0 r :=
      hF.meromorphicOn.circleIntegrable_posLog_norm
    have hmono := circleAverage_mono (CircleIntegrable.sum S hint_a)
      (hint_F.add (circleIntegrable_const C₁' 0 r)) fun z _ ↦ by
      simpa only [Finset.sum_apply, Pi.add_apply] using hC₁' (f z)
    rw [circleAverage_sum hint_a, circleAverage_add hint_F (circleIntegrable_const C₁' 0 r),
      circleAverage_const] at hmono
    simpa only [proximity_coe, proximity_top] using hmono
  have hF_prox : proximity F ⊤ r ≤
      proximity (deriv f) 0 r + ∑ a ∈ S, proximity (logDeriv (fun w ↦ f w - a)) ⊤ r +
        Real.log (#S : ℝ) := by
    rw [proximity_congr_codiscrete hF_fac hr0]
    have hlogD_m : ∀ a ∈ S, Meromorphic (logDeriv (fun w ↦ f w - a)) := fun a _ ↦
      (hf.fun_sub (Meromorphic.const a)).logDeriv
    have h1 := proximity_mul_top_le hf.deriv.inv (Meromorphic.sum hlogD_m) r
    have h2 := proximity_sum_top_le S (fun a ↦ logDeriv (fun w ↦ f w - a)) hlogD_m r
    rw [proximity_inv] at h1
    simp only [Pi.add_apply, Finset.sum_apply] at h1 h2
    linarith
  have hfmt_df : proximity (deriv f) 0 r ≤
      characteristic f ⊤ r + truncatedLogCounting f ⊤ r - logCounting (deriv f) 0 r +
        proximity (logDeriv f) ⊤ r + C_df := by
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hf.deriv (R := r))).1
    have hprox_df := proximity_deriv_top_le hf hr0
    have hN_df := logCounting_deriv_top_eq hf r
    simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv] at hfmt ⊢
    linarith
  have hN_df := logCounting_deriv_top_eq hf r
  have hT_f : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
  linarith

private lemma secondMainTheorem_ramification_core {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (S : Finset ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
      ((#S : ℝ) - 1) * characteristic f ⊤ r ≤
        truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r -
          (logCounting (deriv f) 0 r -
            ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r)) +
          proximity (logDeriv f) ⊤ r +
          ∑ a ∈ S, proximity (logDeriv (fun z ↦ f z - a)) ⊤ r + C := by
  obtain ⟨C₀, hC₀, hprox⟩ := secondMainTheorem_proximity_core hf hne S
  let C_shift (a : ℂ) : ℝ :=
    max |Real.log ‖f 0 - a‖| |Real.log ‖meromorphicTrailingCoeffAt (fun w ↦ f w - a) 0‖| +
      log⁺ ‖a‖ + Real.log 2
  have hC_shift_nn (a : ℂ) : 0 ≤ C_shift a := by
    dsimp [C_shift]
    exact add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left _ _)) posLog_nonneg)
      (Real.log_nonneg one_le_two)
  refine ⟨C₀ + ∑ a ∈ S, C_shift a,
    add_nonneg hC₀ (Finset.sum_nonneg fun a _ ↦ hC_shift_nn a), fun r hr1 ↦ ?_⟩
  have hfmt_a : ∀ a ∈ S,
      characteristic f ⊤ r ≤ proximity f a r + logCounting f a r + C_shift a := fun a _ ↦ by
    have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf (a₀ := a)
      (r := r))).2
    have hinv := (abs_le.mp (characteristic_sub_characteristic_inv_le
      (hf.fun_sub (Meromorphic.const a)) (R := r))).2
    have hchar_eq :
        characteristic (fun w ↦ f w - a)⁻¹ ⊤ r = proximity f a r + logCounting f a r := by
      simp only [characteristic, Pi.add_apply, proximity_inv, logCounting_inv,
        proximity_coe_eq_proximity_sub_const_zero, logCounting_coe_eq_logCounting_sub_const_zero]
      rfl
    have hshift' : characteristic f ⊤ r - characteristic (fun w ↦ f w - a) ⊤ r ≤
        log⁺ ‖a‖ + Real.log 2 := hshift
    dsimp only [C_shift]
    linarith
  have hsum_char : (#S : ℝ) * characteristic f ⊤ r ≤
      (∑ a ∈ S, proximity f a r) + (∑ a ∈ S, logCounting f a r) + ∑ a ∈ S, C_shift a := by
    have h1 := Finset.sum_le_sum hfmt_a
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h1
    linarith
  have hmul_sub : ((#S : ℝ) - 1) * characteristic f ⊤ r =
      (#S : ℝ) * characteristic f ⊤ r - characteristic f ⊤ r := by ring
  have hram_eq : ∑ a ∈ S, truncatedLogCounting f a r -
      (logCounting (deriv f) 0 r -
        ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r)) =
      ∑ a ∈ S, logCounting f a r - logCounting (deriv f) 0 r := by
    rw [Finset.sum_sub_distrib]; ring
  have hN_df := logCounting_deriv_top_eq hf r
  have hT_f : characteristic f ⊤ r = proximity f ⊤ r + logCounting f ⊤ r := rfl
  linarith [hprox hr1]

private lemma isTranscendental_sub_const {f : ℂ → ℂ} (hf : IsTranscendental f) (a : ℂ) :
    IsTranscendental (fun z ↦ f z - a) := by
  set K := log⁺ ‖a‖ + Real.log 2
  have hK0 : 0 ≤ K := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
  have hbd : ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ r / 2 ≤ characteristic (fun z ↦ f z - a) ⊤ r ∧
        characteristic (fun z ↦ f z - a) ⊤ r ≤ 2 * characteristic f ⊤ r := by
    filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (2 * K)] with r hr
    have h := abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf.meromorphic (a₀ := a)
      (r := r))
    exact ⟨by linarith, by linarith⟩
  refine (isTranscendental_def _).mpr ⟨hf.meromorphic.fun_sub (Meromorphic.const a),
    by filter_upwards [hf.2.1, hbd] with r hT h; linarith, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hf.2.2.const_mul 2) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hf.2.1, hbd] with r hr1 hT h
    exact div_nonneg (Real.log_nonneg hr1) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hf.2.1, hbd] with r hr1 hT h
    exact (div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by linarith) h.1).trans_eq
      (by field_simp [hT.ne'])

private lemma isSmallError_of_sub_const {f : ℂ → ℂ} (hf : IsTranscendental f) (a : ℂ) {S : ℝ → ℝ}
    (hS : IsSmallError (fun z ↦ f z - a) S) : IsSmallError f S := by
  set K := log⁺ ‖a‖ + Real.log 2
  obtain ⟨E, hE, hle⟩ := (isSmallError_def _ _).mp hS
  refine (isSmallError_def _ _).mpr ⟨E, hE, fun ε hε ↦ ?_⟩
  filter_upwards [hle (ε / 2) (half_pos hε),
    hf.tendsto_characteristic_top_atTop.eventually_ge_atTop K] with r hr hT hrE
  have h := abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf.meromorphic (a₀ := a)
    (r := r))
  have hT2 : characteristic (fun z ↦ f z - a) ⊤ r ≤ 2 * characteristic f ⊤ r := by linarith
  exact (hr hrE).trans (by nlinarith)

private lemma exists_measurableSet_volume_lt_top_sum_logDeriv_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (S : Finset ℂ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        ∑ a ∈ S, proximity (logDeriv (fun z ↦ f z - a)) ⊤ r ≤
          C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨∅, MeasurableSet.empty, by simp, 0, le_rfl, fun _ _ _ ↦ by simp⟩
  | insert a s ha ih =>
    obtain ⟨E₁, hEm₁, hEt₁, C₁, hC₁, hbd₁⟩ := ih
    obtain ⟨E₂, hEm₂, _, hEt₂, C₂, hC₂, hbd₂⟩ :=
      exists_measurableSet_volume_lt_top_proximity_logDeriv_le (hf.fun_sub (Meromorphic.const a))
    set K := log⁺ (log⁺ ‖a‖ + Real.log 2) + Real.log 2
    have hK0 : 0 ≤ K := add_nonneg posLog_nonneg (Real.log_nonneg one_le_two)
    refine ⟨E₁ ∪ E₂, hEm₁.union hEm₂, measure_union_lt_top hEt₁ hEt₂,
      C₁ + C₂ * (1 + K), by positivity, fun r hr1 hrE ↦ ?_⟩
    have hrE₁ : r ∉ E₁ := fun h ↦ hrE (Or.inl h)
    have hrE₂ : r ∉ E₂ := fun h ↦ hrE (Or.inr h)
    have h1 := hbd₁ hr1 hrE₁
    have h2 := (hbd₂ hr1 hrE₂).1
    have hT_le : characteristic (fun z ↦ f z - a) ⊤ r ≤
        characteristic f ⊤ r + (log⁺ ‖a‖ + Real.log 2) :=
      by linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le hf (a₀ := a)
        (r := r))).1]
    have hpl_le : log⁺ (characteristic (fun z ↦ f z - a) ⊤ r) ≤
        log⁺ (characteristic f ⊤ r) + K := by
      have hpl := (posLog_le_posLog (neg_one_lt_zero.le.trans
        (characteristic_nonneg hr1)) hT_le).trans posLog_add
      dsimp only [K]; linarith
    have hX1 : 1 ≤ log⁺ (characteristic f ⊤ r) + Real.log r + 1 := by
      linarith [posLog_nonneg (x := characteristic f ⊤ r), Real.log_nonneg hr1]
    have h2' : proximity (logDeriv (fun z ↦ f z - a)) ⊤ r ≤
        C₂ * (1 + K) * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
      calc proximity (logDeriv (fun z ↦ f z - a)) ⊤ r
          ≤ C₂ * (log⁺ (characteristic f ⊤ r) + Real.log r + 1 + K) := by
            have hK_add : log⁺ (characteristic (fun z ↦ f z - a) ⊤ r) + Real.log r + 1 ≤
                log⁺ (characteristic f ⊤ r) + Real.log r + 1 + K := by linarith
            exact h2.trans (mul_le_mul_of_nonneg_left hK_add (by linarith))
        _ ≤ C₂ * ((1 + K) * (log⁺ (characteristic f ⊤ r) + Real.log r + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            linarith [le_mul_of_one_le_right hK0 hX1]
        _ = C₂ * (1 + K) * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by ring
    rw [Finset.sum_insert ha]
    linarith

private lemma const_le_mul_posLog_characteristic_add_log_add_one {f : ℂ → ℂ} {C : ℝ}
    (hC : 0 ≤ C) {r : ℝ} (hr1 : 1 ≤ r) :
    C ≤ C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) :=
  le_mul_of_one_le_right hC
    (by linarith [posLog_nonneg (x := characteristic f ⊤ r), Real.log_nonneg hr1])

private lemma exists_measurableSet_volume_lt_top_smt_logDeriv_le {f : ℂ → ℂ} (hf : Meromorphic f)
    (S : Finset ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        proximity (logDeriv f) ⊤ r +
            ∑ a ∈ S, proximity (logDeriv (fun z ↦ f z - a)) ⊤ r + C₀ ≤
          C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  obtain ⟨E₁, hEm₁, _, hEt₁, C₁, hC₁, hbd₁⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le hf
  obtain ⟨E₂, hEm₂, hEt₂, C₂, hC₂, hbd₂⟩ :=
    exists_measurableSet_volume_lt_top_sum_logDeriv_le hf S
  refine ⟨E₁ ∪ E₂, hEm₁.union hEm₂, measure_union_lt_top hEt₁ hEt₂,
    C₁ + C₂ + C₀, by positivity, fun r hr1 hrE ↦ ?_⟩
  have h1 := (hbd₁ hr1 fun h ↦ hrE (Or.inl h)).1
  have h2 := hbd₂ hr1 fun h ↦ hrE (Or.inr h)
  have hC₀_le := const_le_mul_posLog_characteristic_add_log_add_one (f := f) hC₀ hr1
  linarith

/-- **Nevanlinna's Second Main Theorem (proximity-sum form, finite-measure exceptional set)**:
for any meromorphic `f : ℂ → ℂ` not codiscretely constant and any `S : Finset ℂ`, there exist a
measurable `E ⊆ ℝ` with `volume E < ⊤` and `C ≥ 0` such that for all `1 ≤ r` with `r ∉ E`,
`m(r, f) + ∑ a ∈ S, m(r, a, f) ≤ 2 T(r, f) - (2 N(r, f) - N(r, f') + N(r, 1/f'))`
`+ C (log⁺ T(r, f) + log r + 1)`. -/
theorem secondMainTheorem_proximity_volume_lt_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (S : Finset ℂ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        proximity f ⊤ r + ∑ a ∈ S, proximity f a r ≤
          2 * characteristic f ⊤ r -
            (2 * logCounting f ⊤ r - logCounting (deriv f) ⊤ r + logCounting (deriv f) 0 r) +
            C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  obtain ⟨C₀, hC₀, hcore⟩ := secondMainTheorem_proximity_core hf hne S
  obtain ⟨E, hEm, hEt, C, hC, hbd⟩ := exists_measurableSet_volume_lt_top_smt_logDeriv_le hf S hC₀
  exact ⟨E, hEm, hEt, C, hC, fun r hr1 hrE ↦ by linarith [hcore hr1, hbd hr1 hrE]⟩

/-- **Nevanlinna's Second Main Theorem (proximity-sum truncated-ramification form, finite-measure
exceptional set)**: for any meromorphic `f : ℂ → ℂ` not codiscretely constant and any
`S : Finset ℂ`, there exist a measurable `E ⊆ ℝ` with `volume E < ⊤` and `C ≥ 0` such that for
all `1 ≤ r` with `r ∉ E`,
`m(r, f) + ∑ a ∈ S, m(r, a, f) ≤ 2 T(r, f) - (N(r, f) - N̄(r, f) + N(r, 1/f'))`
`+ C (log⁺ T(r, f) + log r + 1)`. -/
theorem secondMainTheorem_proximity_truncated_volume_lt_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (S : Finset ℂ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        proximity f ⊤ r + ∑ a ∈ S, proximity f a r ≤
          2 * characteristic f ⊤ r -
            (logCounting f ⊤ r - truncatedLogCounting f ⊤ r + logCounting (deriv f) 0 r) +
            C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  obtain ⟨E, hEm, hEt, C, hC, hbd⟩ := secondMainTheorem_proximity_volume_lt_top hf hne S
  refine ⟨E, hEm, hEt, C, hC, fun r hr1 hrE ↦ ?_⟩
  have hN_df := logCounting_deriv_top_eq hf r
  linarith [hbd hr1 hrE]

/-- **Nevanlinna's Second Main Theorem (ramification form, finite-measure exceptional set)**:
for any meromorphic `f : ℂ → ℂ` not codiscretely constant and any `S : Finset ℂ`, there exist a
measurable `E ⊆ ℝ` with `volume E < ⊤` and `C ≥ 0` such that for all `1 ≤ r` with `r ∉ E`,
`(#S - 1) * T(r, f) ≤ N̄(r, f) + ∑ a ∈ S, N̄(r, a, f)`
`- (N(r, 1/f') - ∑ a ∈ S, (N(r, a, f) - N̄(r, a, f))) + C (log⁺ T(r, f) + log r + 1)`. -/
theorem secondMainTheorem_ramification_volume_lt_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (S : Finset ℂ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        ((#S : ℝ) - 1) * characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r -
            (logCounting (deriv f) 0 r -
              ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r)) +
            C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  obtain ⟨C₀, hC₀, hcore⟩ := secondMainTheorem_ramification_core hf hne S
  obtain ⟨E, hEm, hEt, C, hC, hbd⟩ := exists_measurableSet_volume_lt_top_smt_logDeriv_le hf S hC₀
  exact ⟨E, hEm, hEt, C, hC, fun r hr1 hrE ↦ by linarith [hcore hr1, hbd hr1 hrE]⟩

/-- **Nevanlinna's Second Main Theorem (truncated form, finite-measure exceptional set)**:
for any meromorphic `f : ℂ → ℂ` not codiscretely constant and any `S : Finset ℂ`, there exist a
measurable `E ⊆ ℝ` with `volume E < ⊤` and `C ≥ 0` such that for all `1 ≤ r` with `r ∉ E`,
`(#S - 1) * T(r, f) ≤ N̄(r, f) + ∑ a ∈ S, N̄(r, a, f) + C (log⁺ T(r, f) + log r + 1)`. -/
theorem secondMainTheorem_volume_lt_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (S : Finset ℂ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        ((#S : ℝ) - 1) * characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r +
            C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  obtain ⟨E, hEm, hEt, C, hC, hbd⟩ := secondMainTheorem_ramification_volume_lt_top hf hne S
  refine ⟨E, hEm, hEt, C, hC, fun r hr1 hrE ↦ ?_⟩
  linarith [hbd hr1 hrE, sum_sub_truncatedLogCounting_le_logCounting_deriv_zero hf S hr1]

private lemma isSmallError_proximity_logDeriv {f : ℂ → ℂ} (hf : IsTranscendental f) :
    IsSmallError f (fun r ↦ proximity (logDeriv f) ⊤ r) := by
  rw [show logDeriv f = fun z ↦ deriv f z / f z from funext fun z ↦ logDeriv_apply f z]
  exact proximity_deriv_div_isSmallError hf

/-- **Nevanlinna's Second Main Theorem (proximity-sum `IsSmallError` form)**: for any
transcendental meromorphic `f : ℂ → ℂ` and `S : Finset ℂ`, there exists `R : ℝ → ℝ` with
`IsSmallError f R` such that eventually
`m(r, f) + ∑ a ∈ S, m(r, a, f) ≤ 2 T(r, f) - (2 N(r, f) - N(r, f') + N(r, 1/f')) + R r`. -/
theorem secondMainTheorem_proximity_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f)
    (S : Finset ℂ) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        proximity f ⊤ r + ∑ a ∈ S, proximity f a r ≤
          2 * characteristic f ⊤ r -
            (2 * logCounting f ⊤ r - logCounting (deriv f) ⊤ r + logCounting (deriv f) 0 r) +
            R r := by
  obtain ⟨C, _, hcore⟩ :=
    secondMainTheorem_proximity_core hf.meromorphic hf.not_eventuallyEq_codiscrete_const S
  refine ⟨fun r ↦ proximity (logDeriv f) ⊤ r +
      ∑ a ∈ S, proximity (logDeriv (fun z ↦ f z - a)) ⊤ r + C, ?_,
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by linarith [hcore hr]⟩
  refine ((isSmallError_proximity_logDeriv hf).add (IsSmallError.sum S fun a _ ↦ ?_)).add
    (IsSmallError.of_const hf C)
  exact isSmallError_of_sub_const hf a
    (isSmallError_proximity_logDeriv (isTranscendental_sub_const hf a))

/-- **Nevanlinna's Second Main Theorem (proximity-sum truncated-ramification `IsSmallError`
form)**: for any transcendental meromorphic `f : ℂ → ℂ` and `S : Finset ℂ`, there exists
`R : ℝ → ℝ` with `IsSmallError f R` such that eventually
`m(r, f) + ∑ a ∈ S, m(r, a, f) ≤ 2 T(r, f) - (N(r, f) - N̄(r, f) + N(r, 1/f')) + R r`. -/
theorem secondMainTheorem_proximity_truncated_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f)
    (S : Finset ℂ) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        proximity f ⊤ r + ∑ a ∈ S, proximity f a r ≤
          2 * characteristic f ⊤ r -
            (logCounting f ⊤ r - truncatedLogCounting f ⊤ r + logCounting (deriv f) 0 r) +
            R r := by
  obtain ⟨R, hR_small, hR⟩ := secondMainTheorem_proximity_isSmallError hf S
  refine ⟨R, hR_small, hR.mono fun r hr ↦ ?_⟩
  have hN_df := logCounting_deriv_top_eq hf.meromorphic r
  linarith

/-- **Nevanlinna's Second Main Theorem (ramification `IsSmallError` form)**: for any transcendental
meromorphic `f : ℂ → ℂ` and `S : Finset ℂ`, there exists `R : ℝ → ℝ` with `IsSmallError f R` such
that eventually `(#S - 1) * T(r, f) ≤ N̄(r, f) + ∑ a ∈ S, N̄(r, a, f)`
`- (N(r, 1/f') - ∑ a ∈ S, (N(r, a, f) - N̄(r, a, f))) + R r`. -/
theorem secondMainTheorem_ramification_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f)
    (S : Finset ℂ) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        ((#S : ℝ) - 1) * characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r -
            (logCounting (deriv f) 0 r -
              ∑ a ∈ S, (logCounting f a r - truncatedLogCounting f a r)) + R r := by
  obtain ⟨C, _, hcore⟩ :=
    secondMainTheorem_ramification_core hf.meromorphic hf.not_eventuallyEq_codiscrete_const S
  refine ⟨fun r ↦ proximity (logDeriv f) ⊤ r +
      ∑ a ∈ S, proximity (logDeriv (fun z ↦ f z - a)) ⊤ r + C, ?_,
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by linarith [hcore hr]⟩
  refine ((isSmallError_proximity_logDeriv hf).add (IsSmallError.sum S fun a _ ↦ ?_)).add
    (IsSmallError.of_const hf C)
  exact isSmallError_of_sub_const hf a
    (isSmallError_proximity_logDeriv (isTranscendental_sub_const hf a))

/-- **Nevanlinna's Second Main Theorem (truncated `IsSmallError` form)**: for any transcendental
meromorphic `f : ℂ → ℂ` and `S : Finset ℂ`, there exists `R : ℝ → ℝ` with `IsSmallError f R` such
that eventually `(#S - 1) * T(r, f) ≤ N̄(r, f) + ∑ a ∈ S, N̄(r, a, f) + R r`. -/
theorem secondMainTheorem_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f) (S : Finset ℂ) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        ((#S : ℝ) - 1) * characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + ∑ a ∈ S, truncatedLogCounting f a r + R r := by
  obtain ⟨R, hR_small, hR⟩ := secondMainTheorem_ramification_isSmallError hf S
  refine ⟨R, hR_small, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hR] with r hr1 hr
  linarith [sum_sub_truncatedLogCounting_le_logCounting_deriv_zero hf.meromorphic S hr1]

/-- Specialization of Nevanlinna's Second Main Theorem to `{0, 1, ⊤}`: for any transcendental
meromorphic `f : ℂ → ℂ`,
`T(r, f) ≤ N̄(r, f) + N̄(r, 1/f) + N̄(r, 1/(f - 1)) + S(r, f)`. -/
theorem secondMainTheorem_zero_one_top_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + truncatedLogCounting f 0 r +
            truncatedLogCounting f 1 r + R r := by
  obtain ⟨R, hR_small, hR⟩ := secondMainTheorem_isSmallError hf ({0, 1} : Finset ℂ)
  refine ⟨R, hR_small, hR.mono fun r hr ↦ ?_⟩
  have hcard : ({0, 1} : Finset ℂ).card = 2 := Finset.card_pair zero_ne_one
  have hsum : ∑ a ∈ ({0, 1} : Finset ℂ), truncatedLogCounting f a r =
      truncatedLogCounting f 0 r + truncatedLogCounting f 1 r := by
    rw [Finset.sum_pair zero_ne_one, WithTop.coe_zero, WithTop.coe_one]
  rw [hcard, hsum] at hr
  norm_num at hr
  linarith

private lemma eventually_exists_notMem_Icc_half {E : Set ℝ} (hE : HasZeroUpperDensity E) :
    ∀ᶠ r : ℝ in atTop, ∃ t ∈ Icc (r / 2) r, t ∉ E := by
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp ((hasZeroUpperDensity_def E).mp hE))
    (1 / 4) (by norm_num)
  filter_upwards [eventually_ge_atTop (max R₁ 1)] with r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_right R₁ 1).trans hr)
  by_contra! hall
  have hmeas : ENNReal.ofReal (r / 2) ≤ volume (E ∩ Icc 0 r) := by
    have h1 : volume (Icc (r / 2) r) ≤ volume (E ∩ Icc 0 r) :=
      measure_mono fun t ht ↦ ⟨hall t ht, by linarith [ht.1], ht.2⟩
    rwa [Real.volume_Icc, show r - r / 2 = r / 2 by ring] at h1
  have hfin : volume (E ∩ Icc 0 r) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hto := ENNReal.toReal_mono hfin hmeas
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  have hd := hR₁ r ((le_max_left R₁ 1).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hr_pos.le)] at hd
  have hlt := (div_lt_iff₀ hr_pos).mp hd
  linarith

private lemma isTranscendental_of_characteristic_half_le {f g : ℂ → ℂ} (hf : IsTranscendental f)
    (hg_m : Meromorphic g)
    (hlo : ∀ᶠ r : ℝ in atTop, characteristic f ⊤ (r / 2) / 2 ≤ characteristic g ⊤ r) :
    IsTranscendental g := by
  obtain ⟨R_pos, hR_pos⟩ := eventually_atTop.mp hf.2.1
  have hf_half_pos : ∀ᶠ r : ℝ in atTop, 0 < characteristic f ⊤ (r / 2) :=
    (eventually_ge_atTop (2 * R_pos)).mono fun r hr ↦ hR_pos (r / 2) (by linarith)
  refine (isTranscendental_def g).mpr ⟨hg_m,
    by filter_upwards [hlo, hf_half_pos] with r h1 hpos; linarith, ?_⟩
  have htend : Tendsto (fun r : ℝ ↦ r / 2) atTop atTop := by
    simpa [div_eq_mul_inv] using tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hlim_half : Tendsto (fun r : ℝ ↦ 4 * (log (r / 2) / characteristic f ⊤ (r / 2)) +
      2 * log 2 / characteristic f ⊤ (r / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ 4 * (log (r / 2) / characteristic f ⊤ (r / 2))) atTop (𝓝 0) :=
      by simpa [Function.comp_def] using (hf.2.2.comp htend).const_mul 4
    have h2 : Tendsto (fun r : ℝ ↦ 2 * log 2 / characteristic f ⊤ (r / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hf.tendsto_characteristic_top_atTop.comp htend)
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_half ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hlo, hf_half_pos] with r hr1 h1 hpos
    exact div_nonneg (log_nonneg hr1) (by linarith)
  · filter_upwards [eventually_ge_atTop (2 : ℝ), hlo, hf_half_pos] with r hr2 h1 hpos
    have hlog_eq : log r = log (r / 2) + log 2 := by
      rw [← log_mul (by linarith) two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
    have hdiv : log r / characteristic g ⊤ r ≤ log r / (characteristic f ⊤ (r / 2) / 2) :=
      div_le_div_of_nonneg_left (log_nonneg (by linarith)) (by linarith) h1
    have hlog_nn : 0 ≤ log (r / 2) := log_nonneg (by linarith)
    refine hdiv.trans ?_
    rw [hlog_eq, div_div_eq_mul_div, add_mul, add_div]
    have h4 : (log (r / 2) * 2) / characteristic f ⊤ (r / 2) ≤
        4 * (log (r / 2) / characteristic f ⊤ (r / 2)) := by
      have : (log (r / 2) * 2) / characteristic f ⊤ (r / 2) =
          2 * (log (r / 2) / characteristic f ⊤ (r / 2)) := by ring
      rw [this]
      linarith [div_nonneg hlog_nn hpos.le]
    have h2 : (log 2 * 2) / characteristic f ⊤ (r / 2) =
        2 * log 2 / characteristic f ⊤ (r / 2) := by ring
    linarith

private lemma truncated_posPart_divisor_div_le {u v : ℂ → ℂ} (hu : Meromorphic u)
    (hv : Meromorphic v) (hv0 : ∀ z, meromorphicOrderAt v z ≠ ⊤) :
    (divisor (fun z ↦ u z / v z) univ)⁺.truncate₁ ≤
      (divisor u univ)⁺.truncate₁ + (divisor v univ)⁻.truncate₁ := fun z ↦ by
  simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    Function.locallyFinsuppWithin.truncate_apply, Function.locallyFinsuppWithin.posPart_apply,
    Function.locallyFinsuppWithin.negPart_apply]
  by_cases hutop : meromorphicOrderAt u z = ⊤
  · have hu0 : u =ᶠ[codiscrete ℂ] 0 :=
      (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hu).mp ⟨z, hutop⟩
    have huv0 : (fun w ↦ u w / v w) =ᶠ[codiscrete ℂ] 0 := hu0.mono fun _ hw ↦ by simp [hw]
    have huv_top : meromorphicOrderAt (fun w ↦ u w / v w) z = ⊤ :=
      (meromorphicOrderAt_eq_top_iff).mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp huv0 z)
    have huv_div0 : divisor (fun w ↦ u w / v w) univ z = 0 := by
      rw [divisor_apply (hu.fun_div hv).meromorphicOn (mem_univ z), huv_top, WithTop.untop₀_top]
    simp only [huv_div0, posPart_zero]
    exact add_nonneg (le_min (posPart_nonneg ((divisor u univ) z)) zero_le_one)
      (le_min (negPart_nonneg ((divisor v univ) z)) zero_le_one)
  · have huv_div : divisor (fun w ↦ u w / v w) univ = divisor u univ - divisor v univ := by
      have hmul : (fun w ↦ u w / v w) = u * v⁻¹ := by ext w; simp [div_eq_mul_inv]
      rw [hmul, divisor_mul hu.meromorphicOn hv.inv.meromorphicOn
        (fun w _ htop ↦
          hutop <| (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_forall hu).mp ⟨w, htop⟩ z)
        (fun w _ htop ↦ hv0 w (by simpa [meromorphicOrderAt_inv] using htop)), divisor_inv,
        sub_eq_add_neg]
    rw [huv_div, Function.locallyFinsuppWithin.coe_sub, Pi.sub_apply]
    simp only [posPart_def, negPart_def]
    omega

/-- **Three-small-function Second Main Theorem** for `{0, ∞, α}` without subnormality:
for any transcendental meromorphic `f : ℂ → ℂ` and any meromorphic `α : ℂ → ℂ` with
`¬ (α =ᶠ[codiscrete ℂ] 0)` and `IsSmallError f (characteristic α ⊤)`,
`T(r, f) ≤ N̄(r, f) + N̄(r, 1/f) + N̄(r, 1/(f - α)) + S(r, f)`. -/
theorem secondMainTheorem_zero_top_smallFun_isSmallError {f α : ℂ → ℂ} (hf : IsTranscendental f)
    (hα : Meromorphic α) (hα0 : ¬ (α =ᶠ[codiscrete ℂ] 0))
    (hα_small : IsSmallError f (characteristic α ⊤)) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + truncatedLogCounting f 0 r +
            truncatedLogCounting (fun z ↦ f z - α z) 0 r + R r := by
  have hα_ntop : ∀ z, meromorphicOrderAt α z ≠ ⊤ := fun z htop ↦
    hα0 ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hα).mp ⟨z, htop⟩)
  have hf_ntop : ∀ z, meromorphicOrderAt f z ≠ ⊤ := hf.meromorphicOrderAt_ne_top
  let g : ℂ → ℂ := f / α
  have hg : Meromorphic g := hf.meromorphic.div hα
  set Cα := max |Real.log ‖α 0‖| |Real.log ‖meromorphicTrailingCoeffAt α 0‖|
  have hCα0 : 0 ≤ Cα := (abs_nonneg _).trans (le_max_left _ _)
  have hgf_diff : ∀ r : ℝ, 1 ≤ r →
      |characteristic g ⊤ r - characteristic f ⊤ r| ≤ characteristic α ⊤ r + Cα := fun r hr1 ↦ by
    have hup : characteristic g ⊤ r ≤ characteristic f ⊤ r + characteristic α ⊤ r + Cα := by
      have h1 := characteristic_mul_top_le_add hf.meromorphic hα.inv hr1
      have h2 := (abs_le.mp (characteristic_sub_characteristic_inv_le hα (R := r))).1
      change characteristic (f / α) ⊤ r ≤ _
      rw [div_eq_mul_inv]
      linarith
    have hlo : characteristic f ⊤ r ≤ characteristic g ⊤ r + characteristic α ⊤ r := by
      have hmul : f =ᶠ[codiscrete ℂ] g * α :=
        (hα.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hα_ntop z).mono
          fun z hz ↦ by simp [g, div_mul_cancel₀ _ hz]
      rw [characteristic_congr_codiscrete hmul (zero_lt_one.trans_le hr1).ne']
      exact characteristic_mul_top_le_add hg hα hr1
    rw [abs_le]; constructor <;> linarith
  obtain ⟨Eα, hEα_dens, hEα⟩ := (isSmallError_def f (characteristic α ⊤)).mp hα_small
  have hEα_bd : ∀ᶠ r : ℝ in atTop,
      r ∉ Eα → characteristic α ⊤ r + Cα ≤ characteristic f ⊤ r / 2 := by
    filter_upwards [hEα (1 / 4) (by norm_num),
      hf.tendsto_characteristic_top_atTop.eventually_ge_atTop (4 * Cα),
      eventually_ge_atTop (1 : ℝ)] with r hr hT hr1 hrE
    have h1 := (le_abs_self (characteristic α ⊤ r)).trans (hr hrE)
    linarith
  have hlo_half : ∀ᶠ r : ℝ in atTop,
      characteristic f ⊤ (r / 2) / 2 ≤ characteristic g ⊤ r := by
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hEα_bd
    filter_upwards [eventually_exists_notMem_Icc_half hEα_dens,
      eventually_ge_atTop (max (2 * R₀) 2)] with r ⟨t, ht, htE⟩ hr
    have hr2 : 2 ≤ r := (le_max_right _ _).trans hr
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hr_pos : 0 < r := zero_lt_one.trans_le (by linarith)
    have hhalf_pos : 0 < r / 2 := by linarith
    have hmono_g := characteristic_monotoneOn hg ht_pos hr_pos ht.2
    have hmono_f := characteristic_monotoneOn hf.meromorphic hhalf_pos ht_pos ht.1
    have hdiff := (abs_le.mp (hgf_diff t ht1)).1
    have hαt := hR₀ t (by linarith [ht.1, le_max_left (2 * R₀) 2]) htE
    linarith
  have hg_tr : IsTranscendental g := isTranscendental_of_characteristic_half_le hf hg hlo_half
  have hSmall_g : ∀ {S : ℝ → ℝ}, IsSmallError g S → IsSmallError f S := fun {S} hS ↦ by
    obtain ⟨Eg, hEg_dens, hEg⟩ := (isSmallError_def g S).mp hS
    refine (isSmallError_def f S).mpr
      ⟨Eg ∪ Eα, hasZeroUpperDensity_union hEg_dens hEα_dens, fun ε hε ↦ ?_⟩
    filter_upwards [hEg (ε / 2) (half_pos hε), hEα_bd,
      eventually_ge_atTop (1 : ℝ), hf.2.1] with r hr_g hr_α hr1 _ hrE
    have hTg_le : characteristic g ⊤ r ≤ 2 * characteristic f ⊤ r := by
      have h1 := (abs_le.mp (hgf_diff r hr1)).2
      have h2 := hr_α fun h ↦ hrE (Or.inr h)
      linarith
    exact (hr_g fun h ↦ hrE (Or.inl h)).trans (by nlinarith)
  obtain ⟨R₀, hR₀_small, hR₀⟩ := secondMainTheorem_zero_one_top_isSmallError hg_tr
  have h_cnt_top : ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting g ⊤ r ≤ truncatedLogCounting f ⊤ r + truncatedLogCounting α 0 r :=
    fun r hr1 ↦ by
    have hinv_g : g = (fun z ↦ α z / f z)⁻¹ := by ext z; simp [g, inv_div]
    have hle := Function.locallyFinsuppWithin.logCounting_le
      (truncated_posPart_divisor_div_le hα hf.meromorphic hf_ntop) hr1
    rw [map_add, Pi.add_apply] at hle
    have hle' : truncatedLogCounting (fun z ↦ α z / f z) 0 r ≤
        truncatedLogCounting α 0 r + truncatedLogCounting f ⊤ r := by
      simpa only [truncatedLogCounting_zero, truncatedLogCounting_top] using hle
    rw [hinv_g, truncatedLogCounting_inv]
    linarith
  have h_cnt_zero : ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting g 0 r ≤ truncatedLogCounting f 0 r + truncatedLogCounting α ⊤ r :=
    fun r hr1 ↦ by
    have hle := Function.locallyFinsuppWithin.logCounting_le
      (truncated_posPart_divisor_div_le hf.meromorphic hα hα_ntop) hr1
    rw [map_add, Pi.add_apply] at hle
    change truncatedLogCounting (fun z ↦ f z / α z) 0 r ≤ _
    simpa only [truncatedLogCounting_top, truncatedLogCounting_zero] using hle
  have h_cnt_one : ∀ r : ℝ, 1 ≤ r →
      truncatedLogCounting g 1 r ≤
        truncatedLogCounting (fun z ↦ f z - α z) 0 r + truncatedLogCounting α ⊤ r :=
    fun r hr1 ↦ by
    have hdiv_eq :
        divisor (fun z ↦ g z - 1) univ = divisor (fun z ↦ (f z - α z) / α z) univ := by
      refine divisor_congr_codiscreteWithin ?_ isOpen_univ
      refine codiscreteWithin_mono (subset_univ _) ?_
      exact (hα.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hα_ntop z).mono
        fun z hz ↦ by simp [g, sub_div, div_self hz]
    have hle := Function.locallyFinsuppWithin.logCounting_le
      (truncated_posPart_divisor_div_le (hf.meromorphic.fun_sub hα) hα hα_ntop) hr1
    rw [map_add, Pi.add_apply] at hle
    change Function.locallyFinsuppWithin.logCounting (divisor (fun z ↦ g z - 1) univ)⁺.truncate₁
        r ≤ _
    rw [hdiv_eq]
    simpa only [truncatedLogCounting_zero, truncatedLogCounting_top] using hle
  have hNα0_le : ∀ r : ℝ, 1 ≤ r → truncatedLogCounting α 0 r ≤ characteristic α ⊤ r + Cα :=
    fun r hr1 ↦ by
    have h1 := truncatedLogCounting_le (f := α) (a := (0 : WithTop ℂ)) hr1
    have h2 : logCounting α 0 r ≤ characteristic α⁻¹ ⊤ r := by
      rw [← logCounting_inv]
      exact le_add_of_nonneg_left (proximity_nonneg r)
    have h3 := (abs_le.mp (characteristic_sub_characteristic_inv_le hα (R := r))).1
    linarith
  have hNαtop_le : ∀ r : ℝ, 1 ≤ r → truncatedLogCounting α ⊤ r ≤ characteristic α ⊤ r :=
    fun r hr1 ↦ (truncatedLogCounting_le (f := α) (a := ⊤) hr1).trans
      (le_add_of_nonneg_left (proximity_nonneg r))
  refine ⟨fun r ↦ R₀ r + 4 * characteristic α ⊤ r + 2 * Cα,
    ((hSmall_g hR₀_small).add (hα_small.const_mul 4)).add (IsSmallError.of_const hf (2 * Cα)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hR₀] with r hr1 hr0
  have hfg := (abs_le.mp (hgf_diff r hr1)).1
  have h1 := h_cnt_top r hr1
  have h2 := h_cnt_zero r hr1
  have h3 := h_cnt_one r hr1
  have h4 := hNα0_le r hr1
  have h5 := hNαtop_le r hr1
  linarith

end SecondMainTheorem

/-! ### Section 4: Milloux's Inequality -/

section MillouxInequality

private lemma milloux_inequality_core {f : ℂ → ℂ} (hf : Meromorphic f)
    (hntop_f : ∀ z, meromorphicOrderAt f z ≠ ⊤) (k : ℕ)
    (hntop_gp : ∀ z, meromorphicOrderAt (iteratedDeriv (k + 1) f) z ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r →
      characteristic f ⊤ r ≤
        truncatedLogCounting f ⊤ r + logCounting f 0 r +
          logCounting (fun z ↦ iteratedDeriv k f z - 1) 0 r -
          logCounting (iteratedDeriv (k + 1) f) 0 r +
          proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r +
          proximity (fun z ↦ iteratedDeriv (k + 1) f z / f z) ⊤ r +
          proximity (logDeriv (fun z ↦ iteratedDeriv k f z - 1)) ⊤ r + C := by
  let g : ℂ → ℂ := iteratedDeriv k f
  let g' : ℂ → ℂ := iteratedDeriv (k + 1) f
  have hg : Meromorphic g := meromorphic_iteratedDeriv hf k
  have hg' : Meromorphic g' := meromorphic_iteratedDeriv hf (k + 1)
  have hg'_eq : g' = deriv g := iteratedDeriv_succ
  have hntop_g1 : ∀ z, meromorphicOrderAt (fun w ↦ g w - 1) z ≠ ⊤ := fun z htop ↦ by
    have h1 : g =ᶠ[codiscrete ℂ] fun _ ↦ (1 : ℂ) :=
      ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
        (hg.fun_sub (Meromorphic.const 1))).mp ⟨z, htop⟩).mono fun _ hw ↦ sub_eq_zero.mp hw
    have hd0 : g' =ᶠ[codiscrete ℂ] 0 := by
      rw [hg'_eq]
      exact (iteratedDeriv_congr_codiscrete h1 1).mono fun w hw ↦ by
        simpa [iteratedDeriv_one] using hw
    have hord_top : meromorphicOrderAt g' z = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (mem_codiscrete_iff_forall_mem_nhdsNE.mp hd0 z)
    exact hntop_gp z hord_top
  let H : ℂ → ℂ := fun z ↦ (g z - 1) / g' z
  have hH : Meromorphic H := (hg.fun_sub (Meromorphic.const 1)).fun_div hg'
  set Cf := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  set CH := max |Real.log ‖H 0‖| |Real.log ‖meromorphicTrailingCoeffAt H 0‖|
  refine ⟨Cf + CH + Real.log 2,
    add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left _ _))
      ((abs_nonneg _).trans (le_max_left _ _))) (Real.log_nonneg one_le_two), fun r hr1 ↦ ?_⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hfinv_eq : f⁻¹ =ᶠ[codiscrete ℂ]
      (fun z ↦ g z / f z) + fun z ↦ -(H z * (g' z / f z)) := by
    filter_upwards [hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hntop_f z,
      hg'.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun z _ ↦ hntop_gp z]
      with z hfz hgz
    simp only [Pi.inv_apply, Pi.add_apply, H]
    field_simp [hfz, hgz]
    ring
  have hHinv_eq : H⁻¹ =ᶠ[codiscrete ℂ] logDeriv (fun w ↦ g w - 1) := by
    filter_upwards [hg.meromorphicOn.analyticAt_mem_codiscreteWithin] with z _
    simp only [Pi.inv_apply, H, inv_div, logDeriv_apply, deriv_sub_const, hg'_eq]
  have hdiv_H : divisor H univ = divisor (fun w ↦ g w - 1) univ - divisor g' univ := by
    have hH_mul : H = (fun w ↦ g w - 1) * g'⁻¹ := by ext w; simp [H, div_eq_mul_inv]
    rw [hH_mul, divisor_mul (hg.fun_sub (Meromorphic.const 1)).meromorphicOn hg'.inv.meromorphicOn
      (fun z _ ↦ hntop_g1 z)
      (fun z _ htop ↦ hntop_gp z (by simpa [meromorphicOrderAt_inv] using htop)),
      divisor_inv, sub_eq_add_neg]
  have hdiv_H_log (t : ℝ) :
      (divisor H univ).logCounting t =
        truncatedLogCounting f ⊤ t + logCounting (fun w ↦ g w - 1) 0 t - logCounting g' 0 t := by
    rw [hdiv_H, map_sub, log_counting_zero_sub_logCounting_top,
      log_counting_zero_sub_logCounting_top]
    have hsub1 : logCounting (fun w ↦ g w - 1) ⊤ t = logCounting g ⊤ t := by
      rw [show (fun w ↦ g w - 1) = (g - fun _ ↦ (1 : ℂ)) from rfl, logCounting_sub_const hg]
    have hN_gp : logCounting g' ⊤ t = logCounting g ⊤ t + truncatedLogCounting g ⊤ t := by
      rw [hg'_eq, logCounting_deriv_top_eq hg t]
    have htr := truncatedLogCounting_iteratedDeriv_top_eq hf k t
    change (logCounting (fun w ↦ g w - 1) 0 t - logCounting (fun w ↦ g w - 1) ⊤ t) -
      (logCounting g' 0 t - logCounting g' ⊤ t) = _
    linarith
  have hprox_H : proximity H ⊤ r ≤
      proximity (logDeriv (fun w ↦ g w - 1)) ⊤ r + truncatedLogCounting f ⊤ r +
        logCounting (fun w ↦ g w - 1) 0 r - logCounting g' 0 r + CH := by
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hH (R := r))).2
    change proximity H ⊤ r + logCounting H ⊤ r -
      (proximity H⁻¹ ⊤ r + logCounting H⁻¹ ⊤ r) ≤ CH at hfmt
    rw [proximity_congr_codiscrete hHinv_eq hr0, logCounting_inv] at hfmt
    have hdiff : logCounting H 0 r - logCounting H ⊤ r = (divisor H univ).logCounting r := by
      change (logCounting H 0 - logCounting H ⊤) r = _
      rw [← log_counting_zero_sub_logCounting_top]
    linarith [hdiv_H_log r]
  have hprox_f0 : proximity f 0 r ≤
      proximity (fun z ↦ g z / f z) ⊤ r + proximity H ⊤ r + proximity (fun z ↦ g' z / f z) ⊤ r +
        Real.log 2 := by
    rw [← proximity_inv, proximity_congr_codiscrete hfinv_eq hr0]
    have hadd := proximity_add_top_le (hg.fun_div hf) (hH.fun_mul (hg'.fun_div hf)).neg r
    have hneg : proximity (fun z ↦ -(H z * (g' z / f z))) ⊤ r =
        proximity (fun z ↦ H z * (g' z / f z)) ⊤ r := by
      simp [proximity_top]
    have hmul := proximity_mul_top_le hH (hg'.fun_div hf) r
    change proximity ((fun z ↦ g z / f z) + fun z ↦ -(H z * (g' z / f z))) ⊤ r ≤
      proximity (fun z ↦ g z / f z) ⊤ r + proximity (fun z ↦ -(H z * (g' z / f z))) ⊤ r +
        Real.log 2 at hadd
    change proximity (fun z ↦ H z * (g' z / f z)) ⊤ r ≤
      proximity H ⊤ r + proximity (fun z ↦ g' z / f z) ⊤ r at hmul
    linarith
  have hfmt_f : characteristic f ⊤ r ≤ proximity f 0 r + logCounting f 0 r + Cf := by
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).2
    rw [← proximity_inv (f := f), ← logCounting_inv (f := f)]
    change characteristic f ⊤ r - (proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r) ≤ Cf at hfmt
    linarith
  linarith

private lemma exists_measurableSet_volume_lt_top_proximity_logDeriv_iteratedDeriv_sub_one_le
    {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        proximity (logDeriv (fun z ↦ iteratedDeriv k f z - 1)) ⊤ r ≤
          C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  obtain ⟨E₁, hEm₁, _, hEt₁, C₁, hC₁, hbd₁⟩ :=
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf k
  obtain ⟨E₃, hEm₃, _, hEt₃, C₃, hC₃, hbd₃⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_le
      ((meromorphic_iteratedDeriv hf k).fun_sub (Meromorphic.const 1))
  set M : ℝ := (2 : ℝ) ^ (k + 1) + C₁ + 1
  set K : ℝ := log⁺ M + 2 * Real.log 2
  have hK0 : 0 ≤ K := add_nonneg posLog_nonneg (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))
  refine ⟨E₁ ∪ E₃, hEm₁.union hEm₃, measure_union_lt_top hEt₁ hEt₃,
    C₃ * (2 + K), by positivity, fun r hr1 hrE ↦ ?_⟩
  have hc₁ := (hbd₁ hr1 fun h ↦ hrE (Or.inl h)).2
  have hp₃ := (hbd₃ hr1 fun h ↦ hrE (Or.inr h)).1
  have hT_nn : 0 ≤ characteristic f ⊤ r := characteristic_nonneg hr1
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hX1 : 1 ≤ log⁺ (characteristic f ⊤ r) + Real.log r + 1 := by
    linarith [posLog_nonneg (x := characteristic f ⊤ r)]
  have hTg_le : characteristic (fun z ↦ iteratedDeriv k f z - 1) ⊤ r ≤
      M * (characteristic f ⊤ r + Real.log r + 1) := by
    have hshift := (abs_le.mp (abs_characteristic_sub_characteristic_shift_le
      (meromorphic_iteratedDeriv hf k) (a₀ := (1 : ℂ)) (r := r))).1
    have hpl_le : log⁺ (characteristic f ⊤ r) ≤ characteristic f ⊤ r :=
      (posLog_le_abs _).trans_eq (abs_of_nonneg hT_nn)
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
    simp only [norm_one, posLog_one, zero_add] at hshift
    dsimp only [M]; nlinarith [show 0 ≤ (2 : ℝ) ^ (k + 1) by positivity]
  have hpl_Tg : log⁺ (characteristic (fun z ↦ iteratedDeriv k f z - 1) ⊤ r) ≤
      log⁺ (characteristic f ⊤ r) + Real.log r + K := by
    have hnn_g := characteristic_nonneg (f := fun z ↦ iteratedDeriv k f z - 1) (a := ⊤) hr1
    have h1 := (posLog_le_posLog (by linarith) hTg_le).trans posLog_mul
    have h2 : log⁺ (characteristic f ⊤ r + Real.log r + 1) ≤
        log⁺ (characteristic f ⊤ r) + Real.log r + 2 * Real.log 2 := by
      have ha1 := posLog_add (x := characteristic f ⊤ r + Real.log r) (y := 1)
      have ha2 := posLog_add (x := characteristic f ⊤ r) (y := Real.log r)
      have hlogL : log⁺ (Real.log r) ≤ Real.log r :=
        (posLog_le_abs _).trans_eq (abs_of_nonneg hlog_nn)
      simp only [posLog_one, add_zero] at ha1
      linarith
    dsimp only [K]; linarith
  have h1 : log⁺ (characteristic (fun z ↦ iteratedDeriv k f z - 1) ⊤ r) + Real.log r + 1 ≤
      (2 + K) * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
    have h2X : 2 * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) =
        2 * log⁺ (characteristic f ⊤ r) + 2 * Real.log r + 2 := by ring
    linarith [hpl_Tg, posLog_nonneg (x := characteristic f ⊤ r), le_mul_of_one_le_right hK0 hX1]
  calc proximity (logDeriv (fun z ↦ iteratedDeriv k f z - 1)) ⊤ r
      ≤ C₃ * (log⁺ (characteristic (fun z ↦ iteratedDeriv k f z - 1) ⊤ r) + Real.log r + 1) := hp₃
    _ ≤ C₃ * ((2 + K) * (log⁺ (characteristic f ⊤ r) + Real.log r + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = C₃ * (2 + K) * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by ring

private lemma isSmallError_of_nonneg_le_log_outside {S : ℝ → ℝ}
    (f_fun : ℂ → ℂ) (hf : IsTranscendental f_fun)
    (hS_nn : ∀ᶠ r in atTop, 0 ≤ S r) {E : Set ℝ} (hE : volume E < ⊤) {C : ℝ}
    (hS_le : ∀ᶠ r in atTop, r ∉ E → S r ≤ C * (log⁺ (characteristic f_fun ⊤ r) + Real.log r + 1)) :
    IsSmallError f_fun S := by
  refine ⟨E, hasZeroUpperDensity_of_measure_ne_top hE.ne, fun ε hε ↦ ?_⟩
  have hlim : Tendsto (fun r : ℝ ↦
      C * (log⁺ (characteristic f_fun ⊤ r) + Real.log r + 1) / characteristic f_fun ⊤ r)
      atTop (𝓝 0) := by
    have hlogT : Tendsto (fun r : ℝ ↦ log⁺ (characteristic f_fun ⊤ r) / characteristic f_fun ⊤ r)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      refine (h0.comp hf.tendsto_characteristic_top_atTop).congr' ?_
      filter_upwards [hf.tendsto_characteristic_top_atTop.eventually_ge_atTop 1] with r hr1
      rw [Function.comp_apply, posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hr1)]
    have h1 : Tendsto (fun r : ℝ ↦ (1 : ℝ) / characteristic f_fun ⊤ r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hf.tendsto_characteristic_top_atTop
    have hsum := ((hlogT.add hf.2.2).add h1).const_mul C
    simp only [add_zero, mul_zero] at hsum
    exact hsum.congr fun r ↦ by ring
  filter_upwards [hS_nn, hS_le, hf.2.1, hlim.eventually (Iio_mem_nhds hε)] with r hnn hle hT hlt hrE
  rw [abs_of_nonneg hnn]
  have h1 : C * (log⁺ (characteristic f_fun ⊤ r) + Real.log r + 1) < ε * characteristic f_fun ⊤ r :=
    (div_lt_iff₀ hT).mp hlt
  exact (hle hrE).trans h1.le

/-- **Milloux's inequality (finite-measure exceptional-set form)**: for any meromorphic
`f : ℂ → ℂ` not codiscretely zero and `k : ℕ` with `iteratedDeriv (k + 1) f` not codiscretely
zero, there exist a measurable `E ⊆ ℝ` with `volume E < ⊤` and `C ≥ 0` such that for all `1 ≤ r`
with `r ∉ E`,
`T(r, f) ≤ N̄(r, f) + N(r, 1/f) + N(r, 1/(f⁽ᵏ⁾ - 1)) - N(r, 1/f⁽ᵏ⁺¹⁾)`
`+ C (log⁺ T(r, f) + log r + 1)`. -/
theorem milloux_inequality_volume_lt_top {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ (f =ᶠ[codiscrete ℂ] 0)) (k : ℕ)
    (hgp : ¬ (iteratedDeriv (k + 1) f =ᶠ[codiscrete ℂ] 0)) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E < ⊤ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E →
        characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + logCounting f 0 r +
            logCounting (fun z ↦ iteratedDeriv k f z - 1) 0 r -
            logCounting (iteratedDeriv (k + 1) f) 0 r +
            C * (log⁺ (characteristic f ⊤ r) + Real.log r + 1) := by
  have hntop_f : ∀ z, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
    hf0 ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨z, htop⟩)
  have hntop_gp : ∀ z, meromorphicOrderAt (iteratedDeriv (k + 1) f) z ≠ ⊤ := fun z htop ↦
    hgp ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero
      (meromorphic_iteratedDeriv hf (k + 1))).mp ⟨z, htop⟩)
  obtain ⟨C₀, hC₀, hcore⟩ := milloux_inequality_core hf hntop_f k hntop_gp
  obtain ⟨E₁, hEm₁, _, hEt₁, C₁, hC₁, hbd₁⟩ :=
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf k
  obtain ⟨E₂, hEm₂, _, hEt₂, C₂, hC₂, hbd₂⟩ :=
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf (k + 1)
  obtain ⟨E₃, hEm₃, hEt₃, C₃, hC₃, hbd₃⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_iteratedDeriv_sub_one_le hf k
  refine ⟨E₁ ∪ E₂ ∪ E₃, (hEm₁.union hEm₂).union hEm₃,
    measure_union_lt_top (measure_union_lt_top hEt₁ hEt₂) hEt₃,
    C₁ + C₂ + C₃ + C₀, by positivity, fun r hr1 hrE ↦ ?_⟩
  have hp₁ := (hbd₁ hr1 fun h ↦ hrE (Or.inl (Or.inl h))).1
  have hp₂ := (hbd₂ hr1 fun h ↦ hrE (Or.inl (Or.inr h))).1
  have hp₃ := hbd₃ hr1 fun h ↦ hrE (Or.inr h)
  have hC₀_le := const_le_mul_posLog_characteristic_add_log_add_one (f := f) hC₀ hr1
  linarith [hcore hr1]

/-- **Milloux's inequality (`IsSmallError` form)**: for any transcendental meromorphic `f : ℂ → ℂ`
and `k : ℕ`, there exists `R : ℝ → ℝ` with `IsSmallError f R` such that eventually
`T(r, f) ≤ N̄(r, f) + N(r, 1/f) + N(r, 1/(f⁽ᵏ⁾ - 1)) - N(r, 1/f⁽ᵏ⁺¹⁾) + R r`. -/
theorem milloux_inequality_isSmallError {f : ℂ → ℂ} (hf : IsTranscendental f) (k : ℕ) :
    ∃ R : ℝ → ℝ, IsSmallError f R ∧
      ∀ᶠ r in atTop,
        characteristic f ⊤ r ≤
          truncatedLogCounting f ⊤ r + logCounting f 0 r +
            logCounting (fun z ↦ iteratedDeriv k f z - 1) 0 r -
            logCounting (iteratedDeriv (k + 1) f) 0 r + R r := by
  obtain ⟨C₀, _, hcore⟩ := milloux_inequality_core hf.meromorphic hf.meromorphicOrderAt_ne_top k
    (hf.meromorphicOrderAt_iteratedDeriv_ne_top (k + 1))
  obtain ⟨E, _, hEt, C, _, hbd⟩ :=
    exists_measurableSet_volume_lt_top_proximity_logDeriv_iteratedDeriv_sub_one_le hf.meromorphic k
  have hsmall_g1 :
      IsSmallError f (fun r ↦ proximity (logDeriv (fun z ↦ iteratedDeriv k f z - 1)) ⊤ r) :=
    isSmallError_of_nonneg_le_log_outside f hf
      (Eventually.of_forall fun r ↦ proximity_nonneg r) hEt
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 hrE ↦ hbd hr1 hrE)
  refine ⟨fun r ↦ proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r +
      proximity (fun z ↦ iteratedDeriv (k + 1) f z / f z) ⊤ r +
      proximity (logDeriv (fun z ↦ iteratedDeriv k f z - 1)) ⊤ r + C₀,
    (((proximity_iteratedDeriv_div_isSmallError hf k).add
      (proximity_iteratedDeriv_div_isSmallError hf (k + 1))).add hsmall_g1).add
      (IsSmallError.of_const hf C₀),
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ by linarith [hcore hr]⟩

end MillouxInequality

end ValueDistribution
