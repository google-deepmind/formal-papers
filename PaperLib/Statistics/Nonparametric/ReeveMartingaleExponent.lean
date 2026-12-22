module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Parametric Martingale Exponent Inequality for Reeve's DKWMR Proof

This module proves the elementary one-parameter exponential optimization lemma
underlying Reeve's (2024) martingale proof of the sharp finite-sample
Dvoretzky–Kiefer–Wolfowitz–Massart–Reeve (DKWMR) inequality: for every `ε ∈ (0, 1)`,
there exists `p ∈ (0, 1)` such that for every `s ∈ [0, 1)`,
$$(s - \varepsilon) \log(1 - p) + (1 - s + \varepsilon) \log\Bigl(1 + \frac{ps}{1 - s}\Bigr)
\ge 2\varepsilon^2.$$

## Main declarations

- `ProbabilityTheory.exists_dkw_martingale_exponent`: existence of the optimal tilt parameter
  `p ∈ (0, 1)` realizing the global quadratic lower bound `2 * ε ^ 2` across `[0, 1)`.

## References

* Tianyi Ma, Kabir A. Verchand, Chao Gao, Richard J. Samworth, *Adaptive confidence intervals
  with missing data*, arXiv:2609.28336 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

private def dkwLogOdds (p : ℝ) : ℝ :=
  Real.log ((1 + p) / (1 - p))

private def dkwPhi (p : ℝ) : ℝ :=
  ((1 + p) / (4 * p)) * dkwLogOdds p - 1 / 2

private def dkwG (ε p s : ℝ) : ℝ :=
  (s - ε) * Real.log (1 - p) + (1 - s + ε) * Real.log (1 + p * s / (1 - s))

private def dkwH (p : ℝ) : ℝ :=
  (1 / 2) * Real.log (1 - p ^ 2) + dkwPhi p * dkwLogOdds p - 2 * dkwPhi p ^ 2

private lemma dkwLogOdds_eq_sub {p : ℝ} (hp0 : -1 < p) (hp1 : p < 1) :
    dkwLogOdds p = Real.log (1 + p) - Real.log (1 - p) :=
  Real.log_div (by linarith) (by linarith)

private lemma hasDerivAt_dkwLogOdds {p : ℝ} (hp0 : -1 < p) (hp1 : p < 1) :
    HasDerivAt dkwLogOdds (2 / (1 - p ^ 2)) p := by
  have h1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + p)) p := by
    have ha : HasDerivAt (fun x ↦ 1 + x) 1 p := (hasDerivAt_id p).const_add 1
    simpa [one_div] using ha.log (by linarith)
  have h2 : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - p)) p := by
    have hb : HasDerivAt (fun x ↦ 1 - x) (-1) p := by
      simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
    simpa [neg_div, one_div] using hb.log (by linarith)
  have heq : dkwLogOdds =ᶠ[𝓝 p] fun x ↦ Real.log (1 + x) - Real.log (1 - x) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    exact dkwLogOdds_eq_sub hx.1 hx.2
  have hsub := h1.fun_sub h2
  have hval : 1 / (1 + p) - -1 / (1 - p) = 2 / (1 - p ^ 2) := by
    have hp1' : 1 + p ≠ 0 := by linarith
    have hp2' : 1 - p ≠ 0 := by linarith
    have hp3' : 1 - p ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [hval] at hsub
  exact hsub.congr_of_eventuallyEq heq

private lemma continuousOn_dkwLogOdds : ContinuousOn dkwLogOdds (Set.Ico 0 1) := fun p hp ↦
  (hasDerivAt_dkwLogOdds (by linarith [hp.1]) hp.2).continuousAt.continuousWithinAt

private lemma two_mul_le_dkwLogOdds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    2 * p ≤ dkwLogOdds p := by
  let f : ℝ → ℝ := fun x ↦ dkwLogOdds x - 2 * x
  have hcont : ContinuousOn f (Set.Ico 0 1) :=
    continuousOn_dkwLogOdds.fun_sub (continuous_const.mul continuous_id).continuousOn
  have hderiv : DifferentiableOn ℝ f (interior (Set.Ico (0 : ℝ) 1)) := by
    intro x hx
    rw [interior_Ico] at hx
    have h2 : HasDerivAt (fun t ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact ((hasDerivAt_dkwLogOdds (by linarith [hx.1]) hx.2).fun_sub h2).differentiableAt
      |>.differentiableWithinAt
  have hnonneg : ∀ x ∈ interior (Set.Ico (0 : ℝ) 1), 0 ≤ deriv f x := by
    intro x hx
    rw [interior_Ico] at hx
    have h2 : HasDerivAt (fun t ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hdx : HasDerivAt f (2 / (1 - x ^ 2) - 2) x :=
      (hasDerivAt_dkwLogOdds (by linarith [hx.1]) hx.2).fun_sub h2
    rw [hdx.deriv]
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have heq : 2 / (1 - x ^ 2) - 2 = 2 * x ^ 2 / (1 - x ^ 2) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (by positivity) hden.le
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont hderiv hnonneg
  have h0 : f 0 ≤ f p := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hp0, hp1⟩ hp0
  have hf0 : f 0 = 0 := by simp [f, dkwLogOdds]
  linarith

private lemma dkwLogOdds_le_two_mul_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    dkwLogOdds p ≤ 2 * p / (1 - p) := by
  have hpos : 0 < (1 + p) / (1 - p) := div_pos (by linarith) (by linarith)
  have hle := Real.log_le_sub_one_of_pos hpos
  have heq : (1 + p) / (1 - p) - 1 = 2 * p / (1 - p) := by
    have hp1' : 1 - p ≠ 0 := by linarith
    field_simp
    ring
  simpa [dkwLogOdds, heq] using hle

private lemma dkwPhi_le_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    dkwPhi p ≤ p / (1 - p) := by
  have hlog := dkwLogOdds_le_two_mul_div hp0.le hp1
  have hfac : 0 ≤ (1 + p) / (4 * p) := by positivity
  calc
    dkwPhi p = ((1 + p) / (4 * p)) * dkwLogOdds p - 1 / 2 := rfl
    _ ≤ ((1 + p) / (4 * p)) * (2 * p / (1 - p)) - 1 / 2 := by gcongr
    _ = p / (1 - p) := by
      have hp' : p ≠ 0 := hp0.ne'
      have hp1' : 1 - p ≠ 0 := by linarith
      field_simp
      ring

private lemma continuousOn_dkwPhi : ContinuousOn dkwPhi (Set.Ioo 0 1) := by
  have h1 : ContinuousOn (fun p : ℝ ↦ (1 + p) / (4 * p)) (Set.Ioo 0 1) :=
    (continuousOn_const.add continuousOn_id).div
      (continuousOn_const.mul continuousOn_id) fun p hp ↦ by dsimp; linarith [hp.1]
  have h2 : ContinuousOn dkwLogOdds (Set.Ioo 0 1) :=
    continuousOn_dkwLogOdds.mono Ioo_subset_Ico_self
  exact (h1.mul h2).sub continuousOn_const

private lemma exists_dkwPhi_eq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, dkwPhi p = ε := by
  let a : ℝ := ε / 2
  let b : ℝ := 19 / 20
  have ha0 : 0 < a := half_pos hε0
  have ha1 : a < 1 := by simp [a]; linarith
  have hab : a ≤ b := by simp [a, b]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioo 0 1 := fun x hx ↦
    ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt hx.2 (by norm_num [b])⟩
  have hphia : dkwPhi a ≤ ε := by
    have h1 := dkwPhi_le_div ha0 ha1
    have h2 : a / (1 - a) ≤ ε := by
      rw [div_le_iff₀ (by linarith)]
      have heq : ε / 2 ≤ ε * (1 - ε / 2) ↔ 0 ≤ ε * (1 - ε) := by
        constructor <;> intro h <;> linarith
      dsimp [a]
      nlinarith [hε0, hε1]
    exact h1.trans h2
  have hphib : ε ≤ dkwPhi b := by
    have hlog39 : 5 * (0.6931471803 : ℝ) < dkwLogOdds b := by
      have hb_eq : (1 + b) / (1 - b) = 39 := by norm_num [b]
      have h32 : (32 : ℝ) < 39 := by norm_num
      have hlog32 : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
        norm_num
      calc
        5 * (0.6931471803 : ℝ) < 5 * Real.log 2 := by linarith [Real.log_two_gt_d9]
        _ = Real.log 32 := hlog32.symm
        _ < Real.log 39 := Real.log_lt_log (by norm_num) h32
        _ = dkwLogOdds b := by rw [dkwLogOdds, hb_eq]
    have hfac : (1 + b) / (4 * b) = 39 / 76 := by norm_num [b]
    have h1 : 1 < dkwPhi b := by
      rw [dkwPhi, hfac]
      nlinarith
    linarith
  obtain ⟨p, hp_mem, hp_eq⟩ :=
    intermediate_value_Icc hab (continuousOn_dkwPhi.mono hsub) ⟨hphia, hphib⟩
  exact ⟨p, hsub hp_mem, hp_eq⟩

private lemma le_two_mul_of_dkwPhi_eq {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hphi : dkwPhi p = ε) : p ≤ 2 * ε := by
  have hlog := two_mul_le_dkwLogOdds hp0.le hp1
  have hfac : 0 ≤ (1 + p) / (4 * p) := by positivity
  have hge : p / 2 ≤ dkwPhi p := by
    calc
      p / 2 = ((1 + p) / (4 * p)) * (2 * p) - 1 / 2 := by
        have hp' : p ≠ 0 := hp0.ne'
        field_simp
        ring
      _ ≤ ((1 + p) / (4 * p)) * dkwLogOdds p - 1 / 2 := by gcongr
      _ = dkwPhi p := rfl
  linarith

private def dkwGDeriv (ε p s : ℝ) : ℝ :=
  Real.log (1 - p) + Real.log (1 - s) - Real.log (1 - s + p * s) +
    p * (1 - s + ε) / ((1 - s) * (1 - s + p * s))

private lemma dkwG_eq_split {ε p s : ℝ} (hp0 : 0 < p) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    dkwG ε p s =
      (s - ε) * Real.log (1 - p) +
        (1 - s + ε) * (Real.log (1 - s + p * s) - Real.log (1 - s)) := by
  have h1s : 0 < 1 - s := by linarith
  have hden : 0 < 1 - s + p * s := by nlinarith
  have heq : 1 + p * s / (1 - s) = (1 - s + p * s) / (1 - s) := by
    have hne : 1 - s ≠ 0 := h1s.ne'
    field_simp
  rw [dkwG, heq, Real.log_div hden.ne' h1s.ne']

private lemma hasDerivAt_dkwG {ε p s : ℝ} (hp0 : 0 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (dkwG ε p) (dkwGDeriv ε p s) s := by
  have h1s : 0 < 1 - s := by linarith
  have hden : 0 < 1 - s + p * s := by nlinarith
  let F : ℝ → ℝ := fun t ↦
    (t - ε) * Real.log (1 - p) +
      (1 - t + ε) * (Real.log (1 - t + p * t) - Real.log (1 - t))
  have heq : dkwG ε p =ᶠ[𝓝 s] F := by
    filter_upwards [Ioo_mem_nhds hs0 hs1] with t ht
    exact dkwG_eq_split hp0 ht.1.le ht.2
  have hA : HasDerivAt (fun t ↦ (t - ε) * Real.log (1 - p)) (Real.log (1 - p)) s := by
    have hd : HasDerivAt (fun t ↦ t - ε) 1 s := (hasDerivAt_id s).sub_const ε
    simpa using hd.mul_const (Real.log (1 - p))
  have hB1 : HasDerivAt (fun t ↦ 1 - t + ε) (-1) s := by
    have hd : HasDerivAt (fun t ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    exact hd.add_const ε
  have hB2a : HasDerivAt (fun t ↦ 1 - t + p * t) (-1 + p) s := by
    have hd1 : HasDerivAt (fun t ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    have hd2 : HasDerivAt (fun t ↦ p * t) p s := by
      simpa using (hasDerivAt_id s).const_mul p
    exact hd1.fun_add hd2
  have hB2b : HasDerivAt (fun t ↦ 1 - t) (-1) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
  have hB2 : HasDerivAt (fun t ↦ Real.log (1 - t + p * t) - Real.log (1 - t))
      ((-1 + p) / (1 - s + p * s) - (-1) / (1 - s)) s :=
    (hB2a.log hden.ne').fun_sub (hB2b.log h1s.ne')
  have hF : HasDerivAt F
      (Real.log (1 - p) +
        ((-1) * (Real.log (1 - s + p * s) - Real.log (1 - s)) +
          (1 - s + ε) * ((-1 + p) / (1 - s + p * s) - (-1) / (1 - s)))) s :=
    hA.fun_add (hB1.fun_mul hB2)
  have hval :
      Real.log (1 - p) +
        ((-1) * (Real.log (1 - s + p * s) - Real.log (1 - s)) +
          (1 - s + ε) * ((-1 + p) / (1 - s + p * s) - (-1) / (1 - s))) =
      dkwGDeriv ε p s := by
    rw [dkwGDeriv]
    have h1s' : 1 - s ≠ 0 := h1s.ne'
    have hden' : 1 - s + p * s ≠ 0 := hden.ne'
    field_simp
    ring
  rw [hval] at hF
  exact hF.congr_of_eventuallyEq heq

private lemma continuousOn_dkwG {ε p : ℝ} (hp0 : 0 < p) :
    ContinuousOn (dkwG ε p) (Set.Ico 0 1) := by
  have heq : Set.EqOn (dkwG ε p)
      (fun s ↦ (s - ε) * Real.log (1 - p) +
        (1 - s + ε) * (Real.log (1 - s + p * s) - Real.log (1 - s))) (Set.Ico 0 1) :=
    fun _ hs ↦ dkwG_eq_split hp0 hs.1 hs.2
  refine ContinuousOn.congr ?_ heq
  refine ((continuousOn_id.sub continuousOn_const).mul continuousOn_const).add ?_
  refine ((continuousOn_const.sub continuousOn_id).add continuousOn_const).mul ?_
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.log ?_ fun s hs ↦ ?_
    · exact (continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id)
    · have : 0 < 1 - s + p * s := by nlinarith [hs.1, hs.2]
      exact this.ne'
  · refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun s hs ↦ ?_
    linarith [hs.2]

private lemma dkwGDeriv_half_eq_zero {ε p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hphi : dkwPhi p = ε) : dkwGDeriv ε p (1 / 2) = 0 := by
  have h1p : 0 < 1 + p := by linarith
  have hlog : Real.log (1 - (1 / 2 : ℝ)) - Real.log (1 - 1 / 2 + p * (1 / 2)) =
      -Real.log (1 + p) := by
    have heq1 : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    have heq2 : (1 - (1 / 2 : ℝ) + p * (1 / 2)) = (1 + p) * (2 : ℝ)⁻¹ := by ring
    rw [heq2, heq1, Real.log_mul h1p.ne' (by norm_num)]
    ring
  have hhalf_add : 1 / 2 + ε = ((1 + p) / (4 * p)) * dkwLogOdds p := by
    linarith [show ε = ((1 + p) / (4 * p)) * dkwLogOdds p - 1 / 2 from hphi.symm]
  have hfrac : p * (1 - 1 / 2 + ε) / ((1 - 1 / 2) * (1 - 1 / 2 + p * (1 / 2))) =
      dkwLogOdds p := by
    have heq : 1 - (1 / 2 : ℝ) + ε = 1 / 2 + ε := by ring
    rw [heq, hhalf_add]
    have hp' : p ≠ 0 := hp0.ne'
    have h1p' : 1 + p ≠ 0 := h1p.ne'
    field_simp
    ring
  rw [dkwGDeriv, add_sub_assoc, hlog, hfrac, dkwLogOdds_eq_sub (by linarith) hp1]
  ring

private lemma continuousOn_dkwGDeriv {ε p : ℝ} (hp0 : 0 < p) :
    ContinuousOn (dkwGDeriv ε p) (Set.Ico 0 1) := by
  refine ContinuousOn.add ?_ ?_
  · refine (continuousOn_const.add ?_).sub ?_
    · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun s hs ↦ by
        linarith [hs.2]
    · refine ContinuousOn.log
        ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ ?_
      exact (show 0 < 1 - s + p * s by nlinarith [hs.1, hs.2]).ne'
  · refine ContinuousOn.div ?_ ?_ fun s hs ↦ ?_
    · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
    · exact (continuousOn_const.sub continuousOn_id).mul
        ((continuousOn_const.sub continuousOn_id).add (continuousOn_const.mul continuousOn_id))
    · have h1s : 0 < 1 - s := by linarith [hs.2]
      have hden : 0 < 1 - s + p * s := by nlinarith [hs.1, hs.2]
      exact (mul_pos h1s hden).ne'

private lemma hasDerivAt_dkwGDeriv {ε p s : ℝ} (hp0 : 0 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (dkwGDeriv ε p)
      (p * ((1 - s) * (2 * (1 - p) * ε - p) + p * ε) /
        ((1 - s) ^ 2 * (1 - s + p * s) ^ 2)) s := by
  have h1s : 0 < 1 - s := by linarith
  have hden : 0 < 1 - s + p * s := by nlinarith
  have hd_num : HasDerivAt (fun t ↦ p * (1 - t + ε)) (-p) s := by
    have hd1 : HasDerivAt (fun t ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    simpa using (hd1.add_const ε).const_mul p
  have hd_den : HasDerivAt (fun t ↦ (1 - t) * (1 - t + p * t))
      ((-1) * (1 - s + p * s) + (1 - s) * (-1 + p)) s := by
    have hd1 : HasDerivAt (fun t ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    have hd2 : HasDerivAt (fun t ↦ 1 - t + p * t) (-1 + p) s :=
      hd1.fun_add (by simpa using (hasDerivAt_id s).const_mul p)
    exact hd1.fun_mul hd2
  have hd_log1 : HasDerivAt (fun t ↦ Real.log (1 - t)) (-1 / (1 - s)) s := by
    have hd : HasDerivAt (fun t ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    simpa [neg_div, one_div] using hd.log h1s.ne'
  have hd_log2 : HasDerivAt (fun t ↦ Real.log (1 - t + p * t)) ((-1 + p) / (1 - s + p * s)) s := by
    have hd1 : HasDerivAt (fun t ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    have hd2 : HasDerivAt (fun t ↦ 1 - t + p * t) (-1 + p) s :=
      hd1.fun_add (by simpa using (hasDerivAt_id s).const_mul p)
    exact hd2.log hden.ne'
  have hd_quot := hd_num.fun_div hd_den (mul_pos h1s hden).ne'
  have hd_all : HasDerivAt (dkwGDeriv ε p)
      (0 + -1 / (1 - s) - (-1 + p) / (1 - s + p * s) +
        (-p * ((1 - s) * (1 - s + p * s)) -
          p * (1 - s + ε) * ((-1) * (1 - s + p * s) + (1 - s) * (-1 + p))) /
          ((1 - s) * (1 - s + p * s)) ^ 2) s :=
    (((hasDerivAt_const s (Real.log (1 - p))).fun_add hd_log1).fun_sub hd_log2).fun_add hd_quot
  have hsimp :
      (0 + -1 / (1 - s) - (-1 + p) / (1 - s + p * s)) +
          (-p * ((1 - s) * (1 - s + p * s)) -
            p * (1 - s + ε) * ((-1) * (1 - s + p * s) + (1 - s) * (-1 + p))) /
            ((1 - s) * (1 - s + p * s)) ^ 2 =
        p * ((1 - s) * (2 * (1 - p) * ε - p) + p * ε) /
          ((1 - s) ^ 2 * (1 - s + p * s) ^ 2) := by
    have h1s' : 1 - s ≠ 0 := h1s.ne'
    have hden' : 1 - s + p * s ≠ 0 := hden.ne'
    field_simp
    ring
  rwa [hsimp] at hd_all

private lemma dkwGDeriv_zero_nonpos {ε p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hneg : 2 * ε - p - p * ε < 0) : dkwGDeriv ε p 0 ≤ 0 := by
  let u : ℝ := p / (2 - p)
  have h2p : 0 < 2 - p := by linarith
  have hu0 : 0 < u := div_pos hp0 h2p
  have hu1 : u < 1 := by
    rw [div_lt_one h2p]
    linarith
  have hlog_eq : dkwLogOdds u = -Real.log (1 - p) := by
    have h1p : 0 < 1 - p := by linarith
    have heq : (1 + u) / (1 - u) = (1 - p)⁻¹ := by
      dsimp [u]
      have h2p' : 2 - p ≠ 0 := h2p.ne'
      have h1p' : 1 - p ≠ 0 := h1p.ne'
      calc
        (1 + p / (2 - p)) / (1 - p / (2 - p))
          = (2 / (2 - p)) / ((2 * (1 - p)) / (2 - p)) := by
            congr 1 <;> field_simp <;> ring
        _ = (1 - p)⁻¹ := by
            rw [div_div_div_cancel_right₀ h2p']
            field_simp
    rw [dkwLogOdds, heq, Real.log_inv]
  have h2u : 2 * u ≤ -Real.log (1 - p) := hlog_eq ▸ two_mul_le_dkwLogOdds hu0.le hu1
  have heps_lt : ε < u := by
    have h1 : ε * (2 - p) < p := by linarith
    exact (lt_div_iff₀ h2p).mpr h1
  have hp_mul : p * (1 + ε) < 2 * u := by
    have h1 : 1 + ε < 2 / (2 - p) := by
      have : 1 + u = 2 / (2 - p) := by
        dsimp [u]
        have : 2 - p ≠ 0 := h2p.ne'
        field_simp
        ring
      linarith
    calc
      p * (1 + ε) < p * (2 / (2 - p)) := mul_lt_mul_of_pos_left h1 hp0
      _ = 2 * u := by dsimp [u]; ring
  have hval : dkwGDeriv ε p 0 = Real.log (1 - p) + p * (1 + ε) := by
    simp [dkwGDeriv]
  linarith

private lemma dkwG_half_le_dkwG {ε p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hphi : dkwPhi p = ε) (hε0 : 0 < ε) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    dkwG ε p (1 / 2) ≤ dkwG ε p s := by
  have hpe := le_two_mul_of_dkwPhi_eq hp0 hp1 hphi
  have hgp0 := dkwGDeriv_half_eq_zero hp0 hp1 hphi
  have hderiv_nonpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), dkwGDeriv ε p x ≤ 0 := by
    intro x hx
    let N0 : ℝ := 2 * ε - p - p * ε
    let N1 : ℝ := p * ε
    have hN1 : 0 < N1 := mul_pos hp0 hε0
    have hN_lin : ∀ t : ℝ, (1 - t) * (2 * (1 - p) * ε - p) + p * ε =
        (1 - t) * N0 + t * N1 := fun t ↦ by
      dsimp [N0, N1]
      ring
    by_cases hN0 : 0 ≤ N0
    · have hmon : MonotoneOn (dkwGDeriv ε p) (Set.Icc 0 (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          ((continuousOn_dkwGDeriv hp0).mono fun y hy ↦ ⟨hy.1, hy.2.trans_lt (by norm_num)⟩)
          ?_ ?_
        · intro y hy
          rw [interior_Icc] at hy
          exact (hasDerivAt_dkwGDeriv hp0 hy.1 (hy.2.trans (by norm_num))).differentiableAt
            |>.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          have hy1 : y < 1 := hy.2.trans (by norm_num)
          rw [(hasDerivAt_dkwGDeriv hp0 hy.1 hy1).deriv, hN_lin]
          have hnum : 0 ≤ (1 - y) * N0 + y * N1 := by
            have h1y : 0 ≤ 1 - y := by linarith
            exact add_nonneg (mul_nonneg h1y hN0) (mul_nonneg hy.1.le hN1.le)
          exact div_nonneg (mul_nonneg hp0.le hnum) (by positivity)
      exact (hmon hx ⟨by norm_num, le_rfl⟩ hx.2).trans_eq hgp0
    · push Not at hN0
      let s0 : ℝ := -N0 / (N1 - N0)
      have hden0 : 0 < N1 - N0 := by linarith
      have hs0_pos : 0 < s0 := div_pos (neg_pos.mpr hN0) hden0
      have hs0_le : s0 ≤ 1 / 2 := by
        rw [div_le_iff₀ hden0]
        dsimp [N0, N1]
        linarith
      have hgp_zero : dkwGDeriv ε p 0 ≤ 0 := dkwGDeriv_zero_nonpos hp0 hp1 hN0
      have hN_fac : ∀ t : ℝ, (1 - t) * N0 + t * N1 = (N1 - N0) * (t - s0) := fun t ↦ by
        dsimp [s0]
        have hne : N1 - N0 ≠ 0 := hden0.ne'
        field_simp
        ring
      rcases le_or_gt x s0 with hxs0 | hxs0
      · have hant : AntitoneOn (dkwGDeriv ε p) (Set.Icc 0 s0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s0)
            ((continuousOn_dkwGDeriv hp0).mono fun y hy ↦
              ⟨hy.1, (hy.2.trans hs0_le).trans_lt (by norm_num)⟩)
            ?_ ?_
          · intro y hy
            rw [interior_Icc] at hy
            have hy1 : y < 1 := (hy.2.le.trans hs0_le).trans_lt (by norm_num)
            exact (hasDerivAt_dkwGDeriv hp0 hy.1 hy1).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [interior_Icc] at hy
            have hy1 : y < 1 := (hy.2.le.trans hs0_le).trans_lt (by norm_num)
            rw [(hasDerivAt_dkwGDeriv hp0 hy.1 hy1).deriv, hN_lin, hN_fac]
            have hnum : p * ((N1 - N0) * (y - s0)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hp0.le
                (mul_nonpos_of_nonneg_of_nonpos hden0.le (by linarith [hy.2]))
            exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
        exact (hant ⟨le_rfl, hs0_pos.le⟩ ⟨hx.1, hxs0⟩ hx.1).trans hgp_zero
      · have hmon : MonotoneOn (dkwGDeriv ε p) (Set.Icc s0 (1 / 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc s0 (1 / 2))
            ((continuousOn_dkwGDeriv hp0).mono fun y hy ↦
              ⟨hs0_pos.le.trans hy.1, hy.2.trans_lt (by norm_num)⟩)
            ?_ ?_
          · intro y hy
            rw [interior_Icc] at hy
            exact (hasDerivAt_dkwGDeriv hp0 (hs0_pos.trans hy.1)
              (hy.2.trans (by norm_num))).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [interior_Icc] at hy
            have hy1 : y < 1 := hy.2.trans (by norm_num)
            rw [(hasDerivAt_dkwGDeriv hp0 (hs0_pos.trans hy.1) hy1).deriv, hN_lin, hN_fac]
            have hnum : 0 ≤ (N1 - N0) * (y - s0) :=
              mul_nonneg hden0.le (by linarith [hy.1])
            exact div_nonneg (mul_nonneg hp0.le hnum) (by positivity)
        exact (hmon ⟨hxs0.le, hx.2⟩ ⟨hs0_le, le_rfl⟩ hx.2).trans_eq hgp0
  rcases le_or_gt s (1 / 2) with hs | hs
  · have hant : AntitoneOn (dkwG ε p) (Set.Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
        ((continuousOn_dkwG hp0).mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt (by norm_num)⟩) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_dkwG hp0 hx.1 (hx.2.trans (by norm_num))).differentiableAt
          |>.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_dkwG hp0 hx.1 (hx.2.trans (by norm_num))).deriv]
        exact hderiv_nonpos x ⟨hx.1.le, hx.2.le⟩
    exact hant ⟨hs0, hs⟩ ⟨by norm_num, le_rfl⟩ hs
  · have hderiv_nonneg : ∀ x ∈ Set.Ico (1 / 2 : ℝ) 1, 0 ≤ dkwGDeriv ε p x := by
      have hmon : MonotoneOn (dkwGDeriv ε p) (Set.Ico (1 / 2) 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2) 1)
          ((continuousOn_dkwGDeriv hp0).mono fun x hx ↦
            ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, hx.2⟩) ?_ ?_
        · intro x hx
          rw [interior_Ico] at hx
          exact (hasDerivAt_dkwGDeriv hp0 (lt_trans (by norm_num) hx.1) hx.2).differentiableAt
            |>.differentiableWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          rw [(hasDerivAt_dkwGDeriv hp0 (lt_trans (by norm_num) hx.1) hx.2).deriv]
          have hdecomp :
              (1 - x) * (2 * (1 - p) * ε - p) + p * ε =
                2 * (1 - x) * (ε - p / 2) + (2 * x - 1) * (p * ε) := by ring
          rw [hdecomp]
          have h1x : 0 ≤ 1 - x := by linarith [hx.2]
          have hx_half : 0 ≤ 2 * x - 1 := by linarith [hx.1]
          have hep : 0 ≤ ε - p / 2 := by linarith
          have hnum : 0 ≤ 2 * (1 - x) * (ε - p / 2) + (2 * x - 1) * (p * ε) :=
            add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1x) hep)
              (mul_nonneg hx_half (mul_nonneg hp0.le hε0.le))
          exact div_nonneg (mul_nonneg hp0.le hnum) (by positivity)
      intro x hx
      exact hgp0.symm.trans_le (hmon ⟨le_rfl, by norm_num⟩ hx hx.1)
    have hmon : MonotoneOn (dkwG ε p) (Set.Ico (1 / 2) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2) 1)
        ((continuousOn_dkwG hp0).mono fun x hx ↦
          ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, hx.2⟩) ?_ ?_
      · intro x hx
        rw [interior_Ico] at hx
        exact (hasDerivAt_dkwG hp0 (lt_trans (by norm_num) hx.1) hx.2).differentiableAt
          |>.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hasDerivAt_dkwG hp0 (lt_trans (by norm_num) hx.1) hx.2).deriv]
        exact hderiv_nonneg x ⟨hx.1.le, hx.2⟩
    exact hmon ⟨le_rfl, by norm_num⟩ ⟨hs.le, hs1⟩ hs.le

private lemma dkwG_half_sub_two_sq_eq_dkwH {p : ℝ} (hp1 : p < 1) (hp0 : -1 < p) :
    dkwG (dkwPhi p) p (1 / 2) - 2 * dkwPhi p ^ 2 = dkwH p := by
  have heq : 1 + p * (1 / 2) / (1 - (1 / 2 : ℝ)) = 1 + p := by ring
  have h1m : 1 - p ≠ 0 := by linarith
  have h1p : 1 + p ≠ 0 := by linarith
  have hlog_prod : Real.log (1 - p ^ 2) = Real.log (1 - p) + Real.log (1 + p) := by
    rw [show 1 - p ^ 2 = (1 - p) * (1 + p) by ring, Real.log_mul h1m h1p]
  rw [dkwG, heq, dkwH, dkwLogOdds_eq_sub hp0 hp1, hlog_prod]
  ring

private lemma tendsto_dkwH_nhdsGT_zero : Tendsto dkwH (𝓝[>] 0) (𝓝 0) := by
  have hL0 : HasDerivAt dkwLogOdds 2 0 := by
    have h := hasDerivAt_dkwLogOdds (p := 0) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hslope : Tendsto (slope dkwLogOdds 0) (𝓝[>] 0) (𝓝 2) :=
    hL0.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have hdiv : Tendsto (fun p : ℝ ↦ dkwLogOdds p / p) (𝓝[>] 0) (𝓝 2) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp [slope, dkwLogOdds, div_eq_inv_mul]
  have hPhi : Tendsto dkwPhi (𝓝[>] 0) (𝓝 0) := by
    have hfac : Tendsto (fun p : ℝ ↦ (1 + p) / 4) (𝓝[>] 0) (𝓝 ((1 + 0) / 4)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id).div_const 4).mono_left
        nhdsWithin_le_nhds
    have h1 : Tendsto (fun p : ℝ ↦ ((1 + p) / 4) * (dkwLogOdds p / p) - 1 / 2)
        (𝓝[>] 0) (𝓝 (((1 + 0) / 4) * 2 - 1 / 2)) :=
      (hfac.mul hdiv).sub tendsto_const_nhds
    have heq_norm : ((1 + (0 : ℝ)) / 4) * 2 - 1 / 2 = 0 := by norm_num
    rw [heq_norm] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : p ≠ 0 := ne_of_gt hp
    rw [dkwPhi]
    field_simp
  have hL_lim : Tendsto dkwLogOdds (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt dkwLogOdds 0 :=
      (hasDerivAt_dkwLogOdds (p := 0) (by norm_num) (by norm_num)).continuousAt
    simpa [dkwLogOdds] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlog_sq : Tendsto (fun p : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - p ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun p : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - p ^ 2)) 0 :=
      continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).log (by norm_num))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htarget : Tendsto dkwH (𝓝[>] 0) (𝓝 (0 + 0 * 0 - 2 * 0 ^ 2)) :=
    (hlog_sq.add (hPhi.mul hL_lim)).sub (tendsto_const_nhds.mul (hPhi.pow 2))
  simpa using htarget

private lemma dkwH_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ dkwH p := by
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt dkwH ((dkwLogOdds x - 2 * x) ^ 2 / (4 * x ^ 3)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd_sq : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log (1 - t ^ 2))
        (-x / (1 - x ^ 2)) x := by
      have hd1 : HasDerivAt (fun t ↦ 1 - t ^ 2) (-2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
      have hd2 := (hd1.log hx2).const_mul (1 / 2 : ℝ)
      have heq : (1 / 2 : ℝ) * (-2 * x / (1 - x ^ 2)) = -x / (1 - x ^ 2) := by field_simp
      rwa [heq] at hd2
    have hd_L := hasDerivAt_dkwLogOdds (by linarith [hx.1]) hx.2
    have hd_fac : HasDerivAt (fun t ↦ (1 + t) / (4 * t)) (-1 / (4 * x ^ 2)) x := by
      have hd1 : HasDerivAt (fun t ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
      have hd2 : HasDerivAt (fun t ↦ 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
      have hdq := hd1.fun_div hd2 (mul_ne_zero (by norm_num) hx0)
      have heq : (1 * (4 * x) - (1 + x) * 4) / (4 * x) ^ 2 = -1 / (4 * x ^ 2) := by
        field_simp
        ring
      rwa [heq] at hdq
    have hd_phi : HasDerivAt dkwPhi
        ((-1 / (4 * x ^ 2)) * dkwLogOdds x + ((1 + x) / (4 * x)) * (2 / (1 - x ^ 2))) x :=
      (hd_fac.fun_mul hd_L).sub_const (1 / 2)
    have hd_all : HasDerivAt dkwH ((dkwLogOdds x - 2 * x) ^ 2 / (4 * x ^ 3)) x := by
      have hd := (hd_sq.fun_add (hd_phi.fun_mul hd_L)).fun_sub ((hd_phi.fun_pow 2).const_mul 2)
      refine hd.congr_deriv ?_
      have h2_1 : ((2 : ℕ) : ℝ) * dkwPhi x ^ (2 - 1) = 2 * dkwPhi x := by norm_num
      rw [h2_1, dkwPhi]
      field_simp
      ring
    exact hd_all
  have hmono : MonotoneOn dkwH (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hderiv x hx).deriv]
      have hx0 : 0 < x := hx.1
      exact div_nonneg (sq_nonneg _) (by positivity)
  have hle : ∀ᶠ q in 𝓝[>] 0, dkwH q ≤ dkwH p := by
    filter_upwards [Ioo_mem_nhdsGT hp0] with q hq
    exact hmono ⟨hq.1, hq.2.trans hp1⟩ ⟨hp0, hp1⟩ hq.2.le
  exact le_of_tendsto tendsto_dkwH_nhdsGT_zero hle

/-- **Parametric martingale exponent inequality**: for every `ε ∈ (0, 1)`, there exists a tilt
parameter `p ∈ (0, 1)` such that
`(s - ε) * log (1 - p) + (1 - s + ε) * log (1 + p * s / (1 - s)) ≥ 2 * ε ^ 2`
for all `s ∈ [0, 1)`. -/
theorem exists_dkw_martingale_exponent {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s ∈ Set.Ico (0 : ℝ) 1,
        2 * ε ^ 2 ≤
          (s - ε) * Real.log (1 - p) + (1 - s + ε) * Real.log (1 + p * s / (1 - s)) := by
  obtain ⟨p, hp, hphi⟩ := exists_dkwPhi_eq hε0 hε1
  refine ⟨p, hp, fun s hs ↦ ?_⟩
  have h1 := dkwH_nonneg hp.1 hp.2
  have h2 := dkwG_half_sub_two_sq_eq_dkwH hp.2 (by linarith [hp.1])
  have h3 := dkwG_half_le_dkwG hp.1 hp.2 hphi hε0 hs.1 hs.2
  rw [hphi] at h2
  change 2 * ε ^ 2 ≤ dkwG ε p s
  linarith

end ProbabilityTheory
