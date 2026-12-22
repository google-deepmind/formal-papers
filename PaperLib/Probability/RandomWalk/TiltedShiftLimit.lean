module

public import PaperLib.Probability.BranchingProcess.Semigroup
public import PaperLib.Probability.RandomWalk.TiltedGenFun
import PaperLib.Probability.RandomWalk.TiltedLocalLimit
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Shifted Step-Count Stability and Local Limit Corollaries on `ℕ`

This module establishes $O(1 / n)$ saddlepoint shift stability, uniform upper bounds on the lower
deviation window $-k_n \le z \le 0$, exact local limit asymptotics at shifted step count
$n - k_n - r$, and a concrete non-vacuity witness in the sublinear regime $k_n \to \infty$,
$k_n / n \to 0$:

- `ProbabilityTheory.saddlepoint_shift_ratio`: $|b_{n,r} / b_n - 1| = O(1 / n)$ when
  $m_\eta(b_{n,r}) = k_n / (n - k_n - r)$ and $m_\eta(b_n) = k_n / (n - k_n)$.
- `ProbabilityTheory.eventually_iidWalk_prob_shift_le`: uniform upper bound
  $\mathbb{P}(\sum_{i < n - k_n - r} X_i = k_n + z) \le
  \frac{C}{\sqrt{k_n}} \frac{G_\eta(b_n)^{n - k_n - r}}{b_n^{k_n + z}}$ for $-k_n \le z \le 0$.
- `ProbabilityTheory.tendsto_iidWalk_prob_shift_asymp`: exact local limit asymptotic
  $\mathbb{P}(\sum_{i < n - k_n - r} X_i = k_n - s) \sim
  \frac{1}{\sqrt{2\pi k_n}} \frac{G_\eta(b_n)^{n - k_n - r}}{b_n^{k_n - s}}$
  for fixed $s \in \mathbb{Z}$.
- `ProbabilityTheory.binaryOffspringMeasure_sublinear_witness`: non-vacuity witness on the binary
  offspring law $\frac{1}{4}\delta_0 + \frac{1}{2}\delta_1 + \frac{1}{4}\delta_2$ with
  $k_n = \lfloor \sqrt{n} \rfloor$.

## Main declarations

- `ProbabilityTheory.saddlepoint_shift_ratio`: $O(1 / n)$ stability of the saddlepoint under an
  $O(1)$ shift $r$ in the step count.
- `ProbabilityTheory.eventually_iidWalk_prob_shift_le`: uniform upper bound at shifted step count
  $n - k_n - r$ across $-k_n \le z \le 0$.
- `ProbabilityTheory.tendsto_iidWalk_prob_shift_asymp`: exact local limit asymptotics at shifted
  step count $n - k_n - r$ and target $k_n - s$.
- `ProbabilityTheory.binaryOffspringMeasure_sublinear_witness`: non-vacuity witness on the binary
  offspring law with $k_n = \lfloor \sqrt{n} \rfloor$.

## References

* Vanessa Dan, *On the degree distribution of large tentacular Bienaymé-Galton-Watson trees*,
  arXiv:2607.14792 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Topology

/-! ### Shifted step-count stability and local limit corollaries -/

section Corollaries

private lemma tendsto_saddlepoint_zero_of_shift (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) {b_r : ℕ → ℝ} (r : ℕ)
    (hbr : ∀ᶠ n in atTop,
      0 < b_r n ∧ b_r n < 1 ∧
        natTiltLogDeriv η (b_r n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ) - (r : ℝ))) :
    Tendsto b_r atTop (𝓝 0) := by
  have hm_lim : Tendsto (fun n ↦ natTiltLogDeriv η (b_r n)) atTop (𝓝 0) := by
    have hratio := hk_sub.div (((tendsto_const_nhds (x := (1 : ℝ))).sub hk_sub).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (r : ℝ) / (n : ℝ)) atTop (𝓝 0))) (by norm_num)
    rw [sub_zero, sub_zero, zero_div] at hratio; refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hbr] with n hn ⟨_, _, hbeq⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [Pi.div_apply]; rw [hbeq]; field_simp [hn_pos.ne']
  rw [tendsto_order]; refine ⟨fun a ha ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hbr] with n ⟨hb0, _, _⟩; linarith
  · set x₀ := min (ε / 2) (1 / 2)
    have hx₀_pos : 0 < x₀ := by positivity
    have hx₀_lt1 : x₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hm_pos : 0 < natTiltLogDeriv η x₀ := by
      rw [← natTiltLogDeriv_zero η]
      exact strictMonoOn_natTiltLogDeriv η h0 h1 ⟨le_rfl, zero_lt_one⟩ ⟨hx₀_pos.le, hx₀_lt1⟩ hx₀_pos
    filter_upwards [hbr, hm_lim.eventually (gt_mem_nhds hm_pos)] with n ⟨hb0, hb1, _⟩ hlt
    have hlt_x₀ : b_r n < x₀ := by
      by_contra hge; push Not at hge
      have hmono := (strictMonoOn_natTiltLogDeriv η h0 h1).le_iff_le
        ⟨hx₀_pos.le, hx₀_lt1⟩ ⟨hb0.le, hb1⟩ |>.mpr hge
      linarith
    have hx₀_le : x₀ ≤ ε / 2 := min_le_left _ _; linarith

/-- Stability of the saddlepoint under an $O(1)$ shift $r$ in the step count:
$|b_{n,r} / b_n - 1| = O(1 / n)$. -/
theorem saddlepoint_shift_ratio (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b b_r : ℕ → ℝ} (r : ℕ)
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)))
    (hbr : ∀ᶠ n in atTop,
      0 < b_r n ∧ b_r n < 1 ∧
        natTiltLogDeriv η (b_r n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ) - (r : ℝ))) :
    ∃ C > 0, ∀ᶠ n in atTop, |b_r n / b n - 1| ≤ C / (n : ℝ) := by
  have hb0_lim := tendsto_saddlepoint_zero η h0 h1 hk_sub hk_top hb
  have hbr0_lim := tendsto_saddlepoint_zero_of_shift η h0 h1 hk_sub r hbr
  have hb_asymp := tendsto_saddlepoint_div η h0 h1 hk_sub hk_top hb
  have hc_pos : 0 < η.real {1} / η.real {0} := div_pos h1 h0
  set d_lo := (η.real {1} / η.real {0}) / 2
  have hd_lo_pos : 0 < d_lo := by positivity
  have hc_cont := continuousWithinAt_deriv_natTiltLogDeriv_zero η h0
  rw [ContinuousWithinAt, (hasDerivAt_natTiltLogDeriv_zero η h0).deriv,
    Metric.tendsto_nhdsWithin_nhds] at hc_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hc_cont d_lo (by dsimp [d_lo]; linarith)
  set η₀ := min δ₀ (1 / 2)
  have hη₀_pos : 0 < η₀ := by positivity
  have hderiv_ge : ∀ x : ℝ, 0 ≤ x → x < η₀ → d_lo ≤ deriv (natTiltLogDeriv η) x := by
    intro x hx0 hxη; by_cases hx_eq : x = 0
    · subst hx_eq; rw [(hasDerivAt_natTiltLogDeriv_zero η h0).deriv]; dsimp [d_lo]; linarith
    · have hdist : dist x 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]; exact lt_of_lt_of_le hxη (min_le_left _ _)
      have hclose := hδ₀ ⟨hx0, lt_of_lt_of_le hxη (le_trans (min_le_right _ _) (by norm_num))⟩ hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hclose; dsimp [d_lo] at hclose ⊢; linarith
  set C := (8 * ((r : ℝ) + 1)) / (d_lo * ((1 / 2) * (η.real {0} / η.real {1})))
  have hr_div_lim : Tendsto (fun n : ℕ ↦ (r : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hb, hbr, eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1,
    hk_sub.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hr_div_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hb0_lim.eventually (gt_mem_nhds hη₀_pos), hbr0_lim.eventually (gt_mem_nhds hη₀_pos),
    hb_asymp.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
    n ⟨hb0, hb1, hbeq⟩ ⟨hbr0, hbr1, hbreq⟩ hn hk1 hk_small hr_small hb_small hbr_small hb_lo
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
  have hkn_lt : (k n : ℝ) < (n : ℝ) / 4 := by rw [div_lt_iff₀ hn_pos] at hk_small; linarith
  have hr_lt : (r : ℝ) < (n : ℝ) / 4 := by rw [div_lt_iff₀ hn_pos] at hr_small; linarith
  have hsub1_ge : (n : ℝ) / 2 ≤ (n : ℝ) - (k n : ℝ) := by linarith
  have hsub2_ge : (n : ℝ) / 2 ≤ (n : ℝ) - (k n : ℝ) - (r : ℝ) := by linarith
  have hsub1_pos : 0 < (n : ℝ) - (k n : ℝ) := by linarith
  have hsub2_pos : 0 < (n : ℝ) - (k n : ℝ) - (r : ℝ) := by linarith
  have hm_diff : |natTiltLogDeriv η (b_r n) - natTiltLogDeriv η (b n)| ≤
      4 * (r : ℝ) * (k n : ℝ) / (n : ℝ) ^ 2 := by
    rw [hbreq, hbeq,
      show (k n : ℝ) / ((n : ℝ) - (k n : ℝ) - (r : ℝ)) - (k n : ℝ) / ((n : ℝ) - (k n : ℝ)) =
        (k n : ℝ) * (r : ℝ) / (((n : ℝ) - (k n : ℝ) - (r : ℝ)) * ((n : ℝ) - (k n : ℝ))) by
        field_simp [hsub1_pos.ne', hsub2_pos.ne']; ring,
      abs_of_nonneg (by positivity)]
    calc (k n : ℝ) * (r : ℝ) / (((n : ℝ) - (k n : ℝ) - (r : ℝ)) * ((n : ℝ) - (k n : ℝ)))
        ≤ (k n : ℝ) * (r : ℝ) / (((n : ℝ) / 2) * ((n : ℝ) / 2)) := by gcongr
      _ = 4 * (r : ℝ) * (k n : ℝ) / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
  have hmvt : d_lo * |b_r n - b n| ≤ |natTiltLogDeriv η (b_r n) - natTiltLogDeriv η (b n)| := by
    rcases lt_trichotomy (b n) (b_r n) with hlt | heq | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (natTiltLogDeriv η)
        (deriv (natTiltLogDeriv η)) hlt
        (fun x hx ↦ (hasDerivAt_natTiltLogDeriv η h0 (lt_of_lt_of_le hb0 hx.1).le
          (lt_of_le_of_lt hx.2 hbr1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          have hd := hasDerivAt_natTiltLogDeriv η h0 (lt_trans hb0 hx.1).le (lt_trans hx.2 hbr1)
          exact hd.deriv.symm ▸ hd)
      have hξ_ge := hderiv_ge ξ (le_trans hb0.le hξ.1.le) (lt_trans hξ.2 hbr_small)
      have hsub_pos : 0 < b_r n - b n := sub_pos.mpr hlt
      have heq_m : natTiltLogDeriv η (b_r n) - natTiltLogDeriv η (b n) =
          deriv (natTiltLogDeriv η) ξ * (b_r n - b n) := by
        rw [eq_div_iff hsub_pos.ne'] at hslope; linarith
      rw [heq_m, abs_mul, abs_of_pos (lt_of_lt_of_le hd_lo_pos hξ_ge), abs_of_pos hsub_pos]
      exact mul_le_mul_of_nonneg_right hξ_ge hsub_pos.le
    · rw [heq, sub_self, sub_self, abs_zero, mul_zero]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (natTiltLogDeriv η)
        (deriv (natTiltLogDeriv η)) hgt
        (fun x hx ↦ (hasDerivAt_natTiltLogDeriv η h0 (lt_of_lt_of_le hbr0 hx.1).le
          (lt_of_le_of_lt hx.2 hb1)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          have hd := hasDerivAt_natTiltLogDeriv η h0 (lt_trans hbr0 hx.1).le (lt_trans hx.2 hb1)
          exact hd.deriv.symm ▸ hd)
      have hξ_ge := hderiv_ge ξ (le_trans hbr0.le hξ.1.le) (lt_trans hξ.2 hb_small)
      have hsub_pos : 0 < b n - b_r n := sub_pos.mpr hgt
      have heq_m : natTiltLogDeriv η (b n) - natTiltLogDeriv η (b_r n) =
          deriv (natTiltLogDeriv η) ξ * (b n - b_r n) := by
        rw [eq_div_iff hsub_pos.ne'] at hslope; linarith
      rw [abs_sub_comm (b_r n) (b n), abs_sub_comm (natTiltLogDeriv η (b_r n)) _, heq_m, abs_mul,
        abs_of_pos (lt_of_lt_of_le hd_lo_pos hξ_ge), abs_of_pos hsub_pos]
      exact mul_le_mul_of_nonneg_right hξ_ge hsub_pos.le
  have hb_ge : ((1 / 2) * (η.real {0} / η.real {1})) * ((k n : ℝ) / (n : ℝ)) ≤ b n := by
    rw [lt_div_iff₀ (by positivity : 0 < ((k n : ℝ) / (n : ℝ)) * (η.real {0} / η.real {1}))]
      at hb_lo
    linarith
  have hrel : |b_r n / b n - 1| = |b_r n - b n| / b n := by
    rw [show b_r n / b n - 1 = (b_r n - b n) / b n by field_simp [hb0.ne'], abs_div, abs_of_pos hb0]
  rw [hrel, div_le_iff₀ hb0]
  calc |b_r n - b n| ≤ |natTiltLogDeriv η (b_r n) - natTiltLogDeriv η (b n)| / d_lo := by
        rw [le_div_iff₀ hd_lo_pos]; linarith
    _ ≤ (4 * (r : ℝ) * (k n : ℝ) / (n : ℝ) ^ 2) / d_lo := by gcongr
    _ ≤ (8 * ((r : ℝ) + 1) * (k n : ℝ) / (n : ℝ) ^ 2) / d_lo :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (by linarith [Nat.cast_nonneg (α := ℝ) r]) (Nat.cast_nonneg _))
            (sq_nonneg _))
          hd_lo_pos.le
    _ = (C / (n : ℝ)) * (((1 / 2) * (η.real {0} / η.real {1})) * ((k n : ℝ) / (n : ℝ))) := by
        dsimp [C]; field_simp [hn_pos.ne', hd_lo_pos.ne', h0.ne', h1.ne']
    _ ≤ (C / (n : ℝ)) * b n := by gcongr

private lemma shifted_sublinear_params {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) (r : ℕ) :
    Tendsto (fun n' ↦ (k (n' + r) : ℝ) / (n' : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n' ↦ k (n' + r)) atTop atTop := by
  refine ⟨?_, hk_top.comp (tendsto_add_atTop_nat r)⟩
  have h1 := (hk_sub.comp (tendsto_add_atTop_nat r)).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n' : ℕ ↦ (r : ℝ) / (n' : ℝ)) atTop (𝓝 0)))
  rw [add_zero, zero_mul] at h1; refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n' hn'
  have hn'_pos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'
  dsimp [Function.comp_apply]; push_cast
  field_simp [hn'_pos.ne', (by positivity : ((n' : ℝ) + (r : ℝ)) ≠ 0)]

private lemma exists_shifted_saddlepoint (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) (r : ℕ) :
    ∃ b_r : ℕ → ℝ, ∀ᶠ n in atTop,
      0 < b_r n ∧ b_r n < 1 ∧
        natTiltLogDeriv η (b_r n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ) - (r : ℝ)) := by
  obtain ⟨hk'_sub, hk'_top⟩ := shifted_sublinear_params hk_sub hk_top r
  obtain ⟨b', hb'⟩ := exists_eventually_saddlepoint η h0 h1 hk'_sub hk'_top
  refine ⟨fun n ↦ b' (n - r), ?_⟩
  filter_upwards [eventually_ge_atTop r, (tendsto_sub_atTop_nat r).eventually hb'] with n hnr hbn'
  rw [Nat.sub_add_cancel hnr, Nat.cast_sub hnr, sub_right_comm] at hbn'; exact hbn'

private lemma eventually_tilt_ratio_bounds (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1}) {k : ℕ → ℕ}
    (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b b_r : ℕ → ℝ} (r : ℕ) (s_abs : ℕ)
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ)))
    (hbr : ∀ᶠ n in atTop,
      0 < b_r n ∧ b_r n < 1 ∧
        natTiltLogDeriv η (b_r n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ) - (r : ℝ))) :
    Tendsto (fun n ↦ (natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r)) atTop (𝓝 1) ∧
    (∀ᶠ n in atTop, ∀ m_exp : ℕ, m_exp ≤ k n + s_abs →
      (b n / b_r n) ^ m_exp ≤ Real.exp (1 : ℝ)) ∧
    Tendsto (fun n ↦ (b n / b_r n) ^ (k n + s_abs)) atTop (𝓝 1) := by
  obtain ⟨C₁, hC₁_pos, hratio⟩ := saddlepoint_shift_ratio η h0 h1 hk_sub hk_top r hb hbr
  have hb0_lim := tendsto_saddlepoint_zero η h0 h1 hk_sub hk_top hb
  have hbr0_lim := tendsto_saddlepoint_zero_of_shift η h0 h1 hk_sub r hbr
  have hb_asymp := tendsto_saddlepoint_div η h0 h1 hk_sub hk_top hb
  set M_G := natGenFunDeriv η (1 / 2)
  have hM_G_pos : 0 < M_G := by
    have hle : natGenFunDeriv η 0 ≤ natGenFunDeriv η (1 / 2) :=
      monotoneOn_natGenFunDeriv η ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [natGenFunDeriv_zero] at hle; dsimp [M_G]; linarith
  set C_G := 2 * M_G * (η.real {0} / η.real {1}) * C₁ / η.real {0}
  have hC_G_pos : 0 < C_G := by positivity
  have hCG_lim : Tendsto (fun n : ℕ ↦ C_G * ((k n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hk_sub.const_mul C_G
  have h_gen_asymp :
      Tendsto (fun n ↦ (natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r)) atTop (𝓝 1) := by
    have hlo_lim : Tendsto (fun n : ℕ ↦ 1 - C_G * ((k n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hCG_lim
    have hhi_lim : Tendsto (fun n : ℕ ↦ Real.exp (C_G * ((k n : ℝ) / (n : ℝ)))) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hCG_lim; rw [Real.exp_zero] at h; exact h
    have h_gen_bounds : ∀ᶠ n in atTop,
        1 - C_G * ((k n : ℝ) / (n : ℝ)) ≤
          (natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r) ∧
        (natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r) ≤
          Real.exp (C_G * ((k n : ℝ) / (n : ℝ))) := by
      filter_upwards [hb, hbr, hratio, eventually_gt_atTop 0, hk_top.eventually_ge_atTop 1,
        hb0_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hbr0_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
        hb_asymp.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        hCG_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
        n ⟨hb0, hb1, _⟩ ⟨hbr0, hbr1, _⟩ hr_n hn hk1 hb12 hbr12 hb_hi hCG_small
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
      have hG_pos : 0 < natGenFun η (b n) := natGenFun_pos η h0 hb0.le hb1
      have hG_ge : η.real {0} ≤ natGenFun η (b n) := by
        rw [← natGenFun_zero η]
        exact monotoneOn_natGenFun η ⟨le_rfl, zero_le_one⟩ ⟨hb0.le, hb1.le⟩ hb0.le
      have hG_diff : |natGenFun η (b_r n) - natGenFun η (b n)| ≤ M_G * |b_r n - b n| := by
        rcases lt_trichotomy (b n) (b_r n) with hlt | heq | hgt
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (natGenFun η) (natGenFunDeriv η) hlt
            (fun x hx ↦
              (hasDerivAt_natGenFun η
                ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
            (fun x hx ↦ hasDerivAt_natGenFun η ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          have hsub_pos : 0 < b_r n - b n := sub_pos.mpr hlt
          have heq_g : natGenFun η (b_r n) - natGenFun η (b n) =
              natGenFunDeriv η ξ * (b_r n - b n) := by
            rw [eq_div_iff hsub_pos.ne'] at hslope; linarith
          have hξ_le : natGenFunDeriv η ξ ≤ M_G :=
            monotoneOn_natGenFunDeriv η
              ⟨by linarith [hb0, hξ.1], by linarith [hξ.2, hbr12]⟩
              ⟨by norm_num, by norm_num⟩ (by linarith [hξ.2, hbr12])
          rw [heq_g, abs_mul,
            abs_of_nonneg (natGenFunDeriv_nonneg η (by linarith [hb0, hξ.1])),
            abs_of_pos hsub_pos]
          gcongr
        · rw [heq, sub_self, sub_self, abs_zero, mul_zero]
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (natGenFun η) (natGenFunDeriv η) hgt
            (fun x hx ↦
              (hasDerivAt_natGenFun η
                ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
            (fun x hx ↦ hasDerivAt_natGenFun η ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          have hsub_pos : 0 < b n - b_r n := sub_pos.mpr hgt
          have heq_g : natGenFun η (b n) - natGenFun η (b_r n) =
              natGenFunDeriv η ξ * (b n - b_r n) := by
            rw [eq_div_iff hsub_pos.ne'] at hslope; linarith
          have hξ_le : natGenFunDeriv η ξ ≤ M_G :=
            monotoneOn_natGenFunDeriv η
              ⟨by linarith [hbr0, hξ.1], by linarith [hξ.2, hb12]⟩
              ⟨by norm_num, by norm_num⟩ (by linarith [hξ.2, hb12])
          rw [abs_sub_comm (natGenFun η (b_r n)) _, abs_sub_comm (b_r n) _,
            heq_g, abs_mul,
            abs_of_nonneg (natGenFunDeriv_nonneg η (by linarith [hbr0, hξ.1])),
            abs_of_pos hsub_pos]
          gcongr
      have hb_le : b n ≤ 2 * (((k n : ℝ) / (n : ℝ)) * (η.real {0} / η.real {1})) := by
        rw [div_lt_iff₀ (by positivity : 0 < ((k n : ℝ) / (n : ℝ)) * (η.real {0} / η.real {1}))]
          at hb_hi
        linarith
      have hb_diff : |b_r n - b n| ≤ (C₁ / (n : ℝ)) * b n := by
        rw [show b_r n / b n - 1 = (b_r n - b n) / b n by field_simp [hb0.ne'],
          abs_div, abs_of_pos hb0, div_le_iff₀ hb0] at hr_n; exact hr_n
      have hG_rel : |natGenFun η (b_r n) / natGenFun η (b n) - 1| ≤
          C_G * (k n : ℝ) / (n : ℝ) ^ 2 := by
        rw [show natGenFun η (b_r n) / natGenFun η (b n) - 1 =
          (natGenFun η (b_r n) - natGenFun η (b n)) / natGenFun η (b n) by field_simp [hG_pos.ne'],
          abs_div, abs_of_pos hG_pos, div_le_iff₀ hG_pos]
        calc |natGenFun η (b_r n) - natGenFun η (b n)| ≤ M_G * |b_r n - b n| := hG_diff
          _ ≤ M_G * ((C₁ / (n : ℝ)) * b n) := by gcongr
          _ ≤ M_G * ((C₁ / (n : ℝ)) *
                (2 * (((k n : ℝ) / (n : ℝ)) * (η.real {0} / η.real {1})))) := by gcongr
          _ = (C_G * (k n : ℝ) / (n : ℝ) ^ 2) * η.real {0} := by
              dsimp [C_G]; field_simp [hn_pos.ne', h0.ne', h1.ne']
          _ ≤ (C_G * (k n : ℝ) / (n : ℝ) ^ 2) * natGenFun η (b n) := by gcongr
      have hstep_le : ((n - k n - r : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.sub_le _ _ |>.trans (Nat.sub_le _ _))
      have habs_b := abs_sub_le_iff.mp hG_rel
      have hprod : ((n - k n - r : ℕ) : ℝ) * (C_G * (k n : ℝ) / (n : ℝ) ^ 2) ≤
          C_G * ((k n : ℝ) / (n : ℝ)) := by
        calc ((n - k n - r : ℕ) : ℝ) * (C_G * (k n : ℝ) / (n : ℝ) ^ 2)
            ≤ (n : ℝ) * (C_G * (k n : ℝ) / (n : ℝ) ^ 2) := by gcongr
          _ = C_G * ((k n : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']
      refine ⟨?_, ?_⟩
      · have hbase_ge : 1 - C_G * (k n : ℝ) / (n : ℝ) ^ 2 ≤
            natGenFun η (b_r n) / natGenFun η (b n) := by linarith
        have hbase_nn : 0 ≤ 1 - C_G * (k n : ℝ) / (n : ℝ) ^ 2 := by
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h1 : C_G * (k n : ℝ) / (n : ℝ) ^ 2 ≤ C_G * ((k n : ℝ) / (n : ℝ)) := by
            rw [mul_div_assoc, sq, div_mul_eq_div_div, ← mul_div_assoc]
            exact div_le_self (by positivity) hn_ge1
          linarith
        have hbern := one_add_mul_le_pow (a := -(C_G * (k n : ℝ) / (n : ℝ) ^ 2))
          (by linarith) (n - k n - r)
        have hbern' : 1 - ((n - k n - r : ℕ) : ℝ) * (C_G * (k n : ℝ) / (n : ℝ) ^ 2) ≤
            (1 - C_G * (k n : ℝ) / (n : ℝ) ^ 2) ^ (n - k n - r) := by
          ring_nf at hbern ⊢; linarith only [hbern]
        calc 1 - C_G * ((k n : ℝ) / (n : ℝ))
            ≤ 1 - ((n - k n - r : ℕ) : ℝ) * (C_G * (k n : ℝ) / (n : ℝ) ^ 2) := by linarith
          _ ≤ (1 - C_G * (k n : ℝ) / (n : ℝ) ^ 2) ^ (n - k n - r) := hbern'
          _ ≤ (natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r) :=
              pow_le_pow_left₀ hbase_nn hbase_ge _
      · have hbase_le : natGenFun η (b_r n) / natGenFun η (b n) ≤
            1 + C_G * (k n : ℝ) / (n : ℝ) ^ 2 := by linarith
        have hbase_nn : 0 ≤ natGenFun η (b_r n) / natGenFun η (b n) :=
          div_nonneg (natGenFun_nonneg η hbr0.le) hG_pos.le
        calc (natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r)
            ≤ (1 + C_G * (k n : ℝ) / (n : ℝ) ^ 2) ^ (n - k n - r) :=
              pow_le_pow_left₀ hbase_nn hbase_le _
          _ ≤ Real.exp (C_G * (k n : ℝ) / (n : ℝ) ^ 2) ^ (n - k n - r) :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (C_G * (k n : ℝ) / (n : ℝ) ^ 2)]) _
          _ = Real.exp (((n - k n - r : ℕ) : ℝ) * (C_G * (k n : ℝ) / (n : ℝ) ^ 2)) := by
              rw [← Real.exp_natCast_mul]
          _ ≤ Real.exp (C_G * ((k n : ℝ) / (n : ℝ))) := Real.exp_le_exp.mpr hprod
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
      (h_gen_bounds.mono fun _ h ↦ h.1) (h_gen_bounds.mono fun _ h ↦ h.2)
  have h_exp_prod : ∀ C_c : ℝ,
      Tendsto (fun n : ℕ ↦ C_c * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
    intro C_c
    have hsum : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 := hk_sub.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (s_abs : ℝ) / (n : ℝ)) atTop (𝓝 0))
      rw [add_zero] at h1; refine h1.congr' ?_; filter_upwards with n; ring
    simpa using hsum.const_mul C_c
  have hhi_exp :
      Tendsto (fun n : ℕ ↦ Real.exp ((2 * C₁) * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ))))
        atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (h_exp_prod (2 * C₁))
    rw [Real.exp_zero] at h; exact h
  have hlo_exp :
      Tendsto (fun n : ℕ ↦ Real.exp ((-4 * C₁) * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ))))
        atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp (h_exp_prod (-4 * C₁))
    rw [Real.exp_zero] at h; exact h
  have hC1_div_lim : Tendsto (fun n : ℕ ↦ C₁ / (n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hev_b : ∀ᶠ n in atTop,
      (∀ m_exp : ℕ, m_exp ≤ k n + s_abs → (b n / b_r n) ^ m_exp ≤ Real.exp (1 : ℝ)) ∧
      Real.exp ((-4 * C₁) * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ))) ≤
        (b n / b_r n) ^ (k n + s_abs) ∧
      (b n / b_r n) ^ (k n + s_abs) ≤
        Real.exp ((2 * C₁) * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ))) := by
    filter_upwards [hb, hbr, hratio, eventually_gt_atTop 0,
      hC1_div_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      (h_exp_prod (2 * C₁)).eventually (gt_mem_nhds zero_lt_one)] with
      n ⟨hb0, _, _⟩ ⟨hbr0, _, _⟩ hr_n hn hC1_quarter hC1_le1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set u := C₁ / (n : ℝ)
    have hu0 : 0 ≤ u := div_nonneg hC₁_pos.le hn_pos.le
    have hu_quarter : u < 1 / 4 := hC1_quarter
    have h2u : 2 * C₁ / (n : ℝ) = 2 * u := by dsimp [u]; ring
    have habs := abs_sub_le_iff.mp hr_n
    have hr_lo : (1 - u) * b n ≤ b_r n := by
      rw [← le_div_iff₀ hb0]; dsimp [u]; linarith
    have hr_hi : b_r n ≤ (1 + u) * b n := by
      rw [← div_le_iff₀ hb0]; dsimp [u]; linarith
    have hinv_hi : b n / b_r n ≤ 1 + 2 * u := by
      rw [div_le_iff₀ hbr0]
      nlinarith [mul_nonneg hb0.le (mul_nonneg hu0 (show 0 ≤ 1 - 2 * u by linarith))]
    have hinv_lo : 1 - 2 * u ≤ b n / b_r n := by
      rw [le_div_iff₀ hbr0]
      nlinarith [mul_nonneg hb0.le (mul_nonneg hu0 (show 0 ≤ 1 + 2 * u by linarith))]
    have h_pow_ub : ∀ (q : ℝ) (m_exp : ℕ), 0 ≤ q → q ≤ 1 + 2 * u → m_exp ≤ k n + s_abs →
        q ^ m_exp ≤ Real.exp ((2 * C₁) * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ))) := by
      intro q m_exp hq0 hq_le hm_le
      calc q ^ m_exp ≤ (1 + 2 * u) ^ m_exp := pow_le_pow_left₀ hq0 hq_le m_exp
        _ ≤ Real.exp (2 * u) ^ m_exp :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * u)]) m_exp
        _ = Real.exp ((m_exp : ℝ) * (2 * u)) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp ((2 * C₁) * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ))) := by
            rw [Real.exp_le_exp, ← h2u]
            have hm_cast : (m_exp : ℝ) ≤ (k n : ℝ) + (s_abs : ℝ) := by exact_mod_cast hm_le
            calc (m_exp : ℝ) * (2 * C₁ / (n : ℝ))
                ≤ ((k n : ℝ) + (s_abs : ℝ)) * (2 * C₁ / (n : ℝ)) := by gcongr
              _ = (2 * C₁) * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ)) := by ring
    have hexp_le_sub : Real.exp (-4 * u) ≤ 1 - 2 * u := by
      have h1 : 1 + 4 * u ≤ Real.exp (4 * u) := by linarith [Real.add_one_le_exp (4 * u)]
      have h2 : Real.exp (-4 * u) ≤ (1 + 4 * u)⁻¹ := by
        rw [show -4 * u = -(4 * u) by ring, Real.exp_neg]
        exact inv_anti₀ (by linarith) h1
      have h3 : (1 + 4 * u)⁻¹ ≤ 1 - 2 * u := by
        rw [inv_le_comm₀ (by linarith) (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg hu0 (show 0 ≤ 1 - 4 * u by linarith)]
      exact h2.trans h3
    refine ⟨fun m_exp hm_le ↦ le_trans (h_pow_ub _ m_exp (by positivity) hinv_hi hm_le)
        (Real.exp_le_exp.mpr hC1_le1.le), ?_,
      h_pow_ub _ _ (by positivity) hinv_hi le_rfl⟩
    calc Real.exp ((-4 * C₁) * (((k n : ℝ) + (s_abs : ℝ)) / (n : ℝ)))
        = Real.exp (((k n + s_abs : ℕ) : ℝ) * (-4 * u)) := by
            congr 1; dsimp [u]; push_cast; ring
      _ = Real.exp (-4 * u) ^ (k n + s_abs) := by rw [Real.exp_natCast_mul]
      _ ≤ (1 - 2 * u) ^ (k n + s_abs) := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le_sub _
      _ ≤ (b n / b_r n) ^ (k n + s_abs) := pow_le_pow_left₀ (by linarith) hinv_lo _
  exact ⟨h_gen_asymp, hev_b.mono fun _ h ↦ h.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_exp hhi_exp
      (hev_b.mono fun _ h ↦ h.2.1) (hev_b.mono fun _ h ↦ h.2.2)⟩

/-- Upper bound at shifted step count $n - k_n - r$ across the lower deviation window
$-k_n \le z \le 0$. -/
theorem eventually_iidWalk_prob_shift_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Measure ℕ} [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1})
    {X : ℕ → Ω → ℕ} (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) η P)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b : ℕ → ℝ} (r : ℕ)
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ z : ℤ, -(k n : ℤ) ≤ z → z ≤ 0 →
      P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = (k n + z).toNat} ≤
        C * (1 / Real.sqrt (k n)) *
          (natGenFun η (b n) ^ (n - k n - r) / b n ^ (k n + z).toNat) := by
  obtain ⟨b_r, hbr⟩ := exists_shifted_saddlepoint η h0 h1 hk_sub hk_top r
  obtain ⟨h_gen_asymp, hb_pow_le, _⟩ :=
    eventually_tilt_ratio_bounds η h0 h1 hk_sub hk_top r 0 hb hbr
  obtain ⟨hk'_sub, hk'_top⟩ := shifted_sublinear_params hk_sub hk_top r
  let k' : ℕ → ℕ := fun n' ↦ k (n' + r)
  let b' : ℕ → ℝ := fun n' ↦ b_r (n' + r)
  have hb' : ∀ᶠ n' in atTop, 0 < b' n' ∧ b' n' < 1 ∧
      natTiltLogDeriv η (b' n') = (k' n' : ℝ) / ((n' : ℝ) - (k' n' : ℝ)) := by
    filter_upwards [(tendsto_add_atTop_nat r).eventually hbr] with n' hbr'
    dsimp [b', k']
    rw [show ((n' + r : ℕ) : ℝ) - (k (n' + r) : ℝ) - (r : ℝ) = (n' : ℝ) - (k (n' + r) : ℝ) by
      push_cast; ring] at hbr'; exact hbr'
  have hllt := tendsto_uniform_iidWalk_prob_sub_gaussian h0 h1 hX_indep hX_law
    hk'_sub hk'_top hb' 1 zero_lt_one
  set C := 2 * Real.exp 1 * (1 / Real.sqrt (2 * Real.pi) + 1)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hb, hbr, eventually_ge_atTop r, hk_top.eventually_ge_atTop 1,
    (tendsto_sub_atTop_nat r).eventually hllt,
    h_gen_asymp.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hb_pow_le] with n ⟨hb0, hb1, _⟩ ⟨hbr0, hbr1, _⟩ hnr hk1 hllt_n hgen_lt2 hb_exp_le
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr hk_pos
  have hG_pos : 0 < natGenFun η (b n) := natGenFun_pos η h0 hb0.le hb1
  have hGr_pos : 0 < natGenFun η (b_r n) := natGenFun_pos η h0 hbr0.le hbr1
  have hsub_add : n - r + r = n := Nat.sub_add_cancel hnr
  have hsub_comm : n - k n - r = n - r - k n := Nat.sub_right_comm n (k n) r
  intro z hz_lo hz_hi; set s := (k n + z).toNat
  have hllt_z := hllt_n z (by rw [hsub_add]; exact hz_lo)
  dsimp [k', b'] at hllt_z; rw [hsub_add, ← hsub_comm] at hllt_z
  have hgauss_le : (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((z : ℝ) ^ 2 / (2 * (k n : ℝ)))) ≤
      1 / Real.sqrt (2 * Real.pi) := by
    have hexp_le : Real.exp (-((z : ℝ) ^ 2 / (2 * (k n : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg (sq_nonneg (z : ℝ))
          (mul_nonneg (by norm_num) (Nat.cast_nonneg _))))
    simpa using mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi))
  have hterm_le : Real.sqrt (k n) * (b_r n ^ s / natGenFun η (b_r n) ^ (n - k n - r)) *
      P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = s} ≤
        1 / Real.sqrt (2 * Real.pi) + 1 := by
    have := (abs_sub_le_iff.mp hllt_z.le).1; linarith
  have hprob_nn : 0 ≤ P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = s} := measureReal_nonneg
  have hgen_le : (natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r) ≤ 2 := hgen_lt2.le
  have hb_inv : (b n / b_r n) ^ s ≤ Real.exp 1 := hb_exp_le s (by omega)
  rw [show P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = s} =
      (1 / Real.sqrt (k n)) * ((natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r)) *
        ((b n / b_r n) ^ s) *
        (Real.sqrt (k n) * (b_r n ^ s / natGenFun η (b_r n) ^ (n - k n - r)) *
          P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = s}) *
        (natGenFun η (b n) ^ (n - k n - r) / b n ^ s) by
    rw [div_pow, div_pow]
    field_simp [hsqrt_pos.ne', hG_pos.ne', hGr_pos.ne', hb0.ne', hbr0.ne']]
  have hlead_nn : 0 ≤ (1 / Real.sqrt (k n)) *
      ((natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r)) * ((b n / b_r n) ^ s) := by
    positivity
  have htail_nn : 0 ≤ natGenFun η (b n) ^ (n - k n - r) / b n ^ s := by positivity
  calc (1 / Real.sqrt (k n)) * ((natGenFun η (b_r n) / natGenFun η (b n)) ^ (n - k n - r)) *
        ((b n / b_r n) ^ s) *
        (Real.sqrt (k n) * (b_r n ^ s / natGenFun η (b_r n) ^ (n - k n - r)) *
          P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = s}) *
        (natGenFun η (b n) ^ (n - k n - r) / b n ^ s)
      ≤ (1 / Real.sqrt (k n)) * 2 * Real.exp 1 * (1 / Real.sqrt (2 * Real.pi) + 1) *
          (natGenFun η (b n) ^ (n - k n - r) / b n ^ s) := by gcongr
    _ = C * (1 / Real.sqrt (k n)) * (natGenFun η (b n) ^ (n - k n - r) / b n ^ s) := by
        dsimp [C]; ring

/-- Exact local limit asymptotics at shifted step count $n - k_n - r$ and fixed target offset
$k_n - s$: $\mathbb{P}(\sum_{i < n - k_n - r} X_i = k_n - s) \sim
\frac{1}{\sqrt{2\pi k_n}} \frac{G_\eta(b_n)^{n - k_n - r}}{b_n^{k_n - s}}$. -/
theorem tendsto_iidWalk_prob_shift_asymp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Measure ℕ} [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1})
    {X : ℕ → Ω → ℕ} (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) η P)
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b : ℕ → ℝ} (r : ℕ) (s : ℤ)
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    Tendsto (fun n ↦
      P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = ((k n : ℤ) - s).toNat} /
        ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
          (natGenFun η (b n) ^ (n - k n - r) / b n ^ ((k n : ℤ) - s).toNat)))
      atTop (𝓝 1) := by
  obtain ⟨b_r, hbr⟩ := exists_shifted_saddlepoint η h0 h1 hk_sub hk_top r
  obtain ⟨h_gen_asymp, _, hb_asymp1⟩ :=
    eventually_tilt_ratio_bounds η h0 h1 hk_sub hk_top r s.natAbs hb hbr
  obtain ⟨hk'_sub, hk'_top⟩ := shifted_sublinear_params hk_sub hk_top r
  let k' : ℕ → ℕ := fun n' ↦ k (n' + r)
  let b' : ℕ → ℝ := fun n' ↦ b_r (n' + r)
  have hb' : ∀ᶠ n' in atTop, 0 < b' n' ∧ b' n' < 1 ∧
      natTiltLogDeriv η (b' n') = (k' n' : ℝ) / ((n' : ℝ) - (k' n' : ℝ)) := by
    filter_upwards [(tendsto_add_atTop_nat r).eventually hbr] with n' hbr'
    dsimp [b', k']
    rw [show ((n' + r : ℕ) : ℝ) - (k (n' + r) : ℝ) - (r : ℝ) = (n' : ℝ) - (k (n' + r) : ℝ) by
      push_cast; ring] at hbr'; exact hbr'
  have hllt := tendsto_uniform_iidWalk_prob_sub_gaussian h0 h1 hX_indep hX_law
    hk'_sub hk'_top hb'
  have hmain_lim : Tendsto (fun n ↦
      Real.sqrt (k n) * (b_r n ^ ((k n : ℤ) - s).toNat / natGenFun η (b_r n) ^ (n - k n - r)) *
        P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = ((k n : ℤ) - s).toNat})
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hgauss_lim : Tendsto (fun n ↦
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((-s : ℝ) ^ 2 / (2 * (k n : ℝ)))))
        atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
      have hexp0 : Tendsto (fun n : ℕ ↦ -((-s : ℝ) ^ 2 / (2 * (k n : ℝ)))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hk_top).const_mul_atTop
            (by norm_num : (0 : ℝ) < 2))).neg
      have hexp1 := (Real.continuous_exp.tendsto 0).comp hexp0; rw [Real.exp_zero] at hexp1
      simpa using hexp1.const_mul (1 / Real.sqrt (2 * Real.pi))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_sub_atTop_nat r).eventually (hllt (ε / 2) (half_pos hε)) |>.and
        ((hgauss_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and
          (eventually_ge_atTop r |>.and (hk_top.eventually_ge_atTop s.natAbs))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hllt_n, hgauss_n, hnr, hks⟩ := hN n hn
    have hsub_add : n - r + r = n := Nat.sub_add_cancel hnr
    have hsub_comm : n - k n - r = n - r - k n := Nat.sub_right_comm n (k n) r
    have hllt_s := hllt_n (-s) (by rw [hsub_add]; omega)
    dsimp only [b'] at hllt_s
    rw [hsub_add, ← hsub_comm] at hllt_s
    simp only [← sub_eq_add_neg] at hllt_s
    rw [Real.dist_eq] at hgauss_n ⊢
    have htri := abs_sub_le
      (Real.sqrt (k n) *
        (b_r n ^ ((k n : ℤ) - s).toNat / natGenFun η (b_r n) ^ (n - k n - r)) *
        P.real {ω | ∑ i ∈ Finset.range (n - k n - r), X i ω = ((k n : ℤ) - s).toNat})
      ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((-s : ℝ) ^ 2 / (2 * (k n : ℝ)))))
      (1 / Real.sqrt (2 * Real.pi))
    push_cast at hllt_s htri; linarith
  have hb_exp_lim : Tendsto (fun n ↦ (b n / b_r n) ^ ((k n : ℤ) - s).toNat) atTop (𝓝 1) := by
    have hlo : Tendsto (fun n ↦ min 1 ((b n / b_r n) ^ (k n + s.natAbs))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hb_asymp1
    have hhi : Tendsto (fun n ↦ max 1 ((b n / b_r n) ^ (k n + s.natAbs))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hb_asymp1
    have hbnd : ∀ᶠ n in atTop,
        min 1 ((b n / b_r n) ^ (k n + s.natAbs)) ≤ (b n / b_r n) ^ ((k n : ℤ) - s).toNat ∧
        (b n / b_r n) ^ ((k n : ℤ) - s).toNat ≤ max 1 ((b n / b_r n) ^ (k n + s.natAbs)) := by
      filter_upwards [hb, hbr, hk_top.eventually_ge_atTop s.natAbs] with
        n ⟨hb0, _, _⟩ ⟨hbr0, _, _⟩ hks
      have hq_pos : 0 < b n / b_r n := div_pos hb0 hbr0
      have hexp_le : ((k n : ℤ) - s).toNat ≤ k n + s.natAbs := by omega
      rcases le_total (b n / b_r n) 1 with hle1 | hge1
      · exact ⟨le_trans (min_le_right _ _) (pow_le_pow_of_le_one hq_pos.le hle1 hexp_le),
          le_trans (pow_le_one₀ hq_pos.le hle1) (le_max_left _ _)⟩
      · exact ⟨le_trans (min_le_left _ _) (one_le_pow₀ hge1),
          le_trans (pow_le_pow_right₀ hge1 hexp_le) (le_max_right _ _)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (hbnd.mono fun _ h ↦ h.1) (hbnd.mono fun _ h ↦ h.2)
  have hcomb := (h_gen_asymp.mul hb_exp_lim).mul (hmain_lim.const_mul (Real.sqrt (2 * Real.pi)))
  have hlim_one : 1 * 1 * (Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (2 * Real.pi))) = 1 := by
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpi_ne]
  rw [hlim_one] at hcomb; refine hcomb.congr' ?_
  filter_upwards [hb, hbr, hk_top.eventually_ge_atTop (s.natAbs + 1)] with
    n ⟨hb0, hb1, _⟩ ⟨hbr0, hbr1, _⟩ hks
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
  have hsqrt_k_ne : Real.sqrt (k n) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hsqrt_2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hG_pos : 0 < natGenFun η (b n) := natGenFun_pos η h0 hb0.le hb1
  have hGr_pos : 0 < natGenFun η (b_r n) := natGenFun_pos η h0 hbr0.le hbr1
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), div_pow, div_pow]
  field_simp [hsqrt_k_ne, hsqrt_2pi_ne, hG_pos.ne', hGr_pos.ne', hb0.ne', hbr0.ne']

/-- Non-vacuity witness on `ProbabilityTheory.binaryOffspringMeasure (1 / 4) (1 / 2) (1 / 4)`
and $k_n = \lfloor \sqrt{n} \rfloor$. -/
theorem binaryOffspringMeasure_sublinear_witness :
    let η := binaryOffspringMeasure (1 / 4) (1 / 2) (1 / 4)
    IsProbabilityMeasure η ∧ 0 < η.real {0} ∧ 0 < η.real {1} ∧
      Tendsto (fun n ↦ (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto Nat.sqrt atTop atTop := by
  dsimp only
  refine ⟨isProbabilityMeasure_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    by rw [Measure.real, binaryOffspringMeasure_def]; simp,
    by rw [Measure.real, binaryOffspringMeasure_def]; simp, ?_,
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b ^ 2, fun n hn ↦ Nat.le_sqrt.mpr (by simpa [sq] using hn)⟩⟩
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
    have h1 :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    refine h1.congr fun n ↦ ?_; dsimp [Function.comp_apply]; exact (Real.sqrt_eq_rpow _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_top)
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hle_sqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le
    (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le n : Nat.sqrt n ^ 2 ≤ n))
  calc (Nat.sqrt n : ℝ) / (n : ℝ) ≤ Real.sqrt (n : ℝ) / (n : ℝ) := by gcongr
    _ = 1 / Real.sqrt (n : ℝ) := by
        rw [div_eq_div_iff hn_pos.ne' hsqrt_pos.ne', one_mul, ← sq, Real.sq_sqrt hn_pos.le]

end Corollaries

end ProbabilityTheory
