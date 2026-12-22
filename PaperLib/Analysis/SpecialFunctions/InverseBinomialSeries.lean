module

public import PaperLib.Analysis.SpecialFunctions.ClausenIdentities
public import PaperLib.Analysis.SpecialFunctions.InverseBinomialArcsin

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Davydychev--Kalmykov Harmonic Inverse Central Binomial Series

This module proves the Davydychev--Kalmykov inverse central binomial series identities on
$\theta \in [0, \pi]$ with $u = 4 \sin^2(\theta / 2)$:
* $\sum_{n=1}^{\infty} \frac{u^n}{n^3 \binom{2n}{n}}
    = 2\mathrm{Cl}_3(\theta) + 2\theta\,\mathrm{Cl}_2(\theta) - 2\,\mathrm{Re}\,\zeta(3)
      + \theta^2 \log(2 \sin(\theta / 2))$,
* $\sum_{n=1}^{\infty} \frac{H_{n-1} u^n}{n^2 \binom{2n}{n}}
    = 4\mathrm{Cl}_3(\pi - \theta) - 2\theta\,\mathrm{Cl}_2(\pi - \theta)
      + 3\,\mathrm{Re}\,\zeta(3)$,
* $\sum_{n=1}^{\infty} \frac{H_{2n-1} u^n}{n^2 \binom{2n}{n}}
    = -2\mathrm{Cl}_3(\theta) + 4\mathrm{Cl}_3(\pi - \theta)
      - 2\theta\,\mathrm{Cl}_2(\pi - \theta) - \theta\,\mathrm{Cl}_2(\theta)
      + 5\,\mathrm{Re}\,\zeta(3)$,
* $\sum_{n=1}^{\infty} \frac{(H_{2n} - H_{n-1}) u^n}{n^2 \binom{2n}{n}}
    = \mathrm{Re}\,\zeta(3) - \mathrm{Cl}_3(\theta)
      + \frac{\theta^2}{2} \log(2 \sin(\theta / 2))$.

The term $\theta^2 \log(2 \sin(\theta / 2))$ is understood via its continuous extension $0$ at
$\theta = 0$ (matching Lean's convention `0 ^ 2 * Real.log 0 = 0`).

## Main declarations

- `Real.tsum_pow_div_cube_mul_centralBinom_eq`: Davydychev--Kalmykov cubic weight identity.
- `Real.tsum_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq`: Davydychev--Kalmykov $H_{n-1}$
  inverse central binomial identity.
- `Real.tsum_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom_eq`: Davydychev--Kalmykov
  $H_{2n-1}$ inverse central binomial identity.
- `Real.tsum_harmonic_two_mul_sub_pred_mul_pow_div_sq_mul_centralBinom_eq`: combined
  $H_{2n} - H_{n-1}$ harmonic inverse central binomial identity on $[0, \pi]$.

## References

* Ce Xu, Jianqiang Zhao, *A Note on Sun's Conjectures on Ap\'ery-like Sums Involving Lucas
  Sequences and Harmonic Numbers*, arXiv:2204.08277 (2022) (source licensed under CC BY 4.0).
-/

namespace Real

open Filter Set
open scoped Nat Topology

/-! ### Local Bounds and Calculus Helpers -/

section Helpers

private lemma four_pow_div_two_mul_choose_le (n : ℕ) :
    (4 : ℝ) ^ (n + 1) / ((2 * (n + 1)).choose (n + 1) : ℝ) ≤ 2 * Real.sqrt (n + 1 : ℝ) := by
  have hcb := inv_two_mul_sqrt_le_centralBinomHalf (m := n + 1) (Nat.succ_pos n)
  rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose] at hcb
  have hpos_cb : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos_sq : (0 : ℝ) < 2 * Real.sqrt (n + 1 : ℝ) := by positivity
  have h1 : (4 : ℝ) ^ (n + 1) ≤ 2 * Real.sqrt (n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) := by
    push_cast at hcb
    have hmul := (div_le_div_iff₀ hpos_sq (by positivity : (0 : ℝ) < 4 ^ (n + 1))).mp hcb
    linarith
  exact (div_le_iff₀ hpos_cb).mpr h1

private lemma four_pow_div_succ_mul_choose_le (n : ℕ) :
    (4 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)) ≤ 2 := by
  have hcb := four_pow_div_two_mul_choose_le n
  have hpos_cb : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsq : Real.sqrt (n + 1 : ℝ) ≤ (n + 1 : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
  rw [div_le_iff₀ (mul_pos (by positivity) hpos_cb)]
  calc
    (4 : ℝ) ^ (n + 1) ≤ 2 * Real.sqrt (n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) :=
      (div_le_iff₀ hpos_cb).mp hcb
    _ ≤ 2 * (n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ) := by gcongr
    _ = 2 * ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by ring

private lemma harmonic_nonneg_cast (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  exact_mod_cast (Finset.sum_nonneg fun _ _ ↦ by positivity : 0 ≤ harmonic n)

private lemma log_le_four_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (t ^ (1 / 4 : ℝ)) ≤ t ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht _)
  rw [Real.log_rpow ht] at h1
  linarith

private lemma harmonic_cast_le_five_rpow_quarter (n : ℕ) :
    (harmonic n : ℝ) ≤ 5 * ((n + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  have h1 : (harmonic n : ℝ) ≤ 1 + Real.log (n + 1 : ℝ) := by
    cases n with
    | zero =>
      simp only [harmonic_zero, Rat.cast_zero, Nat.cast_zero, zero_add, Real.log_one, add_zero]
      linarith
    | succ m =>
      have hb := harmonic_le_one_add_log (m + 1)
      have hlog : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) + 1 : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      push_cast at hb hlog ⊢
      linarith
  have h2 := log_le_four_rpow_quarter (by positivity : (0 : ℝ) < (n + 1 : ℝ))
  have h3 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  linarith

private lemma harmonic_two_mul_add_one_le (n : ℕ) :
    (harmonic (2 * n + 1) : ℝ) ≤ 10 * ((n + 1 : ℝ) ^ (1 / 4 : ℝ)) := by
  have h1 := harmonic_cast_le_five_rpow_quarter (2 * n + 1)
  have h2 : ((2 * n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by push_cast; linarith
  have h3 : (((2 * n + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * ((n : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h3
  have h2q : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
    simpa using this
  push_cast at h1 h3 ⊢
  nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (1 / 4 : ℝ)]

private lemma summable_inv_add_one_rpow_five_quarters :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ (-(5 / 4 : ℝ)))) := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).comp_injective
    (add_left_injective 1)
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity :
    (0 : ℝ) ≤ (n : ℝ) + 1)]

private lemma norm_harmonic_mul_pow_le {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C * ((n + 1 : ℝ) ^ (1 / 4 : ℝ))) {u : ℝ} (hu : |u| ≤ 4) (n : ℕ) :
    ‖c n * u ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))‖ ≤
      2 * C * ((n + 1 : ℝ) ^ (-(5 / 4 : ℝ))) := by
  have hcb_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [mul_div_assoc, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ))]
  have hbase : |u| ^ (n + 1) / ((n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ)) ≤
      2 * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
    calc
      |u| ^ (n + 1) / ((n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ))
          ≤ 4 ^ (n + 1) / ((n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by gcongr
      _ = (4 ^ (n + 1) / ((2 * (n + 1)).choose (n + 1) : ℝ)) / (n + 1 : ℝ) ^ 2 := by
            rw [div_div, mul_comm]
      _ ≤ (2 * Real.sqrt (n + 1 : ℝ)) / (n + 1 : ℝ) ^ 2 := by
            gcongr; exact four_pow_div_two_mul_choose_le n
      _ = 2 * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_natCast (n + 1 : ℝ) 2,
              ← Real.rpow_sub hn_pos]
            congr 2; norm_num
  calc
    |c n| * (|u| ^ (n + 1) / ((n + 1 : ℝ) ^ 2 * ((2 * (n + 1)).choose (n + 1) : ℝ)))
        ≤ (C * (n + 1 : ℝ) ^ (1 / 4 : ℝ)) * (2 * (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul (hc n) hbase (by positivity) (by positivity)
    _ = 2 * C * ((n + 1 : ℝ) ^ (1 / 4 : ℝ) * (n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    _ = 2 * C * ((n + 1 : ℝ) ^ (-(5 / 4 : ℝ))) := by
          rw [← Real.rpow_add hn_pos]; congr 2; norm_num

private lemma centralBinom_succ_eq (n : ℕ) :
    ((n + 1 : ℝ) + 1) * ((2 * (n + 2)).choose (n + 2) : ℝ) =
      2 * (2 * (n + 1 : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ (n + 1))
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  push_cast at h ⊢
  linarith

private lemma summable_odd_series {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, |a n| ≤ C * ((n + 1 : ℝ) ^ 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ |a n| * r ^ (2 * n)) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2) * (r ^ 2) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by rw [Real.norm_of_nonneg (sq_nonneg r)]; exact hr2)
  have hshift : Summable (fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2) * (r ^ 2) ^ n) := by
    have h1 := ((summable_nat_add_iff 1).mpr hbase).mul_left C
    have h2 : Summable (fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ 2) * ((r ^ 2) ^ n * r ^ 2)) :=
      h1.congr fun n ↦ by push_cast; rw [pow_succ]; ring
    by_cases hr_eq : r = 0
    · subst hr_eq
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      simp [zero_pow (by omega : n ≠ 0)]
    · have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_eq
      exact (h2.mul_right (r ^ 2)⁻¹).congr fun n ↦ by
        rw [mul_assoc, mul_assoc, mul_inv_cancel_right₀ hr2_ne]; ring
  refine hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (sq_nonneg r) n)

private lemma eq_zero_on_Icc_of_deriv_eq_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 π))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt f 0 t)
    (hf0 : f 0 = 0) : ∀ θ ∈ Set.Icc (0 : ℝ) π, f θ = 0 := by
  have hconst_oo : ∀ x ∈ Set.Ioo (0 : ℝ) π, f x = 0 := by
    intro x hx
    have hconst : ∀ y ∈ Set.Ioo (0 : ℝ) π, f y = f x := fun y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ (hderiv u hu).deriv) hy hx
    have hlim1 : Tendsto f (𝓝[>] 0) (𝓝 (f x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
      exact (hconst u hu).symm
    have hlim2 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hc0 := hcont 0 ⟨le_rfl, Real.pi_pos.le⟩
      rw [ContinuousWithinAt, hf0] at hc0
      have hmap : Tendsto (fun u : ℝ ↦ u) (𝓝[>] 0) (𝓝[Set.Icc 0 π] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
        exact ⟨hu.1.le, hu.2.le⟩
      exact hc0.comp hmap
    exact tendsto_nhds_unique hlim1 hlim2
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · exact hf0
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθpi
    · have hlim1 : Tendsto f (𝓝[<] π) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with u hu
        exact (hconst_oo u hu).symm
      have hlim2 : Tendsto f (𝓝[<] π) (𝓝 (f π)) := by
        have hcpi := hcont π ⟨Real.pi_pos.le, le_rfl⟩
        have hmap : Tendsto (fun u : ℝ ↦ u) (𝓝[<] π) (𝓝[Set.Icc 0 π] π) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with u hu
          exact ⟨hu.1.le, hu.2.le⟩
        exact hcpi.tendsto.comp hmap
      exact tendsto_nhds_unique hlim2 hlim1
    · exact hconst_oo θ ⟨hθ0, hθpi⟩

private lemma tendsto_mul_log_two_sin_half_nhdsGT_zero :
    Tendsto (fun θ : ℝ ↦ θ * Real.log (2 * Real.sin (θ / 2))) (𝓝[>] 0) (𝓝 0) := by
  have hsin_lim : Tendsto (fun θ : ℝ ↦ 2 * Real.sin (θ / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun θ : ℝ ↦ 2 * Real.sin (θ / 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact mul_pos two_pos
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos]))
  have h1 : Tendsto (fun θ : ℝ ↦ (2 * Real.sin (θ / 2)) * Real.log (2 * Real.sin (θ / 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto
    rw [zero_mul] at h
    exact h.comp (hsin_lim.mono_right nhdsWithin_le_nhds)
  have hratio : Tendsto (fun θ : ℝ ↦ θ / (2 * Real.sin (θ / 2))) (𝓝[>] 0) (𝓝 1) := by
    have hderiv : HasDerivAt (fun θ : ℝ ↦ 2 * Real.sin (θ / 2)) 1 0 := by
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) (0 : ℝ) :=
        (hasDerivAt_id (0 : ℝ)).div_const 2
      have h1 := ((Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp (0 : ℝ) hdiv).const_mul 2
      refine h1.congr_deriv ?_; simp
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    have hs' : Tendsto (fun θ : ℝ ↦ (2 * Real.sin (θ / 2)) / θ) (𝓝[>] 0) (𝓝 1) := by
      refine hs.congr fun θ ↦ ?_
      simp [div_eq_inv_mul]
    have hinv := hs'.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun θ ↦ ?_
    rw [inv_div]
  have hprod := hratio.mul h1
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  field_simp [hsin_pos.ne']

private lemma continuousOn_sq_mul_log_two_sin_half :
    ContinuousOn (fun θ : ℝ ↦ θ ^ 2 * Real.log (2 * Real.sin (θ / 2))) (Set.Icc 0 π) := by
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · rw [ContinuousWithinAt, zero_pow two_ne_zero, zero_mul]
    have hlim : Tendsto (fun t : ℝ ↦ t * (t * Real.log (2 * Real.sin (t / 2)))) (𝓝[>] 0)
        (𝓝 (0 * 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_mul_log_two_sin_half_nhdsGT_zero
    rw [mul_zero] at hlim
    have hlim' : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.log (2 * Real.sin (t / 2))) (𝓝[>] 0) (𝓝 0) :=
      hlim.congr fun t ↦ by ring
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim' ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hlim' ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [dist_self] using hε
    · exact h ht0 hdist
  · have hsin_pos : 0 < 2 * Real.sin (θ / 2) := mul_pos two_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, Real.pi_pos]))
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ 2 * Real.log (2 * Real.sin (t / 2))) θ := by
      have h1 : ContinuousAt (fun t : ℝ ↦ t ^ 2) θ := by fun_prop
      have h2 : ContinuousAt (fun t : ℝ ↦ Real.log (2 * Real.sin (t / 2))) θ :=
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ 2 * Real.sin (t / 2)) θ).log hsin_pos.ne'
      exact h1.mul h2
    exact hc.continuousWithinAt

private lemma continuousOn_even_invBinom {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ n, |c n| ≤ C * ((n + 1 : ℝ) ^ (1 / 4 : ℝ))) :
    ContinuousOn
      (fun θ : ℝ ↦ ∑' n : ℕ, c n * (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) (Set.Icc 0 π) := by
  refine continuousOn_tsum (fun n ↦ (by fun_prop : Continuous _).continuousOn)
    (summable_inv_add_one_rpow_five_quarters.mul_left (2 * C)) fun n θ _ ↦ ?_
  have hu : |4 * Real.sin (θ / 2) ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.sin_sq_le_one (θ / 2)]
  exact norm_harmonic_mul_pow_le hC hc hu n

private lemma sin_half_abs_lt_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    |Real.sin (t / 2)| < 1 := by
  have hpos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  have hlt : Real.sin (t / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [ht.2])
  rwa [abs_of_pos hpos]

private lemma hasDerivAt_sin_half (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (u / 2)) (Real.cos (t / 2) / 2) t := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  refine ((Real.hasDerivAt_sin (t / 2)).comp t hdiv).congr_deriv ?_
  ring

private lemma hasDerivAt_cos_half (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (u / 2)) (-Real.sin (t / 2) / 2) t := by
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
  refine ((Real.hasDerivAt_cos (t / 2)).comp t hdiv).congr_deriv ?_
  ring

private lemma cos_half_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    0 < Real.cos (t / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩

private lemma sqrt_one_sub_sin_half_sq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    Real.sqrt (1 - Real.sin (t / 2) ^ 2) = Real.cos (t / 2) := by
  rw [show 1 - Real.sin (t / 2) ^ 2 = Real.cos (t / 2) ^ 2 by
    linarith [Real.sin_sq_add_cos_sq (t / 2)], Real.sqrt_sq (cos_half_pos_of_mem_Ioo ht).le]

private lemma arcsin_sin_half {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) π) :
    Real.arcsin (Real.sin (t / 2)) = t / 2 :=
  Real.arcsin_sin (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2])

end Helpers

/-! ### Davydychev--Kalmykov Identities -/

section DavydychevKalmykov

/-- Davydychev--Kalmykov identity (2.36): for every $\theta \in [0, \pi]$ with
$u = 4 \sin^2(\theta / 2)$,
$$\sum_{n=1}^{\infty} \frac{u^n}{n^3 \binom{2n}{n}}
  = 2\mathrm{Cl}_3(\theta) + 2\theta\,\mathrm{Cl}_2(\theta) - 2\,\mathrm{Re}\,\zeta(3)
    + \theta^2 \log\!\left(2 \sin\frac{\theta}{2}\right).$$ -/
public theorem tsum_pow_div_cube_mul_centralBinom_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    (∑' n : ℕ, (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 3) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      2 * multipleClausen [3] θ + 2 * θ * multipleClausen [2] θ - 2 * (riemannZeta 3).re +
        θ ^ 2 * Real.log (2 * Real.sin (θ / 2)) := by
  let S : ℝ → ℝ := fun t ↦
    ∑' n : ℕ, (1 / (n + 1 : ℝ)) * (4 * Real.sin (t / 2) ^ 2) ^ (n + 1) /
      (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))
  let R : ℝ → ℝ := fun t ↦
    2 * multipleClausen [3] t + 2 * t * multipleClausen [2] t - 2 * (riemannZeta 3).re +
      t ^ 2 * Real.log (2 * Real.sin (t / 2))
  have hS_eq : ∀ t, S t = ∑' n : ℕ, (4 * Real.sin (t / 2) ^ 2) ^ (n + 1) /
      (((n + 1 : ℝ) ^ 3) * ((2 * (n + 1)).choose (n + 1) : ℝ)) := fun t ↦ by
    refine tsum_congr fun n ↦ ?_
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hcb : ((2 * (n + 1)).choose (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hn1, hcb]
  have hS_cont : ContinuousOn S (Set.Icc 0 π) :=
    continuousOn_even_invBinom zero_le_one fun n ↦ by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)), one_mul]
      have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      exact h1.trans (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
  have hR_cont : ContinuousOn R (Set.Icc 0 π) := by
    have hc3 : ContinuousOn (multipleClausen [3]) (Set.Icc 0 π) :=
      (continuous_multipleClausen_singleton (by decide)).continuousOn
    have hc2 : ContinuousOn (multipleClausen [2]) (Set.Icc 0 π) :=
      (continuous_multipleClausen_singleton le_rfl).continuousOn
    exact (((continuousOn_const.mul hc3).add ((continuousOn_const.mul continuousOn_id).mul hc2)).sub
      continuousOn_const).add continuousOn_sq_mul_log_two_sin_half
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) π, S t - R t = 0 := by
    refine eq_zero_on_Icc_of_deriv_eq_zero (hS_cont.sub hR_cont) (fun t ht ↦ ?_) ?_
    · have hsin_lt := sin_half_abs_lt_one ht
      have hsin_pos : 0 < Real.sin (t / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
      have hcomp := (hasDerivAt_even_invBinom (c := fun n ↦ 1 / (n + 1 : ℝ)) (C := 1) zero_le_one
        (fun n ↦ by
          rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)), one_mul]
          have h1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀
            (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          linarith [Nat.cast_nonneg (α := ℝ) n]) hsin_lt).comp t (hasDerivAt_sin_half t)
      have hS_d : HasDerivAt S (t ^ 2 / 2 * (Real.cos (t / 2) / Real.sin (t / 2))) t := by
        refine hcomp.congr_deriv ?_
        have hsum_sq := tsum_pow_div_sq_mul_centralBinom_eq (θ := t) ⟨ht.1.le, ht.2.le⟩
        have hrel : (∑' n : ℕ, (1 / (n + 1 : ℝ)) * (4 : ℝ) ^ (n + 1) *
              Real.sin (t / 2) ^ (2 * n + 1) /
              ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
            (∑' n : ℕ, (4 * Real.sin (t / 2) ^ 2) ^ (n + 1) /
              (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) / Real.sin (t / 2) := by
          rw [← tsum_div_const]
          refine tsum_congr fun n ↦ ?_
          rw [mul_pow, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
          field_simp [hsin_pos.ne']
          ring
        rw [hrel, hsum_sq]
        field_simp [hsin_pos.ne']
      have hR_d : HasDerivAt R (t ^ 2 / 2 * (Real.cos (t / 2) / Real.sin (t / 2))) t := by
        have hd3 := (hasDerivAt_multipleClausen_three t).const_mul 2
        have hd2 := hasDerivAt_multipleClausen_two ht.1 (by linarith [ht.2, Real.pi_pos])
        have hd2m := ((hasDerivAt_id t).const_mul 2).mul hd2
        have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (2 * Real.sin (u / 2)))
            (Real.cos (t / 2) / (2 * Real.sin (t / 2))) t := by
          have h1 := ((hasDerivAt_sin_half t).const_mul 2).log (by positivity)
          refine h1.congr_deriv ?_
          field_simp [hsin_pos.ne']
        have hsqlog := (hasDerivAt_pow 2 t).mul hlog
        refine (((hd3.add hd2m).sub (hasDerivAt_const t (2 * (riemannZeta 3).re))).add
          hsqlog).congr_deriv ?_
        dsimp only [id_eq]
        field_simp [hsin_pos.ne']
        ring
      exact (hS_d.sub hR_d).congr_deriv (by ring)
    · dsimp only [S, R]
      simp only [zero_div, Real.sin_zero, zero_pow two_ne_zero, mul_zero,
        zero_pow (Nat.succ_ne_zero _), zero_div, tsum_zero, multipleClausen_three_zero,
        multipleClausen_even_zero (n := 2) (by decide)]
      ring
  rw [← hS_eq]
  exact sub_eq_zero.mp (hzero θ hθ)

private lemma cos_half_mul_odd_harmonic_pred {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) π) :
    Real.cos (θ / 2) *
        (∑' n : ℕ, (harmonic n : ℝ) * (4 : ℝ) ^ (n + 1) * Real.sin (θ / 2) ^ (2 * n + 1) /
          ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      2 * multipleClausen [2] (π - θ) - 2 * θ * Real.log (2 * Real.cos (θ / 2)) := by
  let g : ℝ → ℝ := fun x ↦
    ∑' n : ℕ, (harmonic n : ℝ) * (4 : ℝ) ^ (n + 1) * x ^ (2 * n + 1) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))
  let F : ℝ → ℝ := fun t ↦
    Real.cos (t / 2) * g (Real.sin (t / 2)) -
      (2 * multipleClausen [2] (π - t) - 2 * t * Real.log (2 * Real.cos (t / 2)))
  have hc_bound : ∀ n, |(harmonic n : ℝ)| ≤ 5 * (n + 1 : ℝ) := fun n ↦ by
    rw [abs_of_nonneg (harmonic_nonneg_cast n)]
    have h1 := harmonic_cast_le_five_rpow_quarter n
    have h2 : (n + 1 : ℝ) ^ (1 / 4 : ℝ) ≤ (n + 1 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        (1 : ℝ) ≤ n + 1) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      simpa using this
    linarith
  have hg_cont_zero : ContinuousAt g 0 :=
    (hasDerivAt_odd_invBinom (c := fun n ↦ (harmonic n : ℝ)) (C := 5) (by norm_num) hc_bound
      (by simp : |(0 : ℝ)| < 1)).continuousAt
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt F 0 t := by
    intro t ht
    have hsin_lt := sin_half_abs_lt_one ht
    have hcos_pos := cos_half_pos_of_mem_Ioo ht
    have hsqrt := sqrt_one_sub_sin_half_sq ht
    have harcsin := arcsin_sin_half ht
    have hode := ode_odd_invBinom (c := fun n ↦ (harmonic n : ℝ)) (C := 5) (by norm_num) hc_bound
      hsin_lt
    have hode_rhs : 2 * (harmonic 0 : ℝ) +
        (∑' n : ℕ, 2 * ((harmonic (n + 1) : ℝ) - (harmonic n : ℝ)) * (4 : ℝ) ^ (n + 1) *
          Real.sin (t / 2) ^ (2 * (n + 1)) / ((2 * (n + 1)).choose (n + 1) : ℝ)) =
        2 * Real.sin (t / 2) * (t / Real.cos (t / 2)) := by
      simp only [harmonic_zero, Rat.cast_zero, mul_zero, zero_add]
      have hterm : (fun n : ℕ ↦ 2 * ((harmonic (n + 1) : ℝ) - (harmonic n : ℝ)) *
            (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * (n + 1)) /
            ((2 * (n + 1)).choose (n + 1) : ℝ)) =
          fun n : ℕ ↦ (2 * Real.sin (t / 2)) * ((4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * n + 1) /
            ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) := by
        ext n
        have hpow : Real.sin (t / 2) ^ (2 * (n + 1)) =
            Real.sin (t / 2) * Real.sin (t / 2) ^ (2 * n + 1) := by
          rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ']
        rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, add_sub_cancel_left, hpow]
        have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hn1]
      rw [hterm, tsum_mul_left, tsum_pow_div_mul_centralBinom_eq_arcsin_div_sqrt hsin_lt, hsqrt,
        harcsin]
      field_simp [hcos_pos.ne']
    rw [hode_rhs] at hode
    have hg_d := (hasDerivAt_odd_invBinom (c := fun n ↦ (harmonic n : ℝ)) (C := 5) (by norm_num)
      hc_bound hsin_lt).comp t (hasDerivAt_sin_half t)
    have hcos_d := hasDerivAt_cos_half t
    have hLHS_d : HasDerivAt (fun u : ℝ ↦ Real.cos (u / 2) * g (Real.sin (u / 2)))
        (t * (Real.sin (t / 2) / Real.cos (t / 2))) t := by
      refine (hcos_d.mul hg_d).congr_deriv ?_
      have hcs : Real.cos (t / 2) ^ 2 = 1 - Real.sin (t / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have h1 : Real.cos (t / 2) ^ 2 *
          (∑' n : ℕ, (2 * (n : ℝ) + 1) * (harmonic n : ℝ) * (4 : ℝ) ^ (n + 1) *
            Real.sin (t / 2) ^ (2 * n) / ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) -
          Real.sin (t / 2) * g (Real.sin (t / 2)) =
          2 * Real.sin (t / 2) * (t / Real.cos (t / 2)) := by
        rw [hcs]; exact hode
      field_simp [hcos_pos.ne'] at h1 ⊢
      dsimp only [g, Function.comp_def] at h1 ⊢
      linarith
    have hcl2_d : HasDerivAt (fun u : ℝ ↦ 2 * multipleClausen [2] (π - u))
        (2 * Real.log (2 * Real.cos (t / 2))) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ π - u) (-1) t := (hasDerivAt_id t).const_sub π
      have h2 := ((hasDerivAt_multipleClausen_two (by linarith [ht.2])
        (by linarith [ht.1, Real.pi_pos])).comp t hsub).const_mul 2
      refine h2.congr_deriv ?_
      rw [show (π - t) / 2 = π / 2 - t / 2 by ring, Real.sin_pi_div_two_sub]; ring
    have hlog_d : HasDerivAt (fun u : ℝ ↦ 2 * u * Real.log (2 * Real.cos (u / 2)))
        (2 * Real.log (2 * Real.cos (t / 2)) - t * (Real.sin (t / 2) / Real.cos (t / 2))) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (2 * Real.cos (u / 2)))
          (-Real.sin (t / 2) / (2 * Real.cos (t / 2))) t := by
        have hl := (hcos_d.const_mul 2).log (by positivity)
        refine hl.congr_deriv ?_
        field_simp [hcos_pos.ne']
      refine (((hasDerivAt_id t).const_mul 2).mul h1).congr_deriv ?_
      dsimp only [id_eq]
      field_simp [hcos_pos.ne']
      ring
    have hRHS_d : HasDerivAt
        (fun u : ℝ ↦ 2 * multipleClausen [2] (π - u) - 2 * u * Real.log (2 * Real.cos (u / 2)))
        (t * (Real.sin (t / 2) / Real.cos (t / 2))) t :=
      (hcl2_d.sub hlog_d).congr_deriv (by ring)
    exact (hLHS_d.sub hRHS_d).congr_deriv (by ring)
  have hconst : ∀ y ∈ Set.Ioo (0 : ℝ) π, F y = F θ := fun y hy ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hF_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hF_deriv u hu).deriv) hy hθ
  have hlim1 : Tendsto F (𝓝[>] 0) (𝓝 (F θ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
    exact (hconst u hu).symm
  have hF0_cont : ContinuousAt F 0 := by
    have h1 : ContinuousAt (fun t : ℝ ↦ Real.cos (t / 2) * g (Real.sin (t / 2))) 0 :=
      (hasDerivAt_cos_half 0).continuousAt.mul
        (hg_cont_zero.comp_of_eq (hasDerivAt_sin_half 0).continuousAt (by simp))
    have h2 : ContinuousAt (fun t : ℝ ↦ 2 * multipleClausen [2] (π - t)) 0 :=
      ((continuous_multipleClausen_singleton le_rfl).comp
        (continuous_const.sub continuous_id)).const_mul 2 |>.continuousAt
    have h3 : ContinuousAt (fun t : ℝ ↦ 2 * t * Real.log (2 * Real.cos (t / 2))) 0 :=
      (by fun_prop : Continuous fun t : ℝ ↦ 2 * t).continuousAt.mul
        ((by fun_prop : ContinuousAt (fun t : ℝ ↦ 2 * Real.cos (t / 2)) 0).log
          (by norm_num : (2 * Real.cos (0 / 2) : ℝ) ≠ 0))
    exact h1.sub (h2.sub h3)
  have hF0_val : F 0 = 0 := by
    dsimp only [F, g]
    simp only [zero_div, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div,
      tsum_zero, sub_zero, multipleClausen_even_pi (n := 2) (by decide) le_rfl]
    ring
  have hlim2 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← hF0_val]
    exact hF0_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)

/-- Davydychev--Kalmykov identity (2.37): for every $\theta \in [0, \pi]$ with
$u = 4 \sin^2(\theta / 2)$,
$$\sum_{n=1}^{\infty} \frac{H_{n-1} u^n}{n^2 \binom{2n}{n}}
  = 4\mathrm{Cl}_3(\pi - \theta) - 2\theta\,\mathrm{Cl}_2(\pi - \theta)
    + 3\,\mathrm{Re}\,\zeta(3).$$ -/
public theorem tsum_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    (∑' n : ℕ, (harmonic n : ℝ) * (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      4 * multipleClausen [3] (π - θ) - 2 * θ * multipleClausen [2] (π - θ) +
        3 * (riemannZeta 3).re := by
  let S : ℝ → ℝ := fun t ↦
    ∑' n : ℕ, (harmonic n : ℝ) * (4 * Real.sin (t / 2) ^ 2) ^ (n + 1) /
      (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))
  let R : ℝ → ℝ := fun t ↦
    4 * multipleClausen [3] (π - t) - 2 * t * multipleClausen [2] (π - t) +
      3 * (riemannZeta 3).re
  have hc_bound : ∀ n, |(harmonic n : ℝ)| ≤ 5 * (n + 1 : ℝ) := fun n ↦ by
    rw [abs_of_nonneg (harmonic_nonneg_cast n)]
    have h1 := harmonic_cast_le_five_rpow_quarter n
    have h2 : (n + 1 : ℝ) ^ (1 / 4 : ℝ) ≤ (n + 1 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        (1 : ℝ) ≤ n + 1) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      simpa using this
    linarith
  have hS_cont : ContinuousOn S (Set.Icc 0 π) :=
    continuousOn_even_invBinom (C := 5) (by norm_num) fun n ↦ by
      rw [abs_of_nonneg (harmonic_nonneg_cast n)]
      exact harmonic_cast_le_five_rpow_quarter n
  have hR_cont : ContinuousOn R (Set.Icc 0 π) := by
    have hc3 : Continuous fun t : ℝ ↦ multipleClausen [3] (π - t) :=
      (continuous_multipleClausen_singleton (by decide)).comp (continuous_const.sub continuous_id)
    have hc2 : Continuous fun t : ℝ ↦ multipleClausen [2] (π - t) :=
      (continuous_multipleClausen_singleton le_rfl).comp (continuous_const.sub continuous_id)
    exact ((((continuous_const.mul hc3).sub ((continuous_const.mul continuous_id).mul hc2)).add
      continuous_const)).continuousOn
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) π, S t - R t = 0 := by
    refine eq_zero_on_Icc_of_deriv_eq_zero (hS_cont.sub hR_cont) (fun t ht ↦ ?_) ?_
    · have hsin_lt := sin_half_abs_lt_one ht
      have hcomp := (hasDerivAt_even_invBinom (c := fun n ↦ (harmonic n : ℝ)) (C := 5)
        (by norm_num) hc_bound hsin_lt).comp t (hasDerivAt_sin_half t)
      have hS_d : HasDerivAt S
          (2 * multipleClausen [2] (π - t) - 2 * t * Real.log (2 * Real.cos (t / 2))) t := by
        refine hcomp.congr_deriv ?_
        have h1 := cos_half_mul_odd_harmonic_pred ht
        linarith
      have hsub : HasDerivAt (fun u : ℝ ↦ π - u) (-1) t := (hasDerivAt_id t).const_sub π
      have hd3 := ((hasDerivAt_multipleClausen_three (π - t)).comp t hsub).const_mul 4
      have hd2 := (hasDerivAt_multipleClausen_two (by linarith [ht.2])
        (by linarith [ht.1, Real.pi_pos])).comp t hsub
      have hd2m := ((hasDerivAt_id t).const_mul 2).mul hd2
      have hR_d : HasDerivAt R
          (2 * multipleClausen [2] (π - t) - 2 * t * Real.log (2 * Real.cos (t / 2))) t := by
        refine ((hd3.sub hd2m).add (hasDerivAt_const t (3 * (riemannZeta 3).re))).congr_deriv ?_
        dsimp only [id_eq, Function.comp_apply]
        rw [show (π - t) / 2 = π / 2 - t / 2 by ring, Real.sin_pi_div_two_sub]
        ring
      exact (hS_d.sub hR_d).congr_deriv (by ring)
    · dsimp only [S, R]
      simp only [zero_div, Real.sin_zero, zero_pow two_ne_zero, mul_zero,
        zero_pow (Nat.succ_ne_zero _), zero_div, tsum_zero, sub_zero,
        multipleClausen_three_pi, multipleClausen_even_pi (n := 2) (by decide) le_rfl]
      ring
  exact sub_eq_zero.mp (hzero θ hθ)

private lemma cos_half_mul_odd_harmonic_diff {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) π) :
    Real.cos (θ / 2) *
        (∑' n : ℕ, ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) * (4 : ℝ) ^ (n + 1) *
          Real.sin (θ / 2) ^ (2 * n + 1) / ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      multipleClausen [2] θ + θ * Real.log (2 * Real.sin (θ / 2)) := by
  let d : ℕ → ℝ := fun n ↦ (harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)
  let g : ℝ → ℝ := fun x ↦
    ∑' n : ℕ, d n * (4 : ℝ) ^ (n + 1) * x ^ (2 * n + 1) /
      ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))
  let F : ℝ → ℝ := fun t ↦
    Real.cos (t / 2) * g (Real.sin (t / 2)) -
      (multipleClausen [2] t + t * Real.log (2 * Real.sin (t / 2)))
  have hd_bound : ∀ n, |d n| ≤ 15 * (n + 1 : ℝ) := fun n ↦ by
    dsimp only [d]
    have h1 := harmonic_two_mul_add_one_le n
    have h2 := harmonic_cast_le_five_rpow_quarter n
    have hnn1 : 0 ≤ (harmonic (2 * n + 1) : ℝ) := harmonic_nonneg_cast _
    have hnn2 : 0 ≤ (harmonic n : ℝ) := harmonic_nonneg_cast _
    have h3 : (n + 1 : ℝ) ^ (1 / 4 : ℝ) ≤ (n + 1 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        (1 : ℝ) ≤ n + 1) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      simpa using this
    rw [abs_le]; constructor <;> linarith
  have hg_cont_zero : ContinuousAt g 0 :=
    (hasDerivAt_odd_invBinom (c := d) (C := 15) (by norm_num) hd_bound
      (by simp : |(0 : ℝ)| < 1)).continuousAt
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) π, HasDerivAt F 0 t := by
    intro t ht
    have hsin_lt := sin_half_abs_lt_one ht
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hcos_pos := cos_half_pos_of_mem_Ioo ht
    have hsqrt := sqrt_one_sub_sin_half_sq ht
    have harcsin := arcsin_sin_half ht
    have hode := ode_odd_invBinom (c := d) (C := 15) (by norm_num) hd_bound hsin_lt
    have hode_rhs : 2 * d 0 +
        (∑' n : ℕ, 2 * (d (n + 1) - d n) * (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * (n + 1)) /
          ((2 * (n + 1)).choose (n + 1) : ℝ)) =
        t * Real.cos (t / 2) / Real.sin (t / 2) := by
      have hd0 : d 0 = 1 := by dsimp [d]; simp [harmonic_succ]
      have hdiff : ∀ n : ℕ, d (n + 1) - d n =
          -1 / (2 * (n + 1 : ℝ) * (2 * (n + 1 : ℝ) + 1)) := fun n ↦ by
        dsimp only [d]
        have hstep1 : harmonic (2 * (n + 1) + 1) =
            harmonic (2 * n + 1) + ((2 * n + 2 : ℕ) : ℚ)⁻¹ + ((2 * n + 3 : ℕ) : ℚ)⁻¹ := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega, harmonic_succ, harmonic_succ]
        rw [hstep1, harmonic_succ n]
        push_cast
        have h1 : (n + 1 : ℝ) ≠ 0 := by positivity
        have h2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
        have h3 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
        field_simp [h1, h2, h3]
        ring
      have h0_series : (∑' n : ℕ, (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * n) /
          ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
          t / (Real.sin (t / 2) * Real.cos (t / 2)) := by
        have h1 := tsum_pow_div_mul_centralBinom_eq_arcsin_div_sqrt hsin_lt
        rw [hsqrt, harcsin] at h1
        have hrel : (∑' n : ℕ, (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * n + 1) /
            ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
            Real.sin (t / 2) * ∑' n : ℕ, (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * n) /
              ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by
          rw [← tsum_mul_left]
          exact tsum_congr fun n ↦ by rw [pow_succ]; ring
        rw [hrel] at h1
        apply mul_left_cancel₀ hsin_pos.ne'
        rw [h1]
        field_simp [hsin_pos.ne', hcos_pos.ne']
      let b : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * n) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))
      have hb_sum : Summable b := by
        have h1 := summable_odd_series (a := fun _ ↦ (2 : ℝ)) (C := 2)
          (fun n ↦ by rw [abs_of_pos two_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
          hsin_pos.le (by simpa [abs_of_pos hsin_pos] using hsin_lt)
        refine h1.of_norm_bounded fun n ↦ ?_
        dsimp only [b]
        have h2 := four_pow_div_succ_mul_choose_le n
        have hcb_pos : (0 : ℝ) < ((2 * (n + 1)).choose (n + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        rw [Real.norm_eq_abs,
          abs_of_pos (div_pos (by positivity) (mul_pos (by positivity) hcb_pos)),
          abs_of_pos two_pos, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      have hb_shift : Summable (fun n : ℕ ↦ b (n + 1)) := (summable_nat_add_iff 1).mpr hb_sum
      have hb_mul : Summable (fun n : ℕ ↦ Real.sin (t / 2) ^ 2 * b n) := hb_sum.mul_left _
      have hdecomp : (1 - Real.sin (t / 2) ^ 2) * (∑' n : ℕ, b n) =
          b 0 + ∑' n : ℕ, (b (n + 1) - Real.sin (t / 2) ^ 2 * b n) := by
        rw [sub_mul, one_mul, ← tsum_mul_left, hb_sum.tsum_eq_zero_add, add_sub_assoc,
          ← hb_shift.tsum_sub hb_mul]
      have hb0 : b 0 = 2 := by dsimp [b]; norm_num [Nat.choose]
      have hterm_eq : ∀ n : ℕ, b (n + 1) - Real.sin (t / 2) ^ 2 * b n =
          2 * (d (n + 1) - d n) * (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * (n + 1)) /
            ((2 * (n + 1)).choose (n + 1) : ℝ) := fun n ↦ by
        rw [hdiff n]
        dsimp only [b]
        have hcb_rec := centralBinom_succ_eq n
        have hcb_ne : ((2 * (n + 1)).choose (n + 1) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        have hn1_ne : (n + 1 : ℝ) ≠ 0 := by positivity
        have h2n3_ne : (2 * (n + 1 : ℝ) + 1) ≠ 0 := by positivity
        have hb1 : (4 : ℝ) ^ (n + 1 + 1) * Real.sin (t / 2) ^ (2 * (n + 1)) /
            (((n + 1 : ℕ) + 1 : ℝ) * ((2 * (n + 1 + 1)).choose (n + 1 + 1) : ℝ)) =
            2 * (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * (n + 1)) /
              ((2 * (n + 1 : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by
          push_cast
          rw [show (n + 1 + 1 : ℕ) = n + 2 by omega, pow_succ (4 : ℝ) (n + 1), hcb_rec]
          field_simp [hcb_ne, h2n3_ne]
          ring
        rw [hb1, show Real.sin (t / 2) ^ 2 * ((4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * n) /
            ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
            (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * (n + 1)) /
              ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ)) by
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring]
        field_simp [hn1_ne, h2n3_ne, hcb_ne]
        ring
      simp_rw [← hterm_eq]
      have hsum_lhs : (2 : ℝ) + ∑' n : ℕ, (b (n + 1) - Real.sin (t / 2) ^ 2 * b n) =
          (1 - Real.sin (t / 2) ^ 2) * (∑' n : ℕ, b n) := by
        calc
          (2 : ℝ) + ∑' n : ℕ, (b (n + 1) - Real.sin (t / 2) ^ 2 * b n)
              = b 0 + ∑' n : ℕ, (b (n + 1) - Real.sin (t / 2) ^ 2 * b n) := by rw [hb0]
          _ = (1 - Real.sin (t / 2) ^ 2) * (∑' n : ℕ, b n) := hdecomp.symm
      rw [hd0, mul_one, hsum_lhs]
      have hcs : 1 - Real.sin (t / 2) ^ 2 = Real.cos (t / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      rw [hcs]
      change Real.cos (t / 2) ^ 2 * (∑' n : ℕ, (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * n) /
        ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) = _
      rw [h0_series]
      field_simp [hsin_pos.ne', hcos_pos.ne']
    rw [hode_rhs] at hode
    have hg_d := (hasDerivAt_odd_invBinom (c := d) (C := 15) (by norm_num) hd_bound
      hsin_lt).comp t (hasDerivAt_sin_half t)
    have hcos_d := hasDerivAt_cos_half t
    have hLHS_d : HasDerivAt (fun u : ℝ ↦ Real.cos (u / 2) * g (Real.sin (u / 2)))
        (t / 2 * (Real.cos (t / 2) / Real.sin (t / 2))) t := by
      refine (hcos_d.mul hg_d).congr_deriv ?_
      have hcs : Real.cos (t / 2) ^ 2 = 1 - Real.sin (t / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have h1 : Real.cos (t / 2) ^ 2 *
          (∑' n : ℕ, (2 * (n : ℝ) + 1) * d n * (4 : ℝ) ^ (n + 1) * Real.sin (t / 2) ^ (2 * n) /
            ((n + 1 : ℝ) * ((2 * (n + 1)).choose (n + 1) : ℝ))) -
          Real.sin (t / 2) * g (Real.sin (t / 2)) =
          t * Real.cos (t / 2) / Real.sin (t / 2) := by
        rw [hcs]; exact hode
      field_simp [hsin_pos.ne'] at h1 ⊢
      dsimp only [g, Function.comp_def] at h1 ⊢
      linarith
    have hcl2_d := hasDerivAt_multipleClausen_two ht.1 (by linarith [ht.2, Real.pi_pos])
    have hlog_d : HasDerivAt (fun u : ℝ ↦ u * Real.log (2 * Real.sin (u / 2)))
        (Real.log (2 * Real.sin (t / 2)) + t / 2 * (Real.cos (t / 2) / Real.sin (t / 2))) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (2 * Real.sin (u / 2)))
          (Real.cos (t / 2) / (2 * Real.sin (t / 2))) t := by
        have hl := ((hasDerivAt_sin_half t).const_mul 2).log (by positivity)
        refine hl.congr_deriv ?_
        field_simp [hsin_pos.ne']
      refine ((hasDerivAt_id t).mul h1).congr_deriv ?_
      dsimp only [id_eq]
      field_simp [hsin_pos.ne']
    have hRHS_d : HasDerivAt
        (fun u : ℝ ↦ multipleClausen [2] u + u * Real.log (2 * Real.sin (u / 2)))
        (t / 2 * (Real.cos (t / 2) / Real.sin (t / 2))) t :=
      (hcl2_d.add hlog_d).congr_deriv (by ring)
    exact (hLHS_d.sub hRHS_d).congr_deriv (by ring)
  have hconst : ∀ y ∈ Set.Ioo (0 : ℝ) π, F y = F θ := fun y hy ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hF_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hF_deriv u hu).deriv) hy hθ
  have hlim1 : Tendsto F (𝓝[>] 0) (𝓝 (F θ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with u hu
    exact (hconst u hu).symm
  have hlim2 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.cos (t / 2) * g (Real.sin (t / 2))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Real.cos (t / 2) * g (Real.sin (t / 2))) 0 :=
        (hasDerivAt_cos_half 0).continuousAt.mul
          (hg_cont_zero.comp_of_eq (hasDerivAt_sin_half 0).continuousAt (by simp))
      have h0 : Real.cos (0 / 2) * g (Real.sin (0 / 2)) = 0 := by
        dsimp only [g]
        simp only [zero_div, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div,
          tsum_zero]
      conv_rhs => rw [← h0]
      exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 : Tendsto (multipleClausen [2]) (𝓝[>] 0) (𝓝 0) := by
      have hc := ((continuous_multipleClausen_singleton le_rfl).continuousAt (x := (0 : ℝ))).tendsto
      rw [multipleClausen_even_zero (n := 2) (by decide)] at hc
      exact hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [sub_zero, add_zero] using h1.sub (h2.add tendsto_mul_log_two_sin_half_nhdsGT_zero)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)

private lemma tsum_harmonic_diff_eq {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    (∑' n : ℕ, ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) *
        (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      -2 * multipleClausen [3] θ - θ * multipleClausen [2] θ + 2 * (riemannZeta 3).re := by
  let d : ℕ → ℝ := fun n ↦ (harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)
  let S : ℝ → ℝ := fun t ↦
    ∑' n : ℕ, d n * (4 * Real.sin (t / 2) ^ 2) ^ (n + 1) /
      (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))
  let R : ℝ → ℝ := fun t ↦
    -2 * multipleClausen [3] t - t * multipleClausen [2] t + 2 * (riemannZeta 3).re
  have hd_q : ∀ n, |d n| ≤ 15 * ((n + 1 : ℝ) ^ (1 / 4 : ℝ)) := fun n ↦ by
    dsimp only [d]
    have h1 := harmonic_two_mul_add_one_le n
    have h2 := harmonic_cast_le_five_rpow_quarter n
    have hnn1 : 0 ≤ (harmonic (2 * n + 1) : ℝ) := harmonic_nonneg_cast _
    have hnn2 : 0 ≤ (harmonic n : ℝ) := harmonic_nonneg_cast _
    rw [abs_le]; constructor <;> linarith
  have hd_lin : ∀ n, |d n| ≤ 15 * (n + 1 : ℝ) := fun n ↦ by
    have h3 : (n + 1 : ℝ) ^ (1 / 4 : ℝ) ≤ (n + 1 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        (1 : ℝ) ≤ n + 1) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      simpa using this
    exact (hd_q n).trans (by linarith)
  have hS_cont : ContinuousOn S (Set.Icc 0 π) :=
    continuousOn_even_invBinom (by norm_num) hd_q
  have hR_cont : ContinuousOn R (Set.Icc 0 π) := by
    have hc3 := continuous_multipleClausen_singleton (n := 3) (by decide)
    have hc2 := continuous_multipleClausen_singleton (n := 2) le_rfl
    exact (((continuous_const.mul hc3).sub (continuous_id.mul hc2)).add
      continuous_const).continuousOn
  have hzero : ∀ t ∈ Set.Icc (0 : ℝ) π, S t - R t = 0 := by
    refine eq_zero_on_Icc_of_deriv_eq_zero (hS_cont.sub hR_cont) (fun t ht ↦ ?_) ?_
    · have hsin_lt := sin_half_abs_lt_one ht
      have hcomp := (hasDerivAt_even_invBinom (c := d) (C := 15) (by norm_num) hd_lin
        hsin_lt).comp t (hasDerivAt_sin_half t)
      have hS_d : HasDerivAt S (multipleClausen [2] t + t * Real.log (2 * Real.sin (t / 2))) t := by
        refine hcomp.congr_deriv ?_
        have h1 := cos_half_mul_odd_harmonic_diff ht
        dsimp only [d]
        linarith
      have hd3 := (hasDerivAt_multipleClausen_three t).const_mul (-2)
      have hd2 := hasDerivAt_multipleClausen_two ht.1 (by linarith [ht.2, Real.pi_pos])
      have hd2m := (hasDerivAt_id t).mul hd2
      have hR_d : HasDerivAt R (multipleClausen [2] t + t * Real.log (2 * Real.sin (t / 2))) t := by
        refine ((hd3.sub hd2m).add (hasDerivAt_const t (2 * (riemannZeta 3).re))).congr_deriv ?_
        dsimp only [id_eq]
        ring
      exact (hS_d.sub hR_d).congr_deriv (by ring)
    · dsimp only [S, R]
      simp only [zero_div, Real.sin_zero, zero_pow two_ne_zero, mul_zero,
        zero_pow (Nat.succ_ne_zero _), zero_div, tsum_zero, multipleClausen_three_zero,
        multipleClausen_even_zero (n := 2) (by decide)]
      ring
  exact sub_eq_zero.mp (hzero θ hθ)

/-- Davydychev--Kalmykov identity (2.67): for every $\theta \in [0, \pi]$ with
$u = 4 \sin^2(\theta / 2)$,
$$\sum_{n=1}^{\infty} \frac{H_{2n-1} u^n}{n^2 \binom{2n}{n}}
  = -2\mathrm{Cl}_3(\theta) + 4\mathrm{Cl}_3(\pi - \theta)
    - 2\theta\,\mathrm{Cl}_2(\pi - \theta) - \theta\,\mathrm{Cl}_2(\theta)
    + 5\,\mathrm{Re}\,\zeta(3).$$ -/
public theorem tsum_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom_eq {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    (∑' n : ℕ, (harmonic (2 * n + 1) : ℝ) * (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      -2 * multipleClausen [3] θ + 4 * multipleClausen [3] (π - θ) -
        2 * θ * multipleClausen [2] (π - θ) - θ * multipleClausen [2] θ +
        5 * (riemannZeta 3).re := by
  have hu : |4 * Real.sin (θ / 2) ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [Real.sin_sq_le_one (θ / 2)]
  have hs_pred := summable_harmonic_pred_mul_pow_div_sq_mul_centralBinom hu
  have hs_2pred := summable_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom hu
  have hdiff := tsum_harmonic_diff_eq hθ
  have hpred := tsum_harmonic_pred_mul_pow_div_sq_mul_centralBinom_eq hθ
  have hsub : (∑' n : ℕ, (harmonic (2 * n + 1) : ℝ) * (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) -
      (∑' n : ℕ, (harmonic n : ℝ) * (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      ∑' n : ℕ, ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) *
        (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) := by
    rw [← hs_2pred.tsum_sub hs_pred]
    exact tsum_congr fun n ↦ by ring
  linarith

/-- Combined harmonic-difference inverse central binomial identity: for every $\theta \in [0, \pi]$
with $u = 4 \sin^2(\theta / 2)$,
$$\sum_{n=1}^{\infty} \frac{(H_{2n} - H_{n-1}) u^n}{n^2 \binom{2n}{n}}
  = \mathrm{Re}\,\zeta(3) - \mathrm{Cl}_3(\theta)
    + \frac{\theta^2}{2} \log\!\left(2 \sin\frac{\theta}{2}\right).$$ -/
public theorem tsum_harmonic_two_mul_sub_pred_mul_pow_div_sq_mul_centralBinom_eq {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) :
    (∑' n : ℕ, ((harmonic (2 * (n + 1)) : ℝ) - (harmonic n : ℝ)) *
        (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      (riemannZeta 3).re - multipleClausen [3] θ +
        θ ^ 2 / 2 * Real.log (2 * Real.sin (θ / 2)) := by
  have hu : |4 * Real.sin (θ / 2) ^ 2| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [Real.sin_sq_le_one (θ / 2)]
  have hs_pred := summable_harmonic_pred_mul_pow_div_sq_mul_centralBinom hu
  have hs_2pred := summable_harmonic_two_mul_pred_mul_pow_div_sq_mul_centralBinom hu
  have hs_cube := summable_pow_div_cube_mul_centralBinom hu
  have hs_diff : Summable (fun n : ℕ ↦ ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) *
      (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
      (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) :=
    (hs_2pred.sub hs_pred).congr fun n ↦ by ring
  have hsplit : (∑' n : ℕ, ((harmonic (2 * (n + 1)) : ℝ) - (harmonic n : ℝ)) *
        (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) =
      (∑' n : ℕ, ((harmonic (2 * n + 1) : ℝ) - (harmonic n : ℝ)) *
        (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ))) +
      (1 / 2 : ℝ) * (∑' n : ℕ, (4 * Real.sin (θ / 2) ^ 2) ^ (n + 1) /
        (((n + 1 : ℝ) ^ 3) * ((2 * (n + 1)).choose (n + 1) : ℝ))) := by
    rw [← tsum_mul_left, ← hs_diff.tsum_add (hs_cube.mul_left (1 / 2 : ℝ))]
    refine tsum_congr fun n ↦ ?_
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hcb : ((2 * (n + 1)).choose (n + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    push_cast
    field_simp [hn1, hcb]
    ring
  rw [hsplit, tsum_harmonic_diff_eq hθ, tsum_pow_div_cube_mul_centralBinom_eq hθ]
  ring

end DavydychevKalmykov

end Real
