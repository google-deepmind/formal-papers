module

public import PaperLib.Analysis.UnivalentFunctions.Subordination

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Higher-Order Jack's Lemma and Nunokawa's Lemma

This module establishes the higher-order boundary-maximum derivative lemma
(`Complex.jacks_lemma_of_order`, generalizing Jack's lemma to functions vanishing to order at
least `m ≥ 1` at the origin) and Nunokawa's lemma (`Complex.nunokawa_lemma` and its convergent
power-series form `Complex.nunokawa_lemma_of_hasSum`) controlling the boundary logarithmic
derivative `z₀ p'(z₀) / p(z₀)` at the first point `z₀` where a normalized analytic function leaves
the open right half-plane.

## Main declarations

- `Complex.jacks_lemma_of_order`: if `ω` is holomorphic on `Metric.ball 0 R` with
  `iteratedDeriv k ω 0 = 0` for all `k < m` (`1 ≤ m`) and `‖ω ·‖` attains its maximum on
  `Metric.closedBall 0 r` (`0 < r < R`) at `z₀` (`‖z₀‖ = r`) with `ω z₀ ≠ 0`, then
  `z₀ * deriv ω z₀ / ω z₀` is a real number `k ≥ m`.
- `Complex.nunokawa_lemma`: if `p` is holomorphic on `Metric.ball 0 1` with `p 0 = 1`,
  `iteratedDeriv k p 0 = 0` for `1 ≤ k < m` (`1 ≤ m`), `0 < (p z).re` on `Metric.ball 0 ‖z₀‖`,
  `(p z₀).re = 0`, and `p z₀ ≠ 0`, then `p z₀ = ±‖p z₀‖ * I` and `z₀ * deriv p z₀ / p z₀ = k * I`
  with `k ≥ (m / 2) * (‖p z₀‖ + ‖p z₀‖⁻¹) ≥ m` in the `+` branch and
  `k ≤ -(m / 2) * (‖p z₀‖ + ‖p z₀‖⁻¹) ≤ -m` in the `-` branch.
- `Complex.nunokawa_lemma_of_hasSum`: power-series formulation of `Complex.nunokawa_lemma`
  assuming `HasSum (fun n : ℕ ↦ c (n + m) * z ^ (n + m)) (p z - 1)` on `Metric.ball 0 1`.
- `Complex.exists_nunokawa_witness`: non-vacuity witness `p z = Complex.exp (Real.pi * z)` at
  `z₀ = (1 / 2 : ℂ) * I`, `m = 1`, where `p z₀ = I` and `z₀ * deriv p z₀ / p z₀ = (π / 2) * I`.
- `Complex.not_jacks_lemma_of_order_const_one`: sharpness counterexample `ω z = 1` for the
  vanishing condition at `0` in `Complex.jacks_lemma_of_order`.
- `Complex.not_nunokawa_of_eq_zero`: sharpness counterexample `p z = 1 - 2 * z` at `z₀ = 1 / 2`
  for the nonvanishing condition `p z₀ ≠ 0` in `Complex.nunokawa_lemma`.

## References

* M. M. Motamedinezhad, R. Kargar, *Some new inequalities for univalent functions*,
  arXiv:1809.03022 (2018) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Higher-order Jack's lemma -/

section JacksLemmaOfOrder

private noncomputable def dslopeIter : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | n + 1, f => dslope (dslopeIter n f) 0

private lemma dslopeIter_spec {ω : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 R)) {m : ℕ}
    (hω_zero : ∀ k < m, iteratedDeriv k ω 0 = 0) :
    ∀ n ≤ m, DifferentiableOn ℂ (dslopeIter n ω) (Metric.ball 0 R) ∧
      (∀ z, ω z = z ^ n * dslopeIter n ω z) ∧
      ((m - n : ℕ) : ℕ∞) ≤ analyticOrderAt (dslopeIter n ω) 0 := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := mem_ball_self hR
  have hω_an : AnalyticAt ℂ ω 0 := hω.analyticAt (isOpen_ball.mem_nhds h0_mem)
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨hω, fun z ↦ by simp [dslopeIter], ?_⟩
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hω_an).mpr hω_zero
  | succ n ih =>
    intro hnm
    obtain ⟨hg_diff, hg_eq, hg_ord⟩ := ih (Nat.le_of_succ_le hnm)
    have hmn_pos : 1 ≤ m - n := by omega
    have hg0_ord : analyticOrderAt (dslopeIter n ω) 0 ≠ 0 := by
      have h1 : (1 : ℕ∞) ≤ ((m - n : ℕ) : ℕ∞) := by exact_mod_cast hmn_pos
      exact ne_of_gt (lt_of_lt_of_le (by simp) (h1.trans hg_ord))
    have hg0 : dslopeIter n ω 0 = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero hg0_ord
    have hg'_diff : DifferentiableOn ℂ (dslopeIter (n + 1) ω) (Metric.ball 0 R) :=
      (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hg_diff
    have hg'_eq : ∀ z, ω z = z ^ (n + 1) * dslopeIter (n + 1) ω z := fun z ↦ by
      have hs := sub_smul_dslope (dslopeIter n ω) 0 z
      rw [sub_zero, smul_eq_mul, hg0, sub_zero] at hs
      rw [hg_eq z, ← hs, dslopeIter, pow_succ, mul_assoc]
    refine ⟨hg'_diff, hg'_eq, ?_⟩
    have hprod : dslopeIter n ω = id * dslopeIter (n + 1) ω := funext fun z ↦ by
      have hs := sub_smul_dslope (dslopeIter n ω) 0 z
      rw [sub_zero, smul_eq_mul, hg0, sub_zero] at hs
      exact hs.symm
    have hg'_an : AnalyticAt ℂ (dslopeIter (n + 1) ω) 0 :=
      hg'_diff.analyticAt (isOpen_ball.mem_nhds h0_mem)
    have hord_mul : analyticOrderAt (dslopeIter n ω) 0 =
        analyticOrderAt (dslopeIter (n + 1) ω) 0 + 1 := by
      rw [hprod, analyticOrderAt_mul analyticAt_id hg'_an, analyticOrderAt_id, add_comm]
    have hsub_eq : ((m - n : ℕ) : ℕ∞) = ((m - (n + 1) : ℕ) : ℕ∞) + 1 := by
      exact_mod_cast (show m - n = (m - (n + 1)) + 1 by omega)
    rw [hsub_eq, hord_mul] at hg_ord
    exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hg_ord

private lemma isMaxOn_of_eq_pow_mul {ω g : ℂ → ℂ} {r R : ℝ} {m : ℕ}
    (hr : 0 < r) (hrR : r < R) (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hω_eq : ∀ z, ω z = z ^ m * g z) {z₀ : ℂ} (hz₀ : ‖z₀‖ = r)
    (hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀) :
    IsMaxOn (fun z ↦ ‖g z‖) (Metric.closedBall 0 r) z₀ := by
  have hρ_bound : ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, ‖g w‖ ≤ ‖ω z₀‖ / ρ ^ m := by
    intro ρ hρ hρr w hw
    have hd : DiffContOnCl ℂ g (Metric.ball 0 ρ) :=
      hg_diff.diffContOnCl_ball (closedBall_subset_ball (hρr.trans hrR))
    have hfront : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖g ζ‖ ≤ ‖ω z₀‖ / ρ ^ m := by
      intro ζ hζ
      have hζ_norm : ‖ζ‖ = ρ := by
        simpa [mem_sphere_iff_norm, sub_zero] using frontier_ball_subset_sphere hζ
      have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) r :=
        mem_closedBall_zero_iff.mpr (hζ_norm.le.trans hρr.le)
      have hω_le : ‖ω ζ‖ ≤ ‖ω z₀‖ := hmax hζ_cb
      have hρm_pos : 0 < ρ ^ m := pow_pos hρ m
      rw [hω_eq ζ, norm_mul, norm_pow, hζ_norm] at hω_le
      exact (le_div_iff₀' hρm_pos).mpr hω_le
    have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) ρ) := by
      rwa [closure_ball (0 : ℂ) hρ.ne']
    exact _root_.Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfront hw_cl
  have hball_le : ∀ w ∈ Metric.ball (0 : ℂ) r, ‖g w‖ ≤ ‖g z₀‖ := by
    intro w hw
    have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    have ha_lt : max ‖w‖ 0 < r := max_lt hw_lt hr
    have hle_ev : ∀ᶠ ρ in 𝓝[<] r, ‖g w‖ ≤ ‖ω z₀‖ / ρ ^ m := by
      filter_upwards [Ioo_mem_nhdsLT ha_lt] with ρ hρ
      have hρ_pos : 0 < ρ := lt_of_le_of_lt (le_max_right ‖w‖ 0) hρ.1
      have hw_cb : w ∈ Metric.closedBall (0 : ℂ) ρ :=
        mem_closedBall_zero_iff.mpr (le_trans (le_max_left ‖w‖ 0) hρ.1.le)
      exact hρ_bound ρ hρ_pos hρ.2 w hw_cb
    have htend : Tendsto (fun ρ : ℝ ↦ ‖ω z₀‖ / ρ ^ m) (𝓝[<] r) (𝓝 (‖ω z₀‖ / r ^ m)) := by
      have hcont : ContinuousAt (fun ρ : ℝ ↦ ‖ω z₀‖ / ρ ^ m) r :=
        continuousAt_const.div (continuousAt_id.pow m) (pow_ne_zero m hr.ne')
      exact hcont.continuousWithinAt.tendsto
    have hdiv_le : ‖g w‖ ≤ ‖ω z₀‖ / r ^ m := ge_of_tendsto htend hle_ev
    have hrm_pos : 0 < r ^ m := pow_pos hr m
    have hgz₀_eq : ‖ω z₀‖ / r ^ m = ‖g z₀‖ := by
      rw [hω_eq z₀, norm_mul, norm_pow, hz₀, mul_div_cancel_left₀ _ hrm_pos.ne']
    rwa [hgz₀_eq] at hdiv_le
  intro w hw
  have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) r) := by rwa [closure_ball (0 : ℂ) hr.ne']
  have : (𝓝[Metric.ball (0 : ℂ) r] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hw_cl
  have hg_at : ContinuousAt (fun u ↦ ‖g u‖) w :=
    (hg_diff.differentiableAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball hrR hw))).continuousAt.norm
  have hev : ∀ᶠ u in 𝓝[Metric.ball (0 : ℂ) r] w, ‖g u‖ ≤ ‖g z₀‖ :=
    eventually_nhdsWithin_of_forall fun u hu ↦ hball_le u hu
  exact le_of_tendsto hg_at.continuousWithinAt hev

private lemma hasDerivAt_normSq_comp {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u').re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma mul_deriv_div_eq_nonneg_of_isMaxOn {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = r) (hg_at : DifferentiableAt ℂ g z₀)
    (hmax : IsMaxOn (fun z ↦ ‖g z‖) (Metric.closedBall 0 r) z₀) (hgz₀ : g z₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ z₀ * deriv g z₀ / g z₀ = (c : ℂ) := by
  set v : ℂ := z₀ * deriv g z₀ / g z₀
  have hv_mul : z₀ * deriv g z₀ = v * g z₀ := (div_mul_cancel₀ _ hgz₀).symm
  have hcz : starRingEnd ℂ (g z₀) * g z₀ = (normSq (g z₀) : ℂ) := by rw [mul_comm, mul_conj]
  have hv_im : v.im = 0 := by
    let γ : ℝ → ℂ := fun θ ↦ z₀ * exp ((θ : ℂ) * I)
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hexp : HasDerivAt (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
    have hcomp_d : HasDerivAt (fun θ : ℝ ↦ g (γ θ)) ((z₀ * I) * deriv g z₀) 0 :=
      (hγ0.symm ▸ hg_at.hasDerivAt : HasDerivAt g (deriv g z₀) (γ 0)).scomp 0 (hexp.const_mul z₀)
    have hφ_max : IsLocalMax (fun θ : ℝ ↦ normSq (g (γ θ))) 0 :=
      Filter.Eventually.of_forall fun θ ↦ by
        simp only [hγ0, normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmax (by
          rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, hz₀])) 2
    have hzero := hφ_max.hasDerivAt_eq_zero (hasDerivAt_normSq_comp hcomp_d)
    rw [hγ0] at hzero
    have halg : starRingEnd ℂ (g z₀) * ((z₀ * I) * deriv g z₀) =
        (normSq (g z₀) : ℂ) * (I * v) := by
      calc starRingEnd ℂ (g z₀) * ((z₀ * I) * deriv g z₀)
          = starRingEnd ℂ (g z₀) * (I * (v * g z₀)) := by rw [← hv_mul]; ring
        _ = (normSq (g z₀) : ℂ) * (I * v) := by linear_combination (I * v) * hcz
    rw [halg, re_ofReal_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at hzero
    nlinarith [normSq_pos.mpr hgz₀]
  have hv_re : 0 ≤ v.re := by
    let ψ : ℝ → ℝ := fun t ↦ normSq (g ((t : ℂ) * z₀))
    have hray_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z₀) z₀ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const z₀
    have hg_1 : HasDerivAt g (deriv g z₀) (((1 : ℝ) : ℂ) * z₀) := by
      simpa using hg_at.hasDerivAt
    have hψ_d : HasDerivAt ψ
        (2 * (starRingEnd ℂ (g z₀) * (z₀ * deriv g z₀)).re) 1 := by
      simpa using hasDerivAt_normSq_comp (hg_1.scomp (1 : ℝ) hray_d)
    have hslope_tendsto :
        Tendsto (slope ψ 1) (𝓝[<] (1 : ℝ))
          (𝓝 (2 * (starRingEnd ℂ (g z₀) * (z₀ * deriv g z₀)).re)) :=
      (hasDerivAt_iff_tendsto_slope.mp hψ_d).mono_left
        (nhdsWithin_mono 1 fun _ ht ↦ ne_of_lt ht)
    have hslope_nonneg : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ slope ψ 1 t := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have htz_cb : (t : ℂ) * z₀ ∈ Metric.closedBall (0 : ℂ) r := by
        rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, hz₀]
        exact mul_le_of_le_one_left hr.le ht.2.le
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (by
        simp only [ψ, ofReal_one, one_mul, normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmax htz_cb) 2)) (sub_nonpos.mpr ht.2.le)
    have hd_nonneg := ge_of_tendsto hslope_tendsto hslope_nonneg
    have halg : starRingEnd ℂ (g z₀) * (z₀ * deriv g z₀) = (normSq (g z₀) : ℂ) * v := by
      rw [hv_mul]; linear_combination v * hcz
    rw [halg, re_ofReal_mul] at hd_nonneg
    nlinarith [normSq_pos.mpr hgz₀]
  exact ⟨v.re, hv_re, Complex.ext rfl (by simp [hv_im])⟩

/-- **Higher-order Jack's lemma.** If `ω : ℂ → ℂ` is holomorphic on `Metric.ball 0 R` with
`iteratedDeriv k ω 0 = 0` for all `k < m` (`1 ≤ m`), and `‖ω ·‖` attains its maximum on
`Metric.closedBall 0 r` (`0 < r < R`) at a boundary point `z₀` (`‖z₀‖ = r`) with `ω z₀ ≠ 0`,
then `z₀ * deriv ω z₀ / ω z₀` is a real number `k ≥ m`. -/
theorem jacks_lemma_of_order {ω : ℂ → ℂ} {r R : ℝ} {m : ℕ}
    (hr : 0 < r) (hrR : r < R) (hm : 1 ≤ m)
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 R))
    (hω_zero : ∀ k < m, iteratedDeriv k ω 0 = 0)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = r)
    (hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀)
    (hωz₀ : ω z₀ ≠ 0) :
    ∃ k : ℝ, (m : ℝ) ≤ k ∧ z₀ * deriv ω z₀ / ω z₀ = (k : ℂ) := by
  have hR_pos : 0 < R := hr.trans hrR
  obtain ⟨hg_diff, hω_eq, _⟩ := dslopeIter_spec hR_pos hω hω_zero m le_rfl
  let g : ℂ → ℂ := dslopeIter m ω
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz₀]; exact hrR
  have hg_at : DifferentiableAt ℂ g z₀ := hg_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_mem)
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀ ▸ hr)
  have hgz₀ : g z₀ ≠ 0 := by
    intro h0
    dsimp only [g] at h0
    apply hωz₀
    rw [hω_eq z₀, h0, mul_zero]
  have hg_max : IsMaxOn (fun z ↦ ‖g z‖) (Metric.closedBall 0 r) z₀ :=
    isMaxOn_of_eq_pow_mul hr hrR hg_diff hω_eq hz₀ hmax
  obtain ⟨c, hc_nonneg, hc_eq⟩ := mul_deriv_div_eq_nonneg_of_isMaxOn hr hz₀ hg_at hg_max hgz₀
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ m) ((m : ℂ) * z₀ ^ (m - 1)) z₀ := hasDerivAt_pow m z₀
  have hω_hd : HasDerivAt ω ((m : ℂ) * z₀ ^ (m - 1) * g z₀ + z₀ ^ m * deriv g z₀) z₀ :=
    (hpow.mul hg_at.hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall hω_eq)
  have hzpow_ne : z₀ ^ m ≠ 0 := pow_ne_zero m hz₀_ne
  have hmul_pow : z₀ * z₀ ^ (m - 1) = z₀ ^ m := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hm]
  have hlog_eq : z₀ * deriv ω z₀ / ω z₀ = (m : ℂ) + z₀ * deriv g z₀ / g z₀ := by
    rw [hω_hd.deriv, hω_eq z₀]
    calc z₀ * ((m : ℂ) * z₀ ^ (m - 1) * g z₀ + z₀ ^ m * deriv g z₀) / (z₀ ^ m * g z₀)
        = ((m : ℂ) * (z₀ * z₀ ^ (m - 1)) * g z₀ + z₀ ^ m * (z₀ * deriv g z₀)) /
            (z₀ ^ m * g z₀) := by ring
      _ = ((m : ℂ) * (z₀ ^ m * g z₀) + z₀ ^ m * (z₀ * deriv g z₀)) / (z₀ ^ m * g z₀) := by
          rw [hmul_pow]; ring
      _ = (m : ℂ) + z₀ * deriv g z₀ / g z₀ := by
          field_simp [hzpow_ne, hgz₀]
  refine ⟨(m : ℝ) + c, by linarith, ?_⟩
  rw [hlog_eq, hc_eq, ofReal_add, ofReal_natCast]

end JacksLemmaOfOrder

/-! ### Nunokawa's lemma -/

section NunokawaLemma

private lemma exists_radius_one_add_ne_zero {p : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (p z).re) :
    ∃ R : ℝ, r < R ∧ R < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) R, p z + 1 ≠ 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | p z + 1 ≠ 0}
  have hU_open : IsOpen U :=
    (hp.continuousOn.add continuousOn_const).isOpen_inter_preimage isOpen_ball isOpen_ne
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ U := by
    intro z hz
    refine ⟨closedBall_subset_ball hr1 hz, fun h0 ↦ ?_⟩
    have hre0 := congrArg re h0
    simp only [add_re, one_re, zero_re] at hre0
    linarith [hre z hz]
  obtain ⟨δ, hδ_pos, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hU_open hsub
  refine ⟨min ((r + 1) / 2) (r + δ), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < r + δ := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
  by_cases hzr : ‖z‖ ≤ r
  · exact (hsub (mem_closedBall_zero_iff.mpr hzr)).2
  · have hrz : r < ‖z‖ := lt_of_not_ge hzr
    have hz_pos : 0 < ‖z‖ := hr0.trans hrz
    let w : ℂ := ((r / ‖z‖ : ℝ) : ℂ) * z
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, norm_real,
        Real.norm_of_nonneg (div_nonneg hr0.le hz_pos.le), div_mul_cancel₀ _ hz_pos.ne']
    have hdist : dist z w < δ := by
      rw [dist_eq_norm]
      have hsub_eq : z - w = ((1 - r / ‖z‖ : ℝ) : ℂ) * z := by
        dsimp [w]; push_cast; ring
      have h1r : 0 ≤ 1 - r / ‖z‖ := sub_nonneg.mpr ((div_le_one hz_pos).mpr hrz.le)
      rw [hsub_eq, norm_mul, norm_real, Real.norm_of_nonneg h1r, sub_mul, one_mul,
        div_mul_cancel₀ _ hz_pos.ne']
      linarith
    have hz_thick : z ∈ Metric.thickening δ (Metric.closedBall (0 : ℂ) r) :=
      mem_thickening_iff.mpr ⟨w, hw_cb, hdist⟩
    exact (hthick hz_thick).2

private lemma iteratedDeriv_cayley_eq_zero {p : ℂ → ℂ} {m : ℕ} {R : ℝ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hp_vanish : ∀ k, 1 ≤ k → k < m → iteratedDeriv k p 0 = 0)
    (hR : 0 < R) (hR1 : R ≤ 1) (hden : ∀ z ∈ Metric.ball (0 : ℂ) R, p z + 1 ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ (p z - 1) / (p z + 1)) (Metric.ball 0 R) ∧
      ∀ k < m, iteratedDeriv k (fun z ↦ (p z - 1) / (p z + 1)) 0 = 0 := by
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (p z + 1)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R) :=
    ((hp.mono (ball_subset_ball hR1)).sub (differentiableOn_const 1)).div
      ((hp.mono (ball_subset_ball hR1)).add (differentiableOn_const 1)) hden
  refine ⟨hω_diff, ?_⟩
  have hp_an : AnalyticAt ℂ p 0 := hp.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hp1_an : AnalyticAt ℂ (fun z ↦ p z - 1) 0 := hp_an.sub analyticAt_const
  have hp1_vanish : ∀ k < m, iteratedDeriv k (fun z ↦ p z - 1) 0 = 0 := fun k hk ↦ by
    cases k with
    | zero => simp [hp0]
    | succ j =>
      have hcd : ContDiffAt ℂ (j + 1) p 0 := hp_an.contDiffAt
      rw [iteratedDeriv_fun_sub hcd contDiffAt_const, iteratedDeriv_const]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
      exact hp_vanish (j + 1) (by omega) hk
  have hm_le : (m : ℕ∞) ≤ analyticOrderAt (fun z ↦ p z - 1) 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hp1_an).mpr hp1_vanish
  have hinv_an : AnalyticAt ℂ (fun z ↦ (p z + 1)⁻¹) 0 :=
    (hp_an.add analyticAt_const).inv (by dsimp; rw [hp0]; norm_num)
  have hprod : ω = (fun z ↦ p z - 1) * (fun z ↦ (p z + 1)⁻¹) := by
    ext z; simp [ω, div_eq_mul_inv]
  have hω_ord : (m : ℕ∞) ≤ analyticOrderAt ω 0 := by
    rw [hprod, analyticOrderAt_mul hp1_an hinv_an]
    exact hm_le.trans le_self_add
  have hω_an : AnalyticAt ℂ ω 0 := hω_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hω_an).mp hω_ord

private lemma nunokawa_branch_algebra {z₀ p_z₀ dp_z₀ : ℂ} {c : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hm_le : (m : ℝ) ≤ c) (hre : p_z₀.re = 0) (hpz₀ : p_z₀ ≠ 0)
    (hlog : z₀ * dp_z₀ / p_z₀ = (c : ℂ) * ((p_z₀ - p_z₀⁻¹) / 2)) :
    ∃ k : ℝ, z₀ * dp_z₀ / p_z₀ = (k : ℂ) * I ∧
      (p_z₀ = (‖p_z₀‖ : ℂ) * I ∨ p_z₀ = -((‖p_z₀‖ : ℂ) * I)) ∧
      (p_z₀ = (‖p_z₀‖ : ℂ) * I →
        (m : ℝ) / 2 * (‖p_z₀‖ + ‖p_z₀‖⁻¹) ≤ k ∧
          (m : ℝ) ≤ (m : ℝ) / 2 * (‖p_z₀‖ + ‖p_z₀‖⁻¹)) ∧
      (p_z₀ = -((‖p_z₀‖ : ℂ) * I) →
        k ≤ -((m : ℝ) / 2 * (‖p_z₀‖ + ‖p_z₀‖⁻¹)) ∧
          -((m : ℝ) / 2 * (‖p_z₀‖ + ‖p_z₀‖⁻¹)) ≤ -(m : ℝ)) := by
  set a : ℝ := ‖p_z₀‖
  have ha_pos : 0 < a := norm_pos_iff.mpr hpz₀
  have htwo_le : (2 : ℝ) ≤ a + a⁻¹ := by
    have hsq : 0 ≤ (a - 1) ^ 2 := sq_nonneg _
    have hmul : 2 * a ≤ a * a + 1 := by linarith
    have hdiv := (div_le_div_iff_of_pos_right ha_pos).mpr hmul
    simpa [add_div, mul_div_cancel_right₀ _ ha_pos.ne', one_div] using hdiv
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hm_le_bound : (m : ℝ) ≤ (m : ℝ) / 2 * (a + a⁻¹) := by
    calc (m : ℝ) = (m : ℝ) / 2 * 2 := by ring
      _ ≤ (m : ℝ) / 2 * (a + a⁻¹) := mul_le_mul_of_nonneg_left htwo_le hm_nonneg
  have him_ne : p_z₀.im ≠ 0 := fun him0 ↦ hpz₀ (Complex.ext hre him0)
  have hp_eq_im : p_z₀ = (p_z₀.im : ℂ) * I := by
    simpa [hre] using (re_add_im p_z₀).symm
  have hnorm_eq : a = |p_z₀.im| := by
    dsimp [a]
    nth_rw 1 [hp_eq_im]
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
  rcases him_ne.lt_or_gt with him_neg | him_pos
  · have hpa : p_z₀ = -((a : ℂ) * I) := by
      calc p_z₀ = (p_z₀.im : ℂ) * I := hp_eq_im
        _ = -(((|p_z₀.im| : ℝ) : ℂ) * I) := by rw [abs_of_neg him_neg]; push_cast; ring
        _ = -((a : ℂ) * I) := by rw [hnorm_eq]
    have hpinv : p_z₀⁻¹ = ((a⁻¹ : ℝ) : ℂ) * I := by
      have hmul : -((a : ℂ) * I) * (((a⁻¹ : ℝ) : ℂ) * I) = 1 := by
        rw [ofReal_inv]
        calc -((a : ℂ) * I) * (((a : ℂ)⁻¹) * I)
            = -((a : ℂ) * (a : ℂ)⁻¹) * (I * I) := by ring
          _ = -1 * (-1) := by rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr ha_pos.ne'), I_mul_I]
          _ = 1 := by norm_num
      rw [hpa]
      exact inv_eq_of_mul_eq_one_right hmul
    let k : ℝ := -(c / 2 * (a + a⁻¹))
    have hval : z₀ * dp_z₀ / p_z₀ = (k : ℂ) * I := by
      rw [hlog, hpinv, hpa]
      simp only [k, ofReal_neg, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_add, ofReal_inv]
      ring
    refine ⟨k, hval, Or.inr hpa, fun hpos ↦ False.elim ?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · have h0 : (2 : ℂ) * (a : ℂ) * I = 0 := by linear_combination hpos.symm.trans hpa
      have h0' : (a : ℂ) = 0 := by
        simpa [I_ne_zero] using (mul_eq_zero.mp h0).resolve_right I_ne_zero
      exact ha_pos.ne' (ofReal_eq_zero.mp h0')
    · dsimp [k]
      have hsum_pos : 0 < a + a⁻¹ := add_pos ha_pos (inv_pos.mpr ha_pos)
      have hdiv_le : (m : ℝ) / 2 ≤ c / 2 :=
        div_le_div_of_nonneg_right hm_le (by norm_num : (0 : ℝ) ≤ 2)
      linarith [mul_le_mul_of_nonneg_right hdiv_le hsum_pos.le]
    · linarith
  · have hpa : p_z₀ = (a : ℂ) * I := by
      calc p_z₀ = (p_z₀.im : ℂ) * I := hp_eq_im
        _ = ((|p_z₀.im| : ℝ) : ℂ) * I := by rw [abs_of_pos him_pos]
        _ = (a : ℂ) * I := by rw [hnorm_eq]
    have hpinv : p_z₀⁻¹ = -(((a⁻¹ : ℝ) : ℂ) * I) := by
      have hmul : ((a : ℂ) * I) * -(((a⁻¹ : ℝ) : ℂ) * I) = 1 := by
        rw [ofReal_inv]
        calc ((a : ℂ) * I) * -(((a : ℂ)⁻¹) * I)
            = -((a : ℂ) * (a : ℂ)⁻¹) * (I * I) := by ring
          _ = -1 * (-1) := by rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr ha_pos.ne'), I_mul_I]
          _ = 1 := by norm_num
      rw [hpa]
      exact inv_eq_of_mul_eq_one_right hmul
    let k : ℝ := c / 2 * (a + a⁻¹)
    have hval : z₀ * dp_z₀ / p_z₀ = (k : ℂ) * I := by
      rw [hlog, hpinv, hpa]
      simp only [k, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_add, ofReal_inv]
      ring
    refine ⟨k, hval, Or.inl hpa, fun _ ↦ ⟨?_, hm_le_bound⟩, fun hneg ↦ False.elim ?_⟩
    · dsimp [k]
      have hsum_pos : 0 < a + a⁻¹ := add_pos ha_pos (inv_pos.mpr ha_pos)
      have hdiv_le : (m : ℝ) / 2 ≤ c / 2 :=
        div_le_div_of_nonneg_right hm_le (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_right hdiv_le hsum_pos.le
    · have h0 : (2 : ℂ) * (a : ℂ) * I = 0 := by linear_combination hpa.symm.trans hneg
      have h0' : (a : ℂ) = 0 := by
        simpa [I_ne_zero] using (mul_eq_zero.mp h0).resolve_right I_ne_zero
      exact ha_pos.ne' (ofReal_eq_zero.mp h0')

/-- **Nunokawa's lemma.** Suppose `p : ℂ → ℂ` is holomorphic on `Metric.ball 0 1` with `p 0 = 1`
and `iteratedDeriv k p 0 = 0` for `1 ≤ k < m` (`1 ≤ m`). If `z₀ ∈ Metric.ball 0 1` satisfies
`0 < (p z).re` for all `z ∈ Metric.ball 0 ‖z₀‖`, `(p z₀).re = 0`, and `p z₀ ≠ 0`, then
`p z₀ = ±‖p z₀‖ * I` and `z₀ * deriv p z₀ / p z₀ = k * I` for a real `k` satisfying
`k ≥ (m / 2) * (‖p z₀‖ + ‖p z₀‖⁻¹) ≥ m` when `p z₀ = ‖p z₀‖ * I`, and
`k ≤ -(m / 2) * (‖p z₀‖ + ‖p z₀‖⁻¹) ≤ -m` when `p z₀ = -‖p z₀‖ * I`. -/
theorem nunokawa_lemma {p : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hp_vanish : ∀ k, 1 ≤ k → k < m → iteratedDeriv k p 0 = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hre_pos : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re)
    (hre_z₀ : (p z₀).re = 0) (hpz₀ : p z₀ ≠ 0) :
    ∃ k : ℝ, z₀ * deriv p z₀ / p z₀ = (k : ℂ) * I ∧
      (p z₀ = (‖p z₀‖ : ℂ) * I ∨ p z₀ = -((‖p z₀‖ : ℂ) * I)) ∧
      (p z₀ = (‖p z₀‖ : ℂ) * I →
        (m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹) ≤ k ∧
          (m : ℝ) ≤ (m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹)) ∧
      (p z₀ = -((‖p z₀‖ : ℂ) * I) →
        k ≤ -((m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹)) ∧
          -((m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹)) ≤ -(m : ℝ)) := by
  set r : ℝ := ‖z₀‖
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz₀
  have hr0 : 0 < r := by
    by_contra hr_le
    have hz₀0 : z₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hr_le) (norm_nonneg z₀))
    rw [hz₀0, hp0, one_re] at hre_z₀
    norm_num at hre_z₀
  have hre_cb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (p z).re := by
    intro z hz
    have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) r) := by rwa [closure_ball (0 : ℂ) hr0.ne']
    have : (𝓝[Metric.ball (0 : ℂ) r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    have hcont : ContinuousAt (fun w ↦ (p w).re) z :=
      continuous_re.continuousAt.comp
        ((hp.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr1 hz))).continuousAt)
    have hev : ∀ᶠ w in 𝓝[Metric.ball (0 : ℂ) r] z, 0 ≤ (p w).re :=
      eventually_nhdsWithin_of_forall fun w hw ↦ (hre_pos w hw).le
    exact ge_of_tendsto hcont.continuousWithinAt hev
  obtain ⟨R, hrR, hR1, hden⟩ := exists_radius_one_add_ne_zero hr0 hr1 hp hre_cb
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (p z + 1)
  obtain ⟨hω_diff, hω_zero⟩ :=
    iteratedDeriv_cayley_eq_zero hp hp0 hp_vanish (hr0.trans hrR) hR1.le hden
  have hω_norm_le : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖ω z‖ ≤ 1 := by
    intro z hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R := closedBall_subset_ball hrR hz
    have hden_z : p z + 1 ≠ 0 := hden z hzR
    have hsq_diff : normSq (p z + 1) - normSq (p z - 1) = 4 * (p z).re := by
      simp only [normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]; ring
    have hns_le : normSq (p z - 1) ≤ normSq (p z + 1) := by linarith [hre_cb z hz]
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hns_le
    have hnorm_le : ‖p z - 1‖ ≤ ‖p z + 1‖ := by
      nlinarith [norm_nonneg (p z - 1), norm_nonneg (p z + 1)]
    rw [norm_div]
    exact div_le_one_of_le₀ hnorm_le (norm_nonneg _)
  have hz₀_cb : z₀ ∈ Metric.closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr le_rfl
  have hz₀_R : z₀ ∈ Metric.ball (0 : ℂ) R := closedBall_subset_ball hrR hz₀_cb
  have hden_z₀ : p z₀ + 1 ≠ 0 := hden z₀ hz₀_R
  have hωz₀_norm : ‖ω z₀‖ = 1 := by
    have hsq_diff : normSq (p z₀ + 1) - normSq (p z₀ - 1) = 4 * (p z₀).re := by
      simp only [normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]; ring
    rw [hre_z₀, mul_zero, sub_eq_zero, normSq_eq_norm_sq, normSq_eq_norm_sq] at hsq_diff
    have hnorm_eq : ‖p z₀ + 1‖ = ‖p z₀ - 1‖ := by
      nlinarith [norm_nonneg (p z₀ + 1), norm_nonneg (p z₀ - 1)]
    rw [norm_div, ← hnorm_eq, div_self (norm_ne_zero_iff.mpr hden_z₀)]
  have hmax : IsMaxOn (fun z ↦ ‖ω z‖) (Metric.closedBall 0 r) z₀ := fun z hz ↦
    (hω_norm_le z hz).trans_eq hωz₀_norm.symm
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨c, hc_ge, hc_eq⟩ :=
    jacks_lemma_of_order hr0 hrR hm hω_diff hω_zero rfl hmax hωz₀_ne
  have hp_at : DifferentiableAt ℂ p z₀ := hp.differentiableAt (isOpen_ball.mem_nhds hz₀)
  have hω_hd : HasDerivAt ω
      ((deriv p z₀ * (p z₀ + 1) - (p z₀ - 1) * deriv p z₀) / (p z₀ + 1) ^ 2) z₀ :=
    (hp_at.hasDerivAt.sub_const 1).div (hp_at.hasDerivAt.add_const 1) hden_z₀
  have hnum_ne : p z₀ - 1 ≠ 0 := fun h0 ↦ by
    have hre1 := congrArg re h0
    simp only [sub_re, one_re, hre_z₀, zero_sub, zero_re] at hre1
    norm_num at hre1
  have hlog : z₀ * deriv p z₀ / p z₀ = (c : ℂ) * ((p z₀ - (p z₀)⁻¹) / 2) := by
    have hderiv_ω : deriv ω z₀ = 2 * deriv p z₀ / (p z₀ + 1) ^ 2 := by
      rw [hω_hd.deriv]; ring
    have hcalc : z₀ * (2 * deriv p z₀ / (p z₀ + 1) ^ 2) / ((p z₀ - 1) / (p z₀ + 1)) = (c : ℂ) := by
      simpa [ω, hderiv_ω] using hc_eq
    have hcross : 2 * z₀ * deriv p z₀ = (c : ℂ) * ((p z₀ - 1) * (p z₀ + 1)) := by
      field_simp [hden_z₀, hnum_ne] at hcalc ⊢
      linear_combination hcalc
    field_simp [hpz₀]
    linear_combination hcross
  exact nunokawa_branch_algebra hm (by exact_mod_cast hc_ge) hre_z₀ hpz₀ hlog

/-- **Nunokawa's lemma (power-series form).** Same conclusion as `Complex.nunokawa_lemma`,
assuming `HasSum (fun n : ℕ ↦ c (n + m) * z ^ (n + m)) (p z - 1)` for all `z ∈ Metric.ball 0 1`
in place of `p 0 = 1` and vanishing of `iteratedDeriv k p 0` for `1 ≤ k < m`. -/
theorem nunokawa_lemma_of_hasSum {p : ℂ → ℂ} {c : ℕ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c (n + m) * z ^ (n + m)) (p z - 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hre_pos : ∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re)
    (hre_z₀ : (p z₀).re = 0) (hpz₀ : p z₀ ≠ 0) :
    ∃ k : ℝ, z₀ * deriv p z₀ / p z₀ = (k : ℂ) * I ∧
      (p z₀ = (‖p z₀‖ : ℂ) * I ∨ p z₀ = -((‖p z₀‖ : ℂ) * I)) ∧
      (p z₀ = (‖p z₀‖ : ℂ) * I →
        (m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹) ≤ k ∧
          (m : ℝ) ≤ (m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹)) ∧
      (p z₀ = -((‖p z₀‖ : ℂ) * I) →
        k ≤ -((m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹)) ∧
          -((m : ℝ) / 2 * (‖p z₀‖ + ‖p z₀‖⁻¹)) ≤ -(m : ℝ)) := by
  have hp0 : p 0 = 1 := by
    have h0 := hsum 0 (mem_ball_self one_pos)
    have h0' : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (p 0 - 1) :=
      h0.congr_fun fun n ↦ by simp [zero_pow (by omega : n + m ≠ 0)]
    exact sub_eq_zero.mp (h0'.unique hasSum_zero)
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real]; norm_num
  have h_half_sum : Summable (fun n : ℕ ↦ ‖c (n + m) * ((1 / 2 : ℝ) : ℂ) ^ (n + m)‖) :=
    (hsum _ hhalf_mem).summable.norm
  let M : ℝ := (2 : ℝ) ^ m * ∑' n : ℕ, ‖c (n + m) * ((1 / 2 : ℝ) : ℂ) ^ (n + m)‖
  let q : ℂ → ℂ := fun z ↦ (p z - 1) / z ^ m
  have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) (1 / 2) \ {0}) := by
    refine ((hp.mono ?_).sub (differentiableOn_const 1)).div
      (differentiableOn_id.pow m) fun z hz ↦ pow_ne_zero m hz.2
    exact sdiff_subset.trans (ball_subset_ball (by norm_num))
  have hq_bdd : BddAbove ((norm ∘ q) '' (Metric.ball (0 : ℂ) (1 / 2) \ {0})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz.1
    have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz.2
    have hdiv_sum : HasSum (fun n : ℕ ↦ c (n + m) * z ^ n) (q z) := by
      refine ((hsum z hz_ball).div_const (z ^ m)).congr_fun fun n ↦ ?_
      rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hzm_ne]
    have hterm_le : ∀ n : ℕ,
        ‖c (n + m) * z ^ n‖ ≤ (2 : ℝ) ^ m * ‖c (n + m) * ((1 / 2 : ℝ) : ℂ) ^ (n + m)‖ := by
      intro n
      have hhalf_norm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by rw [norm_real]; norm_num
      have hpow_half : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (n + m) = (1 / 2 : ℝ) ^ n := by
        rw [pow_add, ← mul_assoc, mul_comm ((2 : ℝ) ^ m), mul_assoc, ← mul_pow]; norm_num
      rw [norm_mul, norm_pow, norm_mul, norm_pow, hhalf_norm, ← mul_assoc, mul_comm ((2 : ℝ) ^ m),
        mul_assoc, hpow_half]
      gcongr
      exact (mem_ball_zero_iff.mp hz.1).le
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖c (n + m) * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (h_half_sum.mul_left _)
    have htsum_le : ∑' n : ℕ, ‖c (n + m) * z ^ n‖ ≤ M := by
      simpa [M, tsum_mul_left] using hnorm_sum.tsum_le_tsum hterm_le (h_half_sum.mul_left _)
    calc ‖q z‖ = ‖∑' n : ℕ, c (n + m) * z ^ n‖ := by rw [hdiv_sum.tsum_eq]
      _ ≤ ∑' n : ℕ, ‖c (n + m) * z ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ M := htsum_le
  have hball_half_nhds : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
  have hq'_diff : DifferentiableOn ℂ (Function.update q 0 (limUnder (𝓝[≠] 0) q))
      (Metric.ball 0 (1 / 2)) :=
    differentiableOn_update_limUnder_of_bddAbove hball_half_nhds hq_diff hq_bdd
  have hp1_an : AnalyticAt ℂ (fun z ↦ p z - 1) 0 :=
    (hp.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).sub analyticAt_const
  have hm_le : (m : ℕ∞) ≤ analyticOrderAt (fun z ↦ p z - 1) 0 := by
    refine (natCast_le_analyticOrderAt hp1_an).mpr ⟨Function.update q 0 (limUnder (𝓝[≠] 0) q),
      hq'_diff.analyticAt hball_half_nhds, ?_⟩
    filter_upwards [hball_half_nhds] with z _
    by_cases hz0 : z = 0
    · subst hz0; simp [hp0, zero_pow (by omega : m ≠ 0)]
    · simp only [smul_eq_mul, sub_zero, Function.update_of_ne hz0, q]
      rw [mul_div_cancel₀ _ (pow_ne_zero m hz0)]
  have hp_vanish : ∀ k, 1 ≤ k → k < m → iteratedDeriv k p 0 = 0 := by
    intro k hk1 hkm
    have hk_eq := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hp1_an).mp hm_le k hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hcd : ContDiffAt ℂ (j + 1) p 0 :=
      (hp.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).contDiffAt
    simpa [iteratedDeriv_fun_sub hcd contDiffAt_const, iteratedDeriv_const] using hk_eq
  exact nunokawa_lemma hm hp hp0 hp_vanish hz₀ hre_pos hre_z₀ hpz₀

/-! ### Witnesses and sharpness counterexamples -/

/-- Active witness for `Complex.nunokawa_lemma` at `m = 1`: `p z = Complex.exp (Real.pi * z)` and
`z₀ = (1 / 2 : ℂ) * I` satisfy `0 < (p z).re` on `Metric.ball 0 (1 / 2)`, `p z₀ = I`, and
`z₀ * deriv p z₀ / p z₀ = (Real.pi / 2 : ℂ) * I` with `1 ≤ Real.pi / 2`. -/
theorem exists_nunokawa_witness :
    ∃ p : ℂ → ℂ, ∃ z₀ ∈ Metric.ball (0 : ℂ) 1,
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ p 0 = 1 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re) ∧
        (p z₀).re = 0 ∧ p z₀ = I ∧
        z₀ * deriv p z₀ / p z₀ = (Real.pi / 2 : ℂ) * I ∧
        (1 : ℝ) ≤ Real.pi / 2 := by
  let p : ℂ → ℂ := fun z ↦ Complex.exp (Real.pi * z)
  let z₀ : ℂ := (1 / 2 : ℂ) * I
  have hz₀_norm : ‖z₀‖ = 1 / 2 := by simp [z₀]
  refine ⟨p, z₀, by rw [mem_ball_zero_iff, hz₀_norm]; norm_num, ?_, by simp [p], ?_, ?_, ?_, ?_,
    by linarith [Real.two_le_pi]⟩
  · exact (differentiable_id.const_mul (Real.pi : ℂ)).cexp.differentiableOn
  · intro z hz
    rw [mem_ball_zero_iff, hz₀_norm] at hz
    have him_abs : |z.im| < 1 / 2 := (abs_im_le_norm z).trans_lt hz
    have hmul_im : ((Real.pi : ℂ) * z).im = Real.pi * z.im := by simp
    have him_mem : ((Real.pi : ℂ) * z).im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [hmul_im]
      rcases abs_lt.mp him_abs with ⟨h1, h2⟩
      constructor <;> nlinarith [Real.pi_pos]
    rw [show (p z).re = Real.exp ((Real.pi : ℂ) * z).re * Real.cos ((Real.pi : ℂ) * z).im from
      exp_re _]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo him_mem)
  · have hpz₀ : p z₀ = I := by
      dsimp [p, z₀]
      rw [show (Real.pi : ℂ) * ((1 / 2 : ℂ) * I) = ((Real.pi / 2 : ℝ) : ℂ) * I by
        push_cast; ring, exp_mul_I]
      simp
    rw [hpz₀, I_re]
  · dsimp [p, z₀]
    rw [show (Real.pi : ℂ) * ((1 / 2 : ℂ) * I) = ((Real.pi / 2 : ℝ) : ℂ) * I by
      push_cast; ring, exp_mul_I]
    simp
  · have hd : HasDerivAt p (p z₀ * Real.pi) z₀ := by
      simpa [p] using ((hasDerivAt_id z₀).const_mul (Real.pi : ℂ)).cexp
    have hpz₀_ne : p z₀ ≠ 0 := exp_ne_zero _
    rw [hd.deriv, mul_div_assoc, mul_comm (p z₀) (Real.pi : ℂ), mul_div_cancel_right₀ _ hpz₀_ne]
    dsimp [z₀]; ring

/-- Sharpness of the vanishing condition `ω 0 = 0` in `Complex.jacks_lemma_of_order`: the
constant function `ω z = 1` satisfies all remaining hypotheses at `r = 1 / 2`, `R = 1`,
`z₀ = 1 / 2`, yet `z₀ * deriv ω z₀ / ω z₀ = 0` does not equal `(k : ℂ)` for any `k ≥ 1`. -/
theorem not_jacks_lemma_of_order_const_one :
    DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (Metric.ball 0 1) ∧
      IsMaxOn (fun z ↦ ‖(fun _ : ℂ ↦ (1 : ℂ)) z‖) (Metric.closedBall 0 (1 / 2)) (1 / 2 : ℂ) ∧
      (1 : ℂ) ≠ 0 ∧
      ¬ ∃ k : ℝ, (1 : ℝ) ≤ k ∧
        (1 / 2 : ℂ) * deriv (fun _ : ℂ ↦ (1 : ℂ)) (1 / 2 : ℂ) / (1 : ℂ) = (k : ℂ) := by
  refine ⟨differentiableOn_const 1, fun _ _ ↦ le_rfl, one_ne_zero, ?_⟩
  rintro ⟨k, hk, heq⟩
  simp only [deriv_const, mul_zero, zero_div] at heq
  linarith [ofReal_eq_zero.mp heq.symm]

/-- Sharpness of the nonvanishing condition `p z₀ ≠ 0` in `Complex.nunokawa_lemma`:
`p z = 1 - 2 * z` satisfies `p 0 = 1`, `0 < (p z).re` on `Metric.ball 0 (1 / 2)`, and
`(p (1 / 2)).re = 0`, yet `p (1 / 2) = 0`, `(1 / 2) * deriv p (1 / 2) ≠ k * I * p (1 / 2)` for
every `k : ℝ`, and no real `k` with `1 ≤ |k|` satisfies
`(1 / 2) * deriv p (1 / 2) / p (1 / 2) = k * I`. -/
theorem not_nunokawa_of_eq_zero :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 - 2 * z) (Metric.ball 0 1) ∧
      (fun z : ℂ ↦ 1 - 2 * z) 0 = 1 ∧
      (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ‖(1 / 2 : ℂ)‖, 0 < ((1 : ℂ) - 2 * z).re) ∧
      ((1 : ℂ) - 2 * (1 / 2 : ℂ)).re = 0 ∧
      (1 : ℂ) - 2 * (1 / 2 : ℂ) = 0 ∧
      (∀ k : ℝ, (1 / 2 : ℂ) * deriv (fun z : ℂ ↦ 1 - 2 * z) (1 / 2 : ℂ) ≠
        (k : ℂ) * I * ((1 : ℂ) - 2 * (1 / 2 : ℂ))) ∧
      ¬ ∃ k : ℝ, (1 : ℝ) ≤ |k| ∧
        (1 / 2 : ℂ) * deriv (fun z : ℂ ↦ 1 - 2 * z) (1 / 2 : ℂ) /
          ((1 : ℂ) - 2 * (1 / 2 : ℂ)) = (k : ℂ) * I := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - 2 * z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const 2).mul differentiableOn_id)
  have hd : HasDerivAt (fun z : ℂ ↦ 1 - 2 * z) (-2 : ℂ) (1 / 2 : ℂ) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℂ)).const_mul (2 : ℂ)).const_sub (1 : ℂ)
  refine ⟨hdiff, by norm_num, by rw [mem_ball_zero_iff]; norm_num, ?_, by norm_num, by norm_num,
    ?_, ?_⟩
  · intro z hz
    rw [mem_ball_zero_iff] at hz
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hre_lt : z.re < 1 / 2 := (re_le_norm z).trans_lt (hz.trans_eq hnorm)
    simp only [sub_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    linarith
  · intro k heq
    rw [hd.deriv] at heq
    norm_num at heq
  · rintro ⟨k, hk, heq⟩
    rw [show (1 : ℂ) - 2 * (1 / 2 : ℂ) = 0 by norm_num, div_zero] at heq
    have hk0 : (k : ℂ) * I = 0 := heq.symm
    have hk0' : k = 0 := ofReal_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right I_ne_zero)
    rw [hk0', abs_zero] at hk
    linarith

end NunokawaLemma

end Complex
