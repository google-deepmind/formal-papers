module

public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Miller–Mocanu Second-Order Subordination, Study's Criterion, and Briot–Bouquet Equations

Develops three interconnected results in geometric function theory on `Metric.ball (0 : ℂ) 1`:
1. **Second-order Miller–Mocanu differential subordination**: `exists_millerMocanu_boundary_point`,
   `re_pos_of_millerMocanu_secondOrder`, and `re_pos_of_millerMocanu_firstOrder`.
2. **Unnormalized analytic convexity and Study's bidirectional characterization**: `IsConvexOnDisc`
   and `isConvexOnDisc_iff_injOn_and_convex_image`.
3. **Holomorphic Briot–Bouquet differential equations**: `IsBriotBouquetDiscSol`, canonical disc
   solutions `briotBouquetDiscSol`, uniqueness `IsBriotBouquetDiscSol.eqOn`, and univalence
   criteria `IsBriotBouquetDiscSol.injOn_of_isConvexOnDisc` and
   `IsBriotBouquetDiscSol.injOn_of_convex_image`.

## Main declarations

- `Complex.exists_millerMocanu_boundary_point`, `Complex.re_pos_of_millerMocanu_secondOrder`,
  `Complex.re_pos_of_millerMocanu_firstOrder`
- `Complex.IsConvexOnDisc`, `Complex.isConvexAnalytic_iff_isConvexOnDisc`,
  `Complex.isConvexOnDisc_iff_injOn_and_convex_image`
- `Complex.IsBriotBouquetDiscSol`, `Complex.exists_isBriotBouquetDiscSol`,
  `Complex.briotBouquetDiscSol`, `Complex.briotBouquetDiscSol_spec`,
  `Complex.IsBriotBouquetDiscSol.eqOn`, `Complex.IsBriotBouquetDiscSol.injOn_of_isConvexOnDisc`,
  `Complex.IsBriotBouquetDiscSol.injOn_of_convex_image`

## References

* Mark Elin, Fiana Jacobzon, Nikola Tuneski, *The Fekete--Szeg\"{o} problem and filtration of
  generators*, arXiv:2111.04176 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Complex

/-! ### 1. Second-order Miller–Mocanu differential subordination -/

section MillerMocanu

private lemma second_deriv_nonpos_of_isMaxOn {ψ ψ' : ℝ → ℝ} {a b t₀ c : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hmax : IsMaxOn ψ (Icc a b) t₀)
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t) (hψ'0 : ψ' t₀ = 0)
    (hψ'' : HasDerivAt ψ' c t₀) : c ≤ 0 := by
  by_contra hc; push Not at hc
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
    (hasDerivAt_iff_tendsto_slope.mp hψ'').eventually (Ioi_mem_nhds hc)
  set t₁ : ℝ := min ((t₀ + b) / 2) (t₀ + δ / 2)
  have ht₀_lt : t₀ < t₁ := lt_min (by linarith [ht₀.2]) (by linarith)
  have ht₁_lt : t₁ < b := (min_le_left _ _).trans_lt (by linarith [ht₀.2])
  have hsub : Icc t₀ t₁ ⊆ Icc a b := fun _ hs ↦ ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_lt.le⟩
  obtain ⟨s, hs, hms⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht₀_lt
    (fun s hs ↦ (hψ s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ hψ s (hsub (Ioo_subset_Icc_self hs)))
  have hsl := hδ_spec (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [min_le_right ((t₀ + b) / 2) (t₀ + δ / 2), hs.2]) hs.1.ne'
  rw [slope_def_field, hψ'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1)] at hsl
  linarith [div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hmax ⟨ht₀.1.le.trans ht₀_lt.le, ht₁_lt.le⟩)) (sub_nonneg.mpr ht₀_lt.le)]

private lemma normSq_second_deriv_nonpos {u u' : ℝ → ℂ} {u''₀ : ℂ}
    (hu : ∀ s, HasDerivAt u (u' s) s) (hu' : HasDerivAt u' u''₀ 0) (hle : ∀ s, ‖u s‖ ≤ ‖u 0‖) :
    normSq (u' 0) + (starRingEnd ℂ (u 0) * u''₀).re ≤ 0 := by
  have h1 : ∀ s, HasDerivAt (fun t : ℝ ↦ normSq (u t)) (2 * (starRingEnd ℂ (u s) * u' s).re) s :=
    fun s ↦ by
      have hre := reCLM.hasFDerivAt.comp_hasDerivAt s (hu s)
      have him := imCLM.hasFDerivAt.comp_hasDerivAt s (hu s)
      refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv
          (by simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im,
            neg_mul, sub_neg_eq_add]; ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (starRingEnd ℂ (u s) * u' s).re)
      (2 * (normSq (u' 0) + (starRingEnd ℂ (u 0) * u''₀).re)) 0 := by
    have hre := reCLM.hasFDerivAt.comp_hasDerivAt 0 (hu 0)
    have him := imCLM.hasFDerivAt.comp_hasDerivAt 0 (hu 0)
    have hre' := reCLM.hasFDerivAt.comp_hasDerivAt 0 hu'
    have him' := imCLM.hasFDerivAt.comp_hasDerivAt 0 hu'
    refine ((((hre.fun_mul hre').fun_add (him.fun_mul him')).const_mul 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply, reCLM_apply, imCLM_apply]
        simp only [mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add])).congr_deriv ?_
    simp only [Function.comp_apply, reCLM_apply, imCLM_apply, normSq_apply, mul_re, conj_re,
      conj_im, neg_mul, sub_neg_eq_add]; ring
  have hmax : IsMaxOn (fun s : ℝ ↦ normSq (u s)) (Icc (-1) 1) 0 := fun s _ ↦ by
    simp only [normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hle s) 2
  have h0_oo : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd0 := (hmax.isLocalMax (Icc_mem_nhds h0_oo.1 h0_oo.2)).hasDerivAt_eq_zero (h1 0)
  linarith [second_deriv_nonpos_of_isMaxOn h0_oo hmax (fun s _ ↦ h1 s) hd0 h2]

private lemma jacks_second_order_ineq {ω : ℂ → ℂ} {r R k : ℝ} (hrR : r < R)
    (hω : DifferentiableOn ℂ ω (ball 0 R)) {z₀ : ℂ} (hz₀ : ‖z₀‖ = r)
    (hmax : IsMaxOn (fun z ↦ ‖ω z‖) (closedBall 0 r) z₀) (hωz₀ : ‖ω z₀‖ = 1)
    (hk : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀) (hk1 : 1 ≤ k) :
    k ≤ (1 + z₀ * deriv (deriv ω) z₀ / deriv ω z₀).re := by
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by rw [hωz₀]; exact one_pos)
  have hdω_ne : deriv ω z₀ ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (show (k : ℂ) * ω z₀ = 0 by rw [← hk, h0, mul_zero]) with hk0 | hω0
    · linarith [ofReal_eq_zero.mp hk0]
    · exact hωz₀_ne hω0
  set γ : ℝ → ℂ := fun θ ↦ z₀ * exp ((θ : ℂ) * I)
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ ball (0 : ℂ) R := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, hz₀]; exact hrR
  have hγ_cb : ∀ θ : ℝ, γ θ ∈ closedBall (0 : ℂ) r := fun θ ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, hz₀]
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγ_d : ∀ θ : ℝ, HasDerivAt γ (I * γ θ) θ := fun θ ↦
    ((((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp).const_mul z₀).congr_deriv
      (by dsimp [γ]; ring)
  set u : ℝ → ℂ := fun θ ↦ ω (γ θ)
  set u' : ℝ → ℂ := fun θ ↦ I * γ θ * deriv ω (γ θ)
  set u''₀ : ℂ := -(z₀ * deriv ω z₀ + z₀ ^ 2 * deriv (deriv ω) z₀)
  have hu_d : ∀ θ : ℝ, HasDerivAt u (u' θ) θ := fun θ ↦
    (((hω.differentiableAt (isOpen_ball.mem_nhds (hγ_mem θ))).hasDerivAt).scomp θ
      (hγ_d θ)).congr_deriv (by simp [u'])
  have hu'_d0 : HasDerivAt u' u''₀ 0 := by
    have hd2 : HasDerivAt (fun s : ℝ ↦ deriv ω (γ s)) ((I * γ 0) • deriv (deriv ω) (γ 0)) 0 :=
      (((hω.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (hγ_mem 0))).hasDerivAt).scomp
        0 (hγ_d 0)
    refine (((hγ_d 0).const_mul I).fun_mul hd2).congr_deriv ?_
    dsimp only [u''₀]; rw [smul_eq_mul, hγ0]
    linear_combination (z₀ * deriv ω z₀ + z₀ ^ 2 * deriv (deriv ω) z₀) * I_sq
  have h2nd := normSq_second_deriv_nonpos hu_d hu'_d0 fun θ ↦ by
    dsimp [u]; rw [hγ0]; exact hmax (hγ_cb θ)
  have hnsq_w : normSq (ω z₀) = 1 := by rw [normSq_eq_norm_sq, hωz₀, one_pow]
  have hcz : starRingEnd ℂ (ω z₀) * ω z₀ = 1 := by rw [mul_comm, mul_conj, hnsq_w, ofReal_one]
  have hnsq_u'0 : normSq (u' 0) = k ^ 2 := by
    rw [show u' 0 = I * ((k : ℂ) * ω z₀) by simp only [u', hγ0]; rw [mul_assoc, hk],
      map_mul, map_mul, normSq_I, normSq_ofReal, hnsq_w]; ring
  have hconj_u''0 : starRingEnd ℂ (u 0) * u''₀ =
      -(k : ℂ) * (1 + z₀ * deriv (deriv ω) z₀ / deriv ω z₀) := by
    have hmul : z₀ ^ 2 * deriv (deriv ω) z₀ =
        ((k : ℂ) * ω z₀) * (z₀ * deriv (deriv ω) z₀ / deriv ω z₀) := by
      rw [← hk]; field_simp [hdω_ne]
    simp only [u, u''₀, hγ0]; rw [hk, hmul]
    linear_combination -(k : ℂ) * (1 + z₀ * deriv (deriv ω) z₀ / deriv ω z₀) * hcz
  rw [hnsq_u'0, hconj_u''0, neg_mul, neg_re, re_ofReal_mul] at h2nd
  have hk_pos : 0 < k := by linarith
  nlinarith

private lemma cayley_boundary_identities {w : ℂ} {ρ : ℝ} (hw1 : w ≠ 1)
    (hp : (1 + w) / (1 - w) = (ρ : ℂ) * I) :
    ‖w‖ = 1 ∧ w / (1 - w) ^ 2 = -(((1 + ρ ^ 2) / 4 : ℝ) : ℂ) ∧
      (w / (1 - w)).re = -1 / 2 := by
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hρI_add : (ρ : ℂ) * I + 1 ≠ 0 := fun h0 ↦ by have := congrArg re h0; simp at this
  have hw_eq : w = ((ρ : ℂ) * I - 1) / ((ρ : ℂ) * I + 1) := by
    rw [eq_div_iff hρI_add]; linear_combination (div_eq_iff h1w).mp hp
  have hnorm_w : ‖w‖ = 1 := by
    have hns : normSq w = 1 := by
      rw [hw_eq, map_div₀]
      have h1 : normSq ((ρ : ℂ) * I - 1) = 1 + ρ ^ 2 := by simp [normSq_apply]; ring
      have h2 : normSq ((ρ : ℂ) * I + 1) = 1 + ρ ^ 2 := by simp [normSq_apply]; ring
      rw [h1, h2, div_self (by positivity)]
    rw [normSq_eq_norm_sq] at hns; nlinarith [norm_nonneg w]
  have h1_sub_w : 1 - w = 2 / ((ρ : ℂ) * I + 1) := by rw [hw_eq]; field_simp [hρI_add]; ring
  refine ⟨hnorm_w, ?_, ?_⟩
  · rw [h1_sub_w, hw_eq]; field_simp [hρI_add]; push_cast
    linear_combination (ρ : ℂ) ^ 2 * I_sq
  · rw [show w / (1 - w) = ((ρ : ℂ) * I - 1) / 2 by rw [h1_sub_w, hw_eq]; field_simp [hρI_add],
      div_ofNat_re]; simp

private lemma exists_ball_add_one_ne_zero {p : ℂ → ℂ} {r₀ : ℝ}
    (hp : DifferentiableOn ℂ p (ball 0 1)) (hr₀_lt : r₀ < 1)
    (hre_nonneg_cb : ∀ z ∈ closedBall (0 : ℂ) r₀, 0 ≤ (p z).re) :
    ∃ R : ℝ, r₀ < R ∧ R < 1 ∧ ∀ z ∈ ball (0 : ℂ) R, p z + 1 ≠ 0 := by
  by_contra hno; push Not at hno
  have hseq : ∀ n : ℕ, ∃ w : ℂ, w ∈ closedBall (0 : ℂ) ((r₀ + 1) / 2) ∧
      ‖w‖ < min ((r₀ + 1) / 2) (r₀ + ((n : ℝ) + 1)⁻¹) ∧ p w + 1 = 0 := fun n ↦ by
    obtain ⟨w, hwB, hw0⟩ := hno (min ((r₀ + 1) / 2) (r₀ + ((n : ℝ) + 1)⁻¹))
      (lt_min (by linarith) (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]))
      ((min_le_left _ _).trans_lt (by linarith))
    exact ⟨w, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hwB).le.trans (min_le_left _ _)),
      mem_ball_zero_iff.mp hwB, hw0⟩
  choose wn hwn_cb hwn_lt hwn_zero using hseq
  obtain ⟨wstar, hwstar_cb, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) ((r₀ + 1) / 2)).tendsto_subseq hwn_cb
  have htend_r : Tendsto (fun k : ℕ ↦ r₀ + (((φ k : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 (r₀ + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
  rw [add_zero] at htend_r
  have hwstar_norm : ‖wstar‖ ≤ r₀ :=
    le_of_tendsto_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hφ_lim) htend_r
      fun k ↦ (hwn_lt (φ k)).le.trans (min_le_right _ _)
  have hp_lim : Tendsto (fun k : ℕ ↦ p (wn (φ k)) + 1) atTop (𝓝 (p wstar + 1)) :=
    ((hp.differentiableAt (isOpen_ball.mem_nhds
      (closedBall_subset_ball (by linarith) hwstar_cb))).continuousAt.tendsto.comp hφ_lim).add
      tendsto_const_nhds
  have h0_lim : Tendsto (fun k : ℕ ↦ p (wn (φ k)) + 1) atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr fun k ↦ (hwn_zero (φ k)).symm
  have hre := congrArg re (tendsto_nhds_unique hp_lim h0_lim)
  simp only [add_re, one_re, zero_re] at hre
  linarith [hre_nonneg_cb wstar (mem_closedBall_zero_iff.mpr hwstar_norm)]

/-- **Miller–Mocanu boundary-point lemma**: if `p` is complex differentiable on `Metric.ball 0 1`
with `p 0 = 1` and does not have strictly positive real part throughout `Metric.ball 0 1`, then at a
first point `z₀ ∈ Metric.ball 0 1 \ {0}` where `(p z₀).re = 0`, we have `p z₀ = ρ * I`,
`z₀ * deriv p z₀ = σ`, and `z₀ ^ 2 * deriv (deriv p) z₀ = μ + ν * I` for real numbers `ρ, σ, μ, ν`
satisfying `σ ≤ -(1 + ρ ^ 2) / 2` and `σ + μ ≤ 0`. -/
theorem exists_millerMocanu_boundary_point {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hnot : ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) :
    ∃ (z₀ : ℂ) (ρ σ μ ν : ℝ), z₀ ∈ Metric.ball (0 : ℂ) 1 ∧ z₀ ≠ 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ‖z₀‖, 0 < (p z).re) ∧
      p z₀ = (ρ : ℂ) * I ∧ z₀ * deriv p z₀ = (σ : ℂ) ∧
      z₀ ^ 2 * deriv (deriv p) z₀ = (μ : ℂ) + (ν : ℂ) * I ∧
      σ ≤ -(1 + ρ ^ 2) / 2 ∧ σ + μ ≤ 0 := by
  push Not at hnot; obtain ⟨z₁, hz₁_ball, hz₁_re⟩ := hnot
  have hz₁_lt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁_ball
  let K : Set ℂ := {z ∈ closedBall (0 : ℂ) ‖z₁‖ | (p z).re ≤ 0}
  have hp_cont_z₁ : ContinuousOn (fun z ↦ (p z).re) (closedBall 0 ‖z₁‖) :=
    continuous_re.comp_continuousOn (hp.mono (closedBall_subset_ball hz₁_lt)).continuousOn
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) ‖z₁‖).of_isClosed_subset
    (hp_cont_z₁.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) fun _ hz ↦ hz.1
  obtain ⟨z₀, hz₀_K, hz₀_min⟩ := hK_compact.exists_isMinOn
    ⟨z₁, mem_closedBall_zero_iff.mpr le_rfl, hz₁_re⟩ continuous_norm.continuousOn
  set r₀ : ℝ := ‖z₀‖
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by have h := hz₀_K.2; rw [h0, hp0, one_re] at h; linarith
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hz₀_ne
  have hr₀_lt : r₀ < 1 := (mem_closedBall_zero_iff.mp hz₀_K.1).trans_lt hz₁_lt
  have hre_pos_ball : ∀ z ∈ ball (0 : ℂ) r₀, 0 < (p z).re := fun z hz ↦ by
    by_contra hle; push Not at hle
    have hz_lt : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
    linarith [show r₀ ≤ ‖z‖ from hz₀_min
      ⟨mem_closedBall_zero_iff.mpr (hz_lt.le.trans (mem_closedBall_zero_iff.mp hz₀_K.1)), hle⟩]
  have hre_nonneg_cb : ∀ z ∈ closedBall (0 : ℂ) r₀, 0 ≤ (p z).re := fun z hz ↦ by
    have hcont : ContinuousOn (fun u ↦ (p u).re) (closedBall 0 r₀) :=
      continuous_re.comp_continuousOn (hp.mono (closedBall_subset_ball hr₀_lt)).continuousOn
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
      ((closure_ball (0 : ℂ) hr₀_pos.ne').symm ▸ hz)
    exact ge_of_tendsto
      ((hcont z hz).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
        (Eventually.of_forall fun n ↦ ball_subset_closedBall (hu_mem n))))
      (Eventually.of_forall fun n ↦ (hre_pos_ball (u n) (hu_mem n)).le)
  have hz₀_re_zero : (p z₀).re = 0 :=
    le_antisymm hz₀_K.2 (hre_nonneg_cb z₀ (mem_closedBall_zero_iff.mpr le_rfl))
  set ρ : ℝ := (p z₀).im
  have hpz₀_eq : p z₀ = (ρ : ℂ) * I := by
    have h := (re_add_im (p z₀)).symm; rwa [hz₀_re_zero, ofReal_zero, zero_add] at h
  obtain ⟨R, hR_gt, hR_lt, hball_R⟩ := exists_ball_add_one_ne_zero hp hr₀_lt hre_nonneg_cb
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (p z + 1)
  have hp_R : DifferentiableOn ℂ p (ball 0 R) := hp.mono (ball_subset_ball hR_lt.le)
  have hω_R : DifferentiableOn ℂ ω (ball 0 R) :=
    (hp_R.sub (differentiableOn_const 1)).div (hp_R.add (differentiableOn_const 1)) hball_R
  have hω_ne_one : ∀ z ∈ ball (0 : ℂ) R, ω z ≠ 1 := fun z hz h1 ↦ by
    have hmul : p z - 1 = p z + 1 := by simpa using (div_eq_iff (hball_R z hz)).mp h1
    have h2 : (-2 : ℂ) = 0 := by linear_combination hmul
    exact neg_ne_zero.mpr two_ne_zero h2
  have hp_rec : ∀ z ∈ ball (0 : ℂ) R, p z = (1 + ω z) / (1 - ω z) := fun z hz ↦ by
    have h1 := hball_R z hz; have h2 : 1 - ω z ≠ 0 := sub_ne_zero.mpr (hω_ne_one z hz).symm
    dsimp only [ω]; field_simp [h1, h2]; ring
  have hz₀_R : z₀ ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hR_gt
  obtain ⟨hωz₀_norm, hw_div_sq, hw_div_re⟩ := cayley_boundary_identities (hω_ne_one z₀ hz₀_R)
    ((hp_rec z₀ hz₀_R).symm.trans hpz₀_eq)
  have hω_max : IsMaxOn (fun z ↦ ‖ω z‖) (closedBall 0 r₀) z₀ := fun z hz ↦ by
    change ‖ω z‖ ≤ ‖ω z₀‖
    rw [hωz₀_norm, show ω z = (p z - 1) / (p z + 1) from rfl, norm_div,
      div_le_one (norm_pos_iff.mpr (hball_R z (mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hz).trans_lt hR_gt))))]
    have hdiff : ‖p z + 1‖ ^ 2 - ‖p z - 1‖ ^ 2 = 4 * (p z).re := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]
      ring
    nlinarith [hre_nonneg_cb z hz, norm_nonneg (p z - 1), norm_nonneg (p z + 1)]
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by rw [hωz₀_norm]; exact one_pos)
  obtain ⟨k, hk1, hk_div⟩ := jacks_lemma hr₀_pos hR_gt hω_R (by simp [ω, hp0]) rfl hω_max hωz₀_ne
  have hk_mul : z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := (div_eq_iff hωz₀_ne).mp hk_div
  have hjacks2 := jacks_second_order_ineq hR_gt hω_R rfl hω_max hωz₀_norm hk_mul hk1
  have hderiv_p : deriv p =ᶠ[𝓝 z₀] fun z ↦ 2 * deriv ω z / (1 - ω z) ^ 2 := by
    have hev_p : p =ᶠ[𝓝 z₀] fun z ↦ (1 + ω z) / (1 - ω z) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_R) hp_rec
    filter_upwards [isOpen_ball.mem_nhds hz₀_R, hev_p.eventuallyEq_nhds] with z hz hev
    have hωd := (hω_R.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h1w : 1 - ω z ≠ 0 := sub_ne_zero.mpr (hω_ne_one z hz).symm
    exact hev.deriv_eq.trans (((hωd.const_add 1).fun_div (hωd.const_sub 1) h1w).congr_deriv
      (by field_simp [h1w]; ring : _ = 2 * deriv ω z / (1 - ω z) ^ 2)).deriv
  set σ : ℝ := -k * (1 + ρ ^ 2) / 2
  have hzdp : z₀ * deriv p z₀ = (σ : ℂ) := by
    rw [hderiv_p.self_of_nhds, show z₀ * (2 * deriv ω z₀ / (1 - ω z₀) ^ 2) =
      2 * (z₀ * deriv ω z₀) / (1 - ω z₀) ^ 2 by ring, hk_mul,
      show 2 * ((k : ℂ) * ω z₀) / (1 - ω z₀) ^ 2 = 2 * (k : ℂ) * (ω z₀ / (1 - ω z₀) ^ 2) by ring,
      hw_div_sq]
    dsimp [σ]; push_cast; ring
  have hdω_ne : deriv ω z₀ ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (show (k : ℂ) * ω z₀ = 0 by rw [← hk_mul, h0, mul_zero]) with hk0 | hω0'
    · linarith [ofReal_eq_zero.mp hk0]
    · exact hωz₀_ne hω0'
  have h1w_z₀ : 1 - ω z₀ ≠ 0 := sub_ne_zero.mpr (hω_ne_one z₀ hz₀_R).symm
  have hd2p : deriv (deriv p) z₀ =
      (2 * deriv (deriv ω) z₀) / (1 - ω z₀) ^ 2 + (4 * deriv ω z₀ ^ 2) / (1 - ω z₀) ^ 3 := by
    have hsub1 := ((hω_R.differentiableAt (isOpen_ball.mem_nhds hz₀_R)).hasDerivAt).const_sub 1
    have hden_d : HasDerivAt (fun z ↦ (1 - ω z) ^ 2) (-2 * (1 - ω z₀) * deriv ω z₀) z₀ :=
      ((hsub1.fun_mul hsub1).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ sq (1 - ω z))).congr_deriv (by ring)
    have hq := ((((hω_R.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz₀_R)).hasDerivAt).const_mul 2).fun_div hden_d (pow_ne_zero 2 h1w_z₀)
    rw [hderiv_p.deriv_eq, hq.deriv]; field_simp [h1w_z₀]; ring
  set μ : ℝ := (z₀ ^ 2 * deriv (deriv p) z₀).re
  set ν : ℝ := (z₀ ^ 2 * deriv (deriv p) z₀).im
  have hsum_eq : z₀ * deriv p z₀ + z₀ ^ 2 * deriv (deriv p) z₀ =
      (σ : ℂ) * (1 + z₀ * deriv (deriv ω) z₀ / deriv ω z₀ + 2 * (k : ℂ) * (ω z₀ / (1 - ω z₀))) := by
    have hstep1 : z₀ * deriv p z₀ + z₀ ^ 2 * deriv (deriv p) z₀ =
        (z₀ * deriv p z₀) * (1 + z₀ * deriv (deriv ω) z₀ / deriv ω z₀ +
          2 * (z₀ * deriv ω z₀) / (1 - ω z₀)) := by
      rw [hderiv_p.self_of_nhds, hd2p]; field_simp [h1w_z₀, hdω_ne]; ring
    rw [hstep1, hzdp, hk_mul]; congr 1; field_simp [h1w_z₀]
  have hσμ_le : σ + μ ≤ 0 := by
    have hre := congrArg re hsum_eq
    have h2k_re : (2 * (k : ℂ) * (ω z₀ / (1 - ω z₀))).re = 2 * k * (ω z₀ / (1 - ω z₀)).re := by
      rw [show (2 : ℂ) * (k : ℂ) = ((2 * k : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
    rw [add_re, hzdp, ofReal_re, re_ofReal_mul, add_re, add_re, one_re, h2k_re, hw_div_re,
      show 1 + (z₀ * deriv (deriv ω) z₀ / deriv ω z₀).re + 2 * k * (-1 / 2) =
        (1 + z₀ * deriv (deriv ω) z₀ / deriv ω z₀).re - k by rw [add_re, one_re]; ring] at hre
    have hσ_neg : σ < 0 := by dsimp [σ]; nlinarith [sq_nonneg ρ]
    change σ + μ = _ at hre; nlinarith
  exact ⟨z₀, ρ, σ, μ, ν, mem_ball_zero_iff.mpr hr₀_lt, hz₀_ne, hre_pos_ball, hpz₀_eq, hzdp,
    (re_add_im _).symm, by dsimp [σ]; nlinarith [sq_nonneg ρ], hσμ_le⟩

/-- **Second-order Miller–Mocanu differential subordination criterion**: if `p` is complex
differentiable on `Metric.ball 0 1` with `p 0 = 1`, `ψ (p z) (z * p'(z)) (z ^ 2 * p''(z)) z ∈ Ω`
throughout `Metric.ball 0 1`, and `ψ (ρ * I) σ (μ + ν * I) z ∉ Ω` whenever `σ ≤ -(1 + ρ ^ 2) / 2`
and `σ + μ ≤ 0`, then `0 < (p z).re` for all `z ∈ Metric.ball 0 1`. -/
theorem re_pos_of_millerMocanu_secondOrder {p : ℂ → ℂ} {Ω : Set ℂ}
    {ψ : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hψ_adm : ∀ ρ σ μ ν : ℝ, σ ≤ -(1 + ρ ^ 2) / 2 → σ + μ ≤ 0 →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ ((ρ : ℂ) * I) (σ : ℂ) ((μ : ℂ) + (ν : ℂ) * I) z ∉ Ω)
    (hψ_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ψ (p z) (z * deriv p z) (z ^ 2 * deriv (deriv p) z) z ∈ Ω) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
  by_contra hnot
  obtain ⟨z₀, ρ, σ, μ, ν, hz₀_ball, _, _, hpz₀, hzdp, hz2ddp, hσ, hσμ⟩ :=
    exists_millerMocanu_boundary_point hp hp0 hnot
  have hmem := hψ_mem z₀ hz₀_ball; rw [hpz₀, hzdp, hz2ddp] at hmem
  exact hψ_adm ρ σ μ ν hσ hσμ z₀ hz₀_ball hmem

/-- **First-order Miller–Mocanu differential subordination criterion**: specialization of
`Complex.re_pos_of_millerMocanu_secondOrder` to first-order differential operators
`ψ (p z) (z * p'(z)) z`. -/
theorem re_pos_of_millerMocanu_firstOrder {p : ℂ → ℂ} {Ω : Set ℂ}
    {ψ : ℂ → ℂ → ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hψ_adm : ∀ ρ σ : ℝ, σ ≤ -(1 + ρ ^ 2) / 2 →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ ((ρ : ℂ) * I) (σ : ℂ) z ∉ Ω)
    (hψ_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ (p z) (z * deriv p z) z ∈ Ω) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re :=
  re_pos_of_millerMocanu_secondOrder hp hp0 (ψ := fun u v _ z ↦ ψ u v z)
    (fun ρ σ _ _ hσ _ z hz ↦ hψ_adm ρ σ hσ z hz) hψ_mem

/-- Positive concrete witness for `Complex.re_pos_of_millerMocanu_firstOrder`: if `p` is complex
differentiable on `Metric.ball 0 1` with `p 0 = 1` and `0 < (p z + z * deriv p z).re` throughout
`Metric.ball 0 1`, then `0 < (p z).re` throughout `Metric.ball 0 1`. -/
theorem re_pos_of_re_add_mul_deriv_pos {p : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hp0 : p 0 = 1)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z + z * deriv p z).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re :=
  re_pos_of_millerMocanu_firstOrder hp hp0 (Ω := {w : ℂ | 0 < w.re}) (ψ := fun u v _ ↦ u + v)
    (fun ρ σ hσ _ _ hmem ↦ by
      simp only [Set.mem_ofPred_eq, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, zero_add] at hmem
      linarith [sq_nonneg ρ])
    hre

/-- Sharpness witness for `Complex.re_pos_of_millerMocanu_firstOrder`: `p z = 1 + 2 * z` is complex
differentiable on `Metric.ball 0 1` with `p 0 = 1`, yet fails to have positive real part throughout
`Metric.ball 0 1` (since `(p (-3 / 4)).re = -1 / 2 ≤ 0`). -/
theorem not_forall_re_pos_one_add_two_mul :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 + 2 * z) (Metric.ball 0 1) ∧
      (fun z : ℂ ↦ 1 + 2 * z) 0 = 1 ∧
      ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ((1 : ℂ) + 2 * z).re := by
  refine ⟨(differentiableOn_const 1).add ((differentiableOn_const 2).mul differentiableOn_id),
    by simp, fun h ↦ ?_⟩
  have h1 := h (-3 / 4 : ℂ) (by rw [mem_ball_zero_iff]; norm_num); norm_num at h1

end MillerMocanu

/-! ### 2. Unnormalized analytic convexity and Study's bidirectional characterization -/

section UnnormalizedConvexity

/-- Unnormalized analytic convexity on `Metric.ball (0 : ℂ) 1`: complex differentiable on
`Metric.ball 0 1` with nowhere-vanishing derivative and `0 < (1 + z * F''(z) / F'(z)).re`. -/
def IsConvexOnDisc (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (Metric.ball 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv F z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * deriv (deriv F) z / deriv F z).re

/-- Definitional equation for `Complex.IsConvexOnDisc`. -/
theorem isConvexOnDisc_def (F : ℂ → ℂ) :
    IsConvexOnDisc F =
      (DifferentiableOn ℂ F (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv F z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * deriv (deriv F) z / deriv F z).re) := rfl

/-- Definitional characterization of `Complex.IsConvexOnDisc`. -/
@[simp, grind =]
theorem isConvexOnDisc_iff {F : ℂ → ℂ} :
    IsConvexOnDisc F ↔
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv F z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (1 + z * deriv (deriv F) z / deriv F z).re := Iff.rfl

/-- Every function in `Complex.IsConvexOnDisc` is complex differentiable on `Metric.ball 0 1`. -/
theorem IsConvexOnDisc.differentiableOn {F : ℂ → ℂ} (hF : IsConvexOnDisc F) :
    DifferentiableOn ℂ F (Metric.ball 0 1) := hF.1

/-- Every function in `Complex.IsConvexOnDisc` has nowhere-vanishing derivative on `ball 0 1`. -/
theorem IsConvexOnDisc.deriv_ne_zero {F : ℂ → ℂ} (hF : IsConvexOnDisc F) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv F z ≠ 0 := hF.2.1 z hz

/-- Every function in `Complex.IsConvexOnDisc` satisfies `0 < (1 + z * F''(z) / F'(z)).re`. -/
theorem IsConvexOnDisc.re_one_add_pos {F : ℂ → ℂ} (hF : IsConvexOnDisc F) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (1 + z * deriv (deriv F) z / deriv F z).re :=
  hF.2.2 z hz

/-- Membership in `Complex.IsConvexOnDisc` is preserved by agreement on `Metric.ball 0 1`. -/
theorem IsConvexOnDisc.congr {F₁ F₂ : ℂ → ℂ} (hF : IsConvexOnDisc F₁)
    (heq : Set.EqOn F₁ F₂ (Metric.ball 0 1)) : IsConvexOnDisc F₂ := by
  have hd1 : Set.EqOn (deriv F₁) (deriv F₂) (ball 0 1) :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hd2 : Set.EqOn (deriv (deriv F₁)) (deriv (deriv F₂)) (ball 0 1) :=
    fun _ hz ↦ (hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  exact ⟨hF.differentiableOn.congr heq.symm,
    fun z hz ↦ by rw [← hd1 hz]; exact hF.deriv_ne_zero hz,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hF.re_one_add_pos hz⟩

/-- Bridge between `Complex.IsConvexAnalytic` and `Complex.IsConvexOnDisc`: a function belongs to
the normalized convex class $\mathcal{C}$ if and only if it belongs to `IsConvexOnDisc` with
`f 0 = 0` and `deriv f 0 = 1`. -/
theorem isConvexAnalytic_iff_isConvexOnDisc {f : ℂ → ℂ} :
    IsConvexAnalytic f ↔ IsConvexOnDisc f ∧ f 0 = 0 ∧ deriv f 0 = 1 := by
  rw [isConvexAnalytic_iff, isNormalizedAnalytic_iff, isConvexOnDisc_iff]; tauto

/-- Positive witness: the identity map belongs to `Complex.IsConvexOnDisc`. -/
theorem isConvexOnDisc_id : IsConvexOnDisc id :=
  (isConvexAnalytic_iff_isConvexOnDisc.mp isConvexAnalytic_id).1

/-- Negative witness: no constant function belongs to `Complex.IsConvexOnDisc`. -/
theorem not_isConvexOnDisc_const (c : ℂ) : ¬ IsConvexOnDisc (fun _ ↦ c) := fun h ↦
  h.deriv_ne_zero (mem_ball_self one_pos) (deriv_const (0 : ℂ) c)

/-- Positive non-vacuity witness for `Complex.IsConvexOnDisc`. -/
theorem exists_isConvexOnDisc : ∃ F : ℂ → ℂ, IsConvexOnDisc F := ⟨id, isConvexOnDisc_id⟩

/-- Negative non-tautology witness for `Complex.IsConvexOnDisc`. -/
theorem exists_not_isConvexOnDisc : ∃ F : ℂ → ℂ, ¬ IsConvexOnDisc F :=
  ⟨fun _ ↦ 0, not_isConvexOnDisc_const 0⟩

private lemma convex_image_closedBall_of_injOn_convex {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hinj : InjOn F (ball 0 1))
    (hconv : Convex ℝ (F '' ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Convex ℝ (F '' closedBall 0 r) := by
  have hinv_diff : DifferentiableOn ℂ (Function.invFunOn F (ball 0 1)) (F '' ball 0 1) :=
    DifferentiableOn.invFunOn hF isOpen_ball hinj
  have hnorm_seg : ∀ {z₁ z₂ : ℂ} {a b : ℝ},
      z₁ ∈ closedBall (0 : ℂ) r → z₂ ∈ closedBall (0 : ℂ) r → ‖z₁‖ ≤ ‖z₂‖ →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ z ∈ closedBall (0 : ℂ) r, a • F z₁ + b • F z₂ = F z := by
    intro z₁ z₂ a b hz₁ hz₂ hle ha hb hab
    by_cases hz₂0 : z₂ = 0
    · have hz₁0 : z₁ = 0 := norm_le_zero_iff.mp ((norm_eq_zero.mpr hz₂0) ▸ hle)
      subst hz₁0 hz₂0
      exact ⟨0, mem_closedBall_self hr0, by rw [← add_smul, hab, one_smul]⟩
    have hz₂_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂0
    have hz₂_lt : ‖z₂‖ < 1 := (mem_closedBall_zero_iff.mp hz₂).trans_lt hr1
    set μ : ℂ := z₁ / z₂
    have hμ_le : ‖μ‖ ≤ 1 := by rw [norm_div, div_le_one hz₂_pos]; exact hle
    have hμ_maps : MapsTo (fun z : ℂ ↦ μ * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg z) hμ_le).trans_lt (mem_ball_zero_iff.mp hz)
    let Φ : ℂ → ℂ := fun z ↦ a • F (μ * z) + b • F z
    have hΦ_maps : MapsTo Φ (ball 0 1) (F '' ball 0 1) := fun z hz ↦
      hconv (mem_image_of_mem F (hμ_maps hz)) (mem_image_of_mem F hz) ha hb hab
    have hΦ_diff : DifferentiableOn ℂ Φ (ball 0 1) :=
      ((hF.comp ((differentiableOn_const μ).mul differentiableOn_id) hμ_maps).const_smul
        (a : ℂ)).add (hF.const_smul (b : ℂ)) |>.congr fun _ _ ↦ by simp [Φ, Complex.real_smul]
    let g : ℂ → ℂ := fun z ↦ Function.invFunOn F (ball 0 1) (Φ z)
    have hg0 : g 0 = 0 := by
      have hΦ0 : Φ 0 = F 0 := by dsimp only [Φ]; rw [mul_zero, ← add_smul, hab, one_smul]
      simpa [g, hΦ0] using hinj.leftInvOn_invFunOn (mem_ball_self one_pos)
    have hg_norm : ‖g z₂‖ ≤ ‖z₂‖ := norm_le_norm_of_mapsTo_ball (hinv_diff.comp hΦ_diff hΦ_maps)
      (fun z hz ↦ ball_subset_closedBall (Function.invFunOn_mem (hΦ_maps hz))) hg0 hz₂_lt
    refine ⟨g z₂, mem_closedBall_zero_iff.mpr (hg_norm.trans (mem_closedBall_zero_iff.mp hz₂)), ?_⟩
    have heq := (Function.invFunOn_eq (hΦ_maps (mem_ball_zero_iff.mpr hz₂_lt))).symm
    dsimp only [g, Φ] at heq ⊢
    convert heq using 2; simp [μ, div_mul_cancel₀ z₁ hz₂0]
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  rcases le_total ‖z₁‖ ‖z₂‖ with hle | hle
  · obtain ⟨z, hz, hFz⟩ := hnorm_seg hz₁ hz₂ hle ha hb hab; exact ⟨z, hz, hFz.symm⟩
  · obtain ⟨z, hz, hFz⟩ := hnorm_seg hz₂ hz₁ hle hb ha (by linarith)
    exact ⟨z, hz, by rw [add_comm] at hFz; exact hFz.symm⟩

private lemma re_one_add_nonneg_of_injOn_convex {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hinj : InjOn F (ball 0 1))
    (hconv : Convex ℝ (F '' ball 0 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hz₀_ne : z₀ ≠ 0) :
    0 ≤ (1 + z₀ * deriv (deriv F) z₀ / deriv F z₀).re := by
  set r₀ : ℝ := ‖z₀‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hz₀_ne
  have hr₀_lt : r₀ < 1 := mem_ball_zero_iff.mp hz₀
  have hconv_r₀ := convex_image_closedBall_of_injOn_convex hF hinj hconv hr₀_pos.le hr₀_lt
  set g : ℂ → ℂ := Function.invFunOn F (ball 0 1)
  have hU_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hF hinj
  have hg_diff : DifferentiableOn ℂ g (F '' ball 0 1) :=
    DifferentiableOn.invFunOn hF isOpen_ball hinj
  set γ₁ : ℝ → ℂ := fun s ↦ z₀ * exp ((s : ℂ) * I)
  set γ₂ : ℝ → ℂ := fun s ↦ z₀ * exp (-(s : ℂ) * I)
  have hγ₁_cb : ∀ s : ℝ, γ₁ s ∈ closedBall (0 : ℂ) r₀ := fun s ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hγ₂_cb : ∀ s : ℝ, γ₂ s ∈ closedBall (0 : ℂ) r₀ := fun s ↦ by
    rw [mem_closedBall_zero_iff, norm_mul,
      show -(s : ℂ) * I = ((-s : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one]
  have hγ₁_B : ∀ s : ℝ, γ₁ s ∈ ball (0 : ℂ) 1 := fun s ↦ closedBall_subset_ball hr₀_lt (hγ₁_cb s)
  have hγ₂_B : ∀ s : ℝ, γ₂ s ∈ ball (0 : ℂ) 1 := fun s ↦ closedBall_subset_ball hr₀_lt (hγ₂_cb s)
  let m : ℝ → ℂ := fun s ↦ (F (γ₁ s) + F (γ₂ s)) / 2
  have hm_mem_cb : ∀ s : ℝ, m s ∈ F '' closedBall 0 r₀ := fun s ↦ by
    have h := hconv_r₀ (mem_image_of_mem F (hγ₁_cb s)) (mem_image_of_mem F (hγ₂_cb s))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert h using 1; simp [m, Complex.real_smul]; ring
  have hm_mem_U : ∀ s : ℝ, m s ∈ F '' ball 0 1 := fun s ↦
    image_mono (closedBall_subset_ball hr₀_lt) (hm_mem_cb s)
  have hγ₁_0 : γ₁ 0 = z₀ := by simp [γ₁]
  have hγ₂_0 : γ₂ 0 = z₀ := by simp [γ₂]
  have hm0 : m 0 = F z₀ := by simp [m, hγ₁_0, hγ₂_0]
  have hu0 : g (m 0) = z₀ := by rw [hm0]; exact hinj.leftInvOn_invFunOn hz₀
  have hγ₁_d : ∀ s : ℝ, HasDerivAt γ₁ (I * γ₁ s) s := fun s ↦
    ((((hasDerivAt_id s).ofReal_comp.mul_const I).cexp).const_mul z₀).congr_deriv
      (by dsimp [γ₁]; ring)
  have hγ₂_d : ∀ s : ℝ, HasDerivAt γ₂ (-I * γ₂ s) s := fun s ↦
    ((((hasDerivAt_id s).ofReal_comp.neg.mul_const I).cexp).const_mul z₀).congr_deriv
      (by dsimp [γ₂]; ring)
  set m' : ℝ → ℂ := fun s ↦ (I * γ₁ s * deriv F (γ₁ s) - I * γ₂ s * deriv F (γ₂ s)) / 2
  set m''₀ : ℂ := -(z₀ * deriv F z₀ + z₀ ^ 2 * deriv (deriv F) z₀)
  have hm_d : ∀ s : ℝ, HasDerivAt m (m' s) s := fun s ↦ by
    have hd1 := ((hF.differentiableAt (isOpen_ball.mem_nhds (hγ₁_B s))).hasDerivAt.scomp s
      (hγ₁_d s)).congr_deriv (by rw [smul_eq_mul])
    have hd2 := ((hF.differentiableAt (isOpen_ball.mem_nhds (hγ₂_B s))).hasDerivAt.scomp s
      (hγ₂_d s)).congr_deriv (by rw [smul_eq_mul])
    exact ((hd1.fun_add hd2).div_const 2).congr_deriv (by dsimp [m']; ring)
  have hm'_d0 : HasDerivAt m' m''₀ 0 := by
    have hd1b : HasDerivAt (fun t : ℝ ↦ deriv F (γ₁ t)) ((I * γ₁ 0) • deriv (deriv F) (γ₁ 0)) 0 :=
      (((hF.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (hγ₁_B 0))).hasDerivAt).scomp 0 (hγ₁_d 0)
    have hd2b : HasDerivAt (fun t : ℝ ↦ deriv F (γ₂ t)) ((-I * γ₂ 0) • deriv (deriv F) (γ₂ 0)) 0 :=
      (((hF.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (hγ₂_B 0))).hasDerivAt).scomp 0 (hγ₂_d 0)
    refine (((((hγ₁_d 0).const_mul I).fun_mul hd1b).fun_sub
      (((hγ₂_d 0).const_mul I).fun_mul hd2b)).div_const 2).congr_deriv ?_
    dsimp only [m''₀]; simp only [smul_eq_mul, hγ₁_0, hγ₂_0]
    linear_combination (z₀ * deriv F z₀ + z₀ ^ 2 * deriv (deriv F) z₀) * I_sq
  set u : ℝ → ℂ := fun s ↦ g (m s)
  set u' : ℝ → ℂ := fun s ↦ m' s * deriv g (m s)
  have hu_d : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    (((hg_diff.differentiableAt (hU_open.mem_nhds (hm_mem_U s))).hasDerivAt).scomp s
      (hm_d s)).congr_deriv (by simp [u'])
  have hm'0 : m' 0 = 0 := by simp [m', hγ₁_0, hγ₂_0]
  have hu'_d0 : HasDerivAt u' (m''₀ * deriv g (F z₀)) 0 := by
    have hdg_0 : HasDerivAt (fun t : ℝ ↦ deriv g (m t)) (m' 0 • deriv (deriv g) (m 0)) 0 :=
      (((hg_diff.deriv hU_open).differentiableAt
        (hU_open.mem_nhds (hm_mem_U 0))).hasDerivAt).scomp 0 (hm_d 0)
    exact (hm'_d0.fun_mul hdg_0).congr_deriv (by rw [hm0, hm'0, zero_smul, mul_zero, add_zero])
  have h2nd := normSq_second_deriv_nonpos hu_d hu'_d0 fun s ↦ by
    obtain ⟨w, hw_cb, hFw⟩ := hm_mem_cb s
    have hgw : g (m s) = w := by
      rw [← hFw]; exact hinj.leftInvOn_invFunOn (closedBall_subset_ball hr₀_lt hw_cb)
    dsimp [u]; rw [hu0, hgw]; exact mem_closedBall_zero_iff.mp hw_cb
  have hu'0 : u' 0 = 0 := by simp [u', hm'0]
  have hdF_ne := TauCeti.deriv_ne_zero_of_injOn hF isOpen_ball hinj hz₀
  have hdg0 : deriv g (F z₀) = (deriv F z₀)⁻¹ :=
    (TauCeti.hasDerivAt_invFunOn hF isOpen_ball hinj hz₀).deriv
  have hu''0 : m''₀ * deriv g (F z₀) = -z₀ * (1 + z₀ * deriv (deriv F) z₀ / deriv F z₀) := by
    simp only [m''₀, hdg0]; field_simp [hdF_ne]
  have hcz : starRingEnd ℂ z₀ * z₀ = (normSq z₀ : ℂ) := by rw [mul_comm, mul_conj]
  have hprod : starRingEnd ℂ (u 0) * (m''₀ * deriv g (F z₀)) =
      -(normSq z₀ : ℂ) * (1 + z₀ * deriv (deriv F) z₀ / deriv F z₀) := by
    rw [show u 0 = z₀ from hu0, hu''0]
    linear_combination -(1 + z₀ * deriv (deriv F) z₀ / deriv F z₀) * hcz
  rw [hu'0, map_zero, zero_add, hprod, neg_mul, neg_re, re_ofReal_mul] at h2nd
  have hnsq_pos : 0 < normSq z₀ := normSq_pos.mpr hz₀_ne
  nlinarith

/-- **Study's bidirectional analytic convexity characterization**: for any function `F : ℂ → ℂ`
complex differentiable on `Metric.ball 0 1`, `IsConvexOnDisc F` holds if and only if `F` is
injective on `Metric.ball 0 1` and its image `F '' Metric.ball 0 1` is convex over `ℝ`. -/
theorem isConvexOnDisc_iff_injOn_and_convex_image {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    IsConvexOnDisc F ↔ Set.InjOn F (Metric.ball 0 1) ∧ Convex ℝ (F '' Metric.ball 0 1) := by
  constructor
  · intro hFc
    have hd0 : deriv F 0 ≠ 0 := hFc.deriv_ne_zero (mem_ball_self one_pos)
    let f : ℂ → ℂ := fun z ↦ (F z - F 0) / deriv F 0
    have hdf : ∀ z ∈ ball (0 : ℂ) 1, deriv f z = deriv F z / deriv F 0 := fun z hz ↦
      ((((hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).sub_const (F 0)).div_const
        (deriv F 0)).deriv
    have hddf : ∀ z ∈ ball (0 : ℂ) 1, deriv (deriv f) z = deriv (deriv F) z / deriv F 0 :=
      fun z hz ↦ by
        have hev : deriv f =ᶠ[𝓝 z] fun w ↦ deriv F w / deriv F 0 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hdf
        exact hev.deriv_eq.trans
          ((((hF.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds hz)).hasDerivAt).div_const (deriv F 0)).deriv
    have hf_conv : IsConvexAnalytic f := by
      rw [isConvexAnalytic_iff, isNormalizedAnalytic_iff]
      refine ⟨⟨(hF.sub (differentiableOn_const (F 0))).div_const (deriv F 0),
          by simp [f], by rw [hdf 0 (mem_ball_self one_pos), div_self hd0]⟩,
        fun z hz ↦ by rw [hdf z hz]; exact div_ne_zero (hFc.deriv_ne_zero hz) hd0, fun z hz ↦ ?_⟩
      have hdfz : deriv F z ≠ 0 := hFc.deriv_ne_zero hz
      have hdiv_eq : z * (deriv (deriv F) z / deriv F 0) / (deriv F z / deriv F 0) =
          z * deriv (deriv F) z / deriv F z := by field_simp [hd0, hdfz]
      rw [hdf z hz, hddf z hz, hdiv_eq]
      exact hFc.re_one_add_pos hz
    refine ⟨fun z₁ hz₁ z₂ hz₂ hFeq ↦ hf_conv.isSchlicht.injOn hz₁ hz₂ (by simp [f, hFeq]), ?_⟩
    let L : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun w ↦ deriv F 0 * w
        map_add' := fun x y ↦ mul_add (deriv F 0) x y
        map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_left_comm] }
    have himg : F '' ball 0 1 = (fun w ↦ F 0 + w) '' (L '' (f '' ball 0 1)) := by
      ext y; simp only [mem_image, exists_exists_and_eq_and, L, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, by
          dsimp [f]; rw [mul_div_cancel₀ _ hd0, add_sub_cancel, hy]⟩,
        fun ⟨z, hz, hy⟩ ↦ ⟨z, hz, by
          dsimp [f] at hy; rwa [mul_div_cancel₀ _ hd0, add_sub_cancel] at hy⟩⟩
    rw [himg]; exact (hf_conv.convex_image_ball.linear_image L).translate (F 0)
  · rintro ⟨hinj, hconv⟩
    have hd_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv F z ≠ 0 :=
      fun z hz ↦ TauCeti.deriv_ne_zero_of_injOn hF isOpen_ball hinj hz
    let p : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv F) z / deriv F z
    have hp_cara : IsNormalizedCaratheodory p := by
      rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
      refine ⟨⟨(differentiableOn_const 1).add
          ((differentiableOn_id.mul ((hF.deriv isOpen_ball).deriv isOpen_ball)).div
            (hF.deriv isOpen_ball) hd_ne), fun z hz ↦ ?_⟩, by simp [p]⟩
      by_cases hz0 : z = 0
      · subst hz0; simp [p]
      · exact re_one_add_nonneg_of_injOn_convex hF hinj hconv hz hz0
    exact ⟨hF, hd_ne, fun _ hz ↦ hp_cara.re_pos hz⟩

end UnnormalizedConvexity

/-! ### 3. Holomorphic Briot–Bouquet differential equations -/

section BriotBouquet

/-- `IsBriotBouquetDiscSol β γ h q` asserts that `q` is a holomorphic solution on
`Metric.ball (0 : ℂ) 1` of the Briot–Bouquet differential equation
`q(z) + z q'(z) / (β q(z) + γ) = h(z)` with `q(0) = h(0)` and nonvanishing denominator
`β q(z) + γ ≠ 0` throughout `Metric.ball 0 1`. -/
def IsBriotBouquetDiscSol (β γ : ℂ) (h q : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ q (Metric.ball 0 1) ∧ q 0 = h 0 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, β * q z + γ ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + z * deriv q z / (β * q z + γ) = h z

/-- Definitional equation for `Complex.IsBriotBouquetDiscSol`. -/
theorem isBriotBouquetDiscSol_def (β γ : ℂ) (h q : ℂ → ℂ) :
    IsBriotBouquetDiscSol β γ h q =
      (DifferentiableOn ℂ q (Metric.ball 0 1) ∧ q 0 = h 0 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, β * q z + γ ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + z * deriv q z / (β * q z + γ) = h z) := rfl

/-- Definitional characterization of `Complex.IsBriotBouquetDiscSol`. -/
@[simp, grind =]
theorem isBriotBouquetDiscSol_iff {β γ : ℂ} {h q : ℂ → ℂ} :
    IsBriotBouquetDiscSol β γ h q ↔
      DifferentiableOn ℂ q (Metric.ball 0 1) ∧ q 0 = h 0 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, β * q z + γ ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, q z + z * deriv q z / (β * q z + γ) = h z := Iff.rfl

/-- Every Briot–Bouquet disc solution is complex differentiable on `Metric.ball 0 1`. -/
theorem IsBriotBouquetDiscSol.differentiableOn {β γ : ℂ} {h q : ℂ → ℂ}
    (hq : IsBriotBouquetDiscSol β γ h q) : DifferentiableOn ℂ q (Metric.ball 0 1) := hq.1

/-- Every Briot–Bouquet disc solution satisfies the initial condition `q 0 = h 0`. -/
theorem IsBriotBouquetDiscSol.map_zero {β γ : ℂ} {h q : ℂ → ℂ}
    (hq : IsBriotBouquetDiscSol β γ h q) : q 0 = h 0 := hq.2.1

/-- Every Briot–Bouquet disc solution has `β * q z + γ ≠ 0` on `Metric.ball 0 1`. -/
theorem IsBriotBouquetDiscSol.denom_ne_zero {β γ : ℂ} {h q : ℂ → ℂ}
    (hq : IsBriotBouquetDiscSol β γ h q) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    β * q z + γ ≠ 0 := hq.2.2.1 z hz

/-- Every Briot–Bouquet disc solution satisfies `q z + z * deriv q z / (β * q z + γ) = h z` on
`Metric.ball 0 1`. -/
theorem IsBriotBouquetDiscSol.ode_eq {β γ : ℂ} {h q : ℂ → ℂ}
    (hq : IsBriotBouquetDiscSol β γ h q) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    q z + z * deriv q z / (β * q z + γ) = h z := hq.2.2.2 z hz

/-- Congruence in the right-hand side `h` for `Complex.IsBriotBouquetDiscSol` on `ball 0 1`. -/
theorem IsBriotBouquetDiscSol.congr_left {β γ : ℂ} {h₁ h₂ q : ℂ → ℂ}
    (hq : IsBriotBouquetDiscSol β γ h₁ q) (hh : Set.EqOn h₁ h₂ (Metric.ball 0 1)) :
    IsBriotBouquetDiscSol β γ h₂ q :=
  ⟨hq.differentiableOn, hq.map_zero.trans (hh (mem_ball_self one_pos)), hq.2.2.1,
    fun _ hz ↦ (hq.ode_eq hz).trans (hh hz)⟩

/-- Congruence in the solution `q` for `Complex.IsBriotBouquetDiscSol` on `ball 0 1`. -/
theorem IsBriotBouquetDiscSol.congr_right {β γ : ℂ} {h q₁ q₂ : ℂ → ℂ}
    (hq : IsBriotBouquetDiscSol β γ h q₁) (heq : Set.EqOn q₁ q₂ (Metric.ball 0 1)) :
    IsBriotBouquetDiscSol β γ h q₂ := by
  have hd : Set.EqOn (deriv q₁) (deriv q₂) (ball 0 1) :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  exact ⟨hq.differentiableOn.congr heq.symm,
    (heq (mem_ball_self one_pos)).symm.trans hq.map_zero,
    fun z hz ↦ by rw [← heq hz]; exact hq.denom_ne_zero hz,
    fun z hz ↦ by rw [← heq hz, ← hd hz]; exact hq.ode_eq hz⟩

private lemma exists_linear_aux_sol {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball 0 1))
    (hPre : ∀ z ∈ ball (0 : ℂ) 1, 0 < (P z).re) :
    ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (ball 0 1) ∧ v 0 = (P 0)⁻¹ ∧
      (∀ z ∈ ball (0 : ℂ) 1, z * deriv v z + P z * v z = 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, 0 < (v z).re := by
  set δ : ℂ := P 0
  have hδ_re : 0 < δ.re := hPre 0 (mem_ball_self one_pos)
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hδ_re; exact lt_irrefl 0 hδ_re
  let g : ℂ → ℂ := dslope P 0
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hP
  have hmul_g : ∀ w : ℂ, w * g w = P w - δ := fun w ↦ by
    have h := sub_smul_dslope P 0 w; rwa [sub_zero, smul_eq_mul] at h
  obtain ⟨A₀, hA₀⟩ := hg_diff.isExactOn_ball
  let A : ℂ → ℂ := fun z ↦ A₀ z - A₀ 0
  have hA_d : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt A (g z) z :=
    fun z hz ↦ (hA₀ z hz).sub_const (A₀ 0)
  have hA_diff : DifferentiableOn ℂ A (ball 0 1) :=
    fun z hz ↦ (hA_d z hz).differentiableAt.differentiableWithinAt
  let H : ℂ → ℝ → ℂ := fun z t ↦ g ((t : ℂ) * z) * exp (A ((t : ℂ) * z) - A z)
  let H' : ℂ → ℝ → ℂ := fun z t ↦
    ((t : ℂ) * deriv g ((t : ℂ) * z) + g ((t : ℂ) * z) * ((t : ℂ) * g ((t : ℂ) * z) - g z)) *
      exp (A ((t : ℂ) * z) - A z)
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ δ * H z t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ δ * H' z t
  have htz_mem : ∀ {z : ℂ} {t : ℝ}, z ∈ ball (0 : ℂ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun {z t} hz ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hcpow_cont : Continuous (fun t : ℝ ↦ (t : ℂ) ^ δ) := continuous_ofReal_cpow_const hδ_re
  have hF_hasDeriv : ∀ z ∈ ball (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun w ↦ F w t) (F' z t) z := fun z hz t ht ↦ by
    have htz := htz_mem hz ht
    have hlin : HasDerivAt (fun w : ℂ ↦ (t : ℂ) * w) (t : ℂ) z := by
      simpa using (hasDerivAt_id' z).const_mul (t : ℂ)
    have hgd := ((hg_diff.differentiableAt (isOpen_ball.mem_nhds htz)).hasDerivAt).comp z hlin
    have hAd := (((hA_d _ htz).comp z hlin).fun_sub (hA_d z hz)).cexp
    exact ((hgd.fun_mul hAd).congr_deriv (by dsimp [H']; ring)).const_mul ((t : ℂ) ^ δ)
  let J : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, F z t
  have hF_cont_t : ∀ z ∈ ball (0 : ℂ) 1, ContinuousOn (F z) (Icc 0 1) := fun z hz ↦ by
    have hmul_c : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (Icc 0 1) :=
      (continuous_ofReal.mul continuous_const).continuousOn
    exact hcpow_cont.continuousOn.mul
      ((hg_diff.continuousOn.comp hmul_c fun _ ht ↦ htz_mem hz ht).mul
        (((hA_diff.continuousOn.comp hmul_c fun _ ht ↦ htz_mem hz ht).sub continuousOn_const).cexp))
  have hJ_hasDeriv : ∀ z₀ ∈ ball (0 : ℂ) 1,
      HasDerivAt J (∫ t in (0 : ℝ)..1, F' z₀ t) z₀ := fun z₀ hz₀ ↦ by
    set ρ : ℝ := (1 - ‖z₀‖) / 2
    have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [mem_ball_zero_iff.mp hz₀]
    have hcb_sub : closedBall z₀ ρ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      calc ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_le_insert' w z₀
        _ ≤ ‖z₀‖ + ρ := by linarith [mem_closedBall_iff_norm.mp hw]
        _ < 1 := by dsimp [ρ]; linarith [mem_ball_zero_iff.mp hz₀]
    let K : Set (ℂ × ℝ) := closedBall z₀ ρ ×ˢ Icc (0 : ℝ) 1
    have hΦ_maps : MapsTo (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) K (ball (0 : ℂ) 1) :=
      fun p hp ↦ htz_mem (hcb_sub hp.1) hp.2
    have hfst_maps : MapsTo Prod.fst K (ball (0 : ℂ) 1) := fun p hp ↦ hcb_sub hp.1
    have hmul_cont : Continuous (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) :=
      (continuous_ofReal.comp continuous_snd).mul continuous_fst
    have hF'_K : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) K := by
      refine (hcpow_cont.comp continuous_snd).continuousOn.mul ?_
      have hg_p := hg_diff.continuousOn.comp hmul_cont.continuousOn hΦ_maps
      have hg'_p := (hg_diff.deriv isOpen_ball).continuousOn.comp hmul_cont.continuousOn hΦ_maps
      exact (((continuous_ofReal.comp continuous_snd).continuousOn.mul hg'_p).add
        (hg_p.mul (((continuous_ofReal.comp continuous_snd).continuousOn.mul hg_p).sub
          (hg_diff.continuousOn.comp continuous_fst.continuousOn hfst_maps)))).mul
        (((hA_diff.continuousOn.comp hmul_cont.continuousOn hΦ_maps).sub
          (hA_diff.continuousOn.comp continuous_fst.continuousOn hfst_maps)).cexp)
    obtain ⟨M, hM⟩ := (((isCompact_closedBall z₀ ρ).prod isCompact_Icc).image_of_continuousOn
      hF'_K.norm).bddAbove
    have hF'_z₀_cont : ContinuousOn (F' z₀) (Icc 0 1) :=
      hF'_K.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ ht ↦ ⟨mem_closedBall_self hρ_pos.le, ht⟩
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ : ℝ ↦ M) (s := ball z₀ ρ) (ball_mem_nhds z₀ hρ_pos)
      (Filter.eventually_of_mem (ball_mem_nhds z₀ hρ_pos) fun w hw ↦ by
        rw [uIoc_of_le zero_le_one]
        exact ((hF_cont_t w (hcb_sub (ball_subset_closedBall hw))).aestronglyMeasurable
          measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      ((hF_cont_t z₀ hz₀).intervalIntegrable_of_Icc zero_le_one)
      (by rw [uIoc_of_le zero_le_one]
          exact (hF'_z₀_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun t ht w hw ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        exact hM ⟨(w, t), ⟨ball_subset_closedBall hw, Ioc_subset_Icc_self ht⟩, rfl⟩)
      intervalIntegrable_const
      (ae_of_all _ fun t ht w hw ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        exact hF_hasDeriv w (hcb_sub (ball_subset_closedBall hw)) t (Ioc_subset_Icc_self ht))).2
  let v : ℂ → ℂ := fun z ↦ δ⁻¹ - (z / δ) * J z
  have hv_d : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt v (-((1 / δ) * J z + (z / δ) * ∫ t in (0 : ℝ)..1, F' z t)) z := fun z hz ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ w / δ) (1 / δ) z := by
      simpa using (hasDerivAt_id' z).div_const δ
    exact ((hlin.fun_mul (hJ_hasDeriv z hz)).const_sub δ⁻¹).congr_deriv (by ring)
  have hv_diff : DifferentiableOn ℂ v (ball 0 1) :=
    fun z hz ↦ (hv_d z hz).differentiableAt.differentiableWithinAt
  have hv0 : v 0 = δ⁻¹ := by simp [v]
  have hv_ode : ∀ z ∈ ball (0 : ℂ) 1, z * deriv v z + P z * v z = 1 := fun z hz ↦ by
    rw [(hv_d z hz).deriv]
    let Φ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ δ * ((t : ℂ) * g ((t : ℂ) * z)) *
      exp (A ((t : ℂ) * z) - A z)
    let φ : ℝ → ℂ := fun t ↦ F z t + z * F' z t + (δ + z * g z) * F z t
    have hmul_c : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * z) (Icc 0 1) :=
      (continuous_ofReal.mul continuous_const).continuousOn
    have hg_tz := hg_diff.continuousOn.comp hmul_c fun _ ht ↦ htz_mem hz ht
    have hexp_tz : ContinuousOn (fun t : ℝ ↦ exp (A ((t : ℂ) * z) - A z)) (Icc 0 1) :=
      ((hA_diff.continuousOn.comp hmul_c fun _ ht ↦ htz_mem hz ht).sub
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ A z) (Icc 0 1))).cexp
    have hF'_cont : ContinuousOn (F' z) (Icc 0 1) :=
      hcpow_cont.continuousOn.mul ((((continuous_ofReal.continuousOn.mul
        ((hg_diff.deriv isOpen_ball).continuousOn.comp hmul_c fun _ ht ↦ htz_mem hz ht)).add
        (hg_tz.mul ((continuous_ofReal.continuousOn.mul hg_tz).sub
          continuousOn_const)))).mul hexp_tz)
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      ((hF_cont_t z hz).add (continuousOn_const.mul hF'_cont)).add
        (continuousOn_const.mul (hF_cont_t z hz))
    have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
      (hcpow_cont.continuousOn.mul (continuous_ofReal.continuousOn.mul hg_tz)).mul hexp_tz
    have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (φ t) t := fun t ht ↦ by
      have htz := htz_mem hz (Ioo_subset_Icc_self ht)
      have hd_pow := hasDerivAt_ofReal_cpow_const ht.1.ne' hδ_ne
      have hd_id_c : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      have hd_lin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using hd_id_c.mul_const z
      have hg_s : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * z)) (z * deriv g ((t : ℂ) * z)) t :=
        (((hg_diff.differentiableAt (isOpen_ball.mem_nhds htz)).hasDerivAt).scomp t
          hd_lin).congr_deriv (by rw [smul_eq_mul])
      have hA_s : HasDerivAt (fun s : ℝ ↦ A ((s : ℂ) * z)) (z * g ((t : ℂ) * z)) t :=
        (((hA_d _ htz).scomp t hd_lin)).congr_deriv (by rw [smul_eq_mul])
      refine (((hd_pow.fun_mul (hd_id_c.fun_mul hg_s)).fun_mul
        ((hA_s.sub_const (A z)).cexp))).congr_deriv ?_
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
      have hpow_mul : (t : ℂ) ^ (δ - 1) * (t : ℂ) = (t : ℂ) ^ δ := by
        rw [cpow_sub _ _ ht_ne, cpow_one, div_mul_cancel₀ _ ht_ne]
      dsimp only [φ, F, F', H, H']
      linear_combination (δ * g ((t : ℂ) * z) * exp (A ((t : ℂ) * z) - A z)) * hpow_mul
    have hint_φ : ∫ t in (0 : ℝ)..1, φ t = g z := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont hΦ_deriv
        (hφ_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
      simp [Φ, zero_cpow hδ_ne]
    have hint_F : IntervalIntegrable (F z) volume 0 1 :=
      (hF_cont_t z hz).intervalIntegrable_of_Icc zero_le_one
    have hint_F' : IntervalIntegrable (F' z) volume 0 1 :=
      hF'_cont.intervalIntegrable_of_Icc zero_le_one
    have hsplit : ∫ t in (0 : ℝ)..1, φ t =
        J z + z * (∫ t in (0 : ℝ)..1, F' z t) + (δ + z * g z) * J z := by
      dsimp only [J, φ]
      rw [intervalIntegral.integral_add (hint_F.add (hint_F'.const_mul z))
        (hint_F.const_mul (δ + z * g z)),
        intervalIntegral.integral_add hint_F (hint_F'.const_mul z),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_φ] at hsplit; dsimp only [v]
    rw [show P z = δ + z * g z by linear_combination -(hmul_g z)]
    set K := ∫ t in (0 : ℝ)..1, F' z t
    have hsplit2 : J z + z * K + (δ + z * g z) * J z = g z := hsplit.symm
    have hLHS : z * -(1 / δ * J z + z / δ * K) + (δ + z * g z) * (δ⁻¹ - z / δ * J z) =
        1 - (z / δ) * (J z + z * K + (δ + z * g z) * J z - g z) := by
      field_simp [hδ_ne]; ring
    rw [hLHS, hsplit2, sub_self, mul_zero, sub_zero]
  have hv_re : ∀ z ∈ ball (0 : ℂ) 1, 0 < (v z).re := by
    set a₀ : ℝ := (v 0).re; set b₀ : ℝ := (v 0).im
    have ha₀_pos : 0 < a₀ := by
      dsimp [a₀]; rw [hv0, inv_re]; exact div_pos hδ_re (normSq_pos.mpr hδ_ne)
    let pv : ℂ → ℂ := fun z ↦ (v z - (b₀ : ℂ) * I) / (a₀ : ℂ)
    have hpv_diff : DifferentiableOn ℂ pv (ball 0 1) :=
      (hv_diff.sub (differentiableOn_const _)).div_const _
    have hpv0 : pv 0 = 1 := by
      dsimp [pv, a₀, b₀]
      rw [show v 0 - ((v 0).im : ℂ) * I = ((v 0).re : ℂ) by linear_combination -(re_add_im (v 0)),
        div_self (ofReal_ne_zero.mpr ha₀_pos.ne')]
    have hv_eq : ∀ z : ℂ, v z = (a₀ : ℂ) * pv z + (b₀ : ℂ) * I := fun z ↦ by
      dsimp [pv]; rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr ha₀_pos.ne'), sub_add_cancel]
    have hdv_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv v z = (a₀ : ℂ) * deriv pv z := fun z hz ↦ by
      have hd := (((hpv_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul
        (a₀ : ℂ)).add_const ((b₀ : ℂ) * I)
      rw [show (fun w ↦ (a₀ : ℂ) * pv w + (b₀ : ℂ) * I) = v from (funext hv_eq).symm] at hd
      exact hd.deriv
    have hpv_pos := re_pos_of_millerMocanu_firstOrder hpv_diff hpv0 (Ω := {(1 : ℂ)})
      (ψ := fun u w z ↦ (a₀ : ℂ) * w + P z * ((a₀ : ℂ) * u + (b₀ : ℂ) * I))
      (fun ρ σ hσ z hz hmem ↦ by
        rw [mem_singleton_iff] at hmem
        have hσ_neg : σ < 0 := by linarith [sq_nonneg ρ]
        set τ : ℝ := a₀ * ρ + b₀
        have halg : (a₀ : ℂ) * ((ρ : ℂ) * I) + (b₀ : ℂ) * I = (τ : ℂ) * I := by
          dsimp [τ]; push_cast; ring
        rw [halg] at hmem
        have hre := congrArg re hmem; have him := congrArg im hmem
        simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, I_im,
          mul_one, zero_sub, one_re, add_im, mul_im, add_zero, one_im] at hre him
        have hτ_ne : τ ≠ 0 := fun hτ0 ↦ by rw [hτ0] at hre; nlinarith [ha₀_pos, hσ_neg]
        linarith [hPre z hz,
          (mul_eq_zero.mp (show (P z).re * τ = 0 by linarith)).resolve_right hτ_ne])
      (fun z hz ↦ by
        rw [mem_singleton_iff, ← hv_eq z,
          show (a₀ : ℂ) * (z * deriv pv z) = z * ((a₀ : ℂ) * deriv pv z) by ring, ← hdv_eq z hz]
        exact hv_ode z hz)
    intro z hz
    have hre := congrArg re (hv_eq z)
    rw [add_re, re_ofReal_mul] at hre
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero] at hre
    rw [hre]; exact mul_pos ha₀_pos (hpv_pos z hz)
  exact ⟨v, hv_diff, hv0, hv_ode, hv_re⟩

private lemma eqOn_zero_of_mul_deriv_add_mul_eq_zero {P d : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (ball 0 1)) (hP0 : 0 < (P 0).re)
    (hd : DifferentiableOn ℂ d (ball 0 1)) (hd0 : d 0 = 0)
    (hode : ∀ z ∈ ball (0 : ℂ) 1, z * deriv d z + P z * d z = 0) :
    Set.EqOn d 0 (ball 0 1) := by
  have hd_an : AnalyticOnNhd ℂ d (ball 0 1) := hd.analyticOnNhd isOpen_ball
  have hP_an : AnalyticAt ℂ P 0 := hP.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hev0 : d =ᶠ[𝓝 (0 : ℂ)] 0 := by
    by_contra hnot0
    obtain ⟨m, g, hg_an, hg0, hdg⟩ :=
      (hd_an 0 (mem_ball_self one_pos)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot0
    have hm_pos : 1 ≤ m := by
      by_contra hm0; obtain rfl : m = 0 := by omega
      have hval := hdg.self_of_nhds; simp [hd0] at hval; exact hg0 hval.symm
    have hdg' : d =ᶠ[𝓝 (0 : ℂ)] fun w ↦ w ^ m * g w := by
      filter_upwards [hdg] with w hw; simpa [smul_eq_mul] using hw
    have hd_deriv : ∀ᶠ w in 𝓝 (0 : ℂ),
        deriv d w = (m : ℂ) * w ^ (m - 1) * g w + w ^ m * deriv g w := by
      filter_upwards [hdg'.eventuallyEq_nhds, hg_an.eventually_analyticAt] with w hev hgw
      have hpow_d : HasDerivAt (fun u : ℂ ↦ u ^ m) ((m : ℂ) * w ^ (m - 1)) w := by
        simpa using (hasDerivAt_pow m w)
      exact hev.deriv_eq.trans
        ((hpow_d.fun_mul hgw.differentiableAt.hasDerivAt).deriv.trans (by ring))
    have hdiv_zero : ∀ᶠ w in 𝓝 (0 : ℂ), ((P w + (m : ℂ)) * g w + w * deriv g w) * w ^ m = 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos), hdg', hd_deriv]
        with w hw hdw hddw
      have hode_w := hode w hw; rw [hdw, hddw] at hode_w
      have hpow : w * w ^ (m - 1) = w ^ m := by
        cases m with | zero => omega | succ k => simp [pow_succ, mul_comm]
      rw [show w * ((m : ℂ) * w ^ (m - 1) * g w + w ^ m * deriv g w) =
          (m : ℂ) * g w * (w * w ^ (m - 1)) + w * deriv g w * w ^ m by ring, hpow] at hode_w
      linear_combination hode_w
    have hfac_an : AnalyticAt ℂ (fun w ↦ (P w + (m : ℂ)) * g w + w * deriv g w) 0 :=
      ((hP_an.add analyticAt_const).mul hg_an).add (analyticAt_id.mul hg_an.deriv)
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), (P w + (m : ℂ)) * g w + w * deriv g w = 0 := by
      refine (eventually_nhdsWithin_iff.mpr ?_).frequently
      filter_upwards [hdiv_zero] with w hw hw0
      exact (mul_eq_zero.mp hw).resolve_right (pow_ne_zero m hw0)
    have h0_val : (P 0 + (m : ℂ)) * g 0 + 0 * deriv g 0 = 0 :=
      (hfac_an.frequently_zero_iff_eventually_zero.mp hfreq).self_of_nhds
    rw [zero_mul, add_zero] at h0_val
    have hPm_ne : P 0 + (m : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg re h0; simp only [add_re, natCast_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hg0 ((mul_eq_zero.mp h0_val).resolve_left hPm_ne)
  exact hd_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self one_pos) hev0

private lemma inv_denom_ode_of_isBriotBouquetDiscSol {β γ : ℂ} {h q : ℂ → ℂ}
    (hq : IsBriotBouquetDiscSol β γ h q) :
    DifferentiableOn ℂ (fun z ↦ (β * q z + γ)⁻¹) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        z * deriv (fun w ↦ (β * q w + γ)⁻¹) z + (β * h z + γ) * (β * q z + γ)⁻¹ = 1 := by
  refine ⟨(((differentiableOn_const β).mul hq.differentiableOn).add
    (differentiableOn_const γ)).inv fun _ hz ↦ hq.denom_ne_zero hz, fun z hz ↦ ?_⟩
  have hqd := (hq.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  rw [(((hqd.const_mul β).add_const γ).fun_inv (hq.denom_ne_zero hz)).deriv]
  have hden := hq.denom_ne_zero hz
  have hmul := congrArg (· * (β * q z + γ)) (hq.ode_eq hz)
  rw [add_mul, div_mul_cancel₀ _ hden] at hmul
  field_simp [hden]; linear_combination -β * hmul

/-- **Holomorphic Briot–Bouquet existence theorem (Miller–Mocanu 1985)**: if `β ≠ 0` and `h` is
complex differentiable on `Metric.ball (0 : ℂ) 1` with `0 < (β * h z + γ).re` throughout
`Metric.ball 0 1`, then there exists a holomorphic solution `q` of
`IsBriotBouquetDiscSol β γ h q` satisfying `0 < (β * q z + γ).re` throughout `Metric.ball 0 1`. -/
theorem exists_isBriotBouquetDiscSol {β γ : ℂ} (hβ : β ≠ 0) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (β * h z + γ).re) :
    ∃ q : ℂ → ℂ, IsBriotBouquetDiscSol β γ h q ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (β * q z + γ).re := by
  let P : ℂ → ℂ := fun z ↦ β * h z + γ
  obtain ⟨v, hv_diff, hv0, hv_ode, hv_re⟩ := exists_linear_aux_sol
    (((differentiableOn_const β).mul hh).add (differentiableOn_const γ)) hP
  have hv_ne : ∀ z ∈ ball (0 : ℂ) 1, v z ≠ 0 := fun z hz h0 ↦ by
    have hr := hv_re z hz; change 0 < (v z).re at hr; rw [h0, zero_re] at hr; exact lt_irrefl 0 hr
  let q : ℂ → ℂ := fun z ↦ ((v z)⁻¹ - γ) / β
  have hβq : ∀ z : ℂ, β * q z + γ = (v z)⁻¹ := fun z ↦ by
    dsimp [q]; rw [mul_div_cancel₀ _ hβ, sub_add_cancel]
  refine ⟨q, ⟨((hv_diff.inv hv_ne).sub (differentiableOn_const γ)).div_const β,
      by dsimp [q, P] at hv0 ⊢; rw [hv0, inv_inv]; field_simp [hβ]; ring,
      fun z hz ↦ by rw [hβq z]; exact inv_ne_zero (hv_ne z hz), fun z hz ↦ ?_⟩,
    fun z hz ↦ by rw [hβq z, inv_re]; exact div_pos (hv_re z hz) (normSq_pos.mpr (hv_ne z hz))⟩
  have hqd : deriv q z = -(deriv v z / v z ^ 2) / β :=
    ((((((hv_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).fun_inv
      (hv_ne z hz)).sub_const γ).div_const β).deriv).trans (by ring)
  have hode := hv_ode z hz; have hvz := hv_ne z hz
  rw [hqd, hβq z]
  dsimp only [q, P] at hode ⊢
  simp only [Pi.add_apply, Pi.mul_apply] at hode
  field_simp [hβ, hvz] at hode ⊢; linear_combination -hode

/-- Canonical holomorphic solution on `Metric.ball (0 : ℂ) 1` of the Briot–Bouquet differential
equation `q(z) + z q'(z) / (β q(z) + γ) = h(z)` (defaulting to `h` outside the admissible domain).
-/
noncomputable def briotBouquetDiscSol (β γ : ℂ) (h : ℂ → ℂ) : ℂ → ℂ := by
  classical
  exact if hex : ∃ q : ℂ → ℂ, IsBriotBouquetDiscSol β γ h q ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (β * q z + γ).re
    then Classical.choose hex else h

/-- Specification of `Complex.briotBouquetDiscSol`: when `β ≠ 0`, `h` is complex differentiable on
`Metric.ball 0 1`, and `0 < (β * h z + γ).re` on `Metric.ball 0 1`, `briotBouquetDiscSol β γ h`
solves the Briot–Bouquet ODE and satisfies `0 < (β * briotBouquetDiscSol β γ h z + γ).re` on
`Metric.ball 0 1`. -/
theorem briotBouquetDiscSol_spec {β γ : ℂ} (hβ : β ≠ 0) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (β * h z + γ).re) :
    IsBriotBouquetDiscSol β γ h (briotBouquetDiscSol β γ h) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (β * briotBouquetDiscSol β γ h z + γ).re := by
  classical
  have hex := exists_isBriotBouquetDiscSol hβ hh hP
  simp only [briotBouquetDiscSol, hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- **Uniqueness of Briot–Bouquet disc solutions**: under `0 < (β * h 0 + γ).re` and complex
differentiability of `h` on `Metric.ball (0 : ℂ) 1`, any two solutions `q₁, q₂` satisfying
`IsBriotBouquetDiscSol β γ h` agree throughout `Metric.ball 0 1`. -/
theorem IsBriotBouquetDiscSol.eqOn {β γ : ℂ} {h q₁ q₂ : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hP0 : 0 < (β * h 0 + γ).re)
    (hq₁ : IsBriotBouquetDiscSol β γ h q₁) (hq₂ : IsBriotBouquetDiscSol β γ h q₂) :
    Set.EqOn q₁ q₂ (Metric.ball 0 1) := by
  by_cases hβ : β = 0
  · have hγ_re : 0 < γ.re := by simpa [hβ] using hP0
    have hγ : γ ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hγ_re; exact lt_irrefl 0 hγ_re
    let d : ℂ → ℂ := fun z ↦ q₁ z - q₂ z
    have hd_ode : ∀ z ∈ ball (0 : ℂ) 1, z * deriv d z + γ * d z = 0 := fun z hz ↦ by
      have h1 := hq₁.ode_eq hz; have h2 := hq₂.ode_eq hz
      simp only [hβ, zero_mul, zero_add] at h1 h2
      have hdd := ((hq₁.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_sub
        (hq₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
      dsimp only [d]; rw [hdd]
      have hsub : q₁ z - q₂ z + z * (deriv q₁ z - deriv q₂ z) / γ = 0 := by
        linear_combination h1 - h2
      field_simp [hγ] at hsub; linear_combination hsub
    have heq := eqOn_zero_of_mul_deriv_add_mul_eq_zero (differentiableOn_const γ) hγ_re
      (hq₁.differentiableOn.sub hq₂.differentiableOn)
      (by dsimp [d]; rw [hq₁.map_zero, hq₂.map_zero, sub_self]) hd_ode
    exact fun _ hz ↦ sub_eq_zero.mp (heq hz)
  · obtain ⟨hv₁_diff, hv₁_ode⟩ := inv_denom_ode_of_isBriotBouquetDiscSol hq₁
    obtain ⟨hv₂_diff, hv₂_ode⟩ := inv_denom_ode_of_isBriotBouquetDiscSol hq₂
    let d : ℂ → ℂ := fun z ↦ (β * q₁ z + γ)⁻¹ - (β * q₂ z + γ)⁻¹
    have hd_ode : ∀ z ∈ ball (0 : ℂ) 1, z * deriv d z + (β * h z + γ) * d z = 0 := fun z hz ↦ by
      have hdd := ((hv₁_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_sub
        (hv₂_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
      dsimp only [d]; rw [hdd]; linear_combination hv₁_ode z hz - hv₂_ode z hz
    have heq := eqOn_zero_of_mul_deriv_add_mul_eq_zero
      (((differentiableOn_const β).mul hh).add (differentiableOn_const γ)) hP0
      (hv₁_diff.sub hv₂_diff) (by dsimp [d]; rw [hq₁.map_zero, hq₂.map_zero, sub_self]) hd_ode
    exact fun _ hz ↦ mul_left_cancel₀ hβ (add_right_cancel (inv_inj.mp (sub_eq_zero.mp (heq hz))))

/-- **Briot–Bouquet univalence theorem via `IsConvexOnDisc` (Miller–Mocanu 1985)**: if `β ≠ 0`,
`h` is complex differentiable on `Metric.ball 0 1` with `deriv h 0 ≠ 0` and
`0 < (β * h z + γ).re`, and both `z ↦ Complex.log (β * h z + γ)` and `z ↦ (β * h z + γ)⁻¹` belong
to `Complex.IsConvexOnDisc`, then every solution `q` of `IsBriotBouquetDiscSol β γ h q` is
injective on `Metric.ball 0 1`. -/
theorem IsBriotBouquetDiscSol.injOn_of_isConvexOnDisc {β γ : ℂ} (hβ : β ≠ 0) {h q : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : deriv h 0 ≠ 0)
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (β * h z + γ).re)
    (hQ : IsConvexOnDisc (fun z ↦ Complex.log (β * h z + γ)))
    (hR : IsConvexOnDisc (fun z ↦ (β * h z + γ)⁻¹))
    (hq : IsBriotBouquetDiscSol β γ h q) :
    Set.InjOn q (Metric.ball 0 1) := by
  let P : ℂ → ℂ := fun z ↦ β * h z + γ
  let Q : ℂ → ℂ := fun z ↦ Complex.log (P z)
  let R : ℂ → ℂ := fun z ↦ (P z)⁻¹
  have hP_diff : DifferentiableOn ℂ P (ball 0 1) :=
    ((differentiableOn_const β).mul hh).add (differentiableOn_const γ)
  have hP_ne : ∀ z ∈ ball (0 : ℂ) 1, P z ≠ 0 := fun z hz h0 ↦ by
    have hr := hP z hz; change 0 < (P z).re at hr; rw [h0, zero_re] at hr; exact lt_irrefl 0 hr
  have hP0_ne : P 0 ≠ 0 := hP_ne 0 (mem_ball_self one_pos)
  have hdP0_ne : deriv P 0 ≠ 0 := by
    rw [((((hh.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self one_pos))).hasDerivAt).const_mul β).add_const γ).deriv]
    exact mul_ne_zero hβ hh0
  let v : ℂ → ℂ := fun z ↦ (β * q z + γ)⁻¹
  obtain ⟨hv_diff, hv_ode⟩ := inv_denom_ode_of_isBriotBouquetDiscSol hq
  have hv0 : v 0 = (P 0)⁻¹ := by simp [v, P, hq.map_zero]
  have hdv_ode2 : ∀ z ∈ ball (0 : ℂ) 1,
      (1 + P z) * deriv v z + z * deriv (deriv v) z + deriv P z * v z = 0 := fun z hz ↦ by
    have hlhs := (((hasDerivAt_id' z).fun_mul
      (((hv_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)).fun_add
      (((hP_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).fun_mul
        ((hv_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)))
    have hev_const : (fun w ↦ w * deriv v w + P w * v w) =ᶠ[𝓝 z] fun _ ↦ 1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hv_ode
    linear_combination hlhs.deriv.symm.trans (hev_const.deriv_eq.trans (deriv_const z (1 : ℂ)))
  have hdQ_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv Q z = deriv P z / P z := fun z hz ↦
    (((hP_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).clog
      (Or.inl (hP z hz))).deriv
  have hdR_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv R z = -deriv P z / P z ^ 2 := fun z hz ↦
    (((hP_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).fun_inv (hP_ne z hz)).deriv
  have hdQ_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv Q z ≠ 0 := fun z hz ↦ hQ.deriv_ne_zero hz
  have hdR_ne : ∀ z ∈ ball (0 : ℂ) 1, deriv R z ≠ 0 := fun z hz ↦ hR.deriv_ne_zero hz
  have hcurv_id : ∀ z ∈ ball (0 : ℂ) 1,
      1 + z * deriv (deriv Q) z / deriv Q z - z * deriv Q z =
        1 + z * deriv (deriv R) z / deriv R z := fun z hz ↦ by
    have hev_R : deriv R =ᶠ[𝓝 z] fun w ↦ -deriv Q w / P w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [hdR_eq w hw, hdQ_eq w hw]; field_simp [hP_ne w hw]
    have hddR : deriv (deriv R) z =
        (-deriv (deriv Q) z * P z - (-deriv Q z) * deriv P z) / P z ^ 2 :=
      hev_R.deriv_eq.trans (((((hQ.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt.neg).fun_div
        ((hP_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt) (hP_ne z hz)).deriv)
    have hPz := hP_ne z hz; have hdQz := hdQ_ne z hz
    have hdRz : deriv R z = -deriv Q z / P z := hev_R.self_of_nhds
    have hdP_eq : deriv P z = deriv Q z * P z := by rw [hdQ_eq z hz, div_mul_cancel₀ _ hPz]
    rw [hddR, hdRz, hdP_eq]
    have hdQ' : deriv (fun w ↦ log (P w)) z ≠ 0 := hdQz
    have hdiv_neg : z * ((-deriv (deriv Q) z * P z - -deriv Q z * (deriv Q z * P z)) / P z ^ 2) /
        (-deriv Q z / P z) = z * deriv (deriv Q) z / deriv Q z - z * deriv Q z := by
      dsimp only [Q] at hdQ' ⊢
      field_simp [hPz, hdQ']; ring
    rw [show deriv (fun w ↦ log (P w)) z = deriv Q z from rfl,
      show deriv (deriv fun w ↦ log (P w)) z = deriv (deriv Q) z from rfl]
    rw [hdiv_neg]; ring
  let η : ℂ → ℂ := fun z ↦ -deriv v z / deriv Q z
  have hη_diff : DifferentiableOn ℂ η (ball 0 1) :=
    ((hv_diff.deriv isOpen_ball).neg).div (hQ.differentiableOn.deriv isOpen_ball) hdQ_ne
  have h1P0_ne : 1 + P 0 ≠ 0 := fun h0 ↦ by
    have hr := congrArg re h0; simp only [add_re, one_re, zero_re] at hr
    linarith [hP 0 (mem_ball_self one_pos)]
  have hη0 : η 0 = (1 + P 0)⁻¹ := by
    have h0 := hdv_ode2 0 (mem_ball_self one_pos); rw [zero_mul, add_zero, hv0] at h0
    have hdv0 : deriv v 0 = -(deriv P 0 / P 0) * (1 + P 0)⁻¹ := by
      field_simp [hP0_ne, h1P0_ne] at h0 ⊢; linear_combination h0
    dsimp [η]; rw [hdv0, hdQ_eq 0 (mem_ball_self one_pos)]
    have hdQ0 := div_ne_zero hdP0_ne hP0_ne; field_simp [hdQ0]
  let KR : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv R) z / deriv R z
  have hη_ode : ∀ z ∈ ball (0 : ℂ) 1, z * deriv η z + (P z + KR z) * η z = 1 := fun z hz ↦ by
    have hdη : deriv η z =
        (-deriv (deriv v) z * deriv Q z - (-deriv v z) * deriv (deriv Q) z) / deriv Q z ^ 2 :=
      ((((hv_diff.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt.neg).fun_div
        (((hQ.differentiableOn.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hz)).hasDerivAt) (hdQ_ne z hz)).deriv
    have hode1 := hv_ode z hz; have hode2 := hdv_ode2 z hz
    rw [show deriv P z = P z * deriv Q z by rw [hdQ_eq z hz, mul_div_cancel₀ _ (hP_ne z hz)],
      mul_assoc, show deriv Q z * v z = v z * deriv Q z by ring, ← mul_assoc] at hode2
    have hdQz := hdQ_ne z hz
    dsimp only [η] at hdη ⊢
    rw [hdη, show KR z = 1 + z * deriv (deriv Q) z / deriv Q z - z * deriv Q z from
      (hcurv_id z hz).symm]
    change z * ((-deriv (deriv v) z * deriv Q z - -deriv v z * deriv (deriv Q) z) /
        deriv Q z ^ 2) +
      (P z + (1 + z * deriv (deriv Q) z / deriv Q z - z * deriv Q z)) *
        (-deriv v z / deriv Q z) = 1
    set v₁ := deriv v z
    set v₂ := deriv (deriv v) z
    set q₁ := deriv Q z
    set q₂ := deriv (deriv Q) z
    set pv := P z
    set vv := v z
    have h1 : z * v₁ + pv * vv = 1 := hode1
    have h2 : (1 + pv) * v₁ + z * v₂ + pv * vv * q₁ = 0 := hode2
    have hq₁_ne : q₁ ≠ 0 := hdQz
    field_simp [hq₁_ne]
    linear_combination -q₁ * h2 + q₁ ^ 2 * h1
  have hPKR_diff : DifferentiableOn ℂ (fun z ↦ P z + KR z) (ball 0 1) :=
    hP_diff.add ((differentiableOn_const 1).add
      ((differentiableOn_id.mul ((hR.differentiableOn.deriv isOpen_ball).deriv isOpen_ball)).div
        (hR.differentiableOn.deriv isOpen_ball) hdR_ne))
  have hPKR_re : ∀ z ∈ ball (0 : ℂ) 1, 0 < (P z + KR z).re := fun z hz ↦ by
    rw [add_re]; exact add_pos (hP z hz) (hR.re_one_add_pos hz)
  obtain ⟨η₀, hη₀_diff, hη₀0, hη₀_ode, hη₀_re⟩ := exists_linear_aux_sol hPKR_diff hPKR_re
  have hη_eq_η₀ : Set.EqOn η η₀ (ball 0 1) := by
    let d : ℂ → ℂ := fun z ↦ η z - η₀ z
    have hd_ode : ∀ z ∈ ball (0 : ℂ) 1, z * deriv d z + (P z + KR z) * d z = 0 := fun z hz ↦ by
      have hdd := ((hη_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.fun_sub
        (hη₀_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
      dsimp only [d]; rw [hdd]; linear_combination hη_ode z hz - hη₀_ode z hz
    have hd0 : d 0 = 0 := by dsimp [d, KR] at hη₀0 ⊢; rw [hη0, hη₀0]; simp [add_comm]
    have heq := eqOn_zero_of_mul_deriv_add_mul_eq_zero hPKR_diff (hPKR_re 0 (mem_ball_self one_pos))
      (hη_diff.sub hη₀_diff) hd0 hd_ode
    exact fun _ hz ↦ sub_eq_zero.mp (heq hz)
  obtain ⟨hQ_inj, hQ_conv⟩ := (isConvexOnDisc_iff_injOn_and_convex_image hQ.differentiableOn).mp hQ
  let U : Set ℂ := Q '' ball 0 1
  let G : ℂ → ℂ := fun w ↦ -v (Function.invFunOn Q (ball 0 1) w)
  have hdG_re : ∀ w ∈ U, 0 < (deriv G w).re := by
    rintro _ ⟨z, hz, rfl⟩
    have hd_inv := TauCeti.hasDerivAt_invFunOn hQ.differentiableOn isOpen_ball hQ_inj hz
    have hd_v : HasDerivAt v (deriv v z) (Function.invFunOn Q (ball 0 1) (Q z)) := by
      rw [hQ_inj.leftInvOn_invFunOn hz]
      exact (hv_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdG : deriv G (Q z) = -(deriv v z * (deriv Q z)⁻¹) :=
      ((hd_v.comp (Q z) hd_inv).neg).deriv
    rw [hdG, show -(deriv v z * (deriv Q z)⁻¹) = η z by dsimp [η]; ring, hη_eq_η₀ hz]
    exact hη₀_re z hz
  intro z₁ hz₁ z₂ hz₂ hqe
  have hGe : G (Q z₁) = G (Q z₂) := by
    dsimp [G, v]; rw [hQ_inj.leftInvOn_invFunOn hz₁, hQ_inj.leftInvOn_invFunOn hz₂, hqe]
  refine hQ_inj hz₁ hz₂ ?_
  by_contra hne
  have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos hQ_conv hdG_re
    (mem_image_of_mem Q hz₁) (mem_image_of_mem Q hz₂) hne
  rw [hGe, sub_self, zero_div, zero_re] at hpos; exact lt_irrefl 0 hpos

/-- **Briot–Bouquet univalence theorem via convex images (Miller–Mocanu 1985)**: geometric
characterization equivalent to `Complex.IsBriotBouquetDiscSol.injOn_of_isConvexOnDisc`, assuming
`z ↦ Complex.log (β * h z + γ)` and `z ↦ (β * h z + γ)⁻¹` are injective with convex images on
`Metric.ball 0 1`. -/
theorem IsBriotBouquetDiscSol.injOn_of_convex_image {β γ : ℂ} (hβ : β ≠ 0) {h q : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : deriv h 0 ≠ 0)
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (β * h z + γ).re)
    (hQ_inj : Set.InjOn (fun z ↦ Complex.log (β * h z + γ)) (Metric.ball 0 1))
    (hQ_conv : Convex ℝ ((fun z ↦ Complex.log (β * h z + γ)) '' Metric.ball 0 1))
    (hR_inj : Set.InjOn (fun z ↦ (β * h z + γ)⁻¹) (Metric.ball 0 1))
    (hR_conv : Convex ℝ ((fun z ↦ (β * h z + γ)⁻¹) '' Metric.ball 0 1))
    (hq : IsBriotBouquetDiscSol β γ h q) :
    Set.InjOn q (Metric.ball 0 1) := by
  have hP_diff : DifferentiableOn ℂ (fun z ↦ β * h z + γ) (ball 0 1) :=
    ((differentiableOn_const β).mul hh).add (differentiableOn_const γ)
  have hQ_diff : DifferentiableOn ℂ (fun z ↦ Complex.log (β * h z + γ)) (ball 0 1) :=
    hP_diff.clog fun z hz ↦ Or.inl (hP z hz)
  have hR_diff : DifferentiableOn ℂ (fun z ↦ (β * h z + γ)⁻¹) (ball 0 1) :=
    hP_diff.inv fun z hz h0 ↦ by have hr := hP z hz; rw [h0, zero_re] at hr; exact lt_irrefl 0 hr
  exact hq.injOn_of_isConvexOnDisc hβ hh hh0 hP
    ((isConvexOnDisc_iff_injOn_and_convex_image hQ_diff).mpr ⟨hQ_inj, hQ_conv⟩)
    ((isConvexOnDisc_iff_injOn_and_convex_image hR_diff).mpr ⟨hR_inj, hR_conv⟩)

/-- Explicit positive witness for `Complex.IsBriotBouquetDiscSol`: for `β = 1`, `γ = 0`, and
`h z = (1 + z) / (1 - z)`, the Möbius map `q z = (1 - z)⁻¹` solves
`q z + z * deriv q z / q z = (1 + z) / (1 - z)` on `Metric.ball 0 1`. -/
theorem isBriotBouquetDiscSol_inv_one_sub :
    IsBriotBouquetDiscSol 1 0 (fun z ↦ (1 + z) / (1 - z)) (fun z ↦ (1 - z)⁻¹) := by
  have h1z : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 :=
    fun z hz ↦ (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  refine ⟨((differentiableOn_const 1).sub differentiableOn_id).inv h1z, by simp,
    fun z hz ↦ by simp [inv_ne_zero (h1z z hz)], fun z hz ↦ ?_⟩
  have hd : HasDerivAt (fun w : ℂ ↦ (1 - w)⁻¹) (1 / (1 - z) ^ 2) z :=
    (((hasDerivAt_id' z).const_sub 1).fun_inv (h1z z hz)).congr_deriv (by ring)
  rw [hd.deriv]; have hne := h1z z hz; field_simp [hne]; ring

/-- Univalence witness accompanying `Complex.isBriotBouquetDiscSol_inv_one_sub`: the explicit
Briot–Bouquet solution `z ↦ (1 - z)⁻¹` is injective on `Metric.ball 0 1`. -/
theorem injOn_inv_one_sub_ball : Set.InjOn (fun z : ℂ ↦ (1 - z)⁻¹) (Metric.ball 0 1) :=
  fun _ _ _ _ heq ↦ sub_right_inj.mp (inv_inj.mp heq)

/-- Negative sharpness witness for `Complex.IsBriotBouquetDiscSol`: the constant map `q z = 1`
satisfies `q 0 = 1 = h 0` for `h z = (1 + z) / (1 - z)` (`β = 1`, `γ = 0`), yet fails to solve
the Briot–Bouquet differential equation on `Metric.ball 0 1`. -/
theorem not_isBriotBouquetDiscSol_const_one :
    ¬ IsBriotBouquetDiscSol 1 0 (fun z ↦ (1 + z) / (1 - z)) (fun _ ↦ 1) := by
  intro hsol
  have hode := hsol.ode_eq (z := (1 / 2 : ℂ)) (by rw [mem_ball_zero_iff]; norm_num)
  rw [deriv_const] at hode; norm_num at hode

/-- Positive non-vacuity witness for `Complex.IsBriotBouquetDiscSol`. -/
theorem exists_isBriotBouquetDiscSol_witness :
    ∃ (β γ : ℂ) (h q : ℂ → ℂ), IsBriotBouquetDiscSol β γ h q :=
  ⟨1, 0, fun z ↦ (1 + z) / (1 - z), fun z ↦ (1 - z)⁻¹, isBriotBouquetDiscSol_inv_one_sub⟩

/-- Negative non-tautology witness for `Complex.IsBriotBouquetDiscSol`. -/
theorem exists_not_isBriotBouquetDiscSol :
    ∃ (β γ : ℂ) (h q : ℂ → ℂ), ¬ IsBriotBouquetDiscSol β γ h q :=
  ⟨1, 0, fun z ↦ (1 + z) / (1 - z), fun _ ↦ 1, not_isBriotBouquetDiscSol_const_one⟩

end BriotBouquet

end Complex
