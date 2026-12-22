module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Kalmár's Constant and Certified Numerical Brackets

This module defines **Kalmár's constant** $\rho \approx 1.728647$, the unique real root $\rho > 1$
of $\zeta(\rho) = 2$ governing the asymptotic enumeration of ordered factorizations, and proves
its basic monotonicity and Dirichlet-series identities together with certified rational and
decimal brackets for $\rho$ and $-\zeta'(\rho)$ under standard Lean axioms.

## Main declarations

- `Real.strictAntiOn_riemannZeta_re`, `Real.existsUnique_riemannZeta_eq_two_gt_one`.
- `Real.kalmarConstant`, `Real.kalmarConstant_def`, `Real.one_lt_kalmarConstant`,
  `Real.riemannZeta_kalmarConstant_re`, `Real.riemannZeta_kalmarConstant`,
  `Real.kalmarConstant_eq_of_riemannZeta_eq_two`,
  `Real.lt_kalmarConstant_of_two_lt_riemannZeta_re`,
  `Real.kalmarConstant_lt_of_riemannZeta_re_lt_two`, `Real.kalmarConstant_lt_two`,
  `Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one`.
- `Real.deriv_riemannZeta_im_eq_zero_of_one_lt`,
  `Real.deriv_riemannZeta_kalmarConstant_im_eq_zero`,
  `Real.hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta`,
  `Real.neg_deriv_riemannZeta_kalmarConstant_pos`,
  `Real.deriv_riemannZeta_kalmarConstant_re_lt_zero`.
- `Real.kalmarConstant_gt_121_div_70`, `Real.kalmarConstant_lt_102_div_59`,
  `Real.kalmarConstant_gt_one_point_seven_two`, `Real.kalmarConstant_lt_one_point_seven_three`,
  `Real.neg_deriv_riemannZeta_kalmarConstant_ge`, `Real.neg_deriv_riemannZeta_kalmarConstant_le`.

## References

* Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton*, arXiv:2504.03446 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set Finset
open scoped Topology Real

namespace Real

/-! ### 1. Existence, uniqueness, and basic properties of Kalmár's constant -/

/-- For real `s > 1`, `(riemannZeta (s : ℂ)).re` is strictly antitone on `(1, ∞)`. -/
theorem strictAntiOn_riemannZeta_re :
    StrictAntiOn (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) (Ioi 1) := by
  intro s hs t ht hst
  have hsum_s := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hsum_t := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re ht
  change (riemannZeta (t : ℂ)).re < (riemannZeta (s : ℂ)).re
  rw [← hsum_s.tsum_eq, ← hsum_t.tsum_eq]
  refine hsum_t.summable.tsum_lt_tsum (fun n ↦
    rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith))
    (i := 1) (rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < (1 : ℕ) + 1) (by linarith))
    hsum_s.summable

private lemma continuousOn_riemannZeta_re_Ioi :
    ContinuousOn (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) (Ioi 1) := fun s hs ↦ by
  have hs1 : (s : ℂ) ≠ 1 := fun h ↦ by linarith [mem_Ioi.mp hs, Complex.ofReal_inj.mp h]
  exact (Complex.continuous_re.continuousAt.comp
    ((differentiableAt_riemannZeta hs1).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt

private lemma tendsto_riemannZeta_re_nhdsGT_one :
    Tendsto (fun s : ℝ ↦ (riemannZeta (s : ℂ)).re) (𝓝[>] 1) atTop := by
  have hsub : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hs ↦ sub_pos.mpr hs)
  have hz0 : Tendsto (fun s : ℝ ↦ (riemannZeta₀ (s : ℂ)).re) (𝓝[>] 1) (𝓝 (riemannZeta₀ 1).re) :=
    (Complex.continuous_re.comp (differentiable_riemannZeta₀.continuous.comp
      Complex.continuous_ofReal)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ((tendsto_inv_nhdsGT_zero.comp hsub).atTop_add hz0).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hs1 : (s : ℂ) ≠ 1 := fun h ↦ by linarith [Complex.ofReal_inj.mp h]
  rw [riemannZeta_eq_inv_sub_add hs1, Complex.add_re, Function.comp_apply]
  rw [show ((s : ℂ) - 1)⁻¹ = (((s - 1)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

private lemma riemannZeta_two_re_lt_two : (riemannZeta (2 : ℝ)).re < 2 := by
  rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, riemannZeta_two,
    show ((π : ℂ) ^ 2 / 6) = ((π ^ 2 / 6 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  nlinarith [pi_pos, pi_lt_d2]

/-- There exists a unique real number `ρ > 1` such that `(riemannZeta (ρ : ℂ)).re = 2`. -/
theorem existsUnique_riemannZeta_eq_two_gt_one :
    ∃! ρ : ℝ, 1 < ρ ∧ (riemannZeta (ρ : ℂ)).re = 2 := by
  obtain ⟨a, ha2, ha1, ha_lt2⟩ := ((tendsto_riemannZeta_re_nhdsGT_one.eventually
    (eventually_gt_atTop 2)).and (Ioo_mem_nhdsGT one_lt_two)).exists
  obtain ⟨ρ, hρ_mem, hρ_eq⟩ := (intermediate_value_Icc' ha_lt2.le
    (continuousOn_riemannZeta_re_Ioi.mono fun _ hx ↦ ha1.trans_le hx.1))
    ⟨riemannZeta_two_re_lt_two.le, ha2.le⟩
  exact ⟨ρ, ⟨ha1.trans_le hρ_mem.1, hρ_eq⟩, fun y ⟨hy1, hy_eq⟩ ↦
    strictAntiOn_riemannZeta_re.injOn hy1 (ha1.trans_le hρ_mem.1) (hy_eq.trans hρ_eq.symm)⟩

/-- **Kalmár's constant**: the unique real number `ρ > 1` solving `ζ(ρ) = 2`. -/
noncomputable def kalmarConstant : ℝ :=
  Classical.choose existsUnique_riemannZeta_eq_two_gt_one.exists

/-- Unfolded `Classical.choose` definition of `Real.kalmarConstant`. -/
theorem kalmarConstant_def :
    kalmarConstant = Classical.choose existsUnique_riemannZeta_eq_two_gt_one.exists := by rfl

/-- Kalmár's constant is strictly greater than `1`. -/
theorem one_lt_kalmarConstant : 1 < kalmarConstant :=
  (Classical.choose_spec existsUnique_riemannZeta_eq_two_gt_one.exists).1

/-- The real part of `riemannZeta` at `Real.kalmarConstant` equals `2`. -/
theorem riemannZeta_kalmarConstant_re : (riemannZeta (kalmarConstant : ℂ)).re = 2 :=
  (Classical.choose_spec existsUnique_riemannZeta_eq_two_gt_one.exists).2

/-- Value of `riemannZeta` at `Real.kalmarConstant`: `riemannZeta (kalmarConstant : ℂ) = 2`. -/
theorem riemannZeta_kalmarConstant : riemannZeta (kalmarConstant : ℂ) = 2 :=
  Complex.ext (by simpa using riemannZeta_kalmarConstant_re)
    (by simpa using riemannZeta_im_eq_zero_of_one_lt one_lt_kalmarConstant)

/-- Uniqueness characterization of `Real.kalmarConstant` among real `s > 1`. -/
theorem kalmarConstant_eq_of_riemannZeta_eq_two {s : ℝ} (hs : 1 < s)
    (hz : (riemannZeta (s : ℂ)).re = 2) : kalmarConstant = s :=
  strictAntiOn_riemannZeta_re.injOn one_lt_kalmarConstant hs
    (riemannZeta_kalmarConstant_re.trans hz.symm)

/-- Monotonicity comparison: if `1 < s` and `2 < (riemannZeta (s : ℂ)).re`, then
`s < Real.kalmarConstant`. -/
theorem lt_kalmarConstant_of_two_lt_riemannZeta_re {s : ℝ} (hs : 1 < s)
    (hz : 2 < (riemannZeta (s : ℂ)).re) : s < kalmarConstant := by
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with rfl | hlt
  · linarith [riemannZeta_kalmarConstant_re]
  · linarith [strictAntiOn_riemannZeta_re one_lt_kalmarConstant hs hlt,
      riemannZeta_kalmarConstant_re]

/-- Monotonicity comparison: if `1 < s` and `(riemannZeta (s : ℂ)).re < 2`, then
`Real.kalmarConstant < s`. -/
theorem kalmarConstant_lt_of_riemannZeta_re_lt_two {s : ℝ} (hs : 1 < s)
    (hz : (riemannZeta (s : ℂ)).re < 2) : kalmarConstant < s := by
  by_contra hle; push Not at hle
  rcases hle.eq_or_lt with rfl | hlt
  · linarith [riemannZeta_kalmarConstant_re]
  · linarith [strictAntiOn_riemannZeta_re hs one_lt_kalmarConstant hlt,
      riemannZeta_kalmarConstant_re]

/-- Kalmár's constant is strictly less than `2`. -/
theorem kalmarConstant_lt_two : kalmarConstant < 2 :=
  kalmarConstant_lt_of_riemannZeta_re_lt_two one_lt_two riemannZeta_two_re_lt_two

/-- The Dirichlet series sum `∑_{d ≥ 2} d ^ (-ρ) = 1` at `ρ = Real.kalmarConstant`. -/
theorem hasSum_nat_rpow_neg_kalmarConstant_sub_one :
    HasSum (fun d : ℕ ↦ ((d + 2 : ℕ) : ℝ) ^ (-kalmarConstant)) 1 := by
  have h := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re one_lt_kalmarConstant
  rw [riemannZeta_kalmarConstant_re, ← hasSum_nat_add_iff' 1,
    show ∑ i ∈ Finset.range 1, ((i : ℝ) + 1) ^ (-kalmarConstant) = 1 by simp,
    show (2 : ℝ) - 1 = 1 by norm_num] at h
  exact h.congr_fun fun d ↦ by push_cast; ring_nf

/-! ### 2. Derivative of `riemannZeta` on `(1, ∞)` and certified numerical brackets -/

private lemma neg_deriv_riemannZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s = LSeries (LSeries.logMul 1) s := by
  have heq : riemannZeta =ᶠ[𝓝 s] LSeries 1 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact (LSeries_one_eq_riemannZeta hz).symm
  rw [heq.deriv_eq, LSeries_deriv (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs),
    neg_neg]

private lemma term_logMul_one_ofReal (s : ℝ) (n : ℕ) :
    LSeries.term (LSeries.logMul 1) (s : ℂ) n =
      ((if n = 0 then 0 else Real.log n * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.term_of_ne_zero hn, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
  simp only [LSeries.logMul, Pi.one_apply, mul_one, Complex.ofReal_mul]
  rw [← Complex.natCast_log, Complex.ofReal_cpow hn0.le, Complex.ofReal_neg,
    Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.cpow_neg]

/-- For every real `s > 1`, the imaginary part of `deriv riemannZeta (s : ℂ)` vanishes. -/
theorem deriv_riemannZeta_im_eq_zero_of_one_lt {s : ℝ} (hs : 1 < s) :
    (deriv riemannZeta (s : ℂ)).im = 0 := by
  have hreal : Summable fun n : ℕ ↦ if n = 0 then 0 else Real.log n * (n : ℝ) ^ (-s) := by
    rw [← Complex.summable_ofReal]
    exact (LSeriesSummable_logMul_of_lt_re
      (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)).congr fun n ↦
        term_logMul_one_ofReal s n
  have hneg : -deriv riemannZeta (s : ℂ) =
      ((∑' n : ℕ, if n = 0 then 0 else Real.log n * (n : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [neg_deriv_riemannZeta_eq_LSeries (by simpa using hs), LSeries, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ term_logMul_one_ofReal s n
  have him := congrArg Complex.im hneg
  simp only [Complex.neg_im, Complex.ofReal_im] at him; linarith

/-- At `Real.kalmarConstant`, `(deriv riemannZeta (Real.kalmarConstant : ℂ)).im = 0`. -/
theorem deriv_riemannZeta_kalmarConstant_im_eq_zero :
    (deriv riemannZeta (kalmarConstant : ℂ)).im = 0 :=
  deriv_riemannZeta_im_eq_zero_of_one_lt one_lt_kalmarConstant

/-- For every real `s > 1`, the Dirichlet series `∑ (log (n + 1)) * (n + 1) ^ (-s)` sums to
`-(deriv riemannZeta (s : ℂ)).re`. -/
theorem hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ Real.log (n + 1 : ℝ) * (n + 1 : ℝ) ^ (-s))
      (-(deriv riemannZeta (s : ℂ)).re) := by
  have hhas :
      HasSum (fun n : ℕ ↦ ((if n = 0 then 0 else Real.log n * (n : ℝ) ^ (-s) : ℝ) : ℂ))
        (-deriv riemannZeta (s : ℂ)) := by
    rw [neg_deriv_riemannZeta_eq_LSeries (by simpa using hs)]
    exact (LSeriesSummable_logMul_of_lt_re
      (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hs)).hasSum.congr_fun
        fun n ↦ (term_logMul_one_ofReal s n).symm
  have hre : HasSum (fun n : ℕ ↦ if n = 0 then 0 else Real.log n * (n : ℝ) ^ (-s))
      (-(deriv riemannZeta (s : ℂ)).re) := by
    simpa [Function.comp_def, Complex.neg_re, Complex.ofReal_re] using
      hhas.map Complex.reCLM Complex.continuous_re
  rw [← hasSum_nat_add_iff' 1,
    show ∑ i ∈ Finset.range 1, (if i = 0 then 0 else Real.log i * (i : ℝ) ^ (-s)) = 0 by simp,
    sub_zero] at hre
  exact hre.congr_fun fun n ↦ by simp [Nat.cast_add, Nat.cast_one]

/-- The negative derivative `-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re` is positive. -/
theorem neg_deriv_riemannZeta_kalmarConstant_pos :
    0 < -(deriv riemannZeta (kalmarConstant : ℂ)).re := by
  have h := hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta one_lt_kalmarConstant
  exact h.tsum_eq ▸ (mul_pos (Real.log_pos (by norm_num : (1 : ℝ) < (1 : ℕ) + 1))
    (rpow_pos_of_pos (by norm_num) _)).trans_le (h.summable.le_tsum 1 fun _ _ ↦
      mul_nonneg (Real.log_nonneg (by linarith)) (rpow_nonneg (by positivity) _))

/-- The real part of `deriv riemannZeta (Real.kalmarConstant : ℂ)` is strictly negative. -/
theorem deriv_riemannZeta_kalmarConstant_re_lt_zero :
    (deriv riemannZeta (kalmarConstant : ℂ)).re < 0 :=
  neg_pos.mp neg_deriv_riemannZeta_kalmarConstant_pos

private lemma antitoneOn_neg_deriv_riemannZeta_re :
    AntitoneOn (fun s : ℝ ↦ -(deriv riemannZeta (s : ℂ)).re) (Ioi 1) := fun _ hs _ ht hst ↦
  hasSum_le (fun n : ℕ ↦ mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) (by linarith))
    (Real.log_nonneg (by linarith)))
    (hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta ht)
    (hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta hs)

/-! #### Convex tail bounds for trapezoid and midpoint quadrature -/

private lemma sum_sub_telescope (g : ℕ → ℝ) (K : ℕ) :
    g 0 - g K = ∑ k ∈ Finset.range K, (g k - g (k + 1)) := by
  induction K with | zero => simp | succ K ih => rw [Finset.sum_range_succ, ← ih]; ring

private lemma uIcc_subset_Ici {a u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) :
    Set.uIcc u v ⊆ Ici a := by
  rw [Set.uIcc_of_le huv]; exact fun _ hx ↦ hau.trans hx.1

private lemma integral_eq_sub_of_neg_deriv {a u v : ℝ} {f F : ℝ → ℝ}
    (hsub : Set.uIcc u v ⊆ Ici a) (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ x ∈ Ici a, HasDerivAt F (-f x) x) :
    ∫ x in u..v, f x = F u - F v := by
  have hG : ∀ x ∈ Set.uIcc u v, HasDerivAt (fun t ↦ -F t) (f x) x := fun x hx ↦
    ((hasDerivAt_neg (F x)).comp x (hderiv x (hsub hx))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.mono hsub).intervalIntegrable]
  ring

private lemma convex_tail_lower {a : ℝ} {f F : ℝ → ℝ} {N : ℕ} {S : ℝ} (haN : a ≤ N)
    (hconv : ConvexOn ℝ (Ici a) f) (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ x ∈ Ici a, HasDerivAt F (-f x) x)
    (hF_lim : Tendsto F atTop (𝓝 0)) (hf_lim : Tendsto f atTop (𝓝 0))
    (hsum : HasSum (fun k : ℕ ↦ f ((N + k : ℕ) : ℝ)) S) : f N / 2 + F N ≤ S := by
  have htrap {u : ℝ} (hu : a ≤ u) : F u - F (u + 1) ≤ (f u + f (u + 1)) / 2 := by
    have hsub := uIcc_subset_Ici hu (by linarith : u ≤ u + 1)
    let G : ℝ → ℝ := fun x ↦ -((u + 1 - x) ^ 2 / 2) * f u + ((x - u) ^ 2 / 2) * f (u + 1)
    have hG : ∀ x ∈ Set.uIcc u (u + 1),
        HasDerivAt G ((u + 1 - x) * f u + (x - u) * f (u + 1)) x := fun x _ ↦ by
      have hs1 : HasDerivAt (fun t : ℝ ↦ u + 1 - t) (-1) x :=
        ((hasDerivAt_id x).const_sub (u + 1)).congr_deriv (by norm_num)
      have h1 : HasDerivAt (fun t : ℝ ↦ -((u + 1 - t) ^ 2 / 2) * f u) ((u + 1 - x) * f u) x :=
        (((hs1.pow 2).div_const 2).neg.mul_const (f u)).congr_deriv (by simp; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ ((t - u) ^ 2 / 2) * f (u + 1))
          ((x - u) * f (u + 1)) x :=
        ((((hasDerivAt_id x).sub_const u).pow 2).div_const 2 |>.mul_const
          (f (u + 1))).congr_deriv (by simp)
      exact h1.add h2
    have hint_lin : IntervalIntegrable (fun x ↦ (u + 1 - x) * f u + (x - u) * f (u + 1))
        MeasureTheory.volume u (u + 1) :=
      ((continuous_const.sub continuous_id).mul continuous_const |>.add
        ((continuous_id.sub continuous_const).mul continuous_const)).intervalIntegrable u (u + 1)
    have hlin_int : ∫ x in u..(u + 1), ((u + 1 - x) * f u + (x - u) * f (u + 1)) =
        (f u + f (u + 1)) / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_lin]
      simp only [G, add_sub_cancel_left]; ring
    rw [← integral_eq_sub_of_neg_deriv hsub hcont hderiv, ← hlin_int]
    refine intervalIntegral.integral_mono_on (by linarith) (hcont.mono hsub).intervalIntegrable
      hint_lin fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
    simpa [smul_eq_mul, show (u + 1 - x) * u + (x - u) * (u + 1) = x by ring] using
      hconv.2 (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr (by linarith : a ≤ u + 1))
        (by linarith : 0 ≤ u + 1 - x) (by linarith : 0 ≤ x - u) (by ring)
  have hsum_id (g : ℕ → ℝ) (K : ℕ) : ∑ k ∈ Finset.range K, (g k + g (k + 1)) / 2 =
      (∑ k ∈ Finset.range (K + 1), g k) - g 0 / 2 - g K / 2 := by
    induction K with
    | zero => simp; ring
    | succ K ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := K + 1)]; ring
  have hstep (K : ℕ) : F N - F ((N + K : ℕ) : ℝ) ≤
      (∑ k ∈ Finset.range (K + 1), f ((N + k : ℕ) : ℝ)) -
        f N / 2 - f ((N + K : ℕ) : ℝ) / 2 := by
    rw [show F N = F ((N + 0 : ℕ) : ℝ) by simp,
      sum_sub_telescope (fun k ↦ F ((N + k : ℕ) : ℝ)) K]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (hsum_id (fun k ↦ f ((N + k : ℕ) : ℝ)) K)
    rw [show ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 by push_cast; ring]
    exact htrap (haN.trans (by exact_mod_cast Nat.le_add_right N k))
  have ht_shift : Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℝ)) atTop atTop := by
    simp_rw [Nat.cast_add]; exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  linarith [le_of_tendsto_of_tendsto
    (by simpa using tendsto_const_nhds.sub (hF_lim.comp ht_shift))
    (by simpa using ((hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub
      tendsto_const_nhds).sub ((hf_lim.comp ht_shift).div_const 2))
    (Filter.Eventually.of_forall hstep)]

private lemma convex_tail_upper {a : ℝ} {f F : ℝ → ℝ} {N : ℕ} {S : ℝ} (haN : a ≤ N - 1 / 2)
    (hconv : ConvexOn ℝ (Ici a) f) (hcont : ContinuousOn f (Ici a))
    (hderiv : ∀ x ∈ Ici a, HasDerivAt F (-f x) x) (hF_nonneg : ∀ x ∈ Ici a, 0 ≤ F x)
    (hsum : HasSum (fun k : ℕ ↦ f ((N + k : ℕ) : ℝ)) S) : S ≤ F (N - 1 / 2) := by
  have hmid {u : ℝ} (hu : a ≤ u - 1 / 2) : f u ≤ F (u - 1 / 2) - F (u + 1 / 2) := by
    have hsub := uIcc_subset_Ici hu (by linarith : u - 1 / 2 ≤ u + 1 / 2)
    have hint_sub : IntervalIntegrable (fun t : ℝ ↦ f (u - t)) MeasureTheory.volume 0 (1 / 2) :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by norm_num)]
        exact hcont.comp (continuous_const.sub continuous_id).continuousOn fun _ ht ↦
          hu.trans (by linarith [ht.2]))
    have hint_add : IntervalIntegrable (fun t : ℝ ↦ f (u + t)) MeasureTheory.volume 0 (1 / 2) :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by norm_num)]
        exact hcont.comp (continuous_const.add continuous_id).continuousOn fun _ ht ↦
          hu.trans (by linarith [ht.1]))
    have hle1 : f u ≤ ∫ t in (0 : ℝ)..(1 / 2), (f (u - t) + f (u + t)) := by
      rw [show f u = ∫ _ in (0 : ℝ)..(1 / 2), (2 * f u) by simp [intervalIntegral.integral_const]]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (hint_sub.add hint_add) fun t ht ↦ ?_
      obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp ht
      have hle := hconv.2 (Set.mem_Ici.mpr (hu.trans (by linarith : u - 1 / 2 ≤ u - t)))
        (Set.mem_Ici.mpr (hu.trans (by linarith : u - 1 / 2 ≤ u + t)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) • (u - t) + (1 / 2 : ℝ) • (u + t) = u by simp [smul_eq_mul]; ring,
        smul_eq_mul, smul_eq_mul] at hle; linarith
    have hsplit : ∫ t in (0 : ℝ)..(1 / 2), (f (u - t) + f (u + t)) =
        ∫ x in (u - 1 / 2)..(u + 1 / 2), f x := by
      rw [intervalIntegral.integral_add hint_sub hint_add,
        intervalIntegral.integral_comp_sub_left (f := f) u,
        intervalIntegral.integral_comp_add_left (f := f) u, sub_zero, add_zero,
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.mono (uIcc_subset_Ici hu (by linarith : u - 1 / 2 ≤ u))).intervalIntegrable
          (hcont.mono (uIcc_subset_Ici (hu.trans (by linarith : u - 1 / 2 ≤ u))
            (by linarith : u ≤ u + 1 / 2))).intervalIntegrable]
    rw [integral_eq_sub_of_neg_deriv hsub hcont hderiv] at hsplit; linarith
  refine le_of_tendsto hsum.tendsto_sum_nat (Filter.Eventually.of_forall fun K ↦ ?_)
  have hsum_le : ∑ k ∈ Finset.range K, f ((N + k : ℕ) : ℝ) ≤
      F (N - 1 / 2) - F (((N + K : ℕ) : ℝ) - 1 / 2) := by
    rw [show (N : ℝ) - 1 / 2 = ((N + 0 : ℕ) : ℝ) - 1 / 2 by simp,
      sum_sub_telescope (fun k ↦ F (((N + k : ℕ) : ℝ) - 1 / 2)) K]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [show ((N + (k + 1) : ℕ) : ℝ) - 1 / 2 = ((N + k : ℕ) : ℝ) + 1 / 2 by push_cast; ring]
    exact hmid (haN.trans (by have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; push_cast; linarith))
  have hnonneg : 0 ≤ F (((N + K : ℕ) : ℝ) - 1 / 2) := hF_nonneg _ (haN.trans
    (by have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg K; push_cast; linarith :
      (N : ℝ) - 1 / 2 ≤ ((N + K : ℕ) : ℝ) - 1 / 2))
  linarith

/-! #### Convexity, antiderivatives, and tail bounds -/

private lemma rpow_neg_continuousOn {s : ℝ} :
    ContinuousOn (fun x : ℝ ↦ x ^ (-s)) (Ici (1 : ℝ)) :=
  continuousOn_of_forall_continuousAt fun x hx ↦ continuousAt_id.rpow_const
    (Or.inl (show x ≠ 0 by have := Set.mem_Ici.mp hx; linarith))

private lemma log_mul_rpow_neg_continuousOn {s : ℝ} :
    ContinuousOn (fun x : ℝ ↦ Real.log x * x ^ (-s)) (Ici (3 : ℝ)) :=
  continuousOn_of_forall_continuousAt fun x hx ↦
    (Real.continuousAt_log (by have := Set.mem_Ici.mp hx; linarith)).mul
      (continuousAt_id.rpow_const (Or.inl (show x ≠ 0 by have := Set.mem_Ici.mp hx; linarith)))

private lemma rpow_neg_convexOn {s : ℝ} (hs : 1 < s) :
    ConvexOn ℝ (Ici (1 : ℝ)) (fun x : ℝ ↦ x ^ (-s)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x ↦ -s * x ^ (-s - 1))
    (f'' := fun x ↦ (-s) * (-s - 1) * x ^ (-s - 2)) (convex_Ici 1)
    rpow_neg_continuousOn ?_ ?_ ?_
  · intro x hx; have hx1 : 1 < x := by simpa [interior_Ici] using hx
    simpa [mul_comm] using
      (hasDerivAt_rpow_const (p := -s) (Or.inl (by linarith : x ≠ 0))).hasDerivWithinAt
  · intro x hx; have hx1 : 1 < x := by simpa [interior_Ici] using hx
    refine (((hasDerivAt_rpow_const (p := -s - 1) (Or.inl (by linarith : x ≠ 0))).const_mul
      (-s)).congr_deriv ?_).hasDerivWithinAt
    rw [show (-s - 1 - 1 : ℝ) = -s - 2 by ring]; ring
  · intro x hx; have hx1 : 1 < x := by simpa [interior_Ici] using hx
    exact mul_nonneg (by nlinarith) (rpow_nonneg (by linarith) _)

private lemma log_mul_rpow_neg_convexOn {s : ℝ} (hs : 121 / 70 ≤ s) :
    ConvexOn ℝ (Ici (3 : ℝ)) (fun x : ℝ ↦ Real.log x * x ^ (-s)) := by
  have hs0 : 0 < s := by linarith
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x ↦ x ^ (-s - 1) * (1 - s * Real.log x))
    (f'' := fun x ↦ x ^ (-s - 2) * (s * (s + 1) * Real.log x - (2 * s + 1)))
    (convex_Ici 3) log_mul_rpow_neg_continuousOn ?_ ?_ ?_
  · intro x hx; have hx3 : 3 < x := by simpa [interior_Ici] using hx
    refine (((Real.hasDerivAt_log (by linarith)).mul (hasDerivAt_rpow_const (p := -s)
      (Or.inl (by linarith)))).congr_deriv ?_).hasDerivWithinAt
    rw [rpow_sub_one (by linarith)]; ring
  · intro x hx; have hx3 : 3 < x := by simpa [interior_Ici] using hx
    have hx0 : x ≠ 0 := by linarith
    refine (((hasDerivAt_rpow_const (p := -s - 1) (Or.inl hx0)).mul
      (((Real.hasDerivAt_log hx0).const_mul s).const_sub 1)).congr_deriv ?_).hasDerivWithinAt
    rw [show -s - 1 - 1 = -s - 2 by ring, rpow_sub (by linarith), rpow_sub_one hx0, rpow_two]
    field_simp [hx0]; ring
  · intro x hx; have hx3 : 3 < x := by simpa [interior_Ici] using hx
    have hlogx : 1 < Real.log x := hlog3.trans (Real.log_lt_log (by norm_num) hx3)
    have hsq : 0 ≤ s * (s + 1) - (2 * s + 1) := by nlinarith
    exact mul_nonneg (rpow_nonneg (by linarith) _)
      (by nlinarith [mul_pos hs0 (by linarith : 0 < s + 1)])

private lemma hasDerivAt_rpow_tail {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (1 - s) / (s - 1)) (-(x ^ (-s))) x := by
  have hs1 : s - 1 ≠ 0 := by linarith
  refine ((hasDerivAt_rpow_const (p := 1 - s) (Or.inl hx.ne')).div_const (s - 1)).congr_deriv ?_
  rw [show (1 - s - 1 : ℝ) = -s by ring]; field_simp [hs1]; ring

private lemma hasDerivAt_log_rpow_tail {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (t ^ (1 - s) / (s - 1)) * (Real.log t + 1 / (s - 1)))
      (-(Real.log x * x ^ (-s))) x := by
  have hs1 : s - 1 ≠ 0 := by linarith
  refine ((hasDerivAt_rpow_tail hs hx).mul
    ((Real.hasDerivAt_log hx.ne').add_const (1 / (s - 1)))).congr_deriv ?_
  rw [show (1 - s : ℝ) = -s + 1 by ring, rpow_add hx, rpow_one]; field_simp [hs1, hx.ne']; ring

private lemma tendsto_log_mul_rpow_neg_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ Real.log t * t ^ (-p)) atTop (𝓝 0) :=
  ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero).congr'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [div_eq_mul_inv, ← rpow_neg ht.le])

private lemma hasSum_shift_sub_range {f : ℕ → ℝ} {S : ℝ}
    (h : HasSum (fun n : ℕ ↦ f (n + 1)) S) (N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦ f (N + k)) (S - ∑ n ∈ Finset.range (N - 1), f (n + 1)) := by
  rw [← hasSum_nat_add_iff' (N - 1)] at h
  exact h.congr_fun fun k ↦ by rw [show k + (N - 1) + 1 = N + k by omega]

private lemma zeta_tail_lower {s : ℝ} (hs : 1 < s) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range (N - 1), ((n : ℝ) + 1) ^ (-s)) +
        (N : ℝ) ^ (-s) / 2 + (N : ℝ) ^ (1 - s) / (s - 1) ≤ (riemannZeta (s : ℂ)).re := by
  have htail := convex_tail_lower (a := 1) (f := fun x ↦ x ^ (-s))
    (F := fun x ↦ x ^ (1 - s) / (s - 1)) (N := N) (by exact_mod_cast hN) (rpow_neg_convexOn hs)
    rpow_neg_continuousOn
    (fun x hx ↦ hasDerivAt_rpow_tail hs (by have := Set.mem_Ici.mp hx; linarith))
    (by simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).div_const (s - 1))
    (by simpa using tendsto_rpow_neg_atTop (zero_lt_one.trans hs))
    ((hasSum_shift_sub_range (f := fun n : ℕ ↦ (n : ℝ) ^ (-s))
      ((TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).congr_fun
        fun _ ↦ by push_cast; rfl) N hN).congr_fun fun _ ↦ by push_cast; rfl)
  simp only [Nat.cast_add, Nat.cast_one] at htail; linarith

private lemma zeta_tail_upper {s : ℝ} (hs : 1 < s) (N : ℕ) (hN : 2 ≤ N) :
    (riemannZeta (s : ℂ)).re ≤
      (∑ n ∈ Finset.range (N - 1), ((n : ℝ) + 1) ^ (-s)) +
        ((N : ℝ) - 1 / 2) ^ (1 - s) / (s - 1) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have htail := convex_tail_upper (a := 1) (f := fun x ↦ x ^ (-s))
    (F := fun x ↦ x ^ (1 - s) / (s - 1)) (N := N) (by linarith) (rpow_neg_convexOn hs)
    rpow_neg_continuousOn
    (fun x hx ↦ hasDerivAt_rpow_tail hs (by have := Set.mem_Ici.mp hx; linarith))
    (fun x hx ↦ div_nonneg (rpow_nonneg (by have := Set.mem_Ici.mp hx; linarith) _) (by linarith))
    ((hasSum_shift_sub_range (f := fun n : ℕ ↦ (n : ℝ) ^ (-s))
      ((TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs).congr_fun
        fun _ ↦ by push_cast; rfl) N (by omega)).congr_fun fun _ ↦ by push_cast; rfl)
  simp only [Nat.cast_add, Nat.cast_one] at htail; linarith

private lemma neg_deriv_zeta_tail_lower {s : ℝ} (hs : 121 / 70 ≤ s) (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.range (N - 1), Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s)) +
        (Real.log N * (N : ℝ) ^ (-s)) / 2 +
        ((N : ℝ) ^ (1 - s) / (s - 1)) * (Real.log N + 1 / (s - 1)) ≤
      -(deriv riemannZeta (s : ℂ)).re := by
  have hs1 : 1 < s := by linarith
  have hF_lim : Tendsto (fun t : ℝ ↦
      (t ^ (1 - s) / (s - 1)) * (Real.log t + 1 / (s - 1))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun t : ℝ ↦ t ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
      simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hs1)).div_const (s - 1)
    have hlog1 : Tendsto (fun t : ℝ ↦ Real.log t * t ^ (1 - s)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_log_mul_rpow_neg_zero (sub_pos.mpr hs1)
    simpa [add_zero] using ((hlog1.div_const (s - 1)).add (ht1.div_const (s - 1))).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _; ring)
  have htail := convex_tail_lower (a := 3) (f := fun x ↦ Real.log x * x ^ (-s))
    (F := fun x ↦ (x ^ (1 - s) / (s - 1)) * (Real.log x + 1 / (s - 1))) (N := N)
    (by exact_mod_cast hN) (log_mul_rpow_neg_convexOn hs) log_mul_rpow_neg_continuousOn
    (fun x hx ↦ hasDerivAt_log_rpow_tail hs1 (by have := Set.mem_Ici.mp hx; linarith))
    hF_lim (tendsto_log_mul_rpow_neg_zero (zero_lt_one.trans hs1))
    ((hasSum_shift_sub_range (f := fun n : ℕ ↦ Real.log n * (n : ℝ) ^ (-s))
      ((hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta hs1).congr_fun fun _ ↦ by push_cast; rfl)
      N (by omega)).congr_fun fun _ ↦ by push_cast; rfl)
  simp only [Nat.cast_add, Nat.cast_one] at htail; linarith

private lemma neg_deriv_zeta_tail_upper {s : ℝ} (hs : 121 / 70 ≤ s) (N : ℕ) (hN : 4 ≤ N) :
    -(deriv riemannZeta (s : ℂ)).re ≤
      (∑ n ∈ Finset.range (N - 1), Real.log ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-s)) +
        (((N : ℝ) - 1 / 2) ^ (1 - s) / (s - 1)) *
          (Real.log ((N : ℝ) - 1 / 2) + 1 / (s - 1)) := by
  have hs1 : 1 < s := by linarith
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have htail := convex_tail_upper (a := 3) (f := fun x ↦ Real.log x * x ^ (-s))
    (F := fun x ↦ (x ^ (1 - s) / (s - 1)) * (Real.log x + 1 / (s - 1))) (N := N) (by linarith)
    (log_mul_rpow_neg_convexOn hs) log_mul_rpow_neg_continuousOn
    (fun x hx ↦ hasDerivAt_log_rpow_tail hs1 (by have := Set.mem_Ici.mp hx; linarith))
    (fun x hx ↦ mul_nonneg
      (div_nonneg (rpow_nonneg (by have := Set.mem_Ici.mp hx; linarith) _) (by linarith))
      (add_nonneg (Real.log_nonneg (by have := Set.mem_Ici.mp hx; linarith))
        (div_nonneg zero_le_one (by linarith))))
    ((hasSum_shift_sub_range (f := fun n : ℕ ↦ Real.log n * (n : ℝ) ^ (-s))
      ((hasSum_nat_log_mul_rpow_neg_deriv_riemannZeta hs1).congr_fun fun _ ↦ by push_cast; rfl)
      N (by omega)).congr_fun fun _ ↦ by push_cast; rfl)
  simp only [Nat.cast_add, Nat.cast_one] at htail; linarith

/-! #### Rational power bounds and certified brackets -/

private lemma le_rpow_neg_div {x r : ℝ} (p q : ℕ) (h : r ^ q * x ^ p ≤ 1)
    (hx : 0 < x := by norm_num) (hr : 0 ≤ r := by norm_num) (hq : q ≠ 0 := by decide) :
    r ≤ x ^ (-((p : ℝ) / q)) := by
  rw [← pow_le_pow_iff_left₀ hr (rpow_nonneg hx.le _) hq, ← rpow_mul_natCast hx.le,
    neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), rpow_neg hx.le, rpow_natCast, ← one_div,
    le_div_iff₀ (pow_pos hx p)]; exact h

private lemma rpow_neg_div_le {x r : ℝ} (p q : ℕ) (h : 1 ≤ r ^ q * x ^ p)
    (hx : 0 < x := by norm_num) (hr : 0 ≤ r := by norm_num) (hq : q ≠ 0 := by decide) :
    x ^ (-((p : ℝ) / q)) ≤ r := by
  rw [← pow_le_pow_iff_left₀ (rpow_nonneg hx.le _) hr hq, ← rpow_mul_natCast hx.le,
    neg_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq), rpow_neg hx.le, rpow_natCast, ← one_div,
    div_le_iff₀ (pow_pos hx p)]; exact h

private lemma le_rpow_neg_mul {s : ℝ} {a b : ℕ} {ra rb : ℝ}
    (hra : ra ≤ (a : ℝ) ^ (-s)) (hrb : rb ≤ (b : ℝ) ^ (-s)) (hrb0 : 0 ≤ rb := by norm_num) :
    ra * rb ≤ ((a * b : ℕ) : ℝ) ^ (-s) := by
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact mul_le_mul hra hrb hrb0 (rpow_nonneg (Nat.cast_nonneg _) _)

private lemma rpow_neg_mul_le {s : ℝ} {a b : ℕ} {ra rb : ℝ}
    (hra : (a : ℝ) ^ (-s) ≤ ra) (hrb : (b : ℝ) ^ (-s) ≤ rb) (hra0 : 0 ≤ ra := by norm_num) :
    ((a * b : ℕ) : ℝ) ^ (-s) ≤ ra * rb := by
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact mul_le_mul hra hrb (rpow_nonneg (Nat.cast_nonneg _) _) hra0

private lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

private lemma log_six : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_seven_bounds :
    (1.945910148 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1.945910150 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 8 : ℝ)) (by norm_num) 10
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
    abs_le, show ∑ i ∈ Finset.range 10, ((1 / 8 : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) =
      (90328291871 : ℝ) / 676457349120 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num,
    show (1 / 8 : ℝ) ^ (10 + 1) / (1 - 1 / 8) = (1 : ℝ) / 7516192768 by norm_num] at h
  rw [show Real.log 7 = 3 * Real.log 2 + Real.log (7 / 8) by
    rw [show (7 : ℝ) = 2 ^ 3 * (7 / 8) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Certified lower bound `121 / 70 < Real.kalmarConstant` (`121 / 70 ≈ 1.72857`). -/
theorem kalmarConstant_gt_121_div_70 : (121 / 70 : ℝ) < kalmarConstant := by
  refine lt_kalmarConstant_of_two_lt_riemannZeta_re (by norm_num) ?_
  have hz := zeta_tail_lower (s := 121 / 70) (by norm_num) 16 (by decide)
  have p2 : (793 / 2628 : ℝ) ≤ (2 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have p3 : (340 / 2271 : ℝ) ≤ (3 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have p5 : (112 / 1809 : ℝ) ≤ (5 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have p7 : (19 / 549 : ℝ) ≤ (7 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have p11 : (44 / 2777 : ℝ) ≤ (11 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have p13 : (33 / 2780 : ℝ) ≤ (13 : ℝ) ^ (-(121 / 70 : ℝ)) :=
    le_rpow_neg_div 121 70 (by norm_num)
  have p4 := le_rpow_neg_mul p2 p2; have p6 := le_rpow_neg_mul p2 p3
  have p8 := le_rpow_neg_mul p2 p4; have p9 := le_rpow_neg_mul p3 p3
  have p10 := le_rpow_neg_mul p2 p5; have p12 := le_rpow_neg_mul p3 p4
  have p14 := le_rpow_neg_mul p2 p7; have p15 := le_rpow_neg_mul p3 p5
  have p16 := le_rpow_neg_mul p4 p4
  have p16t :
      16 * ((793 / 2628 : ℝ) ^ 2 * (793 / 2628) ^ 2) ≤ (16 : ℝ) ^ (1 - 121 / 70 : ℝ) := by
    rw [sub_eq_add_neg, rpow_add (by norm_num), rpow_one]; norm_num at p16 ⊢; linarith
  simp only [Nat.cast_ofNat, show (16 - 1 : ℕ) = 15 by rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at hz
  norm_num only [one_rpow] at hz p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16
  linarith

/-- Certified upper bound `Real.kalmarConstant < 102 / 59` (`102 / 59 ≈ 1.72881`). -/
theorem kalmarConstant_lt_102_div_59 : kalmarConstant < (102 / 59 : ℝ) := by
  refine kalmarConstant_lt_of_riemannZeta_re_lt_two (by norm_num) ?_
  have hz := zeta_tail_upper (s := 102 / 59) (by norm_num) 16 (by decide)
  have p2 : (2 : ℝ) ^ (-(102 / 59 : ℝ)) ≤ 763 / 2529 := rpow_neg_div_le 102 59 (by norm_num)
  have p3 : (3 : ℝ) ^ (-(102 / 59 : ℝ)) ≤ 69 / 461 := rpow_neg_div_le 102 59 (by norm_num)
  have p5 : (5 : ℝ) ^ (-(102 / 59 : ℝ)) ≤ 19 / 307 := rpow_neg_div_le 102 59 (by norm_num)
  have p7 : (7 : ℝ) ^ (-(102 / 59 : ℝ)) ≤ 76 / 2197 := rpow_neg_div_le 102 59 (by norm_num)
  have p11 : (11 : ℝ) ^ (-(102 / 59 : ℝ)) ≤ 20 / 1263 := rpow_neg_div_le 102 59 (by norm_num)
  have p13 : (13 : ℝ) ^ (-(102 / 59 : ℝ)) ≤ 17 / 1433 := rpow_neg_div_le 102 59 (by norm_num)
  have ptail : (31 / 2 : ℝ) ^ (-(43 / 59 : ℝ)) ≤ 380 / 2801 :=
    rpow_neg_div_le 43 59 (by norm_num)
  have p4 := rpow_neg_mul_le p2 p2; have p6 := rpow_neg_mul_le p2 p3
  have p8 := rpow_neg_mul_le p2 p4; have p9 := rpow_neg_mul_le p3 p3
  have p10 := rpow_neg_mul_le p2 p5; have p12 := rpow_neg_mul_le p3 p4
  have p14 := rpow_neg_mul_le p2 p7; have p15 := rpow_neg_mul_le p3 p5
  simp only [Nat.cast_ofNat, show (16 - 1 : ℕ) = 15 by rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at hz
  norm_num only [one_rpow] at hz p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 ptail
  linarith

/-- Decimal lower bound `1.72 < Real.kalmarConstant`. -/
theorem kalmarConstant_gt_one_point_seven_two : (1.72 : ℝ) < kalmarConstant :=
  lt_trans (by norm_num) kalmarConstant_gt_121_div_70

/-- Decimal upper bound `Real.kalmarConstant < 1.73`. -/
theorem kalmarConstant_lt_one_point_seven_three : kalmarConstant < (1.73 : ℝ) :=
  lt_trans kalmarConstant_lt_102_div_59 (by norm_num)

private lemma lmul {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c := by norm_num)
    (ha : 0 ≤ a := by norm_num) : a * c ≤ b * d := mul_le_mul hab hcd hc (ha.trans hab)

/-- Certified lower bound `(1.81655 : ℝ) ≤ -(deriv riemannZeta (Real.kalmarConstant : ℂ)).re`. -/
theorem neg_deriv_riemannZeta_kalmarConstant_ge :
    (1.81655 : ℝ) ≤ -(deriv riemannZeta (kalmarConstant : ℂ)).re := by
  refine le_trans ?_ (antitoneOn_neg_deriv_riemannZeta_re one_lt_kalmarConstant (by norm_num)
    kalmarConstant_lt_102_div_59.le)
  have hd := neg_deriv_zeta_tail_lower (s := 102 / 59) (by norm_num) 9 (by decide)
  have p2 : (213 / 706 : ℝ) ≤ (2 : ℝ) ^ (-(102 / 59 : ℝ)) :=
    le_rpow_neg_div 102 59 (by norm_num)
  have p3 : (436 / 2913 : ℝ) ≤ (3 : ℝ) ^ (-(102 / 59 : ℝ)) :=
    le_rpow_neg_div 102 59 (by norm_num)
  have p5 : (177 / 2860 : ℝ) ≤ (5 : ℝ) ^ (-(102 / 59 : ℝ)) :=
    le_rpow_neg_div 102 59 (by norm_num)
  have p7 : (87 / 2515 : ℝ) ≤ (7 : ℝ) ^ (-(102 / 59 : ℝ)) :=
    le_rpow_neg_div 102 59 (by norm_num)
  have p4 := le_rpow_neg_mul p2 p2; have p6 := le_rpow_neg_mul p2 p3
  have p8 := le_rpow_neg_mul p2 p4; have p9 := le_rpow_neg_mul p3 p3
  have p9t : 9 * (436 / 2913 * (436 / 2913 : ℝ)) ≤ (9 : ℝ) ^ (1 - 102 / 59 : ℝ) := by
    rw [sub_eq_add_neg, rpow_add (by norm_num), rpow_one]
    exact mul_le_mul_of_nonneg_left (by simpa using p9) (by norm_num)
  simp only [Nat.cast_ofNat, show (9 - 1 : ℕ) = 8 by rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at hd
  norm_num only [Real.log_one, zero_mul, zero_add] at hd
  rw [log_four, log_six, show Real.log 8 = 3 * Real.log 2 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num,
    show Real.log 9 = 2 * Real.log 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num] at hd
  have t9b := lmul
    (div_le_div_of_nonneg_right (by simpa using p9t) (by norm_num : (0 : ℝ) ≤ 43 / 59))
    (by linarith [Real.log_three_gt_d9] :
      2 * (1.0986122885 : ℝ) + 59 / 43 ≤ 2 * Real.log 3 + 59 / 43) (by norm_num) (by norm_num)
  norm_num only at hd t9b
  linarith [lmul Real.log_two_gt_d9.le p2, lmul Real.log_three_gt_d9.le p3,
    lmul (by linarith [Real.log_two_gt_d9] : 2 * (0.6931471803 : ℝ) ≤ 2 * Real.log 2)
      (by simpa using p4), lmul Real.log_five_gt_d9.le p5,
    lmul (by linarith [Real.log_two_gt_d9, Real.log_three_gt_d9] :
      (0.6931471803 : ℝ) + 1.0986122885 ≤ Real.log 2 + Real.log 3) (by simpa using p6),
    lmul log_seven_bounds.1 p7,
    lmul (by linarith [Real.log_two_gt_d9] : 3 * (0.6931471803 : ℝ) ≤ 3 * Real.log 2)
      (by simpa using p8),
    lmul (by linarith [Real.log_three_gt_d9] : 2 * (1.0986122885 : ℝ) ≤ 2 * Real.log 3)
      (by simpa using p9)]

/-- Certified upper bound `-(deriv riemannZeta (Real.kalmarConstant : ℂ)).re ≤ (1.81897 : ℝ)`. -/
theorem neg_deriv_riemannZeta_kalmarConstant_le :
    -(deriv riemannZeta (kalmarConstant : ℂ)).re ≤ (1.81897 : ℝ) := by
  refine (antitoneOn_neg_deriv_riemannZeta_re (by norm_num) one_lt_kalmarConstant
    kalmarConstant_gt_121_div_70.le).trans ?_
  have hd := neg_deriv_zeta_tail_upper (s := 121 / 70) (by norm_num) 8 (by decide)
  have p2 : (2 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 293 / 971 := rpow_neg_div_le 121 70 (by norm_num)
  have p3 : (3 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 131 / 875 := rpow_neg_div_le 121 70 (by norm_num)
  have p5 : (5 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 145 / 2342 := rpow_neg_div_le 121 70 (by norm_num)
  have p7 : (7 : ℝ) ^ (-(121 / 70 : ℝ)) ≤ 85 / 2456 := rpow_neg_div_le 121 70 (by norm_num)
  have ptail : (15 / 2 : ℝ) ^ (-(51 / 70 : ℝ)) ≤ 185 / 803 :=
    rpow_neg_div_le 51 70 (by norm_num)
  have p4 := rpow_neg_mul_le p2 p2; have p6 := rpow_neg_mul_le p2 p3
  simp only [Nat.cast_ofNat, show (8 - 1 : ℕ) = 7 by rfl, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at hd
  norm_num only [Real.log_one, zero_mul, zero_add] at hd
  rw [log_four, log_six, show Real.log (15 / 2 : ℝ) = Real.log 3 + Real.log 5 - Real.log 2 by
    rw [Real.log_div (by norm_num) (by norm_num), show (15 : ℝ) = 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]] at hd
  have hlog_pos : 0 ≤ Real.log 3 + Real.log 5 - Real.log 2 + 70 / 51 := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)]
  have ttail := lmul (div_le_div_of_nonneg_right ptail (by norm_num : (0 : ℝ) ≤ 51 / 70))
    (by linarith [Real.log_two_gt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9] :
      Real.log 3 + Real.log 5 - Real.log 2 + 70 / 51 ≤
        1.0986122888 + 1.6094379126 - 0.6931471803 + 70 / 51)
    hlog_pos (div_nonneg (rpow_nonneg (by norm_num) _) (by norm_num))
  norm_num only at hd ttail
  have hl2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hl3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  linarith [lmul Real.log_two_lt_d9.le p2 (by positivity) hl2,
    lmul Real.log_three_lt_d9.le p3 (by positivity) hl3,
    lmul (by linarith [Real.log_two_lt_d9] : 2 * Real.log 2 ≤ 2 * (0.6931471808 : ℝ))
      (by simpa using p4) (by positivity) (by linarith),
    lmul Real.log_five_lt_d9.le p5 (by positivity) (Real.log_nonneg (by norm_num)),
    lmul (by linarith [Real.log_two_lt_d9, Real.log_three_lt_d9] :
      Real.log 2 + Real.log 3 ≤ (0.6931471808 : ℝ) + 1.0986122888)
      (by simpa using p6) (by positivity) (by linarith),
    lmul log_seven_bounds.2 p7 (by positivity) (Real.log_nonneg (by norm_num))]

end Real
