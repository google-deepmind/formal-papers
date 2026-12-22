module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import PaperLib.Analysis.Complex.Nunokawa
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.UnivalentFunctions.BriotBouquet
import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
import PaperLib.Analysis.UnivalentFunctions.Starlike

/-!
# Marx–Strohhäcker Theorem, Starlike Rotational Invariance, and Real-First-Coefficient Bounds

This module establishes the classical Marx–Strohhäcker inclusion $\mathcal{C} \subseteq
\mathcal{S}^*(1/2)$ (`Complex.IsConvexAnalytic.isStarlikeOfOrder_half`) via Miller–Mocanu
first-order differential subordination, proves rotational invariance of `Complex.IsStarlikeOfOrder`
and `‖Complex.taylorHankelDet f 3 1‖` under unit-scalar conjugation and normalized rotation,
specializes `Complex.IsNormalizedCaratheodory.exists_coeff_one_to_four_repr` to nonnegative real
`c₁` (`Complex.IsNormalizedCaratheodory.exists_coeff_one_to_four_real_nonneg_repr`), and gives
positive and negative benchmark witnesses for $\mathcal{S}^*(1/2)$.

## Main declarations

- `Complex.IsConvexAnalytic.isStarlikeOfOrder_half`: Marx–Strohhäcker theorem showing every
  normalized convex analytic function is starlike of order `1 / 2`.
- `Complex.IsStarlikeOfOrder.conj_unit`, `Complex.IsStarlikeOfOrder.rotateNormalized`: invariance
  of `Complex.IsStarlikeOfOrder α` under unit-scalar conjugation `z ↦ u⁻¹ * f (u * z)` and
  `Complex.rotateNormalized θ`.
- `Complex.IsNormalizedAnalytic.norm_taylorHankelDet_conj_unit`: rotational invariance of
  `‖taylorHankelDet f 3 1‖` under unit-scalar conjugation.
- `Complex.IsNormalizedCaratheodory.exists_coeff_one_to_four_real_nonneg_repr`: closed-disc
  fourth-order Carathéodory coefficient parameterization for nonnegative real `c₁`.
- `Complex.isStarlikeOfOrder_half_half_log_add_div_sub`,
  `Complex.not_isStarlikeOfOrder_half_koebeFun`:
  positive and negative witnesses for `Complex.IsStarlikeOfOrder (1 / 2)`.

## References

* Molla Basir Ahamed, Partha Pratim Roy, *The third Hankel determinant for inverse coefficients
  of starlike functions of order 1/2*, arXiv:2307.02746 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Marx–Strohhäcker inclusion `𝒞 ⊆ 𝒮*(1/2)` -/

section MarxStrohhacker

/-- **Marx–Strohhäcker theorem (1932–1933):** every normalized convex analytic function
`f ∈ Complex.IsConvexAnalytic` is starlike of order `1 / 2` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsConvexAnalytic.isStarlikeOfOrder_half {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsStarlikeOfOrder (1 / 2) f := by
  have hfA := hf.isNormalizedAnalytic
  have hst0 : IsStarlikeOfOrder 0 f :=
    PaperLib.Complex.IsConvexAnalytic.isStarlikeOfOrder_zero hf
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := hst0.2.1
  let q : ℂ → ℂ := logDerivNormalized f
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hfA.differentiableOn hd_ne
  let p : ℂ → ℂ := fun z ↦ 2 * q z - 1
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    (hq_diff.const_mul 2).sub (differentiableOn_const 1)
  have hp0 : p 0 = 1 := by
    simp only [p, q, logDerivNormalized_zero]
    norm_num
  have hode_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      (p z + 1) / 2 + z * deriv p z / (p z + 1) = 1 + z * deriv (deriv f) z / deriv f z := by
    intro z hz hz0
    have hfz : f z ≠ 0 := by
      rw [hfA.eq_mul_dslope z]
      exact mul_ne_zero hz0 (hd_ne z hz)
    have hnhds : Metric.ball (0 : ℂ) 1 \ {0} ∈ 𝓝 z :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hz0⟩
    have hq_ev : q =ᶠ[𝓝 z] fun w ↦ w * deriv f w / f w := by
      filter_upwards [hnhds] with w hw
      have hfw : f w ≠ 0 := by
        rw [hfA.eq_mul_dslope w]
        exact mul_ne_zero hw.2 (hd_ne w hw.1)
      exact logDerivNormalized_eq_mul_deriv_div
        (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw.1))
        hfA.map_zero hw.2 hfw
    have hq_val : q z = z * deriv f z / f z := hq_ev.self_of_nhds
    have hqz_ne : q z ≠ 0 := by
      rw [hq_val]
      exact div_ne_zero (mul_ne_zero hz0 (hf.deriv_ne_zero hz)) hfz
    have hqf_ev : (fun w ↦ q w * f w) =ᶠ[𝓝 z] fun w ↦ w * deriv f w := by
      filter_upwards [hnhds, hq_ev] with w hw hqw
      have hfw : f w ≠ 0 := by
        rw [hfA.eq_mul_dslope w]
        exact mul_ne_zero hw.2 (hd_ne w hw.1)
      rw [hqw, div_mul_cancel₀ _ hfw]
    have hqd : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hfd : HasDerivAt f (deriv f z) z :=
      (hfA.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hfd2 : HasDerivAt (deriv f) (deriv (deriv f) z) z :=
      ((hfA.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hL : HasDerivAt (fun w ↦ q w * f w) (deriv q z * f z + q z * deriv f z) z :=
      hqd.fun_mul hfd
    have hR : HasDerivAt (fun w ↦ w * deriv f w) (deriv f z + z * deriv (deriv f) z) z := by
      simpa using (hasDerivAt_id' z).fun_mul hfd2
    have hderiv_eq : deriv q z * f z + q z * deriv f z = deriv f z + z * deriv (deriv f) z :=
      hL.deriv.symm.trans (hqf_ev.deriv_eq.trans hR.deriv)
    have hdp_eq : deriv p z = 2 * deriv q z := by
      have hp_at : HasDerivAt p (2 * deriv q z) z :=
        (hqd.const_mul (2 : ℂ)).sub_const (1 : ℂ)
      exact hp_at.deriv
    have hp1 : p z + 1 = 2 * q z := by dsimp [p]; ring
    rw [hp1, hdp_eq]
    have hf' : deriv f z ≠ 0 := hf.deriv_ne_zero hz
    have hq_mul : q z * f z = z * deriv f z := by rw [hq_val, div_mul_cancel₀ _ hfz]
    have hmul_id : z * deriv q z * deriv f z =
        q z * (deriv f z + z * deriv (deriv f) z) - q z ^ 2 * deriv f z := by
      have hdq_mul : deriv q z * f z = deriv f z + z * deriv (deriv f) z - q z * deriv f z := by
        linear_combination hderiv_eq
      calc z * deriv q z * deriv f z
          = deriv q z * (z * deriv f z) := by ring
        _ = deriv q z * (q z * f z) := by rw [hq_mul]
        _ = q z * (deriv q z * f z) := by ring
        _ = q z * (deriv f z + z * deriv (deriv f) z - q z * deriv f z) := by rw [hdq_mul]
        _ = q z * (deriv f z + z * deriv (deriv f) z) - q z ^ 2 * deriv f z := by ring
    have hq_step : q z + z * deriv q z / q z = 1 + z * deriv (deriv f) z / deriv f z := by
      field_simp [hqz_ne, hf']
      linear_combination hmul_id
    calc (2 * q z) / 2 + z * (2 * deriv q z) / (2 * q z)
        = q z + z * deriv q z / q z := by field_simp [hqz_ne]
      _ = 1 + z * deriv (deriv f) z / deriv f z := hq_step
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (p z + 1) / 2 + z * deriv p z / (p z + 1) = 1 + z * deriv (deriv f) z / deriv f z := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hp0, hfA.deriv_zero]
    · exact hode_ne z hz hz0
  have hp_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
    refine re_pos_of_millerMocanu_firstOrder hp_diff hp0
      (Ω := {w : ℂ | 0 < w.re}) (ψ := fun u v _ ↦ (u + 1) / 2 + v / (u + 1)) ?_ ?_
    · intro ρ σ hσ _ _ hmem
      simp only [Set.mem_ofPred_eq] at hmem
      have hnsq : normSq ((ρ : ℂ) * I + 1) = 1 + ρ ^ 2 := by
        rw [normSq_apply]
        simp [sq]
      have hre_div : ((σ : ℂ) / ((ρ : ℂ) * I + 1)).re = σ / (1 + ρ ^ 2) := by
        rw [div_re, hnsq]
        simp
      have hre_half : (((ρ : ℂ) * I + 1) / 2).re = 1 / 2 := by simp
      rw [add_re, hre_half, hre_div] at hmem
      have hpos : 0 < 1 + ρ ^ 2 := by positivity
      have hle : σ / (1 + ρ ^ 2) ≤ -(1 / 2 : ℝ) := by
        rw [div_le_iff₀ hpos]
        linarith
      linarith
    · intro z hz
      simp only [Set.mem_ofPred_eq]
      rw [hode z hz]
      exact hf.re_one_add_mul_deriv_div_pos hz
  refine isStarlikeOfOrder_iff.mpr
    ⟨isNormalizedHolomorphicOn_ball_iff.mpr hfA, hd_ne, fun z hz ↦ ?_⟩
  have h := hp_pos z hz
  dsimp only [p] at h
  rw [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at h
  linarith

end MarxStrohhacker

/-! ### Rotational invariance of `IsStarlikeOfOrder` and `‖taylorHankelDet f 3 1‖` -/

section RotationalInvariance

/-- Rotational invariance of `Complex.IsStarlikeOfOrder`: for `‖u‖ = 1` and
`IsStarlikeOfOrder α f`, the conjugated map `z ↦ u⁻¹ * f (u * z)` belongs to
`Complex.IsStarlikeOfOrder α`. -/
theorem IsStarlikeOfOrder.conj_unit {α : ℝ} {f : ℂ → ℂ} (hf : IsStarlikeOfOrder α f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsStarlikeOfOrder α (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hf_norm : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hfuA : IsNormalizedAnalytic fu := hf_norm.conj_unit hu
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hdslope : Set.EqOn (dslope fu 0) (fun z ↦ dslope f 0 (u * z)) (Metric.ball 0 1) := by
    intro z _
    by_cases hz0 : z = 0
    · subst hz0
      dsimp only
      rw [mul_zero, dslope_same, dslope_same, hfuA.deriv_zero, hf_norm.deriv_zero]
    · have huz0 : u * z ≠ 0 := mul_ne_zero hu0 hz0
      dsimp only
      rw [hfuA.dslope_eq_div hz0, hf_norm.dslope_eq_div huz0]
      dsimp only [fu]
      field_simp [hu0, hz0]
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope fu 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope hz]
    exact hf.2.1 (u * z) (hmaps hz)
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (dslope fu 0) z = u * deriv (dslope f 0) (u * z) := fun z hz ↦ by
    have hev : dslope fu 0 =ᶠ[𝓝 z] fun w ↦ dslope f 0 (u * w) :=
      hdslope.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hfd : DifferentiableAt ℂ (dslope f 0) (u * z) :=
      hf_norm.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    have hcomp : HasDerivAt (fun w : ℂ ↦ dslope f 0 (u * w)) (deriv (dslope f 0) (u * z) * u) z :=
      hfd.hasDerivAt.comp z hlin
    rw [hev.deriv_eq, hcomp.deriv, mul_comm]
  refine isStarlikeOfOrder_iff.mpr
    ⟨isNormalizedHolomorphicOn_ball_iff.mpr hfuA, hne, fun z hz ↦ ?_⟩
  rw [logDerivNormalized_def, hdslope hz, hderiv z hz, ← mul_assoc, mul_comm z u]
  simpa only [logDerivNormalized_def] using hf.2.2 (u * z) (hmaps hz)

/-- Rotational invariance of `Complex.IsStarlikeOfOrder` under `Complex.rotateNormalized`. -/
theorem IsStarlikeOfOrder.rotateNormalized {α : ℝ} {f : ℂ → ℂ} (hf : IsStarlikeOfOrder α f)
    (θ : ℝ) : IsStarlikeOfOrder α (Complex.rotateNormalized θ f) := by
  have hu : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hfun : Complex.rotateNormalized θ f =
      fun z ↦ (Complex.exp (I * (θ : ℂ)))⁻¹ * f (Complex.exp (I * (θ : ℂ)) * z) := by
    ext z
    rw [rotateNormalized_apply, ← Complex.exp_neg]
    congr 2
    ring
  rw [hfun]
  exact hf.conj_unit hu

/-- Rotational invariance of the direct third Hankel determinant modulus
`‖Complex.taylorHankelDet f 3 1‖` under unit-scalar conjugation
`f ↦ (fun z ↦ u⁻¹ * f (u * z))` for `‖u‖ = 1`. -/
theorem IsNormalizedAnalytic.norm_taylorHankelDet_conj_unit {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖taylorHankelDet (fun z ↦ u⁻¹ * f (u * z)) 3 1‖ = ‖taylorHankelDet f 3 1‖ := by
  let fu : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  have hfu : IsNormalizedAnalytic fu := hf.conj_unit hu
  have hc2 : taylorCoeffZero fu 2 = u * taylorCoeffZero f 2 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 1
  have hc3 : taylorCoeffZero fu 3 = u ^ 2 * taylorCoeffZero f 3 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 2
  have hc4 : taylorCoeffZero fu 4 = u ^ 3 * taylorCoeffZero f 4 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 3
  have hc5 : taylorCoeffZero fu 5 = u ^ 4 * taylorCoeffZero f 5 := by
    simpa using hf.taylorCoeffZero_conj_unit hu 4
  have hdet : taylorHankelDet fu 3 1 = u ^ 6 * taylorHankelDet f 3 1 := by
    rw [taylorHankelDet_three_one_of_normalized hfu.deriv_zero,
      taylorHankelDet_three_one_of_normalized hf.deriv_zero, hc2, hc3, hc4, hc5]
    ring
  rw [hdet, norm_mul, norm_pow, hu, one_pow, one_mul]

end RotationalInvariance

/-! ### Fourth-order Carathéodory parameterization for nonnegative real `c₁` -/

section RealFirstCoeffFour

/-- **Fourth-order Cho–Kowalczyk–Lecko–Śmiarowska / Libera–Złotkiewicz parameterization for
nonnegative real `c₁`.** If `p ∈ Complex.IsNormalizedCaratheodory` satisfies
`taylorCoeffZero p 1 = (c : ℂ)` with `0 ≤ c`, then `c ≤ 2` and there exist `δ, η, ρ : ℂ` in
`Metric.closedBall (0 : ℂ) 1` giving the classical fourth-order expressions for
`2 * c₂`, `4 * c₃`, and `8 * c₄`. -/
theorem IsNormalizedCaratheodory.exists_coeff_one_to_four_real_nonneg_repr {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {c : ℝ} (hc : 0 ≤ c)
    (hc₁ : taylorCoeffZero p 1 = (c : ℂ)) :
    c ≤ 2 ∧
      ∃ δ ∈ Metric.closedBall (0 : ℂ) 1, ∃ η ∈ Metric.closedBall (0 : ℂ) 1,
        ∃ ρ ∈ Metric.closedBall (0 : ℂ) 1,
          2 * taylorCoeffZero p 2 = (c : ℂ) ^ 2 + δ * ((4 - c ^ 2 : ℝ) : ℂ) ∧
          4 * taylorCoeffZero p 3 =
            (c : ℂ) ^ 3 + 2 * ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ -
              ((4 - c ^ 2 : ℝ) : ℂ) * (c : ℂ) * δ ^ 2 +
              2 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) * η ∧
          8 * taylorCoeffZero p 4 =
            (c : ℂ) ^ 4 +
              ((4 - c ^ 2 : ℝ) : ℂ) * δ *
                ((c : ℂ) ^ 2 * (δ ^ 2 - 3 * δ + 3) + 4 * δ) -
              4 * ((4 - c ^ 2 : ℝ) : ℂ) * ((1 - ‖δ‖ ^ 2 : ℝ) : ℂ) *
                ((c : ℂ) * (δ - 1) * η + starRingEnd ℂ δ * η ^ 2 -
                  ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ) := by
  have hc_le : c ≤ 2 := by
    have hnorm : ‖taylorCoeffZero p 1‖ ≤ 2 := by
      rw [taylorCoeffZero_def]
      exact hp.norm_iteratedDeriv_zero_div_factorial_le le_rfl
    rwa [hc₁, Complex.norm_real, Real.norm_of_nonneg hc] at hnorm
  obtain ⟨t₁, t₂, t₃, t₄, _, ht₂, ht₃, ht₄, hp₁, hp₂, hp₃, hp₄⟩ :=
    hp.exists_coeff_one_to_four_repr
  have ht₁_eq : t₁ = ((c / 2 : ℝ) : ℂ) := by
    have h2 : 2 * t₁ = (c : ℂ) := hp₁.symm.trans hc₁
    push_cast
    linear_combination h2 / 2
  have hconj : starRingEnd ℂ ((c / 2 : ℝ) : ℂ) = ((c / 2 : ℝ) : ℂ) := conj_ofReal _
  have hnorm_sq : ‖((c / 2 : ℝ) : ℂ)‖ ^ 2 = c ^ 2 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), div_pow]
    norm_num
  have h1t₁ : ((1 - ‖((c / 2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((4 - c ^ 2 : ℝ) : ℂ) / 4 := by
    rw [hnorm_sq]
    push_cast
    ring
  refine ⟨hc_le, t₂, mem_closedBall_zero_iff.mpr ht₂, t₃, mem_closedBall_zero_iff.mpr ht₃,
    t₄, mem_closedBall_zero_iff.mpr ht₄, ?_, ?_, ?_⟩
  · rw [hp₂, ht₁_eq, h1t₁]
    push_cast
    ring
  · rw [hp₃, ht₁_eq, h1t₁, hconj]
    push_cast
    ring
  · rw [hp₄, ht₁_eq, h1t₁, hconj, hnorm_sq]
    push_cast
    ring

end RealFirstCoeffFour

/-! ### Benchmark witnesses for `𝒮*(1/2)` -/

section Witnesses

/-- Positive witness: `z ↦ (1 / 2) * Complex.log ((1 + z) / (1 - z))` belongs to
`Complex.IsStarlikeOfOrder (1 / 2)` by the Marx–Strohhäcker theorem. -/
theorem isStarlikeOfOrder_half_half_log_add_div_sub :
    IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))) :=
  isConvexAnalytic_half_log_add_div_sub.isStarlikeOfOrder_half

/-- Negative witness: the Koebe function `Complex.koebeFun` is starlike of order `0` but does not
belong to `Complex.IsStarlikeOfOrder (1 / 2)` (at `z = -1 / 2`, its normalized logarithmic
derivative equals `1 / 3 < 1 / 2`). -/
theorem not_isStarlikeOfOrder_half_koebeFun : ¬ IsStarlikeOfOrder (1 / 2) koebeFun := by
  intro hs
  have hmem : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hgt := hs.2.2 (-1 / 2 : ℂ) hmem
  have hne : (1 - (-1 / 2 : ℂ)) ≠ 0 := by norm_num
  have hlog : logDerivNormalized koebeFun (-1 / 2 : ℂ) = (1 / 3 : ℂ) := by
    have hd : deriv koebeFun (-1 / 2 : ℂ) =
        (1 + Complex.exp ((0 : ℝ) * I) * (-1 / 2 : ℂ)) /
          (1 - Complex.exp ((0 : ℝ) * I) * (-1 / 2 : ℂ)) ^ 3 := by
      have hdr := hasDerivAt_rotatedKoebeFun 0 (z := (-1 / 2 : ℂ)) (by simpa using hne)
      rw [funext rotatedKoebeFun_zero] at hdr
      exact hdr.deriv
    rw [(hs.isSchlicht (by norm_num)).logDerivNormalized_eq_mul_deriv_div hmem (by norm_num), hd]
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, koebeFun_apply]
    norm_num
  rw [hlog] at hgt
  norm_num at hgt

end Witnesses

end Complex
