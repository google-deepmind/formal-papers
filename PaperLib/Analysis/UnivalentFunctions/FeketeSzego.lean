module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# The Fekete–Szegö Functional, Shifted Cayley–Schwarz Maps, and Keogh–Merkes Bounds

Develops $\Phi_\lambda(f) = a_3(f) - \lambda a_2(f)^2$ (`Complex.feketeSzego`), local-inverse
duality $\Phi_\lambda(f^{-1}) = -\Phi_{2 - \lambda}(f)$, Schwarz second-coefficient and shifted
Cayley–Schwarz half-plane characterizations, the half-real-part class $\mathcal{A}_{1/2}$
(`Complex.IsHalfRealPartAnalytic`), and sharp Keogh–Merkes upper bounds and exact `sSup` identities
across $\mathcal{C}$, $\mathcal{S}_{1/2}$, and $\mathcal{A}_{1/2}$.

## Main declarations
- `Complex.feketeSzego`, `Complex.IsNormalizedAnalytic.feketeSzego_of_isLocalInverseAtZero`,
  `Complex.IsNormalizedAnalytic.feketeSzego_localInvZero`,
  `Complex.IsNormalizedAnalytic.norm_feketeSzego_localInvZero`.
- `Complex.IsSchwarzMap.norm_taylorCoeffZero_two_le`,
  `Complex.IsSchwarzMap.norm_taylorCoeffZero_two_sub_mul_sq_le`,
  `Complex.exists_isSchwarzMap_norm_taylorCoeffZero_two_sub_mul_sq_eq`,
  `Complex.re_gt_iff_isSchwarzMap_cayley`, `Complex.re_gt_iff_isSchwarzMap_cayley_of_im_zero`,
  `Complex.taylorCoeffZero_cayley_one_two`.
- `Complex.IsHalfRealPartAnalytic`, `Complex.IsConvexAnalytic.norm_feketeSzego_le`,
  `Complex.sSup_norm_feketeSzego_isConvexAnalytic`,
  `Complex.IsStarlikeOfOrder.norm_feketeSzego_half_le`,
  `Complex.sSup_norm_feketeSzego_isStarlikeOfOrder_half`,
  `Complex.IsHalfRealPartAnalytic.norm_feketeSzego_le`,
  `Complex.sSup_norm_feketeSzego_isHalfRealPartAnalytic`.

## References

* Mark Elin, Fiana Jacobzon, Nikola Tuneski, *The Fekete--Szeg\"{o} problem and filtration of
  generators*, arXiv:2111.04176 (2021) (source licensed under CC0 1.0).
-/

public section
noncomputable section
open Filter Metric Set Topology

namespace Complex

/-! ### 1. The Fekete–Szegö functional and local-inverse duality -/

section FeketeSzegoDef

private lemma taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]; norm_num [Nat.factorial]

/-- `Complex.taylorCoeffZero f n` depends only on the germ of `f` at `0`. -/
theorem taylorCoeffZero_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, h.iteratedDeriv_eq]

/-- For `f ∈ IsNormalizedAnalytic`, `taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1)`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (n : ℕ) : taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k ↦ taylorCoeffZero f (k + 1))
    (fun z hz ↦ ?_) n
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : HasSum (fun k : ℕ ↦ taylorCoeffZero f (k + 1) * (0 : ℂ) ^ k)
        (∑ k ∈ Finset.range 1, taylorCoeffZero f (k + 1) * (0 : ℂ) ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        have hpos : k ≠ 0 := fun hk0 ↦ by subst hk0; simp at hk
        simp [zero_pow hpos]
    simpa [hf.dslope_zero, taylorCoeffZero_one, hf.deriv_zero] using h0
  · have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hf.map_zero, zero_mul, sub_zero] at hs
    rw [hf.dslope_eq_div hz0]
    exact (hs.div_const z).congr_fun fun k ↦ by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz0]

/-- The Fekete–Szegö functional $\Phi_\lambda(f) = a_3(f) - \lambda a_2(f)^2$ of `f` at `lam`. -/
def feketeSzego (f : ℂ → ℂ) (lam : ℂ) : ℂ := taylorCoeffZero f 3 - lam * taylorCoeffZero f 2 ^ 2

/-- Function-level definitional formula for `Complex.feketeSzego`. -/
theorem feketeSzego_def (f : ℂ → ℂ) :
    feketeSzego f = fun lam ↦ taylorCoeffZero f 3 - lam * taylorCoeffZero f 2 ^ 2 := by
  ext lam; rw [feketeSzego]

/-- Pointwise evaluation formula for `Complex.feketeSzego`. -/
@[simp, grind =] theorem feketeSzego_apply (f : ℂ → ℂ) (lam : ℂ) :
    feketeSzego f lam = taylorCoeffZero f 3 - lam * taylorCoeffZero f 2 ^ 2 := by rw [feketeSzego]

/-- `Complex.feketeSzego f lam` depends only on the germ of `f` at `0`. -/
theorem feketeSzego_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (lam : ℂ) :
    feketeSzego f₁ lam = feketeSzego f₂ lam := by
  simp only [feketeSzego_apply, taylorCoeffZero_congr_nhds h]

/-- `Complex.feketeSzego f lam` is invariant under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem feketeSzego_congr_ball {f₁ f₂ : ℂ → ℂ} (h : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (lam : ℂ) :
    feketeSzego f₁ lam = feketeSzego f₂ lam :=
  feketeSzego_congr_nhds (h.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))) lam

/-- The Fekete–Szegö functional of `id` vanishes for every `lam : ℂ`. -/
theorem feketeSzego_id (lam : ℂ) : feketeSzego id lam = 0 := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  simp [feketeSzego_apply, taylorCoeffZero_two, taylorCoeffZero_three, iteratedDeriv_succ', hd]

/-- Every positive-index Taylor coefficient at `0` of `ruscheweyhKernel 1` equals `1`. -/
theorem taylorCoeffZero_ruscheweyhKernel_one_succ (n : ℕ) :
    taylorCoeffZero (ruscheweyhKernel 1) (n + 1) = 1 := by
  rw [taylorCoeffZero_ruscheweyhKernel_succ, ascPochhammer_eval_one,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ofReal_one]

/-- On `ruscheweyhKernel 1` ($z (1 - z)^{-1}$), `feketeSzego (ruscheweyhKernel 1) lam = 1 - lam`. -/
theorem feketeSzego_ruscheweyhKernel_one (lam : ℂ) :
    feketeSzego (ruscheweyhKernel 1) lam = 1 - lam := by
  rw [feketeSzego_apply, taylorCoeffZero_ruscheweyhKernel_one_succ 2,
    taylorCoeffZero_ruscheweyhKernel_one_succ 1, one_pow, mul_one]

/-- On `z ↦ z / (1 - z)`, `feketeSzego` evaluates to `1 - lam`. -/
theorem feketeSzego_div_one_sub (lam : ℂ) : feketeSzego (fun z : ℂ ↦ z / (1 - z)) lam = 1 - lam :=
  (feketeSzego_congr_ball (fun _ _ ↦ by
    rw [ruscheweyhKernel_apply, ofReal_one, cpow_neg_one, div_eq_mul_inv]) lam).symm.trans
    (feketeSzego_ruscheweyhKernel_one lam)

/-- Second Taylor coefficient of a local inverse `g` at `0` of `f ∈ IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_two_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 2 = -taylorCoeffZero f 2 := by
  rw [taylorCoeffZero_two, taylorCoeffZero_two, hf.iteratedDeriv_two_localInv_zero_div_two hg]

/-- Third Taylor coefficient of a local inverse `g` at `0` of `f ∈ IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_three_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 := by
  rw [taylorCoeffZero_three, taylorCoeffZero_two, taylorCoeffZero_three,
    hf.iteratedDeriv_three_localInv_zero_div_six hg]

/-- Second Taylor coefficient of `localInvZero f` for `f ∈ IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_two_localInvZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) : taylorCoeffZero (localInvZero f) 2 = -taylorCoeffZero f 2 :=
  hf.taylorCoeffZero_two_of_isLocalInverseAtZero hf.localInvZero_spec

/-- Third Taylor coefficient of `localInvZero f` for `f ∈ IsNormalizedAnalytic`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_three_localInvZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero (localInvZero f) 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 :=
  hf.taylorCoeffZero_three_of_isLocalInverseAtZero hf.localInvZero_spec

/-- **Local-inverse duality**: `feketeSzego g lam = -feketeSzego f (2 - lam)`. -/
theorem IsNormalizedAnalytic.feketeSzego_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) (lam : ℂ) :
    feketeSzego g lam = -feketeSzego f (2 - lam) := by
  rw [feketeSzego_apply, feketeSzego_apply, hf.taylorCoeffZero_two_of_isLocalInverseAtZero hg,
    hf.taylorCoeffZero_three_of_isLocalInverseAtZero hg]; ring

/-- Specialization of Fekete–Szegö local-inverse duality to `Complex.localInvZero f`. -/
theorem IsNormalizedAnalytic.feketeSzego_localInvZero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (lam : ℂ) : feketeSzego (localInvZero f) lam = -feketeSzego f (2 - lam) :=
  hf.feketeSzego_of_isLocalInverseAtZero hf.localInvZero_spec lam

/-- Norm form of Fekete–Szegö local-inverse duality for any local inverse `g` at `0`. -/
theorem IsNormalizedAnalytic.norm_feketeSzego_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) (lam : ℂ) :
    ‖feketeSzego g lam‖ = ‖feketeSzego f (2 - lam)‖ := by
  rw [hf.feketeSzego_of_isLocalInverseAtZero hg lam, norm_neg]

/-- Norm form of Fekete–Szegö local-inverse duality for `Complex.localInvZero f`. -/
theorem IsNormalizedAnalytic.norm_feketeSzego_localInvZero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (lam : ℂ) :
    ‖feketeSzego (localInvZero f) lam‖ = ‖feketeSzego f (2 - lam)‖ := by
  rw [hf.feketeSzego_localInvZero lam, norm_neg]

end FeketeSzegoDef

/-! ### 2. Schwarz second-coefficient inequality and shifted Cayley–Schwarz equivalence -/

section SchwarzAndCayley

/-- Every Schwarz map `ω` satisfies `‖taylorCoeffZero ω 1‖ ≤ 1`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_one_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 1‖ ≤ 1 := by
  simpa [taylorCoeffZero_one, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)

/-- **Second-coefficient bound on `Complex.IsSchwarzMap`**:
`‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_two_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 := by
  let ψ : ℂ → ℂ := dslope ω 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : ψ 0 = taylorCoeffZero ω 1 := by rw [taylorCoeffZero_one]; exact dslope_same ω 0
  have hω_eq : ω = fun z ↦ z * ψ z := funext fun z ↦ by
    have hs := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at hs; exact hs.symm
  have hderiv_eq : deriv ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ψ z + z * deriv ψ z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hψz := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hωz : HasDerivAt ω (1 * ψ z + z * deriv ψ z) z := by
      rw [hω_eq]; exact (hasDerivAt_id' z).fun_mul hψz
    simpa [one_mul] using hωz.deriv
  have hψ_d0 := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hψ'_d0 :=
    ((hψ_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have h2_eq : taylorCoeffZero ω 2 = deriv ψ 0 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq,
      (hψ_d0.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hψ'_d0)).deriv]; ring
  rw [h2_eq, ← hψ0]
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖ψ z₀‖ = 1
  · obtain ⟨z₀, hz₀, hnorm⟩ := hmax
    have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) z₀ := fun z hz ↦ by
      simp only [Function.comp_apply, hnorm]; exact hω.norm_dslope_le_one hz
    have hconst := eq_const_of_exists_max hψ_diff hz₀ hismax
    have hd0 : deriv ψ 0 = 0 := by
      rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
      exact deriv_const 0 (ψ z₀)
    rw [hd0, norm_zero]; nlinarith [hω.norm_dslope_le_one h0, norm_nonneg (ψ 0)]
  · push Not at hmax
    have hmaps : Set.MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hω.norm_dslope_le_one hz) (hmax z hz))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hψ_diff hmaps h0
    have hpos : 0 < 1 - ‖ψ 0‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hmaps h0), norm_nonneg (ψ 0)]
    simpa [div_le_one hpos] using hsp

/-- **Sharp quadratic coefficient inequality on `Complex.IsSchwarzMap`**:
`‖taylorCoeffZero ω 2 - s * taylorCoeffZero ω 1 ^ 2‖ ≤ max 1 ‖s‖`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_two_sub_mul_sq_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (s : ℂ) : ‖taylorCoeffZero ω 2 - s * taylorCoeffZero ω 1 ^ 2‖ ≤ max 1 ‖s‖ := by
  have h1 := hω.norm_taylorCoeffZero_one_le
  have h2 := hω.norm_taylorCoeffZero_two_le
  have htri : ‖taylorCoeffZero ω 2 - s * taylorCoeffZero ω 1 ^ 2‖ ≤
      ‖taylorCoeffZero ω 2‖ + ‖s‖ * ‖taylorCoeffZero ω 1‖ ^ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_pow])
  have hsq_le : ‖taylorCoeffZero ω 1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (taylorCoeffZero ω 1)]
  nlinarith [sq_nonneg ‖taylorCoeffZero ω 1‖, le_max_left (1 : ℝ) ‖s‖, le_max_right (1 : ℝ) ‖s‖]

private lemma isSchwarzMap_sq : IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := by
  rw [isSchwarzMap_iff]
  refine ⟨differentiableOn_id.pow 2, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]; nlinarith [norm_nonneg z]

/-- First and second Taylor coefficients of `id` (`b₁ = 1`, `b₂ = 0`). -/
theorem taylorCoeffZero_id_one_two :
    taylorCoeffZero (id : ℂ → ℂ) 1 = 1 ∧ taylorCoeffZero (id : ℂ → ℂ) 2 = 0 := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨by simp [taylorCoeffZero_one], by simp [taylorCoeffZero_two, iteratedDeriv_succ', hd]⟩

/-- First and second Taylor coefficients of `z ↦ z ^ 2` (`b₁ = 0`, `b₂ = 1`). -/
theorem taylorCoeffZero_sq_one_two :
    taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 1 = 0 ∧ taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 2 = 1 := by
  have hd1 : deriv (fun z : ℂ ↦ z ^ 2) = fun z ↦ 2 * z := funext fun z ↦ by
    have h := ((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ sq _)
    linear_combination h.deriv
  have hd2 : deriv (fun z : ℂ ↦ 2 * z) 0 = 2 :=
    ((hasDerivAt_id' (0 : ℂ)).const_mul (2 : ℂ)).deriv.trans (mul_one 2)
  exact ⟨by rw [taylorCoeffZero_one, hd1]; ring,
    by rw [taylorCoeffZero_two, iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2]; norm_num⟩

/-- Sharpness of `IsSchwarzMap.norm_taylorCoeffZero_two_sub_mul_sq_le`: attained on `{id, (· ^ 2)}`.
-/
theorem exists_isSchwarzMap_norm_taylorCoeffZero_two_sub_mul_sq_eq (s : ℂ) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      ‖taylorCoeffZero ω 2 - s * taylorCoeffZero ω 1 ^ 2‖ = max 1 ‖s‖ := by
  by_cases hs : ‖s‖ ≤ 1
  · exact ⟨fun z ↦ z ^ 2, isSchwarzMap_sq, by
      rw [taylorCoeffZero_sq_one_two.1, taylorCoeffZero_sq_one_two.2, max_eq_left hs]; simp⟩
  · exact ⟨id, isSchwarzMap_id, by
      rw [taylorCoeffZero_id_one_two.1, taylorCoeffZero_id_one_two.2,
        max_eq_right (le_of_not_ge hs)]; simp⟩

private lemma normSq_cayley_denom_sub_num (γ : ℝ) (w w₀ : ℂ) :
    normSq (w - 2 * (γ : ℂ) + star w₀) - normSq (w - w₀) = 4 * (w₀.re - γ) * (w.re - γ) := by
  have hsr : (star w₀).re = w₀.re := by simp
  have hsi : (star w₀).im = -w₀.im := by simp
  simp only [normSq_apply, add_re, sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im,
    mul_zero, sub_zero, hsr, add_im, sub_im, mul_im, zero_mul, add_zero, hsi]; ring

/-- **Shifted Cayley–Schwarz half-plane characterization**: for `g` holomorphic on
`Metric.ball (0 : ℂ) 1` and `γ < (g 0).re`, `(∀ z ∈ ball 0 1, γ < (g z).re)` holds iff
`z ↦ (g z - g 0) / (g z - 2 * γ + star (g 0))` belongs to `Complex.IsSchwarzMap`. -/
theorem re_gt_iff_isSchwarzMap_cayley {γ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hγ : γ < (g 0).re) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, γ < (g z).re) ↔
      IsSchwarzMap (fun z ↦ (g z - g 0) / (g z - 2 * (γ : ℂ) + star (g 0))) := by
  let N : ℂ → ℂ := fun z ↦ g z - g 0
  let D : ℂ → ℂ := fun z ↦ g z - 2 * (γ : ℂ) + star (g 0)
  have hγ_pos : 0 < (g 0).re - γ := sub_pos.mpr hγ
  have hsr : (star (g 0)).re = (g 0).re := by simp
  have hN_diff : DifferentiableOn ℂ N (Metric.ball 0 1) := hg.sub (differentiableOn_const _)
  have hD_diff : DifferentiableOn ℂ D (Metric.ball 0 1) :=
    (hg.sub (differentiableOn_const _)).add (differentiableOn_const _)
  constructor
  · intro hre
    have hD_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < normSq (D z) - normSq (N z) := fun z hz ↦ by
      dsimp only [D, N]; rw [normSq_cayley_denom_sub_num]
      exact mul_pos (mul_pos (by norm_num) hγ_pos) (sub_pos.mpr (hre z hz))
    have hD_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, D z ≠ 0 := fun z hz ↦
      normSq_pos.mp (lt_of_le_of_lt (normSq_nonneg (N z)) (sub_pos.mp (hD_pos z hz)))
    rw [isSchwarzMap_iff]
    refine ⟨hN_diff.div hD_diff hD_ne, fun z hz ↦ ?_, by simp⟩
    rw [mem_ball_zero_iff]
    have hdiv_lt : normSq (N z / D z) < 1 := by
      rw [map_div₀, div_lt_one (normSq_pos.mpr (hD_ne z hz))]; linarith [hD_pos z hz]
    rw [normSq_eq_norm_sq] at hdiv_lt; nlinarith [norm_nonneg (N z / D z)]
  · intro hω
    have hD0_re : (D 0).re = 2 * ((g 0).re - γ) := by
      simp only [D, add_re, sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
        sub_zero, hsr]; ring
    have hD0_ne : D 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hD0_re; linarith
    have hD_an : AnalyticOnNhd ℂ D (Metric.ball 0 1) := hD_diff.analyticOnNhd isOpen_ball
    have hD_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, D z ≠ 0 := by
      intro z₀ hz₀ hDz₀
      rcases (hD_an z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with hev0 | hev_ne
      · exact hD0_ne (hD_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected hz₀ hev0 (mem_ball_self one_pos))
      · have hNz₀_re : (N z₀).re = -2 * ((g 0).re - γ) := by
          have hgz₀ : g z₀ = 2 * (γ : ℂ) - star (g 0) :=
            eq_sub_of_add_eq (sub_eq_zero.mp (by simpa [D, sub_add_eq_add_sub] using hDz₀))
          simp only [N, hgz₀, sub_re, mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero,
            sub_zero, hsr]; ring
        have hle_ev : ∀ᶠ z in 𝓝[≠] z₀, ‖N z‖ ≤ ‖D z‖ := by
          filter_upwards [hev_ne,
            mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz₀)] with z hDz hz
          rw [← div_mul_cancel₀ (N z) hDz, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp (hω.mapsTo hz)).le
        have hle0 : ‖N z₀‖ ≤ 0 := by
          simpa [hDz₀] using le_of_tendsto_of_tendsto
            (((hN_diff.differentiableAt
              (isOpen_ball.mem_nhds hz₀)).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds)
            (((hD_diff.differentiableAt
              (isOpen_ball.mem_nhds hz₀)).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds)
            hle_ev
        rw [norm_le_zero_iff.mp hle0, zero_re] at hNz₀_re; linarith
    intro z hz
    have hns_lt : normSq (N z / D z) < 1 := by
      rw [normSq_eq_norm_sq]
      nlinarith [mem_ball_zero_iff.mp (hω.mapsTo hz), norm_nonneg (N z / D z)]
    rw [map_div₀, div_lt_one (normSq_pos.mpr (hD_ne z hz))] at hns_lt
    nlinarith [normSq_cayley_denom_sub_num γ (g z) (g 0)]

/-- Specialization of `Complex.re_gt_iff_isSchwarzMap_cayley` when `(g 0).im = 0`. -/
theorem re_gt_iff_isSchwarzMap_cayley_of_im_zero {γ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hγ : γ < (g 0).re) (him : (g 0).im = 0) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, γ < (g z).re) ↔
      IsSchwarzMap (fun z ↦ (g z - g 0) / (g z - 2 * (γ : ℂ) + g 0)) := by
  have hstar : star (g 0) = g 0 := Complex.ext (by simp) (by simp [him])
  simpa only [hstar] using re_gt_iff_isSchwarzMap_cayley hg hγ

/-- Sharpness of `γ < (g 0).re`: for `g(z) = -2 + z` and `γ = 0`, the shifted Cayley quotient
`z / (z - 4)` lies in `IsSchwarzMap`, yet `(g 0).re = -2 ≤ 0`. -/
theorem isSchwarzMap_cayley_neg_two_add_and_re_le :
    let g : ℂ → ℂ := fun z ↦ -2 + z
    DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      IsSchwarzMap (fun z ↦ (g z - g 0) / (g z - 2 * ((0 : ℝ) : ℂ) + star (g 0))) ∧
      (g 0).re ≤ 0 := by
  dsimp only
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z - 4 ≠ 0 := fun z hz h0 ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [sub_eq_zero.mp h0] at hz1; norm_num at hz1
  have heq : ∀ z : ℂ,
      ((-2 + z) - (-2 + (0 : ℂ))) / ((-2 + z) - 2 * ((0 : ℝ) : ℂ) + star (-2 + (0 : ℂ))) =
        z / (z - 4) := fun z ↦ by
    have hst : star (-2 + (0 : ℂ)) = -2 := by simp
    rw [hst, ofReal_zero]; ring
  refine ⟨(differentiableOn_const (-2 : ℂ)).add differentiableOn_id, ?_, by norm_num⟩
  rw [isSchwarzMap_iff]
  refine ⟨(differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const 4)) hne).congr
      fun z _ ↦ heq z, fun z hz ↦ ?_, by rw [heq 0]; simp⟩
  dsimp only; rw [heq z, mem_ball_zero_iff, norm_div]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have htri : ‖(4 : ℂ)‖ ≤ ‖4 - z‖ + ‖z‖ := by
    simpa only [sub_add_cancel] using norm_add_le (4 - z) z
  have h4z : (3 : ℝ) < ‖z - 4‖ := by rw [norm_sub_rev]; norm_num at htri; linarith
  rw [div_lt_one (by linarith)]; linarith

/-- Sharpness of `star (g 0)`: `g(z) = (1 + z) / (1 - z) + I` satisfies `0 < (g z).re` on
`ball 0 1`, yet `(g z - g 0) / (g z + g 0)` has norm `> 1` at `1 / 2 - (3 / 4) * I ∈ ball 0 1`. -/
theorem re_pos_add_I_and_not_isSchwarzMap_unconjugated_cayley :
    let g : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z) + I
    let z₀ : ℂ := 1 / 2 - (3 / 4 : ℂ) * I
    DifferentiableOn ℂ g (Metric.ball 0 1) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (g z).re) ∧
      z₀ ∈ Metric.ball (0 : ℂ) 1 ∧ 1 < ‖(g z₀ - g 0) / (g z₀ + g 0)‖ ∧
      ¬ IsSchwarzMap (fun z ↦ (g z - g 0) / (g z + g 0)) := by
  intro g z₀
  have hker := isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hker_diff : DifferentiableOn ℂ cayleyCaratheodoryKernel (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hker).1).1
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hker_diff.add (differentiableOn_const I)).congr fun _ _ ↦ by
      simp [g, cayleyCaratheodoryKernel_apply]
  have hg_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (g z).re := fun z hz ↦ by
    simpa [g, cayleyCaratheodoryKernel_apply] using hker.re_pos hz
  have hz₀_ns : normSq z₀ = 13 / 16 := by
    simp only [z₀, normSq_apply, sub_re, div_ofNat_re, one_re, mul_re, I_re, mul_zero,
      div_ofNat_im, one_im, zero_div, I_im, mul_one, sub_im]; norm_num
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖z₀‖ ^ 2 < 1 := by rw [← normSq_eq_norm_sq, hz₀_ns]; norm_num
    nlinarith [norm_nonneg z₀]
  have h1z₀ := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz₀_mem)).ne_zero
  have hden_val : 1 + I - I * z₀ = 1 / 4 + (1 / 2 : ℂ) * I := by
    dsimp only [z₀]; linear_combination (3 / 4 : ℂ) * I_sq
  have hden_ns : normSq (1 + I - I * z₀) = 5 / 16 := by
    rw [hden_val]
    simp only [normSq_apply, add_re, div_ofNat_re, one_re, mul_re, I_re, mul_zero, div_ofNat_im,
      one_im, zero_div, I_im, mul_one, sub_zero, add_im]; norm_num
  have hquot_eq : (g z₀ - g 0) / (g z₀ + g 0) = z₀ / (1 + I - I * z₀) := by
    have hg0 : g 0 = 1 + I := by simp [g]
    have hnum : g z₀ - g 0 = 2 * z₀ / (1 - z₀) := by rw [hg0]; dsimp [g]; field_simp [h1z₀]; ring
    have hden : g z₀ + g 0 = 2 * (1 + I - I * z₀) / (1 - z₀) := by
      rw [hg0]; dsimp [g]; field_simp [h1z₀]; ring
    rw [hnum, hden, div_div_div_cancel_right₀ h1z₀, mul_div_mul_left _ _ (two_ne_zero' ℂ)]
  have hgt1 : 1 < ‖(g z₀ - g 0) / (g z₀ + g 0)‖ := by
    rw [hquot_eq]
    have hns_q : normSq (z₀ / (1 + I - I * z₀)) = 13 / 5 := by
      rw [map_div₀, hz₀_ns, hden_ns]; norm_num
    rw [normSq_eq_norm_sq] at hns_q; nlinarith [norm_nonneg (z₀ / (1 + I - I * z₀))]
  exact ⟨hg_diff, hg_re, hz₀_mem, hgt1,
    fun hω ↦ not_lt_of_ge (mem_ball_zero_iff.mp (hω.mapsTo hz₀_mem)).le hgt1⟩

/-- **Taylor coefficient bridge for the shifted Cayley transform**: for `g` holomorphic on
`Metric.ball (0 : ℂ) 1` with `g 0 = 1` and `γ < 1`, expresses the first two Taylor coefficients of
`ω z := (g z - 1) / (g z + 1 - 2 * γ)` in terms of `taylorCoeffZero g 1` and `taylorCoeffZero g 2`.
-/
theorem taylorCoeffZero_cayley_one_two {γ : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hg0 : g 0 = 1) (hγ : γ < 1) :
    taylorCoeffZero (fun z ↦ (g z - 1) / (g z + 1 - 2 * (γ : ℂ))) 1 =
        taylorCoeffZero g 1 / (2 * (1 - (γ : ℂ))) ∧
      taylorCoeffZero (fun z ↦ (g z - 1) / (g z + 1 - 2 * (γ : ℂ))) 2 =
        taylorCoeffZero g 2 / (2 * (1 - (γ : ℂ))) -
          (taylorCoeffZero g 1 / (2 * (1 - (γ : ℂ)))) ^ 2 := by
  set c : ℂ := 2 * (1 - (γ : ℂ))
  have hc_ne : c ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr fun h ↦
    hγ.ne (by simpa using congrArg re h.symm))
  let u : ℂ → ℂ := fun z ↦ (g z - 1) / c
  let ω : ℂ → ℂ := fun z ↦ (g z - 1) / (g z + 1 - 2 * (γ : ℂ))
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hu_diff : DifferentiableOn ℂ u (Metric.ball 0 1) :=
    (hg.sub (differentiableOn_const 1)).div_const c
  have hu0 : u 0 = 0 := by simp [u, hg0]
  have hω0 : ω 0 = 0 := by simp [ω, hg0]
  have h1u_ev : ∀ᶠ z in 𝓝 (0 : ℂ), 1 + u z ≠ 0 :=
    (continuousAt_const.add
      (hu_diff.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt).eventually_ne
      (by simp [hu0])
  have hω_eq : ω =ᶠ[𝓝 (0 : ℂ)] fun z ↦ u z / (1 + u z) := by
    filter_upwards [h1u_ev] with z _
    have hden : g z + 1 - 2 * (γ : ℂ) = c * (1 + (g z - 1) / c) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hc_ne]; dsimp [c]; ring
    dsimp only [ω, u]; rw [hden, div_mul_eq_div_div]
  have hω_an : AnalyticAt ℂ ω 0 :=
    ((hu_diff.analyticAt (isOpen_ball.mem_nhds h0)).div
      (analyticAt_const.add (hu_diff.analyticAt (isOpen_ball.mem_nhds h0)))
      (by simp [hu0])).congr hω_eq.symm
  have hrel : (fun z ↦ ω z * (1 + u z)) =ᶠ[𝓝 (0 : ℂ)] u := by
    filter_upwards [hω_eq, h1u_ev] with z heq hne; rw [heq, div_mul_cancel₀ _ hne]
  have hd_rel : (fun z ↦ deriv ω z * (1 + u z) + ω z * deriv u z) =ᶠ[𝓝 (0 : ℂ)] deriv u := by
    filter_upwards [hω_an.eventually_analyticAt, isOpen_ball.mem_nhds h0, hrel.eventuallyEq_nhds]
      with z hωz hz heq
    have hud := (hu_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_add 1
    exact (hωz.differentiableAt.hasDerivAt.fun_mul hud).deriv.symm.trans heq.deriv_eq
  have hu1 : deriv u 0 = taylorCoeffZero g 1 / c := by
    rw [taylorCoeffZero_one]
    exact (((hg.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt.sub_const 1).div_const
      c).deriv
  have hu2 : deriv (deriv u) 0 / 2 = taylorCoeffZero g 2 / c := by
    have hdu : deriv u =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv g z / c :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun z hz ↦
        (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const 1).div_const c).deriv
    rw [hdu.deriv_eq, (((hg.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds h0)).hasDerivAt.div_const c).deriv, taylorCoeffZero_two,
      iteratedDeriv_succ, iteratedDeriv_one, div_right_comm]
  have hc1 : deriv ω 0 = deriv u 0 := by
    have h1 := hd_rel.self_of_nhds
    simp only [hu0, hω0, add_zero, mul_one, zero_mul] at h1; exact h1
  have hc2 : deriv (deriv ω) 0 / 2 = deriv (deriv u) 0 / 2 - (deriv u 0) ^ 2 := by
    have hud0 := (hu_diff.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hud2 := ((hu_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hEq := ((hω_an.deriv.differentiableAt.hasDerivAt.fun_mul (hud0.const_add 1)).fun_add
      (hω_an.differentiableAt.hasDerivAt.fun_mul hud2)).deriv.symm.trans
      (hd_rel.deriv_eq.trans hud2.deriv)
    simp only [hu0, hω0, hc1, add_zero, mul_one, zero_mul] at hEq; linear_combination hEq / 2
  exact ⟨by rw [taylorCoeffZero_one, hc1, hu1],
    by rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hc2, hu2, hu1]⟩

end SchwarzAndCayley

/-! ### 3. Half-real-part normalized analytic class $\mathcal{A}_{1/2}$ and Keogh–Merkes bounds -/

section KeoghMerkes

/-- The half-real-part normalized analytic class $\mathcal{A}_{1/2}$ on `Metric.ball (0 : ℂ) 1`. -/
def IsHalfRealPartAnalytic (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 < (dslope f 0 z).re

/-- Definitional formula for `Complex.IsHalfRealPartAnalytic`. -/
theorem isHalfRealPartAnalytic_def {f : ℂ → ℂ} :
    IsHalfRealPartAnalytic f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 < (dslope f 0 z).re := by
  rw [IsHalfRealPartAnalytic]

/-- Definitional characterization of `Complex.IsHalfRealPartAnalytic`. -/
@[simp, grind =] theorem isHalfRealPartAnalytic_iff {f : ℂ → ℂ} :
    IsHalfRealPartAnalytic f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 < (dslope f 0 z).re := by
  rw [IsHalfRealPartAnalytic]

/-- Every `f ∈ IsHalfRealPartAnalytic` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsHalfRealPartAnalytic.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsHalfRealPartAnalytic f) :
    IsNormalizedAnalytic f := hf.1

/-- Every `f ∈ IsHalfRealPartAnalytic` satisfies `1 / 2 < (dslope f 0 z).re` on `ball 0 1`. -/
theorem IsHalfRealPartAnalytic.one_half_lt_re_dslope {f : ℂ → ℂ} (hf : IsHalfRealPartAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 / 2 < (dslope f 0 z).re := hf.2 z hz

/-- Punctured-disc quotient characterization of `Complex.IsHalfRealPartAnalytic`. -/
theorem isHalfRealPartAnalytic_iff_re_div_gt {f : ℂ → ℂ} :
    IsHalfRealPartAnalytic f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 1 / 2 < (f z / z).re := by
  rw [isHalfRealPartAnalytic_iff]
  refine ⟨fun ⟨hf, hre⟩ ↦ ⟨hf, fun z hz hz0 ↦ ?_⟩, fun ⟨hf, hre⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩⟩
  · rw [← hf.dslope_eq_div hz0]; exact hre z hz
  · by_cases hz0 : z = 0
    · subst hz0; rw [hf.dslope_zero, one_re]; norm_num
    · rw [hf.dslope_eq_div hz0]; exact hre z hz hz0

/-- Membership in `Complex.IsHalfRealPartAnalytic` is preserved by agreement on `ball 0 1`. -/
theorem IsHalfRealPartAnalytic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsHalfRealPartAnalytic f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsHalfRealPartAnalytic f₂ := by
  rw [isHalfRealPartAnalytic_iff_re_div_gt] at hf ⊢
  exact ⟨hf.1.congr heq, fun z hz hz0 ↦ by rw [← heq hz]; exact hf.2 z hz hz0⟩

/-- Marx–Strohhäcker inclusion $\mathcal{S}_{1/2} \subseteq \mathcal{A}_{1/2}$. -/
theorem IsStarlikeOfOrder.isHalfRealPartAnalytic {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f) :
    IsHalfRealPartAnalytic f :=
  ⟨isNormalizedHolomorphicOn_ball_iff.mp hf.1, fun _ hz ↦ hf.one_half_lt_re_dslope hz⟩

/-- The identity map belongs to `Complex.IsHalfRealPartAnalytic`. -/
theorem isHalfRealPartAnalytic_id : IsHalfRealPartAnalytic id :=
  (isStarlikeOfOrder_id (by norm_num : (1 / 2 : ℝ) < 1)).isHalfRealPartAnalytic

/-- No constant function belongs to `Complex.IsHalfRealPartAnalytic`. -/
theorem not_isHalfRealPartAnalytic_const (c : ℂ) : ¬ IsHalfRealPartAnalytic (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Positive non-vacuity witness for `Complex.IsHalfRealPartAnalytic`. -/
theorem exists_isHalfRealPartAnalytic : ∃ f : ℂ → ℂ, IsHalfRealPartAnalytic f :=
  ⟨id, isHalfRealPartAnalytic_id⟩

/-- Negative non-tautology witness for `Complex.IsHalfRealPartAnalytic`. -/
theorem exists_not_isHalfRealPartAnalytic : ∃ f : ℂ → ℂ, ¬ IsHalfRealPartAnalytic f :=
  ⟨fun _ ↦ 0, not_isHalfRealPartAnalytic_const 0⟩

private lemma taylorCoeffZero_one_two_of_sub_one_mul_eq_mul_deriv {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hg0 : g 0 = 1) (hh0 : h 0 = 1)
    (hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g z - 1) * h z = z * deriv h z) :
    taylorCoeffZero g 1 = taylorCoeffZero h 1 ∧
      taylorCoeffZero g 2 = 2 * taylorCoeffZero h 2 - taylorCoeffZero h 1 ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hh1 := hh.deriv isOpen_ball; have hh2 := hh1.deriv isOpen_ball
  have hg1 := hg.deriv isOpen_ball
  have hrel_ev : (fun z ↦ (g z - 1) * h z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * deriv h z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hrel
  have hd_ev : (fun z ↦ deriv g z * h z + (g z - 1) * deriv h z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv h z + z * deriv (deriv h) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hrel_ev.eventuallyEq_nhds] with z hz heq
    simpa [one_mul] using (((hd hg z hz).sub_const 1).fun_mul (hd hh z hz)).deriv.symm.trans
      (heq.deriv_eq.trans ((hasDerivAt_id' z).fun_mul (hd hh1 z hz)).deriv)
  have hc1 : deriv g 0 = deriv h 0 := by
    have h1 := hd_ev.self_of_nhds
    simp only [hg0, hh0, sub_self, mul_one, zero_mul, add_zero] at h1; exact h1
  have hc2 : deriv (deriv g) 0 = 2 * deriv (deriv h) 0 - 2 * (deriv h 0) ^ 2 := by
    have hL := ((hd hg1 0 h0).fun_mul (hd hh 0 h0)).fun_add
      (((hd hg 0 h0).sub_const 1).fun_mul (hd hh1 0 h0))
    have hR := (hd hh1 0 h0).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd hh2 0 h0))
    have hEq := hL.deriv.symm.trans (hd_ev.deriv_eq.trans hR.deriv)
    simp only [hg0, hh0, hc1, sub_self, one_mul, mul_one, zero_mul, add_zero] at hEq
    linear_combination hEq
  refine ⟨by rw [taylorCoeffZero_one, taylorCoeffZero_one, hc1], ?_⟩
  rw [taylorCoeffZero_two, taylorCoeffZero_two, taylorCoeffZero_one, iteratedDeriv_succ,
    iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hc2]; ring

private lemma norm_feketeSzego_le_of_schwarz_coeffs {f ω : ℂ → ℂ} {m : ℝ} (hm : 0 < m)
    (hω : IsSchwarzMap ω) (hc1 : taylorCoeffZero ω 1 = taylorCoeffZero f 2)
    (hc2 : taylorCoeffZero ω 2 = (m : ℂ) * (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2))
    (lam : ℂ) : ‖feketeSzego f lam‖ ≤ max m⁻¹ ‖1 - lam‖ := by
  have hm_ne : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hrew : feketeSzego f lam =
      (m : ℂ)⁻¹ * (taylorCoeffZero ω 2 - (m : ℂ) * (lam - 1) * taylorCoeffZero ω 1 ^ 2) := by
    rw [feketeSzego_apply, hc1, hc2]; field_simp [hm_ne]; ring
  have hbound := hω.norm_taylorCoeffZero_two_sub_mul_sq_le ((m : ℂ) * (lam - 1))
  have hmnorm : ‖(m : ℂ) * (lam - 1)‖ = m * ‖1 - lam‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hm.le, norm_sub_rev]
  have hmax : m⁻¹ * max 1 (m * ‖1 - lam‖) = max m⁻¹ ‖1 - lam‖ := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hm.le), mul_one, inv_mul_cancel_left₀ hm.ne']
  rw [hrew, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hm.le, ← hmax, ← hmnorm]
  exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hm.le)

private lemma sSup_image_eq_max_of_le_of_attained {P : (ℂ → ℂ) → Prop} {Φ : (ℂ → ℂ) → ℝ}
    {a b : ℝ} (hle : ∀ f, P f → Φ f ≤ max a b)
    {f₁ f₂ : ℂ → ℂ} (hf₁ : P f₁) (h₁ : Φ f₁ = a) (hf₂ : P f₂) (h₂ : Φ f₂ = b) :
    (∃ f, P f ∧ Φ f = max a b) ∧ BddAbove (Φ '' {f | P f}) ∧ sSup (Φ '' {f | P f}) = max a b := by
  have hatt : ∃ f, P f ∧ Φ f = max a b := by
    by_cases hab : b ≤ a
    · exact ⟨f₁, hf₁, by rw [h₁, max_eq_left hab]⟩
    · exact ⟨f₂, hf₂, by rw [h₂, max_eq_right (le_of_not_ge hab)]⟩
  have hbdd : BddAbove (Φ '' {f | P f}) := ⟨max a b, by rintro _ ⟨f, hf, rfl⟩; exact hle f hf⟩
  refine ⟨hatt, hbdd, le_antisymm (csSup_le ⟨Φ f₁, f₁, hf₁, rfl⟩ fun _ ⟨f, hf, hEq⟩ ↦
    hEq ▸ hle f hf) (max_le (h₁ ▸ le_csSup hbdd ⟨f₁, hf₁, rfl⟩)
      (h₂ ▸ le_csSup hbdd ⟨f₂, hf₂, rfl⟩))⟩

private lemma inv_one_sub_sq_props :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ^ 2 ∈ Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / 2 < ((1 - z ^ 2)⁻¹).re) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) (2 * z * ((1 - z ^ 2) ^ 2)⁻¹) z) ∧
      deriv (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) 0 = 0 ∧
      iteratedDeriv 2 (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) 0 = 2 := by
  have hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ^ 2 ∈ Metric.ball (0 : ℂ) 1 :=
    fun _ hz ↦ isSchwarzMap_sq.mapsTo hz
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hsq z hz))).ne_zero
  have hinv_d : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) (2 * z * ((1 - z ^ 2) ^ 2)⁻¹) z := fun z hz ↦ by
    have hp := ((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ sq _)
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z :=
      (hp.const_sub 1).congr_deriv (by ring)
    exact (hsub.fun_inv (hne z hz)).congr_deriv (by ring)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd1 : deriv (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) 0 = 0 := by rw [(hinv_d 0 h0).deriv]; norm_num
  have hsq_d0 : HasDerivAt (fun z : ℂ ↦ ((1 - z ^ 2) ^ 2)⁻¹) 0 0 :=
    (((hinv_d 0 h0).fun_mul (hinv_d 0 h0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by rw [← inv_pow, sq])).congr_deriv (by norm_num)
  have hd2 : iteratedDeriv 2 (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) 0 = 2 := by
    have hev : deriv (fun w : ℂ ↦ (1 - w ^ 2)⁻¹) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ 2 * z * ((1 - z ^ 2) ^ 2)⁻¹ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun z hz ↦ (hinv_d z hz).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      (((hasDerivAt_id' (0 : ℂ)).const_mul 2).fun_mul hsq_d0).deriv]; norm_num
  refine ⟨hsq, hne, fun z hz ↦ ?_, hinv_d, hd1, hd2⟩
  have hrew : (1 - z ^ 2)⁻¹ = (1 / 2 : ℂ) * (1 + cayleyCaratheodoryKernel (z ^ 2)) := by
    rw [cayleyCaratheodoryKernel_apply]; field_simp [hne z hz]; ring
  have hpos := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hsq z hz)
  rw [hrew, mul_re, div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero,
    add_re, one_re]; linarith

/-- **Sharp Keogh–Merkes Fekete–Szegö bound on $\mathcal{A}_{1/2}$**:
`‖feketeSzego f lam‖ ≤ max 1 ‖1 - lam‖`. -/
theorem IsHalfRealPartAnalytic.norm_feketeSzego_le {f : ℂ → ℂ} (hf : IsHalfRealPartAnalytic f)
    (lam : ℂ) : ‖feketeSzego f lam‖ ≤ max 1 ‖1 - lam‖ := by
  set g : ℂ → ℂ := dslope f 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hg0 : g 0 = 1 := hf.isNormalizedAnalytic.dslope_zero
  let ω : ℂ → ℂ := fun z ↦ (g z - 1) / (g z + 1 - 2 * ((1 / 2 : ℝ) : ℂ))
  have hω : IsSchwarzMap ω :=
    ((re_gt_iff_isSchwarzMap_cayley_of_im_zero hg_diff (by rw [hg0, one_re]; norm_num)
      (by rw [hg0, one_im])).mp fun _ hz ↦ hf.one_half_lt_re_dslope hz).congr fun _ _ ↦ by
        dsimp only [ω]; rw [hg0]; congr 1; ring
  obtain ⟨hc1, hc2⟩ := taylorCoeffZero_cayley_one_two hg_diff hg0 (by norm_num : (1 / 2 : ℝ) < 1)
  have hden1 : (2 : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [hden1, div_one, hf.isNormalizedAnalytic.taylorCoeffZero_dslope 1] at hc1
  rw [hden1, div_one, div_one, hf.isNormalizedAnalytic.taylorCoeffZero_dslope 1,
    hf.isNormalizedAnalytic.taylorCoeffZero_dslope 2] at hc2
  simpa using norm_feketeSzego_le_of_schwarz_coeffs (m := 1) zero_lt_one hω hc1
    (by dsimp only [ω] at hc2 ⊢; rw [hc2]; push_cast; ring) lam

/-- **Sharp Keogh–Merkes Fekete–Szegö bound on $\mathcal{S}_{1/2}$**:
`‖feketeSzego f lam‖ ≤ max (1 / 2) ‖1 - lam‖`. -/
theorem IsStarlikeOfOrder.norm_feketeSzego_half_le {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f)
    (lam : ℂ) : ‖feketeSzego f lam‖ ≤ max (1 / 2) ‖1 - lam‖ := by
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  set g : ℂ → ℂ := logDerivNormalized f
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos) hfA.differentiableOn
      hf.2.1
  have hg0 : g 0 = 1 := logDerivNormalized_zero f
  have hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g z - 1) * dslope f 0 z = z * deriv (dslope f 0) z :=
    fun z hz ↦ by
      change (logDerivNormalized f z - 1) * dslope f 0 z = z * deriv (dslope f 0) z
      rw [logDerivNormalized_def, add_sub_cancel_left, div_mul_cancel₀ _ (hf.2.1 z hz)]
  obtain ⟨hg1, hg2⟩ := taylorCoeffZero_one_two_of_sub_one_mul_eq_mul_deriv hg_diff
    hfA.differentiableOn_dslope hg0 hfA.dslope_zero hrel
  rw [hfA.taylorCoeffZero_dslope 1] at hg1
  rw [hfA.taylorCoeffZero_dslope 1, hfA.taylorCoeffZero_dslope 2] at hg2
  let ω : ℂ → ℂ := fun z ↦ (g z - 1) / (g z + 1 - 2 * ((1 / 2 : ℝ) : ℂ))
  have hω : IsSchwarzMap ω :=
    ((re_gt_iff_isSchwarzMap_cayley_of_im_zero hg_diff (by rw [hg0, one_re]; norm_num)
      (by rw [hg0, one_im])).mp hf.2.2).congr fun _ _ ↦ by dsimp only [ω]; rw [hg0]; congr 1; ring
  obtain ⟨hc1, hc2⟩ := taylorCoeffZero_cayley_one_two hg_diff hg0 (by norm_num : (1 / 2 : ℝ) < 1)
  have hden1 : (2 : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
  rw [hden1, div_one, hg1] at hc1; rw [hden1, div_one, div_one, hg1, hg2] at hc2
  simpa only [one_div] using norm_feketeSzego_le_of_schwarz_coeffs (m := 2) two_pos hω hc1
    (by dsimp only [ω] at hc2 ⊢; rw [hc2]; push_cast; ring) lam

/-- **Sharp Keogh–Merkes Fekete–Szegö bound on $\mathcal{C}$**:
`‖feketeSzego f lam‖ ≤ max (1 / 3) ‖1 - lam‖`. -/
theorem IsConvexAnalytic.norm_feketeSzego_le {f : ℂ → ℂ} (hf : IsConvexAnalytic f) (lam : ℂ) :
    ‖feketeSzego f lam‖ ≤ max (1 / 3) ‖1 - lam‖ := by
  have hfA := hf.isNormalizedAnalytic
  set h : ℂ → ℂ := deriv f
  set g : ℂ → ℂ := fun z ↦ 1 + z * deriv h z / h z
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := hfA.differentiableOn.deriv isOpen_ball
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := (differentiableOn_const 1).add
    ((differentiableOn_id.mul (hh_diff.deriv isOpen_ball)).div hh_diff
      fun _ hz ↦ hf.deriv_ne_zero hz)
  have hg0 : g 0 = 1 := by simp [g]
  have hrel : ∀ z ∈ Metric.ball (0 : ℂ) 1, (g z - 1) * h z = z * deriv h z := fun z hz ↦ by
    dsimp only [g]; rw [add_sub_cancel_left, div_mul_cancel₀ _ (hf.deriv_ne_zero hz)]
  obtain ⟨hg1, hg2⟩ :=
    taylorCoeffZero_one_two_of_sub_one_mul_eq_mul_deriv hg_diff hh_diff hg0 hfA.deriv_zero hrel
  have hh1_eq : taylorCoeffZero h 1 = 2 * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_one, taylorCoeffZero_two, iteratedDeriv_succ', iteratedDeriv_one]; ring
  have hh2_eq : taylorCoeffZero h 2 = 3 * taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_two, taylorCoeffZero_three, iteratedDeriv_succ' (n := 2)]; ring
  rw [hh1_eq] at hg1; rw [hh1_eq, hh2_eq] at hg2
  let ω : ℂ → ℂ := fun z ↦ (g z - 1) / (g z + 1 - 2 * ((0 : ℝ) : ℂ))
  have hω : IsSchwarzMap ω :=
    ((re_gt_iff_isSchwarzMap_cayley_of_im_zero hg_diff (by rw [hg0, one_re]; norm_num)
      (by rw [hg0, one_im])).mp fun _ hz ↦ hf.re_one_add_mul_deriv_div_pos hz).congr fun _ _ ↦ by
        dsimp only [ω]; rw [hg0]; congr 1; ring
  obtain ⟨hc1, hc2⟩ := taylorCoeffZero_cayley_one_two hg_diff hg0 zero_lt_one
  simpa only [one_div] using norm_feketeSzego_le_of_schwarz_coeffs (m := 3) (by norm_num) hω
    (by dsimp only [ω] at hc1 ⊢; rw [hc1, hg1, ofReal_zero]; ring)
    (by dsimp only [ω] at hc2 ⊢; rw [hc2, hg1, hg2, ofReal_zero]; push_cast; ring) lam

/-- The geometric kernel `z ↦ z / (1 - z)` belongs to `Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem isStarlikeOfOrder_half_div_one_sub :
    IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ z / (1 - z)) := by
  have hk := isStarlikeOfOrder_ruscheweyhKernel (by norm_num : (1 / 2 : ℝ) < 1)
  rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num] at hk
  exact hk.congr fun _ _ ↦ by rw [ruscheweyhKernel_apply, ofReal_one, cpow_neg_one, div_eq_mul_inv]

/-- The geometric kernel `z ↦ z / (1 - z)` belongs to `Complex.IsHalfRealPartAnalytic`. -/
theorem isHalfRealPartAnalytic_div_one_sub :
    IsHalfRealPartAnalytic (fun z : ℂ ↦ z / (1 - z)) :=
  isStarlikeOfOrder_half_div_one_sub.isHalfRealPartAnalytic

/-- The geometric kernel `z ↦ z / (1 - z)` belongs to `Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_div_one_sub : IsConvexAnalytic (fun z : ℂ ↦ z / (1 - z)) := by
  let f : ℂ → ℂ := fun z ↦ z / (1 - z)
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 := fun _ hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hdf : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (((1 - z) ^ 2)⁻¹) z := fun z hz ↦
    ((hasDerivAt_id' z).fun_div (by simpa using (hasDerivAt_id' z).const_sub 1)
      (hne z hz)).congr_deriv (by field_simp [hne z hz]; ring)
  have hdf_eq : Set.EqOn (deriv f) (fun z ↦ ((1 - z) ^ 2)⁻¹) (Metric.ball 0 1) :=
    fun z hz ↦ (hdf z hz).deriv
  have hd2f : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (deriv f) z = 2 * ((1 - z) ^ 3)⁻¹ := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub 1
    have hsq := ((hsub.fun_mul hsub).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ sq _)).congr_deriv (by ring : _ = -2 * (1 - z))
    rw [(hdf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
      (hsq.fun_inv (pow_ne_zero 2 (hne z hz))).deriv]; field_simp [hne z hz]
  rw [isConvexAnalytic_iff, isNormalizedAnalytic_iff]
  refine ⟨⟨fun z hz ↦ (hdf z hz).differentiableAt.differentiableWithinAt, by simp,
      by rw [hdf_eq (mem_ball_self one_pos)]; norm_num⟩,
    fun z hz ↦ by rw [hdf_eq hz]; exact inv_ne_zero (pow_ne_zero 2 (hne z hz)), fun z hz ↦ ?_⟩
  have hcay : 1 + z * deriv (deriv f) z / deriv f z = cayleyCaratheodoryKernel z := by
    rw [hdf_eq hz, hd2f z hz, cayleyCaratheodoryKernel_apply]; field_simp [hne z hz]; ring
  rw [hcay]; exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz

/-- The odd function `z ↦ z / (1 - z ^ 2)` belongs to `Complex.IsHalfRealPartAnalytic`. -/
theorem isHalfRealPartAnalytic_div_one_sub_sq :
    IsHalfRealPartAnalytic (fun z : ℂ ↦ z / (1 - z ^ 2)) := by
  obtain ⟨_, _, hre, hq_d, _, _⟩ := inv_one_sub_sq_props
  let f : ℂ → ℂ := fun z ↦ z * (1 - z ^ 2)⁻¹
  have hdf : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f ((1 - z ^ 2)⁻¹ + z * (2 * z * ((1 - z ^ 2) ^ 2)⁻¹)) z :=
    fun z hz ↦ ((hasDerivAt_id' z).fun_mul (hq_d z hz)).congr_deriv (by ring)
  have hfA : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hdf z hz).differentiableAt.differentiableWithinAt, by simp [f],
      by simpa using (hdf 0 (mem_ball_self one_pos)).deriv⟩
  exact (isHalfRealPartAnalytic_iff_re_div_gt.mpr ⟨hfA, fun z hz hz0 ↦ by
    dsimp only [f]; rw [mul_div_cancel_left₀ _ hz0]; exact hre z hz⟩).congr
    fun _ _ ↦ (div_eq_mul_inv _ _).symm

/-- On `z ↦ z / (1 - z ^ 2)`, `feketeSzego` evaluates to `1` for every `lam : ℂ`. -/
theorem feketeSzego_div_one_sub_sq (lam : ℂ) :
    feketeSzego (fun z : ℂ ↦ z / (1 - z ^ 2)) lam = 1 := by
  obtain ⟨_, _, _, _, hd1, hd2⟩ := inv_one_sub_sq_props
  have hfA := isHalfRealPartAnalytic_div_one_sub_sq.isNormalizedAnalytic
  have hd_eq : Set.EqOn (dslope (fun z : ℂ ↦ z / (1 - z ^ 2)) 0) (fun z ↦ (1 - z ^ 2)⁻¹)
      (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; norm_num
    · rw [hfA.dslope_eq_div hz0, div_div_cancel_left₀ hz0]
  have hev := hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have ha2 : taylorCoeffZero (fun z : ℂ ↦ z / (1 - z ^ 2)) 2 = 0 := by
    rw [← hfA.taylorCoeffZero_dslope 1, taylorCoeffZero_one, hev.deriv_eq, hd1]
  have ha3 : taylorCoeffZero (fun z : ℂ ↦ z / (1 - z ^ 2)) 3 = 1 := by
    rw [← hfA.taylorCoeffZero_dslope 2, taylorCoeffZero_two, hev.iteratedDeriv_eq 2, hd2]; norm_num
  rw [feketeSzego_apply, ha2, ha3]; ring

private lemma hasDerivAt_one_sub_sq_cpow_neg_half {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ (-(1 / 2 : ℂ)))
      (z * ((1 - z ^ 2) ^ (-(1 / 2 : ℂ)) * (1 - z ^ 2)⁻¹)) z := by
  obtain ⟨hsq, hne, _, _, _, _⟩ := inv_one_sub_sq_props
  have hslit : 1 - z ^ 2 ∈ slitPlane :=
    one_sub_mem_slitPlane_iff_slitPlaneOne.mpr (ball_zero_one_subset_slitPlaneOne (hsq z hz))
  have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z :=
    (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ sq _)).const_sub 1 |>.congr_deriv (by ring)
  refine (hsub.cpow_const (c := -(1 / 2 : ℂ)) hslit).congr_deriv ?_
  rw [show -(1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) + (-1 : ℂ) by ring, cpow_add _ _ (hne z hz),
    cpow_neg_one]; ring

/-- The odd binomial function `z ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ))` belongs to
`Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem isStarlikeOfOrder_half_mul_one_sub_sq_cpow :
    IsStarlikeOfOrder (1 / 2) (fun z : ℂ ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ))) := by
  obtain ⟨_, hne, hre, _, _, _⟩ := inv_one_sub_sq_props
  let q : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ (-(1 / 2 : ℂ))
  let f : ℂ → ℂ := fun z ↦ z * q z
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 := fun z hz h0 ↦
    hne z hz ((cpow_eq_zero_iff _ _).mp h0).1
  have hf_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f (q z + z * (z * (q z * (1 - z ^ 2)⁻¹))) z :=
    fun z hz ↦ ((hasDerivAt_id' z).fun_mul (hasDerivAt_one_sub_sq_cpow_neg_half hz)).congr_deriv
      (by dsimp [q]; ring)
  have hf_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) f := isNormalizedHolomorphicOn_iff.mpr
    ⟨fun z hz ↦ (hf_d z hz).differentiableAt.differentiableWithinAt, by simp [f],
      by simpa [q] using (hf_d 0 (mem_ball_self one_pos)).deriv⟩
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf_norm
  have hd_eq : Set.EqOn (dslope f 0) q (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; simp [q]
    · rw [hfA.dslope_eq_div hz0]; exact mul_div_cancel_left₀ _ hz0
  rw [isStarlikeOfOrder_iff]
  refine ⟨hf_norm, fun z hz ↦ hd_eq hz ▸ hq_ne z hz, fun z hz ↦ ?_⟩
  have hlog : logDerivNormalized f z = (1 - z ^ 2)⁻¹ := by
    rw [logDerivNormalized_def, hd_eq hz,
      (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
      (hasDerivAt_one_sub_sq_cpow_neg_half hz).deriv]
    dsimp only [q] at hq_ne ⊢; field_simp [hq_ne z hz, hne z hz]; ring
  rw [hlog]; exact hre z hz

/-- On `z ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ))`, `feketeSzego` evaluates to `1 / 2`. -/
theorem feketeSzego_mul_one_sub_sq_cpow (lam : ℂ) :
    feketeSzego (fun z : ℂ ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ))) lam = 1 / 2 := by
  obtain ⟨_, _, _, hinv_d, _, _⟩ := inv_one_sub_sq_props
  let q : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ (-(1 / 2 : ℂ))
  let f : ℂ → ℂ := fun z ↦ z * q z
  have hfA : IsNormalizedAnalytic f :=
    isNormalizedHolomorphicOn_ball_iff.mp isStarlikeOfOrder_half_mul_one_sub_sq_cpow.1
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd_eq : Set.EqOn (dslope f 0) q (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hfA.dslope_zero]; simp [q]
    · rw [hfA.dslope_eq_div hz0]; exact mul_div_cancel_left₀ _ hz0
  have hev := hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  have hdq_ev : deriv q =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * (q z * (1 - z ^ 2)⁻¹) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) fun _ hz ↦
      (hasDerivAt_one_sub_sq_cpow_neg_half hz).deriv
  have ha2 : taylorCoeffZero f 2 = 0 := by
    rw [← hfA.taylorCoeffZero_dslope 1, taylorCoeffZero_one, hev.deriv_eq,
      (hasDerivAt_one_sub_sq_cpow_neg_half h0).deriv]; simp
  have ha3 : taylorCoeffZero f 3 = 1 / 2 := by
    rw [← hfA.taylorCoeffZero_dslope 2, taylorCoeffZero_two, hev.iteratedDeriv_eq 2,
      iteratedDeriv_succ, iteratedDeriv_one, hdq_ev.deriv_eq,
      ((hasDerivAt_id' (0 : ℂ)).fun_mul
        ((hasDerivAt_one_sub_sq_cpow_neg_half h0).fun_mul (hinv_d 0 h0))).deriv]; simp
  change feketeSzego f lam = 1 / 2; rw [feketeSzego_apply, ha2, ha3]; ring

private lemma hasDerivAt_half_log_add_div_sub {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * Complex.log ((1 + w) / (1 - w))) ((1 - z ^ 2)⁻¹) z := by
  have h1z : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have h1pz : 1 + z ≠ 0 := by
    have hnz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hnz)).ne_zero
  have hslit : (1 + z) / (1 - z) ∈ slitPlane := mem_slitPlane_iff.mpr
    (Or.inl (by simpa [cayleyCaratheodoryKernel_apply] using
      isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz))
  have hcay_d : HasDerivAt (fun w : ℂ ↦ (1 + w) / (1 - w)) (2 * ((1 - z) ^ 2)⁻¹) z :=
    (((hasDerivAt_id' z).const_add 1).fun_div
      (by simpa using (hasDerivAt_id' z).const_sub 1) h1z).congr_deriv (by field_simp [h1z]; ring)
  exact (((hasDerivAt_log hslit).comp z hcay_d).const_mul (1 / 2 : ℂ)).congr_deriv (by
    rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]; field_simp [h1z, h1pz])

/-- The logarithmic extremal `z ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))` belongs to
`Complex.IsConvexAnalytic`. -/
theorem isConvexAnalytic_half_log_add_div_sub :
    IsConvexAnalytic (fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))) := by
  obtain ⟨hsq, hne_sq, _, hinv_d, _, _⟩ := inv_one_sub_sq_props
  let f : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))
  have hdf_eq : Set.EqOn (deriv f) (fun z ↦ (1 - z ^ 2)⁻¹) (Metric.ball 0 1) :=
    fun _ hz ↦ (hasDerivAt_half_log_add_div_sub hz).deriv
  rw [isConvexAnalytic_iff, isNormalizedAnalytic_iff]
  refine ⟨⟨fun _ hz ↦ (hasDerivAt_half_log_add_div_sub hz).differentiableAt.differentiableWithinAt,
      by simp, by rw [hdf_eq (mem_ball_self one_pos)]; norm_num⟩,
    fun z hz ↦ by rw [hdf_eq hz]; exact inv_ne_zero (hne_sq z hz), fun z hz ↦ ?_⟩
  have hd2 : deriv (deriv f) z = 2 * z * ((1 - z ^ 2) ^ 2)⁻¹ := by
    rw [(hdf_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, (hinv_d z hz).deriv]
  have hcay : 1 + z * deriv (deriv f) z / deriv f z = cayleyCaratheodoryKernel (z ^ 2) := by
    rw [hdf_eq hz, hd2, cayleyCaratheodoryKernel_apply]; field_simp [hne_sq z hz]; ring
  rw [hcay]; exact isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hsq z hz)

/-- On `z ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))`, `feketeSzego` evaluates to `1 / 3`. -/
theorem feketeSzego_half_log_add_div_sub (lam : ℂ) :
    feketeSzego (fun z : ℂ ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))) lam = 1 / 3 := by
  obtain ⟨_, _, _, _, hd1, hd2⟩ := inv_one_sub_sq_props
  let f : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))
  have hdf_ev : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 - z ^ 2)⁻¹ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      fun _ hz ↦ (hasDerivAt_half_log_add_div_sub hz).deriv
  have ha2 : taylorCoeffZero f 2 = 0 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ', iteratedDeriv_one, hdf_ev.deriv_eq, hd1]; norm_num
  have ha3 : taylorCoeffZero f 3 = 1 / 3 := by
    rw [taylorCoeffZero_three, iteratedDeriv_succ' (n := 2), hdf_ev.iteratedDeriv_eq 2, hd2]
    norm_num
  change feketeSzego f lam = 1 / 3; rw [feketeSzego_apply, ha2, ha3]; ring

private lemma convex_sSup_pkg (lam : ℂ) :
    (∃ f, IsConvexAnalytic f ∧ ‖feketeSzego f lam‖ = max (1 / 3) ‖1 - lam‖) ∧
      BddAbove ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsConvexAnalytic f}) ∧
      sSup ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsConvexAnalytic f}) = max (1 / 3) ‖1 - lam‖ :=
  sSup_image_eq_max_of_le_of_attained (fun _ hf ↦ hf.norm_feketeSzego_le lam)
    isConvexAnalytic_half_log_add_div_sub (by rw [feketeSzego_half_log_add_div_sub]; norm_num)
    isConvexAnalytic_div_one_sub (by rw [feketeSzego_div_one_sub])

private lemma starlike_half_sSup_pkg (lam : ℂ) :
    (∃ f, IsStarlikeOfOrder (1 / 2) f ∧ ‖feketeSzego f lam‖ = max (1 / 2) ‖1 - lam‖) ∧
      BddAbove ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsStarlikeOfOrder (1 / 2) f}) ∧
      sSup ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsStarlikeOfOrder (1 / 2) f}) =
        max (1 / 2) ‖1 - lam‖ :=
  sSup_image_eq_max_of_le_of_attained (fun _ hf ↦ hf.norm_feketeSzego_half_le lam)
    isStarlikeOfOrder_half_mul_one_sub_sq_cpow (by rw [feketeSzego_mul_one_sub_sq_cpow]; norm_num)
    isStarlikeOfOrder_half_div_one_sub (by rw [feketeSzego_div_one_sub])

private lemma half_re_sSup_pkg (lam : ℂ) :
    (∃ f, IsHalfRealPartAnalytic f ∧ ‖feketeSzego f lam‖ = max 1 ‖1 - lam‖) ∧
      BddAbove ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsHalfRealPartAnalytic f}) ∧
      sSup ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsHalfRealPartAnalytic f}) = max 1 ‖1 - lam‖ :=
  sSup_image_eq_max_of_le_of_attained (fun _ hf ↦ hf.norm_feketeSzego_le lam)
    isHalfRealPartAnalytic_div_one_sub_sq (by rw [feketeSzego_div_one_sub_sq]; norm_num)
    isHalfRealPartAnalytic_div_one_sub (by rw [feketeSzego_div_one_sub])

/-- Attainment of the Keogh–Merkes bound on `Complex.IsConvexAnalytic`. -/
theorem exists_isConvexAnalytic_norm_feketeSzego_eq (lam : ℂ) :
    ∃ f : ℂ → ℂ, IsConvexAnalytic f ∧ ‖feketeSzego f lam‖ = max (1 / 3) ‖1 - lam‖ :=
  (convex_sSup_pkg lam).1

/-- Boundedness above of `{‖feketeSzego f lam‖ | IsConvexAnalytic f}`. -/
theorem bddAbove_norm_feketeSzego_isConvexAnalytic (lam : ℂ) :
    BddAbove ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsConvexAnalytic f}) :=
  (convex_sSup_pkg lam).2.1

/-- **Exact Keogh–Merkes supremum on $\mathcal{C}$**. -/
theorem sSup_norm_feketeSzego_isConvexAnalytic (lam : ℂ) :
    sSup ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsConvexAnalytic f}) = max (1 / 3) ‖1 - lam‖ :=
  (convex_sSup_pkg lam).2.2

/-- Attainment of the Keogh–Merkes bound on `Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem exists_isStarlikeOfOrder_half_norm_feketeSzego_eq (lam : ℂ) :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder (1 / 2) f ∧ ‖feketeSzego f lam‖ = max (1 / 2) ‖1 - lam‖ :=
  (starlike_half_sSup_pkg lam).1

/-- Boundedness above of `{‖feketeSzego f lam‖ | IsStarlikeOfOrder (1 / 2) f}`. -/
theorem bddAbove_norm_feketeSzego_isStarlikeOfOrder_half (lam : ℂ) :
    BddAbove ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsStarlikeOfOrder (1 / 2) f}) :=
  (starlike_half_sSup_pkg lam).2.1

/-- **Exact Keogh–Merkes supremum on $\mathcal{S}_{1/2}$**. -/
theorem sSup_norm_feketeSzego_isStarlikeOfOrder_half (lam : ℂ) :
    sSup ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsStarlikeOfOrder (1 / 2) f}) =
      max (1 / 2) ‖1 - lam‖ :=
  (starlike_half_sSup_pkg lam).2.2

/-- Attainment of the Keogh–Merkes bound on `Complex.IsHalfRealPartAnalytic`. -/
theorem exists_isHalfRealPartAnalytic_norm_feketeSzego_eq (lam : ℂ) :
    ∃ f : ℂ → ℂ, IsHalfRealPartAnalytic f ∧ ‖feketeSzego f lam‖ = max 1 ‖1 - lam‖ :=
  (half_re_sSup_pkg lam).1

/-- Boundedness above of `{‖feketeSzego f lam‖ | IsHalfRealPartAnalytic f}`. -/
theorem bddAbove_norm_feketeSzego_isHalfRealPartAnalytic (lam : ℂ) :
    BddAbove ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsHalfRealPartAnalytic f}) :=
  (half_re_sSup_pkg lam).2.1

/-- **Exact Keogh–Merkes supremum on $\mathcal{A}_{1/2}$**. -/
theorem sSup_norm_feketeSzego_isHalfRealPartAnalytic (lam : ℂ) :
    sSup ((fun f ↦ ‖feketeSzego f lam‖) '' {f | IsHalfRealPartAnalytic f}) = max 1 ‖1 - lam‖ :=
  (half_re_sSup_pkg lam).2.2

end KeoghMerkes

end Complex
