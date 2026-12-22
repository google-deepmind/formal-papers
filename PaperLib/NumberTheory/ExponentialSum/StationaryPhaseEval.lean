module

public import PaperLib.NumberTheory.ExponentialSum.FresnelIntegral

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Quantitative Stationary-Phase Evaluation of 1D Oscillatory Integrals

Quantitative stationary-phase asymptotic evaluations for one-dimensional oscillatory integrals
`∫ t in a..b, stdExp (φ t)` under standard Lean axioms, proved via the Hadamard quadratic change
of variables without invoking the inverse function theorem:
- Uniform half-line Fresnel error bounds of the form `3 / (R + 1)`;
- Quantitative stationary-phase evaluation for `C^5` strictly convex and strictly concave phases
  with an interior stationary point `c ∈ Set.Ioo a b`, explicit constant `3 * C₂ ^ 4`, and
  endpoint plus higher-derivative remainder terms.

## Main declarations

- `CircleMethod.norm_integral_cexp_pi_sq_zero_right_sub_le_inv_add_one`
- `CircleMethod.norm_integral_cexp_pi_sq_left_zero_sub_le_inv_add_one`
- `CircleMethod.norm_integral_stdExp_sub_stationaryPhase_le`
- `CircleMethod.norm_integral_stdExp_sub_stationaryPhase_neg_le`

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace CircleMethod

/-! ### 1. Uniform Half-Line Fresnel Error Bounds -/

section FresnelUniformBounds

/-- Uniform half-line Fresnel error bound on `[0, R]`: for every `R > 0`,
`‖(∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * Real.pi * u ^ 2)) - stdExp (1 / 8) / 2‖
  ≤ 3 / (R + 1)`. -/
theorem norm_integral_cexp_pi_sq_zero_right_sub_le_inv_add_one {R : ℝ} (hR : 0 < R) :
    ‖(∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * Real.pi * (u : ℂ) ^ 2)) -
        stdExp (1 / 8) / 2‖ ≤ 3 / (R + 1) := by
  have hR1 : 0 < R + 1 := by linarith
  rcases le_or_gt R 1 with hle | hgt
  · have h1 : ∀ u ∈ Set.uIoc (0 : ℝ) R,
        ‖Complex.exp (Complex.I * Real.pi * (u : ℂ) ^ 2)‖ ≤ 1 := fun u _ ↦ by
      rw [← stdExp_half_sq, norm_stdExp]
    have hnorm_int :
        ‖∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * Real.pi * (u : ℂ) ^ 2)‖ ≤ R := by
      simpa [abs_of_pos hR] using intervalIntegral.norm_integral_le_of_norm_le_const h1
    have hnorm_half : ‖stdExp (1 / 8) / 2‖ = 1 / 2 := by
      rw [norm_div, norm_stdExp, Complex.norm_ofNat]
    have htri : ‖(∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * Real.pi * (u : ℂ) ^ 2)) -
        stdExp (1 / 8) / 2‖ ≤ R + 1 / 2 :=
      (norm_sub_le _ _).trans (by linarith [hnorm_int, hnorm_half])
    exact htri.trans ((le_div_iff₀ hR1).mpr (by nlinarith))
  · have htail := norm_integral_cexp_pi_sq_zero_right_sub_le hR
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hR3 : R ≤ R ^ 3 := by nlinarith [show 1 ≤ R ^ 2 by nlinarith]
    have hterm1 : 1 / (2 * Real.pi * R) ≤ 1 / (6 * R) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hterm2 : 1 / (2 * Real.pi ^ 2 * R ^ 3) ≤ 1 / (18 * R) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsum : 1 / (2 * Real.pi * R) + 1 / (2 * Real.pi ^ 2 * R ^ 3) ≤ 1 / R := by
      calc _ ≤ 1 / (6 * R) + 1 / (18 * R) := add_le_add hterm1 hterm2
        _ = 2 / (9 * R) := by field_simp [hR.ne']; ring
        _ ≤ 1 / R := (div_le_div_iff₀ (by positivity) hR).mpr (by linarith)
    exact htail.trans (hsum.trans ((div_le_div_iff₀ hR hR1).mpr (by linarith)))

/-- Uniform half-line Fresnel error bound on `[u, 0]`: for every `u < 0`,
`‖(∫ y in u..0, Complex.exp (Complex.I * Real.pi * y ^ 2)) - stdExp (1 / 8) / 2‖
  ≤ 3 / (-u + 1)`. -/
theorem norm_integral_cexp_pi_sq_left_zero_sub_le_inv_add_one {u : ℝ} (hu : u < 0) :
    ‖(∫ y in u..0, Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)) -
        stdExp (1 / 8) / 2‖ ≤ 3 / (-u + 1) := by
  have heq : (∫ y in u..0, Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)) =
      ∫ y in (0 : ℝ)..(-u), Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2) := by
    have h := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦ Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)) (a := u) (b := 0)
    simpa only [Complex.ofReal_neg, neg_sq, neg_zero] using h
  rw [heq]
  exact norm_integral_cexp_pi_sq_zero_right_sub_le_inv_add_one (neg_pos.mpr hu)

end FresnelUniformBounds

/-! ### 2. Parametric Convex-Combination Integrals and Interval Calculus Helpers -/

section ParametricConvexHelpers

private lemma convex_comb_mem_Icc {a b c t θ : ℝ} (hc : c ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : c + θ * (t - c) ∈ Set.Icc a b := by
  rw [show c + θ * (t - c) = (1 - θ) * c + θ * t by ring]
  exact convex_Icc a b hc ht (sub_nonneg.mpr hθ.2) hθ.1 (by ring)

private lemma convex_comb_mem_Ioo_of_mem_Ioo {a b c t θ : ℝ} (hc : c ∈ Set.Ioo a b)
    (ht : t ∈ Set.Ioo a b) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : c + θ * (t - c) ∈ Set.Ioo a b := by
  rw [show c + θ * (t - c) = (1 - θ) * c + θ * t by ring]
  exact convex_Ioo a b hc ht (sub_nonneg.mpr hθ.2) hθ.1 (by ring)

private lemma convex_comb_mem_Ioo_of_Ioo_param {a b c t θ : ℝ} (hc : c ∈ Set.Ioo a b)
    (ht : t ∈ Set.Icc a b) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : c + θ * (t - c) ∈ Set.Ioo a b := by
  have h1 : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [show c + θ * (t - c) = (1 - θ) * c + θ * t by ring]
  exact ⟨by nlinarith [hc.1, ht.1, hθ.1, h1], by nlinarith [hc.2, ht.2, hθ.1, h1]⟩

private lemma continuousOn_parametric_convex {a b c : ℝ} {w f : ℝ → ℝ}
    (hc : c ∈ Set.Icc a b) (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun t ↦ ∫ θ in (0 : ℝ)..1, w θ * f (c + θ * (t - c))) (Set.Icc a b) := by
  have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 * f (c + p.2 * (p.1 - c)))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hw.comp (s := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) continuous_snd.continuousOn
      (fun _ hp ↦ hp.2)).mul
      (hf.comp (by fun_prop) fun p hp ↦ convex_comb_mem_Icc hc hp.1 hp.2)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjoint
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
    (fun t ht ↦ ((hw.mul (hf.comp (by fun_prop) fun θ hθ ↦ convex_comb_mem_Icc hc ht hθ)).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hM (t, θ) ⟨ht, ⟨hθ.1.le, hθ.2⟩⟩)
    (integrableOn_const (by simp)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact continuousOn_const.mul
    (hf.comp (by fun_prop) fun t ht ↦ convex_comb_mem_Icc hc ht ⟨hθ.1.le, hθ.2⟩)

private lemma hasDerivAt_parametric_convex {a b c t₀ : ℝ} {w f f' : ℝ → ℝ}
    (hc : c ∈ Set.Ioo a b) (ht₀ : t₀ ∈ Set.Ioo a b)
    (hw : ContinuousOn w (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    HasDerivAt (fun t ↦ ∫ θ in (0 : ℝ)..1, w θ * f (c + θ * (t - c)))
      (∫ θ in (0 : ℝ)..1, w θ * θ * f' (c + θ * (t₀ - c))) t₀ := by
  have hc_cc : c ∈ Set.Icc a b := ⟨hc.1.le, hc.2.le⟩
  have hjoint' : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 * p.2 * f' (c + p.2 * (p.1 - c)))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    ((hw.comp (s := Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) continuous_snd.continuousOn
      (fun _ hp ↦ hp.2)).mul continuous_snd.continuousOn).mul
      (hf'.comp (by fun_prop) fun p hp ↦ convex_comb_mem_Icc hc_cc hp.1 hp.2)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hjoint'
  have hs : Set.Ioo a b ∈ 𝓝 t₀ := Ioo_mem_nhds ht₀.1 ht₀.2
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t θ ↦ w θ * f (c + θ * (t - c)))
    (F' := fun t θ ↦ w θ * θ * f' (c + θ * (t - c)))
    (bound := fun _ ↦ M) hs ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with t ht
    rw [Set.uIoc_of_le zero_le_one]
    exact ((hw.mul (hf.comp (by fun_prop) fun θ hθ ↦
      convex_comb_mem_Icc hc_cc ⟨ht.1.le, ht.2.le⟩ hθ)).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact (hw.mul (hf.comp (by fun_prop)
      fun θ hθ ↦ convex_comb_mem_Icc hc_cc ⟨ht₀.1.le, ht₀.2.le⟩ hθ)).intervalIntegrable_of_Icc
        zero_le_one
  · rw [Set.uIoc_of_le zero_le_one]
    exact (((hw.mul continuousOn_id).mul (hf'.comp (by fun_prop) fun θ hθ ↦
      convex_comb_mem_Icc hc_cc ⟨ht₀.1.le, ht₀.2.le⟩ hθ)).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine Filter.Eventually.of_forall fun θ hθ x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    exact hM (x, θ) ⟨⟨hx.1.le, hx.2.le⟩, ⟨hθ.1.le, hθ.2⟩⟩
  · refine Filter.Eventually.of_forall fun θ hθ x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    have hlin : HasDerivAt (fun t ↦ c + θ * (t - c)) θ x := by
      simpa using (((hasDerivAt_id x).sub_const c).const_mul θ).const_add c
    exact ((hderiv _ (convex_comb_mem_Ioo_of_mem_Ioo hc hx ⟨hθ.1.le, hθ.2⟩)).comp x
      hlin).const_mul (w θ) |>.congr_deriv (by ring)

private lemma iteratedDerivWithin_Icc_hasDerivAt {φ : ℝ → ℝ} {a b x : ℝ} {n k : ℕ}
    (hcd : ContDiffOn ℝ (n : ℕ) φ (Set.Icc a b)) (hk : k + 1 ≤ n) (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (iteratedDerivWithin k φ (Set.Icc a b))
      (iteratedDerivWithin (k + 1) φ (Set.Icc a b) x) x := by
  have hd := (hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : k < n))
    (uniqueDiffOn_Icc (hx.1.trans hx.2)) x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ] at hd
  exact hd.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private lemma continuousOn_le_of_Ioo {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hbd : ∀ x ∈ Set.Ioo a b, f x ≤ M) :
    ∀ x ∈ Set.Icc a b, f x ≤ M := fun x hx ↦ by
  have hne : (𝓝[Set.Ioo a b] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact hx
  exact le_of_tendsto ((hf x hx).tendsto.mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self))
    (eventually_nhdsWithin_of_forall hbd)

private lemma continuousOn_eq_of_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (heq : ∀ x ∈ Set.Ioo a b, f x = g x) :
    ∀ x ∈ Set.Icc a b, f x = g x := fun x hx ↦ by
  have hne : (𝓝[Set.Ioo a b] x).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact hx
  exact tendsto_nhds_unique
    ((hf x hx).tendsto.mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self))
    (((hg x hx).tendsto.mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self)).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (heq y hy).symm))

private lemma deriv_eq_derivWithin_Icc_of_pos_second {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcd : ContDiffOn ℝ (2 : ℕ) φ (Set.Icc a b))
    (h2 : ∀ t ∈ Set.Icc a b, 0 < iteratedDeriv 2 φ t) :
    (∀ t ∈ Set.Icc a b, deriv φ t = derivWithin φ (Set.Icc a b) t) ∧
      (∀ t ∈ Set.Icc a b, iteratedDeriv 2 φ t = iteratedDerivWithin 2 φ (Set.Icc a b) t) := by
  have hc_w := hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (deriv φ) t := fun t ht ↦
    differentiableAt_of_deriv_ne_zero
      (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using (h2 t ht).ne')
  have heq1 : ∀ t ∈ Set.Icc a b, deriv φ t = derivWithin φ (Set.Icc a b) t := fun t ht ↦ by
    have h2' : Tendsto (deriv φ) (𝓝[Set.Ioo a b] t) (𝓝 (derivWithin φ (Set.Icc a b) t)) := by
      refine ((hc_w t ht).tendsto.mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    have hne : (𝓝[Set.Ioo a b] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]; exact ht
    exact tendsto_nhds_unique
      ((hdiff t ht).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioo a b))) h2'
  have heq2 : ∀ t ∈ Set.Icc a b,
      iteratedDeriv 2 φ t = iteratedDerivWithin 2 φ (Set.Icc a b) t := fun t ht ↦ by
    have hhas : HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hdiff t ht).hasDerivAt
    have hdw2 : HasDerivWithinAt (derivWithin φ (Set.Icc a b))
        (iteratedDerivWithin 2 φ (Set.Icc a b) t) (Set.Icc a b) t := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (((hcd.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)) t
        ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv (Set.Icc a b)
      (hhas.hasDerivWithinAt.congr (fun x hx ↦ (heq1 x hx).symm) (heq1 t ht).symm) hdw2
  exact ⟨heq1, heq2⟩

private lemma deriv_bounds_of_second_bounds {φ : ℝ → ℝ} {a b c lam₂ C₂ : ℝ}
    (hac : a < c) (hcb : c < b) (hcd : ContDiffOn ℝ (2 : ℕ) φ (Set.Icc a b))
    (hstat : deriv φ c = 0) (hlam₂ : 0 < lam₂)
    (h2 : ∀ t ∈ Set.Icc a b, lam₂ ≤ iteratedDeriv 2 φ t ∧ iteratedDeriv 2 φ t ≤ C₂ * lam₂) :
    ∀ t ∈ Set.Icc a b,
      (c ≤ t → lam₂ * (t - c) ≤ deriv φ t ∧ deriv φ t ≤ C₂ * lam₂ * (t - c)) ∧
      (t ≤ c → lam₂ * (c - t) ≤ -deriv φ t ∧ -deriv φ t ≤ C₂ * lam₂ * (c - t)) := by
  have hab : a < b := hac.trans hcb
  obtain ⟨heq1, heq2⟩ := deriv_eq_derivWithin_Icc_of_pos_second hab hcd
    fun t ht ↦ lt_of_lt_of_le hlam₂ (h2 t ht).1
  have hc_d : ContinuousOn (deriv φ) (Set.Icc a b) :=
    (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).congr heq1
  have hhas_d : ∀ t ∈ Set.Ioo a b, HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := fun t ht ↦ by
    have h := iteratedDerivWithin_Icc_hasDerivAt (n := 2) hcd (k := 1) (by omega) ht
    rw [iteratedDerivWithin_one, ← heq2 t ⟨ht.1.le, ht.2.le⟩] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact heq1 x ⟨hx.1.le, hx.2.le⟩
  have hseg : ∀ {x y : ℝ}, a ≤ x → x < y → y ≤ b →
      lam₂ * (y - x) ≤ deriv φ y - deriv φ x ∧ deriv φ y - deriv φ x ≤ C₂ * lam₂ * (y - x) := by
    intro x y hax hxy hyb
    have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hax hyb
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv φ) (iteratedDeriv 2 φ) hxy
      (hc_d.mono hsub) (fun z hz ↦ hhas_d z ⟨hax.trans_lt hz.1, hz.2.trans_le hyb⟩)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    rw [eq_div_iff hpos.ne'] at hslope
    have hξm := h2 ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)
    exact ⟨by rw [← hslope]; exact mul_le_mul_of_nonneg_right hξm.1 hpos.le,
      by rw [← hslope]; exact mul_le_mul_of_nonneg_right hξm.2 hpos.le⟩
  intro t ht; constructor
  · intro hct; rcases hct.eq_or_lt with rfl | hlt
    · simp [hstat]
    · simpa [hstat] using hseg hac.le hlt ht.2
  · intro htc; rcases htc.eq_or_lt with rfl | hlt
    · simp [hstat]
    · simpa [hstat] using hseg ht.1 hlt hcb.le

end ParametricConvexHelpers

/-! ### 3. Hadamard Quadratic Quotient and Change-of-Variables Bounds -/

section HadamardChangeOfVariables

private lemma integral_two_one_sub_pow (k : ℕ) :
    ∫ θ in (0 : ℝ)..1, (2 : ℝ) * ((1 - θ) * θ ^ k) =
      2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (2 / ((k : ℝ) + 1)) * x ^ (k + 1) -
        (2 / ((k : ℝ) + 2)) * x ^ (k + 2)) (2 * ((1 - θ) * θ ^ k)) θ := fun θ _ ↦ by
    have h1 := ((hasDerivAt_id θ).pow (k + 1)).const_mul (2 / ((k : ℝ) + 1))
    have h2 := ((hasDerivAt_id θ).pow (k + 2)).const_mul (2 / ((k : ℝ) + 2))
    refine (h1.sub h2).congr_deriv ?_
    simp only [Nat.add_sub_cancel, id_eq, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [show k + 2 - 1 = k + 1 by omega]
    field_simp [hk1, hk2]; ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (2 : ℝ) * ((1 - θ) * θ ^ k)) volume 0 1 :=
    (by fun_prop : Continuous fun θ : ℝ ↦ (2 : ℝ) * ((1 - θ) * θ ^ k)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
  field_simp [hk1, hk2]; ring

private lemma ibp_zero_one {u u' v v' : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1)) (hv : ContinuousOn v (Set.Icc (0 : ℝ) 1))
    (hdu : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' θ) θ)
    (hdv : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' θ) θ)
    (hu' : IntervalIntegrable u' volume 0 1) (hv' : IntervalIntegrable v' volume 0 1) :
    (∫ θ in (0 : ℝ)..1, u' θ * v θ) + (∫ θ in (0 : ℝ)..1, u θ * v' θ) =
      u 1 * v 1 - u 0 * v 0 := by
  have h := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (by rw [Set.uIcc_of_le zero_le_one]; exact hu)
    (by rw [Set.uIcc_of_le zero_le_one]; exact hv)
    (fun θ hθ ↦ by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hθ; exact hdu θ hθ)
    (fun θ hθ ↦ by rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hθ; exact hdv θ hθ)
    hu' hv'
  rw [intervalIntegral.integral_add
    (hu'.mul_continuousOn (by rw [Set.uIcc_of_le zero_le_one]; exact hv))
    (hv'.continuousOn_mul (by rw [Set.uIcc_of_le zero_le_one]; exact hu))] at h
  exact h

private noncomputable def hadamardHk (φ : ℝ → ℝ) (a b c : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..1,
    (1 - θ) * θ ^ k * iteratedDerivWithin (k + 2) φ (Set.Icc a b) (c + θ * (t - c))

private lemma hadamardHk_continuousOn {φ : ℝ → ℝ} {a b c : ℝ} {n k : ℕ}
    (hac : a < c) (hcb : c < b) (hcd : ContDiffOn ℝ (n : ℕ) φ (Set.Icc a b)) (hk : k + 2 ≤ n) :
    ContinuousOn (hadamardHk φ a b c k) (Set.Icc a b) :=
  continuousOn_const.mul (continuousOn_parametric_convex ⟨hac.le, hcb.le⟩ (by fun_prop)
    (hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc (hac.trans hcb))))

private lemma hadamardHk_hasDerivAt {φ : ℝ → ℝ} {a b c t : ℝ} {n k : ℕ}
    (hac : a < c) (hcb : c < b) (hcd : ContDiffOn ℝ (n : ℕ) φ (Set.Icc a b)) (hk : k + 3 ≤ n)
    (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (hadamardHk φ a b c k) (hadamardHk φ a b c (k + 1) t) t := by
  have hab : a < b := hac.trans hcb
  refine ((hasDerivAt_parametric_convex ⟨hac, hcb⟩ ht (by fun_prop)
    (hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast (by omega : k + 2 ≤ n))
      (uniqueDiffOn_Icc hab))
    (hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Icc hab))
    fun x hx ↦ iteratedDerivWithin_Icc_hasDerivAt hcd (k := k + 2) (by omega) hx).const_mul
    2).congr_deriv ?_
  dsimp only [hadamardHk]; congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by ring

private lemma hadamardH_taylor_identity {φ : ℝ → ℝ} {a b c t : ℝ}
    (hac : a < c) (hcb : c < b) (hcd : ContDiffOn ℝ (2 : ℕ) φ (Set.Icc a b))
    (hstat : derivWithin φ (Set.Icc a b) c = 0) (ht : t ∈ Set.Icc a b) :
    φ t - φ c = (1 / 2 : ℝ) * (t - c) ^ 2 * hadamardHk φ a b c 0 t := by
  have hab : a < b := hac.trans hcb
  have hmaps : MapsTo (fun θ : ℝ ↦ c + θ * (t - c)) (Set.Icc (0 : ℝ) 1) (Set.Icc a b) :=
    fun θ hθ ↦ convex_comb_mem_Icc ⟨hac.le, hcb.le⟩ ht hθ
  have hg1_cont : ContinuousOn
      (fun θ ↦ (t - c) * iteratedDerivWithin 1 φ (Set.Icc a b) (c + θ * (t - c)))
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      ((hcd.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) (uniqueDiffOn_Icc hab)).comp
        (by fun_prop) hmaps)
  have hg2_cont : ContinuousOn
      (fun θ ↦ (t - c) ^ 2 * iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c)))
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      ((hcd.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Icc hab)).comp
        (by fun_prop) hmaps)
  have hlin : ∀ θ : ℝ, HasDerivAt (fun x : ℝ ↦ c + x * (t - c)) (t - c) θ := fun θ ↦ by
    simpa using ((hasDerivAt_id θ).mul_const (t - c)).const_add c
  have hftc : (∫ θ in (0 : ℝ)..1,
      (t - c) * iteratedDerivWithin 1 φ (Set.Icc a b) (c + θ * (t - c))) = φ t - φ c := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun θ ↦ (t - c) * iteratedDerivWithin 1 φ (Set.Icc a b) (c + θ * (t - c)))
      zero_le_one (hcd.continuousOn.comp (by fun_prop) hmaps)
      (fun θ hθ ↦ by
        have h0 := iteratedDerivWithin_Icc_hasDerivAt (n := 2) hcd (k := 0) (by omega)
          (convex_comb_mem_Ioo_of_Ioo_param ⟨hac, hcb⟩ ht hθ)
        rw [iteratedDerivWithin_zero, zero_add] at h0
        exact (h0.comp θ (hlin θ)).congr_deriv (mul_comm _ _))
      (hg1_cont.intervalIntegrable_of_Icc zero_le_one)
    simpa using h
  have hibp := ibp_zero_one (u' := fun _ ↦ (-1 : ℝ))
    (by fun_prop : ContinuousOn (fun θ : ℝ ↦ 1 - θ) _) hg1_cont
    (fun θ _ ↦ ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).congr_deriv (by simp))
    (fun θ hθ ↦ by
      have h1 := iteratedDerivWithin_Icc_hasDerivAt (n := 2) hcd (k := 1) (by omega)
        (convex_comb_mem_Ioo_of_Ioo_param ⟨hac, hcb⟩ ht hθ)
      exact ((h1.comp θ (hlin θ)).const_mul (t - c)).congr_deriv (by
        simp only [Nat.reduceAdd]; ring))
    intervalIntegrable_const (hg2_cont.intervalIntegrable_of_Icc zero_le_one)
  have hbdry : (1 - (1 : ℝ)) *
        ((t - c) * iteratedDerivWithin 1 φ (Set.Icc a b) (c + 1 * (t - c))) -
      (1 - (0 : ℝ)) *
        ((t - c) * iteratedDerivWithin 1 φ (Set.Icc a b) (c + 0 * (t - c))) = 0 := by
    simp [iteratedDerivWithin_one, hstat]
  rw [hbdry] at hibp
  have hneg : (∫ θ in (0 : ℝ)..1,
      (-1 : ℝ) * ((t - c) * iteratedDerivWithin 1 φ (Set.Icc a b) (c + θ * (t - c)))) =
      -(φ t - φ c) := by
    simp only [neg_one_mul, intervalIntegral.integral_neg, hftc]
  have hmul : (∫ θ in (0 : ℝ)..1,
      (1 - θ) * ((t - c) ^ 2 * iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c)))) =
      (1 / 2 : ℝ) * (t - c) ^ 2 * hadamardHk φ a b c 0 t := by
    dsimp only [hadamardHk]; simp only [pow_zero, mul_one, zero_add]
    rw [show (1 / 2 : ℝ) * (t - c) ^ 2 * (2 * ∫ θ in (0 : ℝ)..1,
        (1 - θ) * iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c))) =
        (t - c) ^ 2 * ∫ θ in (0 : ℝ)..1,
        (1 - θ) * iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c)) by ring,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext θ; ring
  linarith

private lemma hadamardH₁_mul_sub_bound {φ : ℝ → ℝ} {a b c t lam₂ C₂ : ℝ}
    (hac : a < c) (hcb : c < b) (hcd : ContDiffOn ℝ (3 : ℕ) φ (Set.Icc a b))
    (hlam₂ : 0 < lam₂)
    (h2w : ∀ x ∈ Set.Icc a b,
      lam₂ ≤ iteratedDerivWithin 2 φ (Set.Icc a b) x ∧
      iteratedDerivWithin 2 φ (Set.Icc a b) x ≤ C₂ * lam₂)
    (ht : t ∈ Set.Icc a b) :
    |(t - c) * hadamardHk φ a b c 1 t| ≤ 2 * C₂ * lam₂ := by
  have hab : a < b := hac.trans hcb
  have hmaps : MapsTo (fun θ : ℝ ↦ c + θ * (t - c)) (Set.Icc (0 : ℝ) 1) (Set.Icc a b) :=
    fun θ hθ ↦ convex_comb_mem_Icc ⟨hac.le, hcb.le⟩ ht hθ
  have hg2_cont : ContinuousOn
      (fun θ ↦ iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c))) (Set.Icc (0 : ℝ) 1) :=
    (hcd.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Icc hab)).comp
      (by fun_prop) hmaps
  have hg3_cont : ContinuousOn
      (fun θ ↦ (t - c) * iteratedDerivWithin 3 φ (Set.Icc a b) (c + θ * (t - c)))
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      ((hcd.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) (uniqueDiffOn_Icc hab)).comp
        (by fun_prop) hmaps)
  have hibp := ibp_zero_one
    (v' := fun θ ↦ (t - c) * iteratedDerivWithin 3 φ (Set.Icc a b) (c + θ * (t - c)))
    (by fun_prop : ContinuousOn (fun θ : ℝ ↦ 2 * ((1 - θ) * θ)) _) hg2_cont
    (fun θ _ ↦ ((((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).mul
      (hasDerivAt_id θ)).const_mul 2).congr_deriv (by simp; ring))
    (fun θ hθ ↦ by
      have h2 := iteratedDerivWithin_Icc_hasDerivAt (n := 3) hcd (k := 2) (by omega)
        (convex_comb_mem_Ioo_of_Ioo_param ⟨hac, hcb⟩ ht hθ)
      simp only [Nat.reduceAdd] at h2
      have hlin : HasDerivAt (fun x : ℝ ↦ c + x * (t - c)) (t - c) θ := by
        simpa using ((hasDerivAt_id θ).mul_const (t - c)).const_add c
      exact (h2.comp θ hlin).congr_deriv (mul_comm _ _))
    ((by fun_prop : Continuous fun θ : ℝ ↦ 2 - 4 * θ).intervalIntegrable 0 1)
    (hg3_cont.intervalIntegrable_of_Icc zero_le_one)
  have hbdry : (2 * ((1 - (1 : ℝ)) * 1)) *
        iteratedDerivWithin 2 φ (Set.Icc a b) (c + 1 * (t - c)) -
      (2 * ((1 - (0 : ℝ)) * 0)) *
        iteratedDerivWithin 2 φ (Set.Icc a b) (c + 0 * (t - c)) = 0 := by ring
  rw [hbdry] at hibp
  have hident : (t - c) * hadamardHk φ a b c 1 t =
      -∫ θ in (0 : ℝ)..1,
        (2 - 4 * θ) * iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c)) := by
    have hrew : (t - c) * hadamardHk φ a b c 1 t =
        ∫ θ in (0 : ℝ)..1, 2 * ((1 - θ) * θ) *
          ((t - c) * iteratedDerivWithin 3 φ (Set.Icc a b) (c + θ * (t - c))) := by
      dsimp only [hadamardHk]; simp only [pow_one, Nat.reduceAdd]
      rw [show (t - c) * (2 * ∫ θ in (0 : ℝ)..1,
          (1 - θ) * θ * iteratedDerivWithin 3 φ (Set.Icc a b) (c + θ * (t - c))) =
          (2 * (t - c)) * ∫ θ in (0 : ℝ)..1,
          (1 - θ) * θ * iteratedDerivWithin 3 φ (Set.Icc a b) (c + θ * (t - c)) by ring,
        ← intervalIntegral.integral_const_mul]
      congr 1; ext θ; ring
    linarith
  rw [hident, abs_neg]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖(2 - 4 * θ) * iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c))‖ ≤
        2 * C₂ * lam₂ := fun θ hθ ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hθ
    have h2b := h2w _ (hmaps ⟨hθ.1.le, hθ.2⟩)
    have h2abs : |iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c))| ≤ C₂ * lam₂ := by
      rw [abs_of_nonneg (hlam₂.le.trans h2b.1)]; exact h2b.2
    have hwabs : |2 - 4 * θ| ≤ 2 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hwabs h2abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hpt

private lemma hadamardHk_abs_bound {φ : ℝ → ℝ} {a b c t M : ℝ} {n k : ℕ}
    (hac : a < c) (hcb : c < b) (hcd : ContDiffOn ℝ (n : ℕ) φ (Set.Icc a b)) (hk : k + 2 ≤ n)
    (hbd : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (k + 2) φ (Set.Icc a b) x| ≤ M)
    (ht : t ∈ Set.Icc a b) :
    |hadamardHk φ a b c k t| ≤ 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * M := by
  have hmaps : MapsTo (fun θ : ℝ ↦ c + θ * (t - c)) (Set.Icc (0 : ℝ) 1) (Set.Icc a b) :=
    fun θ hθ ↦ convex_comb_mem_Icc ⟨hac.le, hcb.le⟩ ht hθ
  have hf_cont : ContinuousOn (iteratedDerivWithin (k + 2) φ (Set.Icc a b)) (Set.Icc a b) :=
    hcd.continuousOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc (hac.trans hcb))
  have hw_cont : ContinuousOn (fun θ : ℝ ↦ (1 - θ) * θ ^ k) (Set.Icc (0 : ℝ) 1) := by fun_prop
  have hint_l : IntervalIntegrable
      (fun θ ↦ 2 * ((1 - θ) * θ ^ k *
        iteratedDerivWithin (k + 2) φ (Set.Icc a b) (c + θ * (t - c)))) volume 0 1 :=
    (continuousOn_const.mul
      (hw_cont.mul (hf_cont.comp (by fun_prop) hmaps))).intervalIntegrable_of_Icc zero_le_one
  have hint_r : IntervalIntegrable (fun θ ↦ 2 * ((1 - θ) * θ ^ k) * M) volume 0 1 :=
    ((continuousOn_const.mul hw_cont).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  dsimp only [hadamardHk]
  rw [← intervalIntegral.integral_const_mul, ← integral_two_one_sub_pow k,
    ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hint_l.abs hint_r fun θ hθ ↦ ?_)
  have hw_nn : 0 ≤ (1 - θ) * θ ^ k := mul_nonneg (sub_nonneg.mpr hθ.2) (pow_nonneg hθ.1 k)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg hw_nn]
  calc 2 * ((1 - θ) * θ ^ k *
        |iteratedDerivWithin (k + 2) φ (Set.Icc a b) (c + θ * (t - c))|)
      = 2 * ((1 - θ) * θ ^ k) *
          |iteratedDerivWithin (k + 2) φ (Set.Icc a b) (c + θ * (t - c))| := by ring
    _ ≤ 2 * ((1 - θ) * θ ^ k) * M :=
        mul_le_mul_of_nonneg_left (hbd _ (hmaps hθ)) (by positivity)

private lemma hadamard_sv_pointwise_bounds {L lam₂ C₂ lam₃ lam₄ lam₅ tc H H₁ H₂ H₃ : ℝ}
    (hL : 0 ≤ L) (hlam₂ : 0 < lam₂) (hC₂ : 1 ≤ C₂)
    (hlam₃ : 0 ≤ lam₃) (hlam₄ : 0 ≤ lam₄) (hlam₅ : 0 ≤ lam₅)
    (htc : |tc| ≤ L) (hH : lam₂ ≤ H) (hH₁ : |H₁| ≤ lam₃ / 3) (hH₂ : |H₂| ≤ lam₄ / 6)
    (hH₃ : |H₃| ≤ lam₅ / 10) (htcH₁ : |tc * H₁| ≤ 2 * C₂ * lam₂) :
    let s := Real.sqrt H
    let s₁ := H₁ / (2 * s)
    let s₂ := H₂ / (2 * s) - H₁ ^ 2 / (4 * s ^ 3)
    let s₃ := H₃ / (2 * s) - 3 * H₁ * H₂ / (4 * s ^ 3) + 3 * H₁ ^ 3 / (8 * s ^ 5)
    |s₁| ≤ lam₃ / (6 * Real.sqrt lam₂) ∧
    |2 * s₁ + tc * s₂| ≤ C₂ * (lam₃ + L * lam₄) / (2 * Real.sqrt lam₂) ∧
    |3 * s₂ + tc * s₃| ≤ C₂ * (lam₄ + L * lam₅) / (2 * Real.sqrt lam₂) +
      C₂ * lam₃ ^ 2 / (6 * (lam₂ * Real.sqrt lam₂)) := by
  intro s s₁ s₂ s₃
  have hsq_pos : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂
  have hsq2 : Real.sqrt lam₂ ^ 2 = lam₂ := Real.sq_sqrt hlam₂.le
  have hs_lb : Real.sqrt lam₂ ≤ s := Real.sqrt_le_sqrt hH
  have hs_pos : 0 < s := lt_of_lt_of_le hsq_pos hs_lb
  have hs1_inv : (2 * s)⁻¹ ≤ (2 * Real.sqrt lam₂)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have hs3_inv : (4 * s ^ 3)⁻¹ ≤ (4 * (lam₂ * Real.sqrt lam₂))⁻¹ := inv_anti₀ (by positivity) (by
    have hpow := pow_le_pow_left₀ hsq_pos.le hs_lb 3
    have hcube : lam₂ * Real.sqrt lam₂ = Real.sqrt lam₂ ^ 3 := by
      calc lam₂ * Real.sqrt lam₂ = Real.sqrt lam₂ ^ 2 * Real.sqrt lam₂ := by rw [hsq2]
        _ = Real.sqrt lam₂ ^ 3 := by ring
    linarith)
  have hs5_inv : (8 * s ^ 5)⁻¹ ≤ (8 * (lam₂ ^ 2 * Real.sqrt lam₂))⁻¹ :=
    inv_anti₀ (by positivity) (by
      have hpow := pow_le_pow_left₀ hsq_pos.le hs_lb 5
      have hfive : lam₂ ^ 2 * Real.sqrt lam₂ = Real.sqrt lam₂ ^ 5 := by
        calc lam₂ ^ 2 * Real.sqrt lam₂ = (Real.sqrt lam₂ ^ 2) ^ 2 * Real.sqrt lam₂ := by rw [hsq2]
          _ = Real.sqrt lam₂ ^ 5 := by ring
      linarith)
  have hH₁_sq : |H₁| ^ 2 ≤ (lam₃ / 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hH₁ 2
  have hs₁_ub : |s₁| ≤ lam₃ / (6 * Real.sqrt lam₂) := by
    dsimp only [s₁]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s), div_eq_mul_inv]
    exact (mul_le_mul hH₁ hs1_inv (by positivity) (by positivity)).trans_eq (by ring)
  have h_2s1 : |2 * s₁| ≤ lam₃ / (3 * Real.sqrt lam₂) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hs₁_ub (by positivity)).trans_eq (by ring)
  have h_tcH2 : |tc * (H₂ / (2 * s))| ≤ L * lam₄ / (12 * Real.sqrt lam₂) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * s), div_eq_mul_inv]
    exact (mul_le_mul htc (mul_le_mul hH₂ hs1_inv (by positivity) (by positivity))
      (by positivity) hL).trans_eq (by ring)
  have h_tcH1sq : |tc * (H₁ ^ 2 / (4 * s ^ 3))| ≤ C₂ * lam₃ / (6 * Real.sqrt lam₂) := by
    rw [show tc * (H₁ ^ 2 / (4 * s ^ 3)) = (tc * H₁) * H₁ * (4 * s ^ 3)⁻¹ by ring,
      abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4 * s ^ 3)⁻¹)]
    calc _ ≤ (2 * C₂ * lam₂) * (lam₃ / 3) * (4 * (lam₂ * Real.sqrt lam₂))⁻¹ :=
          mul_le_mul (mul_le_mul htcH₁ hH₁ (abs_nonneg _) (by positivity)) hs3_inv
            (by positivity) (by positivity)
      _ = C₂ * lam₃ / (6 * Real.sqrt lam₂) := by field_simp [hlam₂.ne', hsq_pos.ne']; ring
  have hv₂_ub : |2 * s₁ + tc * s₂| ≤ C₂ * (lam₃ + L * lam₄) / (2 * Real.sqrt lam₂) := by
    rw [show 2 * s₁ + tc * s₂ =
        2 * s₁ + tc * (H₂ / (2 * s)) - tc * (H₁ ^ 2 / (4 * s ^ 3)) by dsimp only [s₂]; ring]
    calc _ ≤ lam₃ / (3 * Real.sqrt lam₂) + L * lam₄ / (12 * Real.sqrt lam₂) +
            C₂ * lam₃ / (6 * Real.sqrt lam₂) :=
          ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
      _ = ((4 + 2 * C₂) * lam₃ + L * lam₄) / (12 * Real.sqrt lam₂) := by ring
      _ ≤ (6 * C₂ * lam₃ + 6 * C₂ * (L * lam₄)) / (12 * Real.sqrt lam₂) :=
          div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hL hlam₄]) (by positivity)
      _ = C₂ * (lam₃ + L * lam₄) / (2 * Real.sqrt lam₂) := by ring
  have h3_1 : |3 * (H₂ / (2 * s))| ≤ lam₄ / (4 * Real.sqrt lam₂) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3), abs_div,
      abs_of_pos (by positivity : 0 < 2 * s), div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hH₂ hs1_inv (by positivity) (by positivity))
      (by positivity)).trans_eq (by ring)
  have h3_2 : |3 * (H₁ ^ 2 / (4 * s ^ 3))| ≤ lam₃ ^ 2 / (12 * (lam₂ * Real.sqrt lam₂)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3), abs_div, abs_pow,
      abs_of_pos (by positivity : 0 < 4 * s ^ 3), div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hH₁_sq hs3_inv (by positivity) (by positivity))
      (by positivity)).trans_eq (by ring)
  have h3_3 : |tc * (H₃ / (2 * s))| ≤ L * lam₅ / (20 * Real.sqrt lam₂) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * s), div_eq_mul_inv]
    exact (mul_le_mul htc (mul_le_mul hH₃ hs1_inv (by positivity) (by positivity))
      (by positivity) hL).trans_eq (by ring)
  have h3_4 : |tc * (3 * H₁ * H₂ / (4 * s ^ 3))| ≤ C₂ * lam₄ / (4 * Real.sqrt lam₂) := by
    rw [show tc * (3 * H₁ * H₂ / (4 * s ^ 3)) = 3 * (tc * H₁) * H₂ * (4 * s ^ 3)⁻¹ by ring,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3),
      abs_of_pos (by positivity : 0 < (4 * s ^ 3)⁻¹)]
    calc _ ≤ 3 * (2 * C₂ * lam₂) * (lam₄ / 6) * (4 * (lam₂ * Real.sqrt lam₂))⁻¹ :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htcH₁ (by positivity)) hH₂
            (abs_nonneg _) (by positivity)) hs3_inv (by positivity) (by positivity)
      _ = C₂ * lam₄ / (4 * Real.sqrt lam₂) := by field_simp [hlam₂.ne', hsq_pos.ne']; ring
  have h3_5 : |tc * (3 * H₁ ^ 3 / (8 * s ^ 5))| ≤
      C₂ * lam₃ ^ 2 / (12 * (lam₂ * Real.sqrt lam₂)) := by
    rw [show tc * (3 * H₁ ^ 3 / (8 * s ^ 5)) = 3 * (tc * H₁) * H₁ ^ 2 * (8 * s ^ 5)⁻¹ by ring,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3), abs_pow,
      abs_of_pos (by positivity : 0 < (8 * s ^ 5)⁻¹)]
    calc _ ≤ 3 * (2 * C₂ * lam₂) * (lam₃ / 3) ^ 2 * (8 * (lam₂ ^ 2 * Real.sqrt lam₂))⁻¹ :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htcH₁ (by positivity)) hH₁_sq
            (by positivity) (by positivity)) hs5_inv (by positivity) (by positivity)
      _ = C₂ * lam₃ ^ 2 / (12 * (lam₂ * Real.sqrt lam₂)) := by
          field_simp [hlam₂.ne', hsq_pos.ne']; ring
  have hv₃_ub : |3 * s₂ + tc * s₃| ≤ C₂ * (lam₄ + L * lam₅) / (2 * Real.sqrt lam₂) +
      C₂ * lam₃ ^ 2 / (6 * (lam₂ * Real.sqrt lam₂)) := by
    rw [show 3 * s₂ + tc * s₃ = 3 * (H₂ / (2 * s)) - 3 * (H₁ ^ 2 / (4 * s ^ 3)) +
        tc * (H₃ / (2 * s)) - tc * (3 * H₁ * H₂ / (4 * s ^ 3)) +
        tc * (3 * H₁ ^ 3 / (8 * s ^ 5)) by dsimp only [s₂, s₃]; ring]
    have htri : |3 * (H₂ / (2 * s)) - 3 * (H₁ ^ 2 / (4 * s ^ 3)) +
        tc * (H₃ / (2 * s)) - tc * (3 * H₁ * H₂ / (4 * s ^ 3)) +
        tc * (3 * H₁ ^ 3 / (8 * s ^ 5))| ≤
        |3 * (H₂ / (2 * s))| + |3 * (H₁ ^ 2 / (4 * s ^ 3))| +
        |tc * (H₃ / (2 * s))| + |tc * (3 * H₁ * H₂ / (4 * s ^ 3))| +
        |tc * (3 * H₁ ^ 3 / (8 * s ^ 5))| := by
      calc _ ≤ |3 * (H₂ / (2 * s)) - 3 * (H₁ ^ 2 / (4 * s ^ 3)) +
              tc * (H₃ / (2 * s)) - tc * (3 * H₁ * H₂ / (4 * s ^ 3))| +
              |tc * (3 * H₁ ^ 3 / (8 * s ^ 5))| := abs_add_le _ _
        _ ≤ |3 * (H₂ / (2 * s)) - 3 * (H₁ ^ 2 / (4 * s ^ 3)) +
              tc * (H₃ / (2 * s))| + |tc * (3 * H₁ * H₂ / (4 * s ^ 3))| +
              |tc * (3 * H₁ ^ 3 / (8 * s ^ 5))| := add_le_add (abs_sub _ _) le_rfl
        _ ≤ |3 * (H₂ / (2 * s)) - 3 * (H₁ ^ 2 / (4 * s ^ 3))| +
              |tc * (H₃ / (2 * s))| + |tc * (3 * H₁ * H₂ / (4 * s ^ 3))| +
              |tc * (3 * H₁ ^ 3 / (8 * s ^ 5))| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ _ := add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
    have hp1 : lam₄ / (4 * Real.sqrt lam₂) + L * lam₅ / (20 * Real.sqrt lam₂) +
        C₂ * lam₄ / (4 * Real.sqrt lam₂) ≤ C₂ * (lam₄ + L * lam₅) / (2 * Real.sqrt lam₂) := by
      calc lam₄ / (4 * Real.sqrt lam₂) + L * lam₅ / (20 * Real.sqrt lam₂) +
              C₂ * lam₄ / (4 * Real.sqrt lam₂)
          = ((5 + 5 * C₂) * lam₄ + L * lam₅) / (20 * Real.sqrt lam₂) := by ring
        _ ≤ (10 * C₂ * lam₄ + 10 * C₂ * (L * lam₅)) / (20 * Real.sqrt lam₂) :=
            div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hL hlam₅]) (by positivity)
        _ = C₂ * (lam₄ + L * lam₅) / (2 * Real.sqrt lam₂) := by ring
    have hp2 : lam₃ ^ 2 / (12 * (lam₂ * Real.sqrt lam₂)) +
        C₂ * lam₃ ^ 2 / (12 * (lam₂ * Real.sqrt lam₂)) ≤
        C₂ * lam₃ ^ 2 / (6 * (lam₂ * Real.sqrt lam₂)) := by
      calc lam₃ ^ 2 / (12 * (lam₂ * Real.sqrt lam₂)) +
              C₂ * lam₃ ^ 2 / (12 * (lam₂ * Real.sqrt lam₂))
          = ((1 + C₂) * lam₃ ^ 2) / (12 * (lam₂ * Real.sqrt lam₂)) := by ring
        _ ≤ (2 * C₂ * lam₃ ^ 2) / (12 * (lam₂ * Real.sqrt lam₂)) :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg lam₃]) (by positivity)
        _ = C₂ * lam₃ ^ 2 / (6 * (lam₂ * Real.sqrt lam₂)) := by ring
    exact htri.trans (by linarith [h3_1, h3_2, h3_3, h3_4, h3_5, hp1, hp2])
  exact ⟨hs₁_ub, hv₂_ub, hv₃_ub⟩

end HadamardChangeOfVariables

/-! ### 4. Main Stationary-Phase Evaluation Theorems -/

section MainTheorems

private lemma fresnel_changeVar_error_bound {a b lam₂ C₂ φ'a φ'b φ''c : ℝ}
    {v v₁ : ℝ → ℝ} (hab : a ≤ b) (hlam₂ : 0 < lam₂) (hC₂ : 1 ≤ C₂)
    (hv_cont : ContinuousOn v (Set.Icc a b)) (hv₁_cont : ContinuousOn v₁ (Set.Icc a b))
    (hv_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (v₁ t) t)
    (hva_neg : v a < 0) (hvb_pos : 0 < v b)
    (hva_lb : |φ'a| / (C₂ * Real.sqrt lam₂) ≤ -v a)
    (hvb_lb : |φ'b| / (C₂ * Real.sqrt lam₂) ≤ v b)
    (hφ''c : lam₂ ≤ φ''c) :
    ‖((Real.sqrt φ''c : ℂ)⁻¹) *
        ((∫ t in a..b, (v₁ t : ℂ) * stdExp (v t ^ 2 / 2)) - stdExp (1 / 8))‖ ≤
      3 * C₂ * (1 / (|φ'a| + Real.sqrt lam₂) + 1 / (|φ'b| + Real.sqrt lam₂)) := by
  let F : ℝ → ℂ := fun u ↦ ∫ y in (0 : ℝ)..u, Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt F (Complex.exp (Complex.I * Real.pi * (u : ℂ) ^ 2)) u := fun u ↦ by
    have hc : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)) := by
      fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt
  have hsub_int : (∫ t in a..b, (v₁ t : ℂ) * stdExp (v t ^ 2 / 2)) =
      (∫ y in (v a)..0, Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)) +
      (∫ y in (0 : ℝ)..(v b), Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)) := by
    have hint : IntervalIntegrable (fun t ↦ (v₁ t : ℂ) * stdExp (v t ^ 2 / 2)) volume a b :=
      ((Complex.continuous_ofReal.comp_continuousOn hv₁_cont).mul
        (continuous_stdExp.comp_continuousOn
          ((hv_cont.pow 2).div_const 2))).intervalIntegrable_of_Icc hab
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      ((continuous_iff_continuousAt.mpr fun u ↦ (hF_deriv u).continuousAt).comp_continuousOn
        hv_cont)
      (fun t ht ↦ ((hF_deriv (v t)).scomp t (hv_deriv t ht)).congr_deriv
        (by rw [stdExp_half_sq, Complex.real_smul])) hint
    rw [hftc]; dsimp only [Function.comp_def, F]; rw [intervalIntegral.integral_symm (v a) 0]; ring
  have hsq_pos : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂
  have hsq_le : Real.sqrt lam₂ ≤ Real.sqrt φ''c := Real.sqrt_le_sqrt hφ''c
  have hsq_c_pos : 0 < Real.sqrt φ''c := lt_of_lt_of_le hsq_pos hsq_le
  have hside : ∀ {x u : ℝ}, 0 ≤ x → 0 < u → x / (C₂ * Real.sqrt lam₂) ≤ u →
      (Real.sqrt φ''c)⁻¹ * (3 / (u + 1)) ≤ 3 * C₂ * (1 / (x + Real.sqrt lam₂)) := by
    intro x u hx hu hlb
    calc (Real.sqrt φ''c)⁻¹ * (3 / (u + 1))
        ≤ (Real.sqrt lam₂)⁻¹ * (3 / (u + 1)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hsq_pos hsq_le) (by positivity)
      _ = 3 / (Real.sqrt lam₂ * (u + 1)) := by field_simp [hsq_pos.ne']
      _ ≤ 3 * C₂ * (1 / (x + Real.sqrt lam₂)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul : x ≤ u * (C₂ * Real.sqrt lam₂) := (div_le_iff₀ (by positivity)).mp hlb
          nlinarith [hC₂, hsq_pos]
  rw [show (∫ t in a..b, (v₁ t : ℂ) * stdExp (v t ^ 2 / 2)) - stdExp (1 / 8) =
      ((∫ y in (v a)..0, Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)) - stdExp (1 / 8) / 2) +
      ((∫ y in (0 : ℝ)..(v b), Complex.exp (Complex.I * Real.pi * (y : ℂ) ^ 2)) -
        stdExp (1 / 8) / 2) by rw [hsub_int]; ring,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsq_c_pos.le]
  calc (Real.sqrt φ''c)⁻¹ * ‖_ + _‖
      ≤ (Real.sqrt φ''c)⁻¹ * (3 / (-v a + 1)) + (Real.sqrt φ''c)⁻¹ * (3 / (v b + 1)) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
          (norm_integral_cexp_pi_sq_left_zero_sub_le_inv_add_one hva_neg)
          (norm_integral_cexp_pi_sq_zero_right_sub_le_inv_add_one hvb_pos)))
          (inv_nonneg.mpr hsq_c_pos.le)
    _ ≤ 3 * C₂ * (1 / (|φ'a| + Real.sqrt lam₂) + 1 / (|φ'b| + Real.sqrt lam₂)) := by
        rw [mul_add]; exact add_le_add (hside (abs_nonneg _) (neg_pos.mpr hva_neg) hva_lb)
          (hside (abs_nonneg _) hvb_pos hvb_lb)

private lemma remainder_gg₁_pointwise_bounds {L lam₂ C₂ lam₃ lam₄ lam₅ v₁ v₂ v₃ : ℝ}
    (hL : 0 ≤ L) (hlam₂ : 0 < lam₂) (hC₂ : 1 ≤ C₂)
    (hlam₃ : 0 ≤ lam₃) (hlam₄ : 0 ≤ lam₄) (hlam₅ : 0 ≤ lam₅)
    (hv₁_lb : Real.sqrt (lam₂ / C₂) ≤ v₁)
    (hv₂_ub : |v₂| ≤ C₂ * (lam₃ + L * lam₄) / (2 * Real.sqrt lam₂))
    (hv₃_ub : |v₃| ≤ C₂ * (lam₄ + L * lam₅) / (2 * Real.sqrt lam₂) +
      C₂ * lam₃ ^ 2 / (6 * (lam₂ * Real.sqrt lam₂))) :
    |-v₂ / v₁ ^ 2| ≤ C₂ ^ 2 * (lam₃ + L * lam₄) / (2 * (lam₂ * Real.sqrt lam₂)) ∧
    |-v₃ / v₁ ^ 2 + 2 * v₂ ^ 2 / v₁ ^ 3| ≤
      C₂ ^ 2 * (lam₄ + L * lam₅) / (2 * (lam₂ * Real.sqrt lam₂)) +
        C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 / (lam₂ ^ 2 * Real.sqrt lam₂) := by
  have hsq_pos : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂
  have hsqC_pos : 0 < Real.sqrt (lam₂ / C₂) := Real.sqrt_pos.mpr (div_pos hlam₂ (by linarith))
  have hv₁_pos : 0 < v₁ := lt_of_lt_of_le hsqC_pos hv₁_lb
  have hv₁_sq : lam₂ / C₂ ≤ v₁ ^ 2 := by
    have h := mul_self_le_mul_self hsqC_pos.le hv₁_lb
    rwa [← sq, ← sq, Real.sq_sqrt (div_nonneg hlam₂.le (by linarith))] at h
  have hv₁_sq_inv : (v₁ ^ 2)⁻¹ ≤ C₂ / lam₂ :=
    (inv_anti₀ (div_pos hlam₂ (by linarith)) hv₁_sq).trans_eq (inv_div _ _)
  have hv₁_cube_inv : (v₁ ^ 3)⁻¹ ≤ C₂ ^ 2 / (lam₂ * Real.sqrt lam₂) := by
    have hC_sq : Real.sqrt C₂ ≤ C₂ := by
      have h1 : C₂ ≤ C₂ ^ 2 := by nlinarith [hC₂]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
    have hlb : Real.sqrt lam₂ / C₂ ≤ v₁ :=
      ((div_le_div_of_nonneg_left hsq_pos.le (Real.sqrt_pos.mpr (by linarith)) hC_sq).trans_eq
        (Real.sqrt_div hlam₂.le C₂).symm).trans hv₁_lb
    have h3_lb : lam₂ * Real.sqrt lam₂ / C₂ ^ 2 ≤ v₁ ^ 3 := by
      calc lam₂ * Real.sqrt lam₂ / C₂ ^ 2 = (lam₂ / C₂) * (Real.sqrt lam₂ / C₂) := by ring
        _ ≤ v₁ ^ 2 * v₁ := mul_le_mul hv₁_sq hlb (by positivity) (sq_nonneg _)
        _ = v₁ ^ 3 := by ring
    exact (inv_anti₀ (by positivity) h3_lb).trans_eq (inv_div _ _)
  have hg_ub : |-v₂ / v₁ ^ 2| ≤ C₂ ^ 2 * (lam₃ + L * lam₄) / (2 * (lam₂ * Real.sqrt lam₂)) := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg v₁), div_eq_mul_inv]
    exact (mul_le_mul hv₂_ub hv₁_sq_inv (by positivity) (by positivity)).trans_eq (by ring)
  have h1 : |-v₃ / v₁ ^ 2| ≤ C₂ ^ 2 * (lam₄ + L * lam₅) / (2 * (lam₂ * Real.sqrt lam₂)) +
      C₂ ^ 2 * lam₃ ^ 2 / (6 * (lam₂ ^ 2 * Real.sqrt lam₂)) := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg v₁), div_eq_mul_inv]
    exact (mul_le_mul hv₃_ub hv₁_sq_inv (by positivity) (by positivity)).trans_eq (by ring)
  have h2 : |2 * v₂ ^ 2 / v₁ ^ 3| ≤
      C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 / (2 * (lam₂ ^ 2 * Real.sqrt lam₂)) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_pow,
      abs_of_pos (pow_pos hv₁_pos 3), div_eq_mul_inv]
    have hv₂_sq : |v₂| ^ 2 ≤ C₂ ^ 2 * (lam₃ + L * lam₄) ^ 2 / (4 * lam₂) :=
      (pow_le_pow_left₀ (abs_nonneg _) hv₂_ub 2).trans_eq
        (by rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hlam₂.le]; ring)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hv₂_sq (by positivity)) hv₁_cube_inv
      (by positivity) (by positivity)).trans_eq (by ring)
  have hC24 : C₂ ^ 2 ≤ C₂ ^ 4 := pow_le_pow_right₀ hC₂ (by norm_num)
  have hcomb : C₂ ^ 2 * lam₃ ^ 2 / (6 * (lam₂ ^ 2 * Real.sqrt lam₂)) +
      C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 / (2 * (lam₂ ^ 2 * Real.sqrt lam₂)) ≤
      C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 / (lam₂ ^ 2 * Real.sqrt lam₂) := by
    have hnum : C₂ ^ 2 * lam₃ ^ 2 ≤ C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 :=
      mul_le_mul hC24 (pow_le_pow_left₀ hlam₃ (by nlinarith [mul_nonneg hL hlam₄]) 2)
        (sq_nonneg _) (by positivity)
    have hpos : 0 ≤ C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 / (lam₂ ^ 2 * Real.sqrt lam₂) := by positivity
    calc _ ≤ C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 / (6 * (lam₂ ^ 2 * Real.sqrt lam₂)) +
            C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 / (2 * (lam₂ ^ 2 * Real.sqrt lam₂)) :=
          add_le_add (div_le_div_of_nonneg_right hnum (by positivity)) le_rfl
      _ = (2 / 3 : ℝ) * (C₂ ^ 4 * (lam₃ + L * lam₄) ^ 2 / (lam₂ ^ 2 * Real.sqrt lam₂)) := by ring
      _ ≤ _ := by linarith [hpos]
  exact ⟨hg_ub, (abs_add_le _ _).trans (by linarith)⟩

private lemma remainder_ibp_error_bound {a b c lam₂ C₂ lam₃ lam₄ lam₅ : ℝ}
    {s s₁ v v₁ v₂ v₃ : ℝ → ℝ}
    (hac : a < c) (hcb : c < b) (hlam₂ : 0 < lam₂) (hC₂ : 1 ≤ C₂)
    (hlam₃ : 0 ≤ lam₃) (hlam₄ : 0 ≤ lam₄) (hlam₅ : 0 ≤ lam₅)
    (hs_cont : ContinuousOn s (Set.Icc a b)) (hs₁_cont : ContinuousOn s₁ (Set.Icc a b))
    (hv_cont : ContinuousOn v (Set.Icc a b)) (hv₁_cont : ContinuousOn v₁ (Set.Icc a b))
    (hv₂_cont : ContinuousOn v₂ (Set.Icc a b)) (hv₃_cont : ContinuousOn v₃ (Set.Icc a b))
    (hs_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt s (s₁ t) t)
    (hv_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (v₁ t) t)
    (hv₁_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v₁ (v₂ t) t)
    (hv₂_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v₂ (v₃ t) t)
    (hv_eq : ∀ t ∈ Set.Icc a b, v t = (t - c) * s t)
    (hs_lb : ∀ t ∈ Set.Icc a b, Real.sqrt lam₂ ≤ s t)
    (hs₁_ub : ∀ t ∈ Set.Icc a b, |s₁ t| ≤ lam₃ / (6 * Real.sqrt lam₂))
    (hv₁_lb : ∀ t ∈ Set.Icc a b, Real.sqrt (lam₂ / C₂) ≤ v₁ t)
    (hv₂_ub : ∀ t ∈ Set.Icc a b, |v₂ t| ≤ C₂ * (lam₃ + (b - a) * lam₄) / (2 * Real.sqrt lam₂))
    (hv₃_ub : ∀ t ∈ Set.Icc a b,
      |v₃ t| ≤ C₂ * (lam₄ + (b - a) * lam₅) / (2 * Real.sqrt lam₂) +
        C₂ * lam₃ ^ 2 / (6 * (lam₂ * Real.sqrt lam₂))) :
    ‖∫ t in a..b, ((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2)‖ ≤
      C₂ ^ 4 * ((lam₃ + (b - a) * lam₄ + (b - a) ^ 2 * lam₅) / lam₂ ^ 2 +
        (b - a) * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3) := by
  have hab : a < b := hac.trans hcb
  have hL_pos : 0 < b - a := sub_pos.mpr hab
  have hsq_pos : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂
  have hsq2 : Real.sqrt lam₂ ^ 2 = lam₂ := Real.sq_sqrt hlam₂.le
  have hsqC_pos : 0 < Real.sqrt (lam₂ / C₂) := Real.sqrt_pos.mpr (div_pos hlam₂ (by linarith))
  have hs_ne : ∀ t ∈ Set.Icc a b, s t ≠ 0 := fun t ht ↦ (lt_of_lt_of_le hsq_pos (hs_lb t ht)).ne'
  have hv₁_ne : ∀ t ∈ Set.Icc a b, v₁ t ≠ 0 :=
    fun t ht ↦ (lt_of_lt_of_le hsqC_pos (hv₁_lb t ht)).ne'
  let g : ℝ → ℝ := fun x ↦ -v₂ x / v₁ x ^ 2
  let g₁ : ℝ → ℝ := fun x ↦ -v₃ x / v₁ x ^ 2 + 2 * v₂ x ^ 2 / v₁ x ^ 3
  let I : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..1, (1 : ℝ) * g (c + θ * (t - c))
  let I₁ : ℝ → ℝ := fun t ↦ ∫ θ in (0 : ℝ)..1, (1 : ℝ) * θ * g₁ (c + θ * (t - c))
  let q : ℝ → ℝ := fun t ↦ I t / s t
  let q₁ : ℝ → ℝ := fun t ↦ I₁ t / s t - I t * s₁ t / s t ^ 2
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hv₂_cont.neg.div (hv₁_cont.pow 2) fun t ht ↦ pow_ne_zero 2 (hv₁_ne t ht)
  have hg₁_cont : ContinuousOn g₁ (Set.Icc a b) :=
    (hv₃_cont.neg.div (hv₁_cont.pow 2) fun t ht ↦ pow_ne_zero 2 (hv₁_ne t ht)).add
      ((continuousOn_const.mul (hv₂_cont.pow 2)).div (hv₁_cont.pow 3)
        fun t ht ↦ pow_ne_zero 3 (hv₁_ne t ht))
  have hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g₁ x) x := fun x hx ↦ by
    have hne := hv₁_ne x ⟨hx.1.le, hx.2.le⟩
    refine ((hv₂_deriv x hx).neg.div ((hv₁_deriv x hx).pow 2) (pow_ne_zero 2 hne)).congr_deriv ?_
    dsimp only [g₁]; simp only [Pi.pow_apply, Pi.neg_apply]; field_simp [hne]; ring
  have hI_cont : ContinuousOn I (Set.Icc a b) :=
    continuousOn_parametric_convex ⟨hac.le, hcb.le⟩ continuousOn_const hg_cont
  have hI₁_cont : ContinuousOn I₁ (Set.Icc a b) :=
    continuousOn_parametric_convex ⟨hac.le, hcb.le⟩
      (continuousOn_const.mul continuousOn_id) hg₁_cont
  have hq_cont : ContinuousOn q (Set.Icc a b) := hI_cont.div hs_cont hs_ne
  have hq₁_cont : ContinuousOn q₁ (Set.Icc a b) :=
    (hI₁_cont.div hs_cont hs_ne).sub
      ((hI_cont.mul hs₁_cont).div (hs_cont.pow 2) fun t ht ↦ pow_ne_zero 2 (hs_ne t ht))
  have hq_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt q (q₁ t) t := fun t ht ↦ by
    have hne := hs_ne t ⟨ht.1.le, ht.2.le⟩
    have hI_d : HasDerivAt I (I₁ t) t :=
      hasDerivAt_parametric_convex ⟨hac, hcb⟩ ht continuousOn_const hg_cont hg₁_cont hg_deriv
    exact (hI_d.div (hs_deriv t ht) hne).congr_deriv (by dsimp only [q₁]; field_simp [hne])
  have hfactor : ∀ t ∈ Set.Icc a b, ((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t = q t * v t * v₁ t := by
    intro t ht
    have hmaps : MapsTo (fun θ : ℝ ↦ c + θ * (t - c)) (Set.Icc (0 : ℝ) 1) (Set.Icc a b) :=
      fun θ hθ ↦ convex_comb_mem_Icc ⟨hac.le, hcb.le⟩ ht hθ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun θ : ℝ ↦ (v₁ (c + θ * (t - c)))⁻¹)
      (f' := fun θ : ℝ ↦ (t - c) * g (c + θ * (t - c))) zero_le_one
      ((hv₁_cont.comp (by fun_prop) hmaps).inv₀ fun θ hθ ↦ hv₁_ne _ (hmaps hθ))
      (fun θ hθ ↦ by
        have hmem := convex_comb_mem_Ioo_of_Ioo_param ⟨hac, hcb⟩ ht hθ
        have hlin : HasDerivAt (fun x : ℝ ↦ c + x * (t - c)) (t - c) θ := by
          simpa using ((hasDerivAt_id θ).mul_const (t - c)).const_add c
        exact (((hv₁_deriv _ hmem).comp θ hlin).inv
          (hv₁_ne _ ⟨hmem.1.le, hmem.2.le⟩)).congr_deriv
            (by dsimp only [g, Function.comp_def]; ring))
      ((continuousOn_const.mul (hg_cont.comp (by fun_prop) hmaps)).intervalIntegrable_of_Icc
        zero_le_one)
    have hinv : (v₁ t)⁻¹ - (v₁ c)⁻¹ = (t - c) * I t := by
      have hrew : (∫ θ in (0 : ℝ)..1, (t - c) * g (c + θ * (t - c))) = (t - c) * I t := by
        dsimp only [I]; rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
      simpa [hrew] using hftc.symm
    rw [hinv, hv_eq t ht]; dsimp only [q]; field_simp [hs_ne t ht]
  let U : ℝ → ℂ := fun t ↦ (q t : ℂ); let U' : ℝ → ℂ := fun t ↦ (q₁ t : ℂ)
  let V : ℝ → ℂ := fun t ↦ stdExp (v t ^ 2 / 2)
  let V' : ℝ → ℂ := fun t ↦
    (2 * Real.pi * Complex.I) * ((v t * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2)
  have hU_cont : ContinuousOn U (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn hq_cont
  have hU'_int : IntervalIntegrable U' volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn hq₁_cont).intervalIntegrable_of_Icc hab.le
  have hV_cont : ContinuousOn V (Set.Icc a b) :=
    continuous_stdExp.comp_continuousOn ((hv_cont.pow 2).div_const 2)
  have hV'_int : IntervalIntegrable V' volume a b :=
    ((continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (hv_cont.mul hv₁_cont))).mul
      hV_cont).intervalIntegrable_of_Icc hab.le
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (by rw [Set.uIcc_of_le hab.le]; exact hU_cont)
    (by rw [Set.uIcc_of_le hab.le]; exact hV_cont)
    (fun t ht ↦ by
      rw [min_eq_left hab.le, max_eq_right hab.le] at ht; exact (hq_deriv t ht).ofReal_comp)
    (fun t ht ↦ by
      rw [min_eq_left hab.le, max_eq_right hab.le] at ht
      have h3 := (((hv_deriv t ht).ofReal_comp.pow 2).const_mul (Complex.I * (Real.pi : ℂ))).cexp
      have hfun : (fun x : ℝ ↦ Complex.exp (Complex.I * (Real.pi : ℂ) * ((v x : ℂ) ^ 2))) = V := by
        ext x; exact (stdExp_half_sq (v x)).symm
      rw [show ((fun y : ℝ ↦ (v y : ℂ)) ^ 2) = fun y : ℝ ↦ (v y : ℂ) ^ 2 from rfl, hfun] at h3
      exact h3.congr_deriv (by
        dsimp only [V', V]; rw [stdExp_half_sq, Complex.ofReal_mul]
        simp only [Nat.cast_ofNat]; ring))
    hU'_int hV'_int
  rw [intervalIntegral.integral_add
    (hU'_int.mul_continuousOn (by rw [Set.uIcc_of_le hab.le]; exact hV_cont))
    (hV'_int.continuousOn_mul (by rw [Set.uIcc_of_le hab.le]; exact hU_cont))] at hibp
  have hLHS_eq :
      (2 * Real.pi * Complex.I) *
        (∫ t in a..b, ((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2)) =
      U b * V b - U a * V a - ∫ t in a..b, U' t * V t := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (∫ t in a..b, (2 * Real.pi * Complex.I) *
        (((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2))) =
        ∫ t in a..b, U t * V' t := intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hab.le] at ht; rw [hfactor t ht]; dsimp only [U, V']; push_cast; ring
    rw [hcongr]; exact eq_sub_of_add_eq' hibp
  set Mg : ℝ := C₂ ^ 2 * (lam₃ + (b - a) * lam₄) / (2 * (lam₂ * Real.sqrt lam₂))
  set Mg₁ : ℝ := C₂ ^ 2 * (lam₄ + (b - a) * lam₅) / (2 * (lam₂ * Real.sqrt lam₂)) +
    C₂ ^ 4 * (lam₃ + (b - a) * lam₄) ^ 2 / (lam₂ ^ 2 * Real.sqrt lam₂)
  have hrem_pt := fun {t θ : ℝ} (ht : t ∈ Set.Icc a b) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) ↦
    let hm := convex_comb_mem_Icc ⟨hac.le, hcb.le⟩ ht hθ
    remainder_gg₁_pointwise_bounds hL_pos.le hlam₂ hC₂ hlam₃ hlam₄ hlam₅
      (hv₁_lb _ hm) (hv₂_ub _ hm) (hv₃_ub _ hm)
  have hI_ub : ∀ t ∈ Set.Icc a b, |I t| ≤ Mg := fun t ht ↦ by
    have hbd : ∀ θ ∈ Set.uIoc (0 : ℝ) 1, ‖(1 : ℝ) * g (c + θ * (t - c))‖ ≤ Mg := fun θ hθ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      simpa [Real.norm_eq_abs] using (hrem_pt ht ⟨hθ.1.le, hθ.2⟩).1
    simpa [I, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hI₁_ub : ∀ t ∈ Set.Icc a b, |I₁ t| ≤ Mg₁ := fun t ht ↦ by
    have hbd : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
        ‖(1 : ℝ) * θ * g₁ (c + θ * (t - c))‖ ≤ Mg₁ := fun θ hθ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      rw [Real.norm_eq_abs, one_mul, abs_mul, abs_of_nonneg hθ.1.le]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans (hrem_pt ht ⟨hθ.1.le, hθ.2⟩).2
    simpa [I₁, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hq_ub : ∀ t ∈ Set.Icc a b,
      |q t| ≤ C₂ ^ 2 * (lam₃ + (b - a) * lam₄) / (2 * lam₂ ^ 2) := fun t ht ↦ by
    dsimp only [q]; have hs_pos : 0 < s t := lt_of_lt_of_le hsq_pos (hs_lb t ht)
    rw [abs_div, abs_of_pos hs_pos, div_eq_mul_inv]
    exact (mul_le_mul (hI_ub t ht) (inv_anti₀ hsq_pos (hs_lb t ht)) (by positivity)
      (by positivity)).trans_eq
        (by dsimp only [Mg]; field_simp [hsq_pos.ne', hlam₂.ne']; rw [hsq2])
  have hq₁_ub : ∀ t ∈ Set.Icc a b,
      |q₁ t| ≤ C₂ ^ 2 * (lam₄ + (b - a) * lam₅) / (2 * lam₂ ^ 2) +
        (13 / 12 : ℝ) * (C₂ ^ 4 * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3) := fun t ht ↦ by
    dsimp only [q₁]; have hs_pos : 0 < s t := lt_of_lt_of_le hsq_pos (hs_lb t ht)
    have h1 : |I₁ t / s t| ≤ C₂ ^ 2 * (lam₄ + (b - a) * lam₅) / (2 * lam₂ ^ 2) +
        C₂ ^ 4 * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3 := by
      rw [abs_div, abs_of_pos hs_pos, div_eq_mul_inv]
      exact (mul_le_mul (hI₁_ub t ht) (inv_anti₀ hsq_pos (hs_lb t ht)) (by positivity)
        (by positivity)).trans_eq
          (by dsimp only [Mg₁]; field_simp [hsq_pos.ne', hlam₂.ne']; rw [hsq2])
    have h2 : |I t * s₁ t / s t ^ 2| ≤
        (1 / 12 : ℝ) * (C₂ ^ 4 * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3) := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (s t)), div_eq_mul_inv]
      have hs_sq_inv : (s t ^ 2)⁻¹ ≤ lam₂⁻¹ :=
        inv_anti₀ hlam₂ (by simpa [← sq, hsq2] using mul_self_le_mul_self hsq_pos.le (hs_lb t ht))
      have hnum_le : C₂ ^ 2 * ((lam₃ + (b - a) * lam₄) * lam₃) ≤
          C₂ ^ 4 * (lam₃ + (b - a) * lam₄) ^ 2 :=
        mul_le_mul (pow_le_pow_right₀ hC₂ (by norm_num))
          (by nlinarith [mul_nonneg hL_pos.le hlam₄])
          (mul_nonneg (by positivity) hlam₃) (by positivity)
      calc _ ≤ (Mg * (lam₃ / (6 * Real.sqrt lam₂))) * lam₂⁻¹ :=
            mul_le_mul (mul_le_mul (hI_ub t ht) (hs₁_ub t ht) (abs_nonneg _) (by positivity))
              hs_sq_inv (by positivity) (by positivity)
        _ = (1 / 12 : ℝ) * (C₂ ^ 2 * ((lam₃ + (b - a) * lam₄) * lam₃) / lam₂ ^ 3) := by
            dsimp only [Mg]; field_simp [hsq_pos.ne', hlam₂.ne']; rw [hsq2]; ring
        _ ≤ (1 / 12 : ℝ) * (C₂ ^ 4 * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (by positivity))
              (by positivity)
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hnorm_lhs : 2 * Real.pi *
      ‖∫ t in a..b, ((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2)‖ =
      ‖U b * V b - U a * V a - ∫ t in a..b, U' t * V t‖ := by
    rw [← hLHS_eq, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  set Mq₁ : ℝ := C₂ ^ 2 * (lam₄ + (b - a) * lam₅) / (2 * lam₂ ^ 2) +
    (13 / 12 : ℝ) * (C₂ ^ 4 * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3)
  have hnorm_int : ‖∫ t in a..b, U' t * V t‖ ≤ Mq₁ * (b - a) := by
    have hbd : ∀ t ∈ Set.uIoc a b, ‖U' t * V t‖ ≤ Mq₁ := fun t ht ↦ by
      rw [Set.uIoc_of_le hab.le] at ht; dsimp only [U', V]
      rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hq₁_ub t ⟨ht.1.le, ht.2⟩
    simpa [abs_of_pos hL_pos] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have htot : 2 * Real.pi *
      ‖∫ t in a..b, ((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2)‖ ≤
      |q b| + |q a| + Mq₁ * (b - a) := by
    rw [hnorm_lhs]
    have hUV : ∀ x, ‖U x * V x‖ = |q x| := fun x ↦ by
      dsimp only [U, V]; rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (by rw [hUV, hUV])) hnorm_int)
  have hC24 : C₂ ^ 2 ≤ C₂ ^ 4 := pow_le_pow_right₀ hC₂ (by norm_num)
  set T₁ : ℝ := (lam₃ + (b - a) * lam₄ + (b - a) ^ 2 * lam₅) / lam₂ ^ 2
  set T₂ : ℝ := (b - a) * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3
  have hq_sum : |q b| + |q a| + C₂ ^ 2 * (lam₄ + (b - a) * lam₅) / (2 * lam₂ ^ 2) * (b - a) ≤
      2 * (C₂ ^ 4 * T₁) := by
    have hqa := hq_ub a ⟨le_rfl, hab.le⟩; have hqb := hq_ub b ⟨hab.le, le_rfl⟩
    have hnum : lam₃ + (3 / 2 : ℝ) * ((b - a) * lam₄) + (1 / 2 : ℝ) * ((b - a) ^ 2 * lam₅) ≤
        2 * (lam₃ + (b - a) * lam₄ + (b - a) ^ 2 * lam₅) := by
      linarith [show 0 ≤ (b - a) * lam₄ by positivity, show 0 ≤ (b - a) ^ 2 * lam₅ by positivity]
    calc |q b| + |q a| + C₂ ^ 2 * (lam₄ + (b - a) * lam₅) / (2 * lam₂ ^ 2) * (b - a)
        ≤ C₂ ^ 2 * (lam₃ + (b - a) * lam₄) / (2 * lam₂ ^ 2) +
            C₂ ^ 2 * (lam₃ + (b - a) * lam₄) / (2 * lam₂ ^ 2) +
            C₂ ^ 2 * (lam₄ + (b - a) * lam₅) / (2 * lam₂ ^ 2) * (b - a) :=
          add_le_add (add_le_add hqb hqa) le_rfl
      _ = C₂ ^ 2 * ((lam₃ + (3 / 2 : ℝ) * ((b - a) * lam₄) +
            (1 / 2 : ℝ) * ((b - a) ^ 2 * lam₅)) / lam₂ ^ 2) := by ring
      _ ≤ C₂ ^ 4 * (2 * (lam₃ + (b - a) * lam₄ + (b - a) ^ 2 * lam₅) / lam₂ ^ 2) :=
          mul_le_mul hC24 (div_le_div_of_nonneg_right hnum (by positivity))
            (by positivity) (by positivity)
      _ = 2 * (C₂ ^ 4 * T₁) := by dsimp only [T₁]; ring
  have hfinal_rhs : |q b| + |q a| + Mq₁ * (b - a) ≤ 6 * (C₂ ^ 4 * (T₁ + T₂)) := by
    rw [show |q b| + |q a| + Mq₁ * (b - a) =
        (|q b| + |q a| + C₂ ^ 2 * (lam₄ + (b - a) * lam₅) / (2 * lam₂ ^ 2) * (b - a)) +
          (13 / 12 : ℝ) * (C₂ ^ 4 * T₂) by dsimp only [Mq₁, T₂]; ring]
    linarith [hq_sum, show 0 ≤ C₂ ^ 4 * T₁ by positivity, show 0 ≤ C₂ ^ 4 * T₂ by positivity]
  nlinarith [htot, hfinal_rhs, show (6 : ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three],
    norm_nonneg (∫ t in a..b, ((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2))]

/-- Quantitative stationary-phase evaluation of a one-dimensional oscillatory integral
`∫ t in a..b, stdExp (φ t)` for a `C^5` strictly convex phase `φ` with interior stationary point
`c ∈ Set.Ioo a b`, explicit curvature ratio `C₂`, and explicit derivative bounds `lam₂, lam₃,
lam₄, lam₅` on `Set.Icc a b`. -/
theorem norm_integral_stdExp_sub_stationaryPhase_le
    {φ : ℝ → ℝ} {a b c lam₂ C₂ lam₃ lam₄ lam₅ : ℝ}
    (hac : a < c) (hcb : c < b) (hlam₂ : 0 < lam₂)
    (hcd : ContDiffOn ℝ 5 φ (Set.Icc a b)) (hstat : deriv φ c = 0)
    (h2 : ∀ t ∈ Set.Icc a b, lam₂ ≤ iteratedDeriv 2 φ t ∧ iteratedDeriv 2 φ t ≤ C₂ * lam₂)
    (h3 : ∀ t ∈ Set.Icc a b, |iteratedDeriv 3 φ t| ≤ lam₃)
    (h4 : ∀ t ∈ Set.Icc a b, |iteratedDeriv 4 φ t| ≤ lam₄)
    (h5 : ∀ t ∈ Set.Icc a b, |iteratedDeriv 5 φ t| ≤ lam₅) :
    ‖(∫ t in a..b, stdExp (φ t)) -
        stdExp (1 / 8) * stdExp (φ c) / (Real.sqrt (iteratedDeriv 2 φ c) : ℂ)‖ ≤
      3 * C₂ ^ 4 *
        (1 / (|deriv φ a| + Real.sqrt lam₂) +
          1 / (|deriv φ b| + Real.sqrt lam₂) +
          (lam₃ + (b - a) * lam₄ + (b - a) ^ 2 * lam₅) / lam₂ ^ 2 +
          (b - a) * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3) := by
  have hab : a < b := hac.trans hcb
  have hc_cc : c ∈ Set.Icc a b := ⟨hac.le, hcb.le⟩
  have hC₂ : 1 ≤ C₂ := by have := h2 c hc_cc; nlinarith
  have hlam₃ : 0 ≤ lam₃ := (abs_nonneg _).trans (h3 c hc_cc)
  have hlam₄ : 0 ≤ lam₄ := (abs_nonneg _).trans (h4 c hc_cc)
  have hlam₅ : 0 ≤ lam₅ := (abs_nonneg _).trans (h5 c hc_cc)
  have hcd5 : ContDiffOn ℝ (5 : ℕ) φ (Set.Icc a b) := hcd
  have hcd2 : ContDiffOn ℝ (2 : ℕ) φ (Set.Icc a b) := hcd.of_le (by norm_num)
  obtain ⟨heq1, heq2⟩ := deriv_eq_derivWithin_Icc_of_pos_second hab hcd2
    fun t ht ↦ lt_of_lt_of_le hlam₂ (h2 t ht).1
  have h2w : ∀ t ∈ Set.Icc a b,
      lam₂ ≤ iteratedDerivWithin 2 φ (Set.Icc a b) t ∧
      iteratedDerivWithin 2 φ (Set.Icc a b) t ≤ C₂ * lam₂ := fun t ht ↦ by
    rw [← heq2 t ht]; exact h2 t ht
  have hw_le : ∀ (k : ℕ) (hk : k ≤ 5) (M : ℝ),
      (∀ t ∈ Set.Icc a b, |iteratedDeriv k φ t| ≤ M) →
      ∀ t ∈ Set.Icc a b, |iteratedDerivWithin k φ (Set.Icc a b) t| ≤ M := fun k hk M hbd ↦
    continuousOn_le_of_Ioo hab
      (hcd5.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) (uniqueDiffOn_Icc hab)).abs
      fun x hx ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
          ((hcd5.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by exact_mod_cast hk))
          ⟨hx.1.le, hx.2.le⟩]
        exact hbd x ⟨hx.1.le, hx.2.le⟩
  let H := hadamardHk φ a b c 0; let H₁ := hadamardHk φ a b c 1
  let H₂ := hadamardHk φ a b c 2; let H₃ := hadamardHk φ a b c 3
  have hHc := fun k (hk : k + 2 ≤ 5) ↦ hadamardHk_continuousOn (φ := φ) hac hcb hcd5 hk
  have hHd := fun k (hk : k + 3 ≤ 5) (t : ℝ) (ht : t ∈ Set.Ioo a b) ↦
    hadamardHk_hasDerivAt (φ := φ) hac hcb hcd5 hk ht
  have hI0 : ∫ θ in (0 : ℝ)..1, (2 : ℝ) * (1 - θ) = 1 := by
    simpa using integral_two_one_sub_pow 0
  have hH_bounds : ∀ t ∈ Set.Icc a b, lam₂ ≤ H t ∧ H t ≤ C₂ * lam₂ := fun t ht ↦ by
    have hmaps : MapsTo (fun θ : ℝ ↦ c + θ * (t - c)) (Set.Icc (0 : ℝ) 1) (Set.Icc a b) :=
      fun θ hθ ↦ convex_comb_mem_Icc hc_cc ht hθ
    have hcont2 :=
      hcd2.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Icc hab)
    have hint_mid : IntervalIntegrable
        (fun θ ↦ 2 * ((1 - θ) * iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c))))
        volume 0 1 :=
      (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun θ : ℝ ↦ 1 - θ) _).mul
        (hcont2.comp (by fun_prop) hmaps))).intervalIntegrable_of_Icc zero_le_one
    have hH_rew : H t = ∫ θ in (0 : ℝ)..1,
        2 * ((1 - θ) * iteratedDerivWithin 2 φ (Set.Icc a b) (c + θ * (t - c))) := by
      dsimp only [H, hadamardHk]; simp only [pow_zero, mul_one, zero_add]
      rw [← intervalIntegral.integral_const_mul]
    rw [hH_rew]; constructor
    · calc lam₂ = ∫ θ in (0 : ℝ)..1, 2 * (1 - θ) * lam₂ := by
              rw [intervalIntegral.integral_mul_const, hI0, one_mul]
        _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
            ((by fun_prop : Continuous fun θ : ℝ ↦ 2 * (1 - θ) * lam₂).intervalIntegrable 0 1)
            hint_mid fun θ hθ ↦ by nlinarith [(h2w _ (hmaps hθ)).1, hθ.2]
    · calc _ ≤ ∫ θ in (0 : ℝ)..1, 2 * (1 - θ) * (C₂ * lam₂) :=
            intervalIntegral.integral_mono_on zero_le_one hint_mid
              ((by fun_prop : Continuous fun θ : ℝ ↦ 2 * (1 - θ) * (C₂ * lam₂)).intervalIntegrable
                0 1)
              fun θ hθ ↦ by nlinarith [(h2w _ (hmaps hθ)).2, hθ.2]
        _ = C₂ * lam₂ := by rw [intervalIntegral.integral_mul_const, hI0, one_mul]
  have hH_c : H c = iteratedDeriv 2 φ c := by
    dsimp only [H, hadamardHk]
    simp only [sub_self, mul_zero, add_zero, pow_zero, mul_one, zero_add]
    rw [← intervalIntegral.integral_const_mul,
      show (∫ θ in (0 : ℝ)..1, 2 * ((1 - θ) * iteratedDerivWithin 2 φ (Set.Icc a b) c)) =
        (∫ θ in (0 : ℝ)..1, (2 : ℝ) * (1 - θ)) * iteratedDerivWithin 2 φ (Set.Icc a b) c by
          rw [← intervalIntegral.integral_mul_const]; congr 1; ext θ; ring,
      hI0, one_mul, heq2 c hc_cc]
  have hH₁_ub : ∀ t ∈ Set.Icc a b, |H₁ t| ≤ lam₃ / 3 := fun t ht ↦ by
    have h := hadamardHk_abs_bound hac hcb hcd5 (by omega) (hw_le 3 (by omega) lam₃ h3) ht
    norm_num at h; linarith [h]
  have hH₂_ub : ∀ t ∈ Set.Icc a b, |H₂ t| ≤ lam₄ / 6 := fun t ht ↦ by
    have h := hadamardHk_abs_bound hac hcb hcd5 (by omega) (hw_le 4 (by omega) lam₄ h4) ht
    norm_num at h; linarith [h]
  have hH₃_ub : ∀ t ∈ Set.Icc a b, |H₃ t| ≤ lam₅ / 10 := fun t ht ↦ by
    have h := hadamardHk_abs_bound hac hcb hcd5 (by omega) (hw_le 5 (by omega) lam₅ h5) ht
    norm_num at h; linarith [h]
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (H t)
  let s₁ : ℝ → ℝ := fun t ↦ H₁ t / (2 * s t)
  let s₂ : ℝ → ℝ := fun t ↦ H₂ t / (2 * s t) - H₁ t ^ 2 / (4 * s t ^ 3)
  let s₃ : ℝ → ℝ := fun t ↦
    H₃ t / (2 * s t) - 3 * H₁ t * H₂ t / (4 * s t ^ 3) + 3 * H₁ t ^ 3 / (8 * s t ^ 5)
  let v : ℝ → ℝ := fun t ↦ (t - c) * s t
  let v₁ : ℝ → ℝ := fun t ↦ s t + (t - c) * s₁ t
  let v₂ : ℝ → ℝ := fun t ↦ 2 * s₁ t + (t - c) * s₂ t
  let v₃ : ℝ → ℝ := fun t ↦ 3 * s₂ t + (t - c) * s₃ t
  have hsq_pos : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂
  have hsq2 : Real.sqrt lam₂ ^ 2 = lam₂ := Real.sq_sqrt hlam₂.le
  have hs_lb : ∀ t ∈ Set.Icc a b, Real.sqrt lam₂ ≤ s t := fun t ht ↦
    Real.sqrt_le_sqrt (hH_bounds t ht).1
  have hs_ub : ∀ t ∈ Set.Icc a b, s t ≤ Real.sqrt (C₂ * lam₂) := fun t ht ↦
    Real.sqrt_le_sqrt (hH_bounds t ht).2
  have hs_ne : ∀ t ∈ Set.Icc a b, s t ≠ 0 := fun t ht ↦ (lt_of_lt_of_le hsq_pos (hs_lb t ht)).ne'
  have hs_cont : ContinuousOn s (Set.Icc a b) := (hHc 0 (by omega)).sqrt
  have h2s_ne : ∀ t ∈ Set.Icc a b, 2 * s t ≠ 0 := fun t ht ↦ mul_ne_zero two_ne_zero (hs_ne t ht)
  have h4s_ne : ∀ t ∈ Set.Icc a b, 4 * s t ^ 3 ≠ 0 :=
    fun t ht ↦ mul_ne_zero (by norm_num) (pow_ne_zero 3 (hs_ne t ht))
  have hs₁_cont : ContinuousOn s₁ (Set.Icc a b) :=
    (hHc 1 (by omega)).div (continuousOn_const.mul hs_cont) h2s_ne
  have hs₂_cont : ContinuousOn s₂ (Set.Icc a b) :=
    ((hHc 2 (by omega)).div (continuousOn_const.mul hs_cont) h2s_ne).sub
      (((hHc 1 (by omega)).pow 2).div (continuousOn_const.mul (hs_cont.pow 3)) h4s_ne)
  have hs₃_cont : ContinuousOn s₃ (Set.Icc a b) :=
    (((hHc 3 (by omega)).div (continuousOn_const.mul hs_cont) h2s_ne).sub
      ((((continuousOn_const.mul (hHc 1 (by omega))).mul (hHc 2 (by omega))).div
        (continuousOn_const.mul (hs_cont.pow 3)) h4s_ne))).add
      ((continuousOn_const.mul ((hHc 1 (by omega)).pow 3)).div
        (continuousOn_const.mul (hs_cont.pow 5))
        fun t ht ↦ mul_ne_zero (by norm_num) (pow_ne_zero 5 (hs_ne t ht)))
  have hs_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt s (s₁ t) t := fun t ht ↦
    (hHd 0 (by omega) t ht).sqrt (lt_of_lt_of_le hlam₂ (hH_bounds t ⟨ht.1.le, ht.2.le⟩).1).ne'
  have hs₁_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt s₁ (s₂ t) t := fun t ht ↦ by
    have hne := hs_ne t ⟨ht.1.le, ht.2.le⟩
    exact ((hHd 1 (by omega) t ht).div ((hs_deriv t ht).const_mul 2)
      (mul_ne_zero two_ne_zero hne)).congr_deriv (by dsimp only [s₂, s₁]; field_simp [hne]; ring)
  have hs₂_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt s₂ (s₃ t) t := fun t ht ↦ by
    have hne := hs_ne t ⟨ht.1.le, ht.2.le⟩
    refine (((hHd 2 (by omega) t ht).div ((hs_deriv t ht).const_mul 2)
        (mul_ne_zero two_ne_zero hne)).sub
      (((hHd 1 (by omega) t ht).pow 2).div (((hs_deriv t ht).pow 3).const_mul 4)
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hne)))).congr_deriv ?_
    dsimp only [s₃, s₁]; simp only [Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
    field_simp [hne]; ring
  have hlin_c : ContinuousOn (fun t : ℝ ↦ t - c) (Set.Icc a b) := by fun_prop
  have hv_cont : ContinuousOn v (Set.Icc a b) := hlin_c.mul hs_cont
  have hv₁_cont : ContinuousOn v₁ (Set.Icc a b) := hs_cont.add (hlin_c.mul hs₁_cont)
  have hv₂_cont : ContinuousOn v₂ (Set.Icc a b) :=
    (continuousOn_const.mul hs₁_cont).add (hlin_c.mul hs₂_cont)
  have hv₃_cont : ContinuousOn v₃ (Set.Icc a b) :=
    (continuousOn_const.mul hs₂_cont).add (hlin_c.mul hs₃_cont)
  have hv_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (v₁ t) t := fun t ht ↦
    (((hasDerivAt_id t).sub_const c).mul (hs_deriv t ht)).congr_deriv
      (by dsimp only [v₁]; simp only [id_eq]; ring)
  have hv₁_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v₁ (v₂ t) t := fun t ht ↦
    ((hs_deriv t ht).add (((hasDerivAt_id t).sub_const c).mul (hs₁_deriv t ht))).congr_deriv
      (by dsimp only [v₂]; simp only [id_eq]; ring)
  have hv₂_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt v₂ (v₃ t) t := fun t ht ↦
    (((hs₁_deriv t ht).const_mul 2).add
      (((hasDerivAt_id t).sub_const c).mul (hs₂_deriv t ht))).congr_deriv
      (by dsimp only [v₃]; simp only [id_eq]; ring)
  have hphi_eq : ∀ t ∈ Set.Icc a b, φ t = φ c + v t ^ 2 / 2 := fun t ht ↦ by
    have h := hadamardH_taylor_identity hac hcb hcd2 (by rw [← heq1 c hc_cc, hstat]) ht
    have hvsq : v t ^ 2 = (t - c) ^ 2 * H t := by
      dsimp only [v, s]; rw [mul_pow, Real.sq_sqrt (hlam₂.le.trans (hH_bounds t ht).1)]
    linarith
  have hvv₁_eq : ∀ t ∈ Set.Icc a b, v t * v₁ t = deriv φ t := by
    refine continuousOn_eq_of_Ioo hab (hv_cont.mul hv₁_cont)
      ((hcd2.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).congr heq1)
      fun t ht ↦ ?_
    have h1 := iteratedDerivWithin_Icc_hasDerivAt hcd2 (k := 0) (by omega) ht
    rw [iteratedDerivWithin_zero, iteratedDerivWithin_one, ← heq1 t ⟨ht.1.le, ht.2.le⟩] at h1
    refine (((((hv_deriv t ht).pow 2).div_const 2).const_add (φ c)).congr_deriv
      (by ring)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
        exact hphi_eq x ⟨hx.1.le, hx.2.le⟩) |>.unique h1
  have hdb := deriv_bounds_of_second_bounds hac hcb hcd2 hstat hlam₂ h2
  have hsq_ratio : lam₂ / Real.sqrt (C₂ * lam₂) = Real.sqrt (lam₂ / C₂) := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_div hlam₂.le C₂]
    have hsqC : 0 < Real.sqrt C₂ := Real.sqrt_pos.mpr (by linarith)
    field_simp [hsq_pos.ne', hsqC.ne']; exact hsq2.symm
  have hv₁_lb : ∀ t ∈ Set.Icc a b, Real.sqrt (lam₂ / C₂) ≤ v₁ t := fun t ht ↦ by
    have hside : ∀ {d r : ℝ}, 0 < d → d * s t * v₁ t = r → lam₂ * d ≤ r →
        Real.sqrt (lam₂ / C₂) ≤ v₁ t := fun {d r} hd hmul hlb ↦ by
      have hv₁_nn : 0 ≤ v₁ t := by
        nlinarith [mul_pos hd (lt_of_lt_of_le hsq_pos (hs_lb t ht))]
      have h1 : lam₂ ≤ Real.sqrt (C₂ * lam₂) * v₁ t := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hs_ub t ht) hd.le) hv₁_nn
        nlinarith
      rw [← hsq_ratio, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
    rcases lt_trichotomy t c with hlt | heq | hgt
    · exact hside (sub_pos.mpr hlt) (by have h := hvv₁_eq t ht; dsimp only [v] at h; linarith)
        ((hdb t ht).2 hlt.le).1
    · subst heq; dsimp only [v₁]; rw [sub_self, zero_mul, add_zero]
      exact (Real.sqrt_le_sqrt (div_le_self hlam₂.le hC₂)).trans (hs_lb t ht)
    · exact hside (sub_pos.mpr hgt) (by have h := hvv₁_eq t ht; dsimp only [v] at h; exact h)
        ((hdb t ht).1 hgt.le).1
  have hva_lb : |deriv φ a| / (C₂ * Real.sqrt lam₂) ≤ -v a := by
    have ha_b := (hdb a ⟨le_rfl, hab.le⟩).2 hac.le
    rw [abs_of_neg (by nlinarith [sub_pos.mpr hac, ha_b.1]), div_le_iff₀ (by positivity)]
    have h1 : (c - a) * Real.sqrt lam₂ ≤ -v a := by
      rw [show -v a = (c - a) * s a by dsimp only [v]; ring]
      exact mul_le_mul_of_nonneg_left (hs_lb a ⟨le_rfl, hab.le⟩) (sub_nonneg.mpr hac.le)
    calc -deriv φ a ≤ C₂ * lam₂ * (c - a) := ha_b.2
      _ = C₂ * (Real.sqrt lam₂ * Real.sqrt lam₂) * (c - a) := by rw [Real.mul_self_sqrt hlam₂.le]
      _ = C₂ * Real.sqrt lam₂ * ((c - a) * Real.sqrt lam₂) := by ring
      _ ≤ -v a * (C₂ * Real.sqrt lam₂) := by
          linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₂ * Real.sqrt lam₂)]
  have hvb_lb : |deriv φ b| / (C₂ * Real.sqrt lam₂) ≤ v b := by
    have hb_b := (hdb b ⟨hab.le, le_rfl⟩).1 hcb.le
    rw [abs_of_pos (by nlinarith [sub_pos.mpr hcb, hb_b.1]), div_le_iff₀ (by positivity)]
    have h1 : (b - c) * Real.sqrt lam₂ ≤ v b :=
      mul_le_mul_of_nonneg_left (hs_lb b ⟨hab.le, le_rfl⟩) (sub_nonneg.mpr hcb.le)
    calc deriv φ b ≤ C₂ * lam₂ * (b - c) := hb_b.2
      _ = C₂ * (Real.sqrt lam₂ * Real.sqrt lam₂) * (b - c) := by rw [Real.mul_self_sqrt hlam₂.le]
      _ = C₂ * Real.sqrt lam₂ * ((b - c) * Real.sqrt lam₂) := by ring
      _ ≤ v b * (C₂ * Real.sqrt lam₂) := by
          linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₂ * Real.sqrt lam₂)]
  have hsv := fun t ht ↦ hadamard_sv_pointwise_bounds (sub_nonneg.mpr hab.le) hlam₂ hC₂ hlam₃
    hlam₄ hlam₅ (abs_le.mpr ⟨by linarith [ht.1, hcb], by linarith [ht.2, hac]⟩)
    (hH_bounds t ht).1 (hH₁_ub t ht) (hH₂_ub t ht) (hH₃_ub t ht)
    (hadamardH₁_mul_sub_bound hac hcb (hcd5.of_le (by norm_num)) hlam₂ h2w ht)
  have hv₁_c : v₁ c = Real.sqrt (iteratedDeriv 2 φ c) := by
    dsimp only [v₁, s]; rw [sub_self, zero_mul, add_zero, hH_c]
  have hv₁_ne : ∀ t ∈ Set.Icc a b, v₁ t ≠ 0 := fun t ht ↦
    (lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hlam₂ (by linarith))) (hv₁_lb t ht)).ne'
  have hint_main :
      (∫ t in a..b, stdExp (φ t)) -
          stdExp (1 / 8) * stdExp (φ c) / (Real.sqrt (iteratedDeriv 2 φ c) : ℂ) =
      stdExp (φ c) *
        (((Real.sqrt (iteratedDeriv 2 φ c) : ℂ)⁻¹ *
            ((∫ t in a..b, (v₁ t : ℂ) * stdExp (v t ^ 2 / 2)) - stdExp (1 / 8))) +
          (∫ t in a..b,
            ((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2))) := by
    have hcongr : (∫ t in a..b, stdExp (φ t)) =
        stdExp (φ c) * ∫ t in a..b, stdExp (v t ^ 2 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab.le] at ht; rw [hphi_eq t ht, stdExp_add]
    have hsplit : (∫ t in a..b, stdExp (v t ^ 2 / 2)) =
        (Real.sqrt (iteratedDeriv 2 φ c) : ℂ)⁻¹ *
            (∫ t in a..b, (v₁ t : ℂ) * stdExp (v t ^ 2 / 2)) +
          ∫ t in a..b, ((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) * stdExp (v t ^ 2 / 2) := by
      have hstd_v : ContinuousOn (fun t ↦ stdExp (v t ^ 2 / 2)) (Set.Icc a b) :=
        continuous_stdExp.comp_continuousOn ((hv_cont.pow 2).div_const 2)
      have hint1 : IntervalIntegrable
          (fun t ↦ (Real.sqrt (iteratedDeriv 2 φ c) : ℂ)⁻¹ *
            ((v₁ t : ℂ) * stdExp (v t ^ 2 / 2))) volume a b :=
        (continuousOn_const.mul
          ((Complex.continuous_ofReal.comp_continuousOn hv₁_cont).mul
            hstd_v)).intervalIntegrable_of_Icc hab.le
      have hint2 : IntervalIntegrable
          (fun t ↦ ((((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) *
            stdExp (v t ^ 2 / 2)) volume a b :=
        ((Complex.continuous_ofReal.comp_continuousOn
          (((hv₁_cont.inv₀ hv₁_ne).sub continuousOn_const).mul hv₁_cont)).mul
          hstd_v).intervalIntegrable_of_Icc hab.le
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab.le] at ht
      have halg : (v₁ c)⁻¹ * v₁ t + ((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t = 1 := by
        field_simp [hv₁_ne t ht]; ring
      rw [← hv₁_c]
      calc stdExp (v t ^ 2 / 2)
          = (((v₁ c)⁻¹ * v₁ t + ((v₁ t)⁻¹ - (v₁ c)⁻¹) * v₁ t : ℝ) : ℂ) *
              stdExp (v t ^ 2 / 2) := by rw [halg]; simp
        _ = _ := by push_cast; ring
    rw [hcongr, hsplit]; ring
  rw [hint_main, norm_mul, norm_stdExp, one_mul]
  have hE1 := fresnel_changeVar_error_bound hab.le hlam₂ hC₂ hv_cont hv₁_cont hv_deriv
    (mul_neg_of_neg_of_pos (sub_neg.mpr hac) (lt_of_lt_of_le hsq_pos (hs_lb a ⟨le_rfl, hab.le⟩)))
    (mul_pos (sub_pos.mpr hcb) (lt_of_lt_of_le hsq_pos (hs_lb b ⟨hab.le, le_rfl⟩)))
    hva_lb hvb_lb (h2 c hc_cc).1
  have hE2 := remainder_ibp_error_bound hac hcb hlam₂ hC₂ hlam₃ hlam₄ hlam₅
    hs_cont hs₁_cont hv_cont hv₁_cont hv₂_cont hv₃_cont
    hs_deriv hv_deriv hv₁_deriv hv₂_deriv (fun _ _ ↦ rfl)
    hs_lb (fun t ht ↦ (hsv t ht).1) hv₁_lb (fun t ht ↦ (hsv t ht).2.1) (fun t ht ↦ (hsv t ht).2.2)
  have hC14 : C₂ ≤ C₂ ^ 4 := by simpa using pow_le_pow_right₀ hC₂ (by norm_num : 1 ≤ 4)
  have hpe : 0 ≤ 1 / (|deriv φ a| + Real.sqrt lam₂) + 1 / (|deriv φ b| + Real.sqrt lam₂) := by
    positivity
  have hpr : 0 ≤ (lam₃ + (b - a) * lam₄ + (b - a) ^ 2 * lam₅) / lam₂ ^ 2 +
      (b - a) * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3 := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab.le; positivity
  exact (norm_add_le _ _).trans (by
    nlinarith [hE1, hE2, hC14, hpe, hpr, show (0 : ℝ) ≤ C₂ ^ 4 by positivity])

/-- Concave stationary-phase evaluation of `∫ t in a..b, stdExp (φ t)` for a `C^5` strictly
concave phase `φ` (`-iteratedDeriv 2 φ t ∈ [lam₂, C₂ * lam₂]`), obtained from
`CircleMethod.norm_integral_stdExp_sub_stationaryPhase_le` by complex conjugation. -/
theorem norm_integral_stdExp_sub_stationaryPhase_neg_le
    {φ : ℝ → ℝ} {a b c lam₂ C₂ lam₃ lam₄ lam₅ : ℝ}
    (hac : a < c) (hcb : c < b) (hlam₂ : 0 < lam₂)
    (hcd : ContDiffOn ℝ 5 φ (Set.Icc a b)) (hstat : deriv φ c = 0)
    (h2 : ∀ t ∈ Set.Icc a b,
      lam₂ ≤ -iteratedDeriv 2 φ t ∧ -iteratedDeriv 2 φ t ≤ C₂ * lam₂)
    (h3 : ∀ t ∈ Set.Icc a b, |iteratedDeriv 3 φ t| ≤ lam₃)
    (h4 : ∀ t ∈ Set.Icc a b, |iteratedDeriv 4 φ t| ≤ lam₄)
    (h5 : ∀ t ∈ Set.Icc a b, |iteratedDeriv 5 φ t| ≤ lam₅) :
    ‖(∫ t in a..b, stdExp (φ t)) -
        stdExp (-1 / 8) * stdExp (φ c) / (Real.sqrt (-iteratedDeriv 2 φ c) : ℂ)‖ ≤
      3 * C₂ ^ 4 *
        (1 / (|deriv φ a| + Real.sqrt lam₂) +
          1 / (|deriv φ b| + Real.sqrt lam₂) +
          (lam₃ + (b - a) * lam₄ + (b - a) ^ 2 * lam₅) / lam₂ ^ 2 +
          (b - a) * (lam₃ + (b - a) * lam₄) ^ 2 / lam₂ ^ 3) := by
  have hconv := norm_integral_stdExp_sub_stationaryPhase_le (φ := fun t ↦ -φ t)
    hac hcb hlam₂ hcd.neg
    (by change deriv (-φ) c = 0; rw [deriv.neg, hstat, neg_zero])
    (fun t ht ↦ by
      have h := h2 t ht
      change lam₂ ≤ iteratedDeriv 2 (-φ) t ∧ iteratedDeriv 2 (-φ) t ≤ C₂ * lam₂
      rwa [iteratedDeriv_neg])
    (fun t ht ↦ by
      change |iteratedDeriv 3 (-φ) t| ≤ lam₃; rw [iteratedDeriv_neg, abs_neg]; exact h3 t ht)
    (fun t ht ↦ by
      change |iteratedDeriv 4 (-φ) t| ≤ lam₄; rw [iteratedDeriv_neg, abs_neg]; exact h4 t ht)
    (fun t ht ↦ by
      change |iteratedDeriv 5 (-φ) t| ≤ lam₅; rw [iteratedDeriv_neg, abs_neg]; exact h5 t ht)
  have hstar_int : star (∫ t in a..b, stdExp (φ t)) = ∫ t in a..b, stdExp (-φ t) := by
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
      Complex.conjCLE.toContinuousLinearMap (μ := volume)
      (f := fun t : ℝ ↦ stdExp (φ t))
      ((continuous_stdExp.comp_continuousOn hcd.continuousOn).intervalIntegrable_of_Icc
        (hac.trans hcb).le)
    change Complex.conjCLE.toContinuousLinearMap (∫ t in a..b, stdExp (φ t)) = _
    rw [← hcomm]; congr 1; ext t; exact star_stdExp (φ t)
  have hstar_main :
      star (stdExp (-1 / 8) * stdExp (φ c) / (Real.sqrt (-iteratedDeriv 2 φ c) : ℂ)) =
        stdExp (1 / 8) * stdExp (-φ c) / (Real.sqrt (iteratedDeriv 2 (fun t ↦ -φ t) c) : ℂ) := by
    rw [show iteratedDeriv 2 (fun t ↦ -φ t) c = -iteratedDeriv 2 φ c from iteratedDeriv_neg 2 φ c]
    simp only [star_div₀, star_mul', star_stdExp, Complex.star_def, Complex.conj_ofReal]
    ring_nf
  rw [← norm_star, star_sub, hstar_int, hstar_main]
  have hda : |deriv (fun t ↦ -φ t) a| = |deriv φ a| := by
    change |deriv (-φ) a| = _; rw [deriv.neg, abs_neg]
  have hdb : |deriv (fun t ↦ -φ t) b| = |deriv φ b| := by
    change |deriv (-φ) b| = _; rw [deriv.neg, abs_neg]
  rwa [hda, hdb] at hconv

end MainTheorems

end CircleMethod
