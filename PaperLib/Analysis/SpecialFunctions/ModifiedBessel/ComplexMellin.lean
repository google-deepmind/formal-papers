module

public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Complex-Order Modified Bessel Function of the Second Kind

Complex-order, complex-argument theory of Macdonald's modified Bessel function `Complex.besselKC`
on `{z : ℂ | 0 < z.re}`, proved under standard Lean axioms:

1. **Schläfli integral and sharp domain**: `Complex.besselKC ν z`, sharp integrability equivalence
   `BesselKCIntegrable ν z ↔ 0 < z.re`, bridges to `Complex.besselK` and `Real.besselK`, symmetry
   `besselKC (-ν) z = besselKC ν z`, and `‖besselKC ν z‖ ≤ Real.besselK ν.re z.re`.
2. **Holomorphy**: `AnalyticOnNhd ℂ (besselKC ν) {z : ℂ | 0 < z.re}` and
   `Differentiable ℂ (fun ν ↦ besselKC ν z)` for `0 < z.re`.
3. **Basset–Macdonald integral and half-order evaluation**: `besselKC_eq_basset_integral` on
   `(0, ∞)` and `besselKC (1 / 2) z = (π / (2 * z)) ^ (1 / 2) * exp (-z)` on `{0 < z.re}`.
4. **Mellin transform and Mellin–Barnes inversion**: `hasMellin_besselKC_kernel` evaluating the
   Mellin transform to `Γ(s + a) * Γ(s + b)`, and sectorial Mellin–Barnes representations via
   `holomorphicMellinInv` on `slitPlane` and `verticalLineIntegral` on `{|u.im| < π}`.

## Main declarations

* `Complex.besselKC`, `Complex.besselKC_def`, `Complex.besselKC_apply`,
  `Complex.BesselKCIntegrable`, `Complex.besselKCIntegrable_def`,
  `Complex.besselKCIntegrable_iff`, `Complex.exists_besselKCIntegrable`,
  `Complex.exists_not_besselKCIntegrable`.
* `Complex.besselKC_ofReal_left`, `Complex.besselKC_ofReal`, `Complex.besselKC_neg_left`,
  `Complex.norm_besselKC_le`, `Complex.analyticOnNhd_besselKC_right`,
  `Complex.differentiable_besselKC_left`.
* `Complex.integrableOn_bassetMacdonald_complex`, `Complex.besselKC_eq_basset_integral`,
  `Complex.besselKC_one_half`.
* `Complex.hasMellin_besselKC_kernel`, `Complex.verticalLineIntegral_Gamma_mul_Gamma_eq_besselKC`,
  `Complex.holomorphicMellinInv_Gamma_mul_Gamma_eq_besselKC`.

## References

* Diksha Rani Bansal, Bibekananda Maji, *An extension of Ramanujan-Guinand identity for the
  Dedekind zeta function and a new formula for $ζ_\mathbb{F}(2)$ and $ζ_\mathbb{F}(2m+1)$*,
  arXiv:2608.07094 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Complex

/-! ### Definition, sharp integrability domain, bridges, and modulus bound -/

/-- Complex-order, complex-argument Macdonald modified Bessel function of the second kind on
`{z : ℂ | 0 < z.re}`, defined via Schläfli's integral
`K_ν(z) = ∫ t in Ioi 0, exp (-z * cosh t) * cosh (ν * t)`. -/
noncomputable def besselKC (ν z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ))

/-- Function-level unfolding equation for `Complex.besselKC`. -/
theorem besselKC_def :
    besselKC = fun ν z ↦
      ∫ t in Set.Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ)) := by
  rfl

/-- Pointwise evaluation formula for `Complex.besselKC`. -/
theorem besselKC_apply (ν z : ℂ) :
    besselKC ν z = ∫ t in Set.Ioi (0 : ℝ), exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ)) := by
  rfl

/-- Integrability predicate for Schläfli's integral defining `Complex.besselKC ν z` on
`(0, ∞)`. -/
def BesselKCIntegrable (ν z : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ))) (Set.Ioi 0)

/-- Unfolding equivalence for `Complex.BesselKCIntegrable`. -/
theorem besselKCIntegrable_def (ν z : ℂ) :
    BesselKCIntegrable ν z ↔
      IntegrableOn (fun t : ℝ ↦ exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ)))
        (Set.Ioi 0) := by
  rfl

private lemma norm_cosh_le_cosh_re (w : ℂ) : ‖cosh w‖ ≤ Real.cosh w.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, norm_ofNat]
  have h := norm_add_le (exp w) (exp (-w))
  rw [norm_exp, norm_exp, neg_re] at h; linarith

private lemma norm_sinh_le_cosh_re (w : ℂ) : ‖sinh w‖ ≤ Real.cosh w.re := by
  rw [Complex.sinh, Real.cosh_eq, norm_div, norm_ofNat]
  have h := norm_sub_le (exp w) (exp (-w))
  rw [norm_exp, norm_exp, neg_re] at h; linarith

private lemma abs_sinh_re_le_norm_cosh (w : ℂ) : |Real.sinh w.re| ≤ ‖cosh w‖ := by
  rw [Complex.cosh, Real.sinh_eq, norm_div, norm_ofNat, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have h1 := norm_sub_le (exp w + exp (-w)) (exp (-w))
  have h2 := norm_sub_le (exp w + exp (-w)) (exp w)
  rw [add_sub_cancel_right, norm_exp, norm_exp, neg_re] at h1
  rw [add_sub_cancel_left, norm_exp, norm_exp, neg_re] at h2
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) zero_le_two

private lemma norm_besselKCIntegrand_le (ν z : ℂ) (t : ℝ) :
    ‖exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ))‖ ≤
      Real.exp (-z.re * Real.cosh t) * Real.cosh (ν.re * t) := by
  rw [norm_mul, norm_exp, show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_re] using norm_cosh_le_cosh_re (ν * (t : ℂ)))
    (Real.exp_pos _).le

private lemma besselKCIntegrable_of_re_pos (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    BesselKCIntegrable ν z := by
  rw [besselKCIntegrable_def]
  exact (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hz).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_besselKCIntegrand_le ν z))

private lemma not_integrableOn_of_norm_ge {f : ℝ → ℂ} {S : Set ℝ} {c : ℝ}
    (hS : MeasurableSet S) (hvol : volume S = ⊤) (hc : 0 < c) (hge : ∀ t ∈ S, c ≤ ‖f t‖) :
    ¬ IntegrableOn f S := fun hint ↦
  (((integrableOn_const_iff).mp (hint.integrable.norm.mono' aestronglyMeasurable_const
    ((ae_restrict_mem hS).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg hc.le]; exact hge t ht))).resolve_left
    (eNorm_eq_zero.not.mpr hc.ne')).ne hvol

private lemma not_besselKCIntegrable_of_re_nonpos (ν : ℂ) {z : ℂ} (hz : z.re ≤ 0) :
    ¬ BesselKCIntegrable ν z := by
  rw [besselKCIntegrable_def]; intro hint
  have hexp_ge : ∀ t : ℝ, 1 ≤ ‖exp (-z * (Real.cosh t : ℂ))‖ := fun t ↦ by
    rw [norm_exp, show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
    exact Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hz) (Real.cosh_pos t).le)
  rcases ne_or_eq ν.re 0 with hνre | hνre
  · have hpos : 0 < Real.sinh |ν.re| := Real.sinh_pos_iff.mpr (abs_pos.mpr hνre)
    refine not_integrableOn_of_norm_ge measurableSet_Ioi (by simp) hpos (fun t (ht : 1 < t) ↦ ?_)
      (hint.mono_set (Ioi_subset_Ioi zero_le_one))
    have hle : |ν.re| ≤ |ν.re * t| := by
      rw [abs_mul, abs_of_pos (zero_lt_one.trans ht)]
      exact le_mul_of_one_le_right (abs_nonneg _) ht.le
    have habs_sh : Real.sinh |ν.re * t| = |Real.sinh (ν.re * t)| := by
      rcases le_or_gt 0 (ν.re * t) with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0)]
      · rw [abs_of_neg h0, Real.sinh_neg, abs_of_neg (Real.sinh_neg_iff.mpr h0)]
    have hsh : Real.sinh |ν.re| ≤ ‖cosh (ν * (t : ℂ))‖ :=
      (Real.sinh_le_sinh.mpr hle).trans (habs_sh.trans_le
        (by simpa [mul_re] using abs_sinh_re_le_norm_cosh (ν * (t : ℂ))))
    rw [norm_mul]; nlinarith [hexp_ge t]
  · rcases eq_or_ne ν.im 0 with hνim | hνim
    · have hν0 : ν = 0 := Complex.ext hνre hνim
      exact not_integrableOn_of_norm_ge measurableSet_Ioi (by simp) zero_lt_one
        (fun t _ ↦ by simpa [hν0] using hexp_ge t) hint
    · set ω : ℝ := |ν.im|
      have hω : 0 < ω := abs_pos.mpr hνim
      let I_k : ℕ → Set ℝ := fun k ↦
        Ioc ((2 * Real.pi * (k : ℝ)) / ω) ((2 * Real.pi * (k : ℝ) + Real.pi / 3) / ω)
      have hdisj_lt : ∀ {j k : ℕ}, j < k → Disjoint (I_k j) (I_k k) := fun {j k} hlt ↦ by
        rw [Set.disjoint_iff]; rintro t ⟨hj, hk⟩
        have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        have h1 : (2 * Real.pi * (j : ℝ) + Real.pi / 3) / ω ≤ (2 * Real.pi * (k : ℝ)) / ω :=
          div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hω.le
        linarith [hj.2, hk.1]
      have hdisj : Pairwise (Function.onFun Disjoint I_k) := fun j k hjk ↦
        (lt_or_gt_of_ne hjk).elim hdisj_lt fun hgt ↦ (hdisj_lt hgt).symm
      have hS_top : volume (⋃ k : ℕ, I_k k) = ⊤ := by
        rw [measure_iUnion hdisj (fun _ ↦ measurableSet_Ioc)]
        have hlen : ∀ k : ℕ, volume (I_k k) = ENNReal.ofReal ((Real.pi / 3) / ω) := fun k ↦ by
          rw [Real.volume_Ioc]; congr 1; ring
        simp_rw [hlen]
        exact ENNReal.tsum_const_eq_top_of_ne_zero
          (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
      have hS_sub : (⋃ k : ℕ, I_k k) ⊆ Ioi 0 := fun t ht ↦ by
        rcases mem_iUnion.mp ht with ⟨k, hk⟩; exact lt_of_le_of_lt (by positivity) hk.1
      refine not_integrableOn_of_norm_ge (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc) hS_top
        (by positivity : (0 : ℝ) < 1 / 2) (fun t ht ↦ ?_) (hint.mono_set hS_sub)
      rcases mem_iUnion.mp ht with ⟨k, htk⟩
      have hνeq : ν * (t : ℂ) = ((ν.im * t : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [hνre]
      have hcos_eq : ‖cosh (ν * (t : ℂ))‖ = |Real.cos (ω * t)| := by
        rw [hνeq, cosh_mul_I, ← ofReal_cos, norm_real, Real.norm_eq_abs]
        rcases le_or_gt 0 ν.im with h0 | h0
        · rw [show ω = ν.im from abs_of_nonneg h0]
        · rw [show ω = -ν.im from abs_of_neg h0, neg_mul, Real.cos_neg]
      set θ : ℝ := ω * t - 2 * Real.pi * (k : ℝ)
      have hθ_lo : 0 < θ := by have := (div_lt_iff₀ hω).mp htk.1; dsimp [θ]; linarith
      have hθ_hi : θ ≤ Real.pi / 3 := by have := (le_div_iff₀ hω).mp htk.2; dsimp [θ]; linarith
      have hcos_θ : Real.cos (ω * t) = Real.cos θ := by
        rw [show ω * t = θ + (k : ℝ) * (2 * Real.pi) by dsimp [θ]; ring]
        exact Real.cos_add_nat_mul_two_pi θ k
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_lo.le (by linarith [Real.pi_pos]) hθ_hi
      rw [norm_mul, hcos_eq, hcos_θ, abs_of_nonneg (by linarith)]; nlinarith [hexp_ge t]

/-- Sharp integrability domain characterization: `BesselKCIntegrable ν z ↔ 0 < z.re`. -/
@[simp, grind =]
theorem besselKCIntegrable_iff {ν z : ℂ} : BesselKCIntegrable ν z ↔ 0 < z.re :=
  ⟨fun h ↦ lt_of_not_ge fun hz ↦ not_besselKCIntegrable_of_re_nonpos ν hz h,
    besselKCIntegrable_of_re_pos ν⟩

/-- Non-vacuity witness: for every `ν : ℂ`, there exists `z` satisfying `BesselKCIntegrable`. -/
theorem exists_besselKCIntegrable (ν : ℂ) : ∃ z : ℂ, BesselKCIntegrable ν z := ⟨1, by simp⟩

/-- Non-tautology witness: for every `ν : ℂ`, there exists `z` failing `BesselKCIntegrable`. -/
theorem exists_not_besselKCIntegrable (ν : ℂ) : ∃ z : ℂ, ¬ BesselKCIntegrable ν z := ⟨I, by simp⟩

/-- Compatibility of `Complex.besselKC` with `Complex.besselK` for real orders `ν : ℝ`. -/
@[simp, grind =]
theorem besselKC_ofReal_left (ν : ℝ) (z : ℂ) : besselKC (ν : ℂ) z = besselK ν z := by
  rw [besselKC_apply, besselK_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [← ofReal_mul, ← ofReal_cosh (ν * t)]

/-- Compatibility of `Complex.besselKC` with `Real.besselK` for real order and argument. -/
theorem besselKC_ofReal (ν x : ℝ) : besselKC (ν : ℂ) (x : ℂ) = (Real.besselK ν x : ℂ) := by
  rw [besselKC_ofReal_left, besselK_ofReal]

/-- Order symmetry `Complex.besselKC (-ν) z = Complex.besselKC ν z`. -/
@[simp, grind =]
theorem besselKC_neg_left (ν z : ℂ) : besselKC (-ν) z = besselKC ν z := by
  simp only [besselKC_apply, neg_mul, cosh_neg]

/-- Modulus bound `‖besselKC ν z‖ ≤ Real.besselK ν.re z.re` on `{z : ℂ | 0 < z.re}`. -/
theorem norm_besselKC_le {ν z : ℂ} (hz : 0 < z.re) : ‖besselKC ν z‖ ≤ Real.besselK ν.re z.re := by
  rw [besselKC_apply, Real.besselK_def]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (besselKCIntegrable_of_re_pos ν hz).norm
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν.re hz) measurableSet_Ioi
      fun t _ ↦ norm_besselKCIntegrand_le ν z t)

/-! ### Holomorphy in argument and order -/

private lemma two_mul_cosh_mul_cosh_real (μ t : ℝ) :
    2 * Real.cosh t * Real.cosh (μ * t) = Real.cosh ((μ - 1) * t) + Real.cosh ((μ + 1) * t) := by
  rw [show (μ - 1) * t = μ * t - t by ring, show (μ + 1) * t = μ * t + t by ring,
    Real.cosh_sub, Real.cosh_add]; ring

/-- `Complex.besselKC ν` is complex-analytic on the open right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem analyticOnNhd_besselKC_right (ν : ℂ) :
    AnalyticOnNhd ℂ (besselKC ν) {z : ℂ | 0 < z.re} := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ (hz₀ : 0 < z₀.re) ↦ ?_)
    (isOpen_lt continuous_const continuous_re)
  have hz2 : 0 < z₀.re / 2 := half_pos hz₀
  let F : ℂ → ℝ → ℂ := fun w t ↦ exp (-w * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    -(exp (-w * (Real.cosh t : ℂ)) * (Real.cosh t : ℂ) * cosh (ν * (t : ℂ)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := {w : ℂ | z₀.re / 2 < w.re}) (F := F) (F' := F')
    (bound := fun t ↦ (Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.cosh ((ν.re - 1) * t) +
      Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.cosh ((ν.re + 1) * t)) / 2)
    ((isOpen_lt continuous_const continuous_re).mem_nhds (half_lt_self hz₀))
    (Filter.Eventually.of_forall fun w ↦ (by fun_prop : Continuous (F w)).aestronglyMeasurable)
    (besselKCIntegrable_of_re_pos ν hz₀) (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t w (hw : z₀.re / 2 < w.re) ↦ by
      dsimp only [F']
      rw [norm_neg, norm_mul, norm_mul, norm_exp, norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.cosh_pos t),
        show (-w * (Real.cosh t : ℂ)).re = -w.re * Real.cosh t by simp]
      have hexp : Real.exp (-w.re * Real.cosh t) ≤ Real.exp (-(z₀.re / 2) * Real.cosh t) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos t])
      have hcosh : ‖cosh (ν * (t : ℂ))‖ ≤ Real.cosh (ν.re * t) := by
        simpa [mul_re] using norm_cosh_le_cosh_re (ν * (t : ℂ))
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hexp (Real.cosh_pos t).le) hcosh
        (norm_nonneg _) (by positivity)
      linarith [show Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.cosh t * Real.cosh (ν.re * t) =
          (Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.cosh ((ν.re - 1) * t) +
            Real.exp (-(z₀.re / 2) * Real.cosh t) * Real.cosh ((ν.re + 1) * t)) / 2 by
        linear_combination
          Real.exp (-(z₀.re / 2) * Real.cosh t) / 2 * two_mul_cosh_mul_cosh_real ν.re t])
    (((Real.integrableOn_exp_neg_mul_cosh_mul_cosh (ν.re - 1) hz2).add
      (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (ν.re + 1) hz2)).div_const 2)
    (Filter.Eventually.of_forall fun t w _ ↦ by
      have h1 : HasDerivAt (fun u : ℂ ↦ -u * (Real.cosh t : ℂ)) (-(Real.cosh t : ℂ)) w :=
        ((hasDerivAt_id w).neg.mul_const _).congr_deriv (by ring)
      exact (h1.cexp.mul_const _).congr_deriv
        (by dsimp only [F']; ring))).2.differentiableAt.differentiableWithinAt

/-- For every `z : ℂ` with `0 < z.re`, the order map `ν ↦ besselKC ν z` is entire on `ℂ`. -/
theorem differentiable_besselKC_left {z : ℂ} (hz : 0 < z.re) :
    Differentiable ℂ (fun ν ↦ besselKC ν z) := fun ν₀ ↦ by
  set R : ℝ := ‖ν₀‖ + 1
  let G : ℂ → ℝ → ℂ := fun ν t ↦ exp (-z * (Real.cosh t : ℂ)) * cosh (ν * (t : ℂ))
  let G' : ℂ → ℝ → ℂ := fun ν t ↦ exp (-z * (Real.cosh t : ℂ)) * ((t : ℂ) * sinh (ν * (t : ℂ)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball ν₀ 1) (F := G) (F' := G')
    (bound := fun t ↦ 2 * (Real.exp (-z.re * Real.cosh t) * Real.cosh ((R + 1) * t)))
    (Metric.ball_mem_nhds ν₀ zero_lt_one)
    (Filter.Eventually.of_forall fun ν ↦ (by fun_prop : Continuous (G ν)).aestronglyMeasurable)
    (besselKCIntegrable_of_re_pos ν₀ hz) (by fun_prop : Continuous (G' ν₀)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) ν hν
      dsimp only [G']
      rw [norm_mul, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, abs_of_pos ht,
        show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
      have hν_norm : |ν.re| ≤ R := by
        rw [Metric.mem_ball, dist_eq_norm] at hν
        exact (abs_re_le_norm ν).trans (by dsimp [R]; linarith [norm_sub_norm_le ν ν₀])
      have h2 : Real.cosh (ν.re * t) ≤ Real.exp (R * t) := by
        have hc : Real.cosh (ν.re * t) ≤ Real.exp |ν.re * t| := by
          rw [Real.cosh_eq]
          linarith [Real.exp_le_exp.mpr (le_abs_self (ν.re * t)),
            Real.exp_le_exp.mpr (neg_le_abs (ν.re * t))]
        exact hc.trans (Real.exp_le_exp.mpr (by
          rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_right hν_norm ht.le))
      have h1 : ‖sinh (ν * (t : ℂ))‖ ≤ Real.cosh (ν.re * t) := by
        simpa [mul_re] using norm_sinh_le_cosh_re (ν * (t : ℂ))
      have hsinh_le : ‖sinh (ν * (t : ℂ))‖ ≤ Real.exp (R * t) := h1.trans h2
      have hprod : t * ‖sinh (ν * (t : ℂ))‖ ≤ 2 * Real.cosh ((R + 1) * t) := by
        calc t * ‖sinh (ν * (t : ℂ))‖ ≤ Real.exp t * Real.exp (R * t) :=
              mul_le_mul (by linarith [Real.add_one_le_exp t]) hsinh_le
                (norm_nonneg _) (Real.exp_pos t).le
          _ = Real.exp ((R + 1) * t) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ 2 * Real.cosh ((R + 1) * t) := by
              rw [Real.cosh_eq]; linarith [Real.exp_pos (-((R + 1) * t))]
      nlinarith [Real.exp_pos (-z.re * Real.cosh t)])
    ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh (R + 1) hz).const_mul 2)
    (Filter.Eventually.of_forall fun t ν _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ w * (t : ℂ)) (t : ℂ) ν := by
        simpa using (hasDerivAt_id ν).mul_const (t : ℂ)
      exact ((h1.ccosh).const_mul _).congr_deriv (by dsimp only [G']; ring))).2.differentiableAt

/-! ### Basset–Macdonald integral on `(0, ∞)` and half-order evaluation -/

private lemma ofReal_cpow_of_pos {u : ℝ} (hu : 0 < u) (w : ℂ) :
    (u : ℂ) ^ w = exp ((Real.log u : ℂ) * w) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ofReal_log hu.le]

/-- Integrability of the complex Basset–Macdonald integrand
`u ↦ u ^ (ν - 1) * exp (-(z / 2) * (u + u⁻¹))` on `(0, ∞)` for `0 < z.re`. -/
theorem integrableOn_bassetMacdonald_complex (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (ν - 1) * exp (-(z / 2) * ((u : ℂ) + (u : ℂ)⁻¹)))
      (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun u : ℝ ↦ (u : ℂ) ^ (ν - 1) * exp (-(z / 2) * ((u : ℂ) + (u : ℂ)⁻¹))) (Ioi 0) :=
    fun u (hu : 0 < u) ↦ ((continuousAt_ofReal_cpow_const u (ν - 1) (Or.inr hu.ne')).mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (continuous_ofReal.continuousAt.add ((continuousAt_inv₀
          (ofReal_ne_zero.mpr hu.ne')).comp continuous_ofReal.continuousAt))))).continuousWithinAt
  refine (Real.integrableOn_bassetMacdonald ν.re hz).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  refine le_of_eq ?_
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re, norm_exp]; congr 2
  rw [← ofReal_inv, ← ofReal_add, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, div_ofNat_re]; ring

/-- **Basset–Macdonald integral representation** of `Complex.besselKC`: for `ν : ℂ` and
`0 < z.re`, `besselKC ν z = (1 / 2) * ∫ u in Ioi 0, u ^ (ν - 1) * exp (-(z / 2) * (u + u⁻¹))`. -/
theorem besselKC_eq_basset_integral (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselKC ν z =
      (1 / 2 : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
        (u : ℂ) ^ (ν - 1) * exp (-(z / 2) * ((u : ℂ) + (u : ℂ)⁻¹)) := by
  let g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (ν - 1) * exp (-(z / 2) * ((u : ℂ) + (u : ℂ)⁻¹))
  let f : ℝ → ℂ := fun t ↦ exp (-z * (Real.cosh t : ℂ) + ν * (t : ℂ))
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by rw [image_univ, Real.range_exp]
  have hstep : ∀ t : ℝ, |Real.exp t| • g (Real.exp t) = f t := fun t ↦ by
    dsimp only [g, f]
    rw [abs_of_pos (Real.exp_pos t), Complex.real_smul, ofReal_cpow_of_pos (Real.exp_pos t),
      Real.log_exp, ← ofReal_inv, ← Real.exp_neg, ofReal_exp, ofReal_exp, ← mul_assoc,
      ← exp_add, ← exp_add]
    congr 1
    rw [Real.cosh_eq, ofReal_div, ofReal_add, ofReal_exp, ofReal_exp, ofReal_neg, ofReal_ofNat]
    ring
  have hf_int : Integrable f := by
    have hb := integrableOn_bassetMacdonald_complex ν hz
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn] at hb
    exact integrableOn_univ.mp (hb.congr_fun (fun t _ ↦ hstep t) MeasurableSet.univ)
  have hchg : (∫ u in Ioi (0 : ℝ), g u) = ∫ t : ℝ, f t := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn,
      setIntegral_congr_fun MeasurableSet.univ fun t _ ↦ hstep t, setIntegral_univ]
  have hneg_img : (fun t : ℝ ↦ -t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨s, hs, hst⟩ ↦ by linarith, fun ht ↦ ⟨-t, neg_pos.mpr ht, neg_neg t⟩⟩
  have hIio : (∫ t in Iio (0 : ℝ), f t) = ∫ t in Ioi (0 : ℝ), f (-t) := by
    rw [← hneg_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) neg_injective.injOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
  have hsplit : (∫ t : ℝ, f t) = 2 * besselKC ν z := by
    rw [← integral_add_compl measurableSet_Iio hf_int, compl_Iio,
      setIntegral_congr_set Ioi_ae_eq_Ici.symm, hIio,
      ← integral_add (hf_int.comp_neg.integrableOn) hf_int.integrableOn, besselKC_apply,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [f]; rw [Real.cosh_neg, ofReal_neg, mul_neg, exp_add, exp_add, Complex.cosh]; ring
  rw [hchg, hsplit]; ring

private lemma tendsto_one_add_inv_nhdsNE :
    Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
  have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_ofReal.tendsto 1).comp hre) (Filter.Eventually.of_forall fun n heq ↦ by
      have hre' := congrArg Complex.re heq; simp only [ofReal_re, one_re] at hre'
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

private lemma eqOn_rightHalfPlane_of_eqOn_pos {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hpos : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ)) : EqOn f g {z : ℂ | 0 < z.re} :=
  hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected (by simp)
    (tendsto_one_add_inv_nhdsNE.frequently (Frequently.of_forall fun n ↦ hpos _ (by positivity)))

/-- Half-order closed form: for `0 < z.re`,
`besselKC (1 / 2) z = ((π : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z)`. -/
theorem besselKC_one_half {z : ℂ} (hz : 0 < z.re) :
    besselKC (1 / 2) z = ((Real.pi : ℂ) / (2 * z)) ^ (1 / 2 : ℂ) * exp (-z) := by
  have hrhs_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ ((Real.pi : ℂ) / (2 * w)) ^ (1 / 2 : ℂ) * exp (-w))
      {w : ℂ | 0 < w.re} := fun w (hw : 0 < w.re) ↦ by
    have hw0 : 2 * w ≠ 0 := mul_ne_zero two_ne_zero (fun h0 ↦ by simp [h0] at hw)
    have hslit : (Real.pi : ℂ) / (2 * w) ∈ slitPlane := by
      refine mem_slitPlane_iff.mpr (Or.inl ?_)
      rw [div_eq_mul_inv, show ((Real.pi : ℂ) * (2 * w)⁻¹).re = Real.pi * ((2 * w)⁻¹).re by
        rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]]
      have hre2 : 0 < (2 * w).re := by simpa using hw
      exact mul_pos Real.pi_pos (by rw [inv_re]; exact div_pos hre2 (normSq_pos.mpr hw0))
    exact ((analyticAt_const.div (analyticAt_const.mul analyticAt_id) hw0).cpow
      analyticAt_const hslit).mul analyticAt_id.neg.cexp
  refine eqOn_rightHalfPlane_of_eqOn_pos (analyticOnNhd_besselKC_right (1 / 2)) hrhs_ana
    (fun x hx ↦ ?_) hz
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, besselKC_ofReal,
    Real.besselK_one_half hx, show (Real.pi : ℂ) / (2 * (x : ℂ)) =
      ((Real.pi / (2 * x) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow (by positivity : 0 ≤ Real.pi / (2 * x)), ← Real.sqrt_eq_rpow]
  push_cast; rfl

/-! ### Mellin transform and Mellin–Barnes representation -/

private lemma mellin_besselKC_slice_eq (a b s : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (s - 1) * (2 * (x : ℂ) ^ ((a + b) / 2) * besselKC (a - b) (2 * (Real.sqrt x : ℂ))) =
      ∫ p in Ioi (0 : ℝ), (p : ℂ) ^ (a - b - 1) * exp (-(p : ℂ)) *
        ((x : ℂ) ^ (s + b - 1) * exp (-((x : ℂ) / (p : ℂ)))) := by
  set r : ℝ := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  let K : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (a - b - 1) * exp (-(r : ℂ) * ((u : ℂ) + (u : ℂ)⁻¹))
  rw [besselKC_eq_basset_integral (a - b) (by simpa using hr),
    show 2 * (r : ℂ) / 2 = (r : ℂ) by ring]
  have hscale := integral_comp_mul_left_Ioi K 0 (inv_pos.mpr hr)
  rw [mul_zero, inv_inv, Complex.real_smul] at hscale
  have hint_eq : (∫ u in Ioi (0 : ℝ), K u) = (r : ℂ)⁻¹ * ∫ p in Ioi (0 : ℝ), K (r⁻¹ * p) := by
    rw [hscale, ← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
  change (x : ℂ) ^ (s - 1) * (2 * (x : ℂ) ^ ((a + b) / 2) * ((1 / 2 : ℂ) * ∫ u in Ioi 0, K u)) = _
  rw [hint_eq, show (x : ℂ) ^ (s - 1) * (2 * (x : ℂ) ^ ((a + b) / 2) *
      ((1 / 2 : ℂ) * ((r : ℂ)⁻¹ * ∫ p in Ioi (0 : ℝ), K (r⁻¹ * p)))) =
      ((x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((a + b) / 2) * (r : ℂ)⁻¹) *
        ∫ p in Ioi (0 : ℝ), K (r⁻¹ * p) by ring, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun p (hp : 0 < p) ↦ ?_
  dsimp only [K]
  have hrp : 0 < r⁻¹ * p := mul_pos (inv_pos.mpr hr) hp
  have hr_inv : (r : ℂ)⁻¹ = exp (-(Real.log x : ℂ) / 2) := by
    rw [← ofReal_inv, ← Real.exp_log hr, ← Real.exp_neg, ofReal_exp, Real.log_sqrt hx.le]
    congr 1; push_cast; ring
  have hlog_rp : Real.log (r⁻¹ * p) = Real.log p - Real.log x / 2 := by
    rw [Real.log_mul (inv_pos.mpr hr).ne' hp.ne', Real.log_inv, Real.log_sqrt hx.le]; ring
  have hexp_arg : -(r : ℂ) * (((r⁻¹ * p : ℝ) : ℂ) + (((r⁻¹ * p : ℝ) : ℂ))⁻¹) =
      -(p : ℂ) + (-((x : ℂ) / (p : ℂ))) := by
    have hrx : (r : ℂ) * (r : ℂ) = (x : ℂ) := by exact_mod_cast Real.mul_self_sqrt hx.le
    push_cast; field_simp [hr0, ofReal_ne_zero.mpr hp.ne']; linear_combination -hrx
  rw [ofReal_cpow_of_pos hx (s - 1), ofReal_cpow_of_pos hx ((a + b) / 2), hr_inv,
    ofReal_cpow_of_pos hrp (a - b - 1), hlog_rp, ofReal_cpow_of_pos hp (a - b - 1),
    ofReal_cpow_of_pos hx (s + b - 1), hexp_arg, exp_add]
  simp only [← exp_add]; congr 1; push_cast; ring

/-- **Mellin transform of the complex-order Macdonald kernel** (DLMF 10.32.13 / Watson §6.5):
for `-a.re < s.re` and `-b.re < s.re`, the Mellin transform of
`x ↦ 2 * x ^ ((a + b) / 2) * besselKC (a - b) (2 * √x)` at `s` is `Γ(s + a) * Γ(s + b)`. -/
theorem hasMellin_besselKC_kernel (a b : ℂ) {s : ℂ} (ha : -a.re < s.re) (hb : -b.re < s.re) :
    HasMellin (fun x : ℝ ↦ 2 * (x : ℂ) ^ ((a + b) / 2) * besselKC (a - b) (2 * (Real.sqrt x : ℂ)))
      s (Gamma (s + a) * Gamma (s + b)) := by
  have ha' : 0 < (s + a).re := by simp only [add_re]; linarith
  have hb' : 0 < (s + b).re := by simp only [add_re]; linarith
  let H : ℝ → ℝ → ℂ := fun x p ↦
    (p : ℂ) ^ (a - b - 1) * exp (-(p : ℂ)) * ((x : ℂ) ^ (s + b - 1) * exp (-((x : ℂ) / (p : ℂ))))
  have hH_meas : AEStronglyMeasurable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    rintro ⟨x, p⟩ ⟨(hx : 0 < x), (hp : 0 < p)⟩
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ) ^ (a - b - 1)) (x, p) :=
      ContinuousAt.comp (g := fun v : ℝ ↦ (v : ℂ) ^ (a - b - 1)) (f := Prod.snd)
        (continuousAt_ofReal_cpow_const p (a - b - 1) (Or.inr hp.ne')) continuous_snd.continuousAt
    have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (s + b - 1)) (x, p) :=
      ContinuousAt.comp (g := fun v : ℝ ↦ (v : ℂ) ^ (s + b - 1)) (f := Prod.fst)
        (continuousAt_ofReal_cpow_const x (s + b - 1) (Or.inr hx.ne')) continuous_fst.continuousAt
    have he2 : ContinuousAt (fun q : ℝ × ℝ ↦ exp (-((q.1 : ℂ) / (q.2 : ℂ)))) (x, p) :=
      Complex.continuous_exp.continuousAt.comp (((continuous_ofReal.continuousAt.comp
        continuous_fst.continuousAt).div (continuous_ofReal.continuousAt.comp
          continuous_snd.continuousAt) (ofReal_ne_zero.mpr hp.ne')).neg)
    exact ((hc1.mul (by fun_prop)).mul (hc2.mul he2)).continuousWithinAt
  have hH_norm : ∀ x p : ℝ, 0 < x → 0 < p → ‖H x p‖ =
      p ^ ((a - b).re - 1) * Real.exp (-p) * (x ^ ((s + b).re - 1) * Real.exp (-(p⁻¹ * x))) :=
    fun x p hx hp ↦ by
      dsimp only [H]
      rw [norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hp,
        norm_cpow_eq_rpow_re_of_pos hx, norm_exp, norm_exp,
        show (a - b - 1).re = (a - b).re - 1 by simp,
        show (s + b - 1).re = (s + b).re - 1 by simp,
        show (-(p : ℂ)).re = -p by simp,
        show (-((x : ℂ) / (p : ℂ))).re = -(p⁻¹ * x) by rw [← ofReal_div, neg_re, ofReal_re]; ring]
  have hH_prod : Integrable (Function.uncurry H)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hH_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p (hp : 0 < p)
      have hx_meas : ContinuousOn (fun x : ℝ ↦ H x p) (Ioi 0) := fun x (hx : 0 < x) ↦
        (continuousAt_const.mul
          ((continuousAt_ofReal_cpow_const x (s + b - 1) (Or.inr hx.ne')).mul
            (by fun_prop))).continuousWithinAt
      refine ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := (s + b).re - 1) (p := 1) (b := p⁻¹)
        (by linarith) one_pos (inv_pos.mpr hp)).const_mul
          (p ^ ((a - b).re - 1) * Real.exp (-p))).mono'
            (hx_meas.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      dsimp only [Function.uncurry_apply_pair]; rw [hH_norm x p hx hp, Real.rpow_one, neg_mul]
    · have hp_real : IntegrableOn
          (fun p : ℝ ↦ Real.Gamma (s + b).re * (Real.exp (-p) * p ^ ((s + a).re - 1))) (Ioi 0) :=
        (Real.GammaIntegral_convergent ha').const_mul _
      refine hp_real.congr_fun (fun p (hp : 0 < p) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry_apply_pair]
      have hcongr : (∫ x in Ioi (0 : ℝ), ‖H x p‖) = (p ^ ((a - b).re - 1) * Real.exp (-p)) *
          ∫ x in Ioi (0 : ℝ), x ^ ((s + b).re - 1) * Real.exp (-(p⁻¹ * x)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ hH_norm x p hx hp
      rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hb' (inv_pos.mpr hp), one_div, inv_inv]
      have hrp : p ^ ((a - b).re - 1) * p ^ (s + b).re = p ^ ((s + a).re - 1) := by
        rw [← Real.rpow_add hp]; congr 1; simp only [sub_re, add_re]; ring
      rw [← hrp]; ring
  refine ⟨by
    rw [MellinConvergent]; refine hH_prod.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Function.uncurry_apply_pair, smul_eq_mul] using
      (mellin_besselKC_slice_eq a b s hx).symm, ?_⟩
  rw [mellin]
  have hlhs : (∫ x in Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) •
        (2 * (x : ℂ) ^ ((a + b) / 2) * besselKC (a - b) (2 * (Real.sqrt x : ℂ)))) =
      ∫ x in Ioi (0 : ℝ), ∫ p in Ioi (0 : ℝ), H x p :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ mellin_besselKC_slice_eq a b s hx
  rw [hlhs, integral_integral_swap hH_prod]
  have dinner : ∀ p : ℝ, 0 < p →
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s + b - 1) * exp (-((x : ℂ) / (p : ℂ)))) =
        (p : ℂ) ^ (s + b) * Gamma (s + b) := fun p hp ↦ by
    have hsc := integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ (x : ℂ) ^ (s + b - 1) * exp (-((x : ℂ) / (p : ℂ)))) 0 hp
    rw [mul_zero, Complex.real_smul, ofReal_inv] at hsc
    have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    have hsc' : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s + b - 1) * exp (-((x : ℂ) / (p : ℂ)))) =
        (p : ℂ) * ∫ q in Ioi (0 : ℝ),
          (((p * q : ℝ) : ℂ) ^ (s + b - 1) * exp (-(((p * q : ℝ) : ℂ) / (p : ℂ)))) := by
      field_simp [hp0] at hsc ⊢; linear_combination -hsc
    rw [hsc', ← integral_const_mul, Gamma_eq_integral hb', GammaIntegral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun q (hq : 0 < q) ↦ ?_
    rw [ofReal_cpow_of_pos (mul_pos hp hq) (s + b - 1), Real.log_mul hp.ne' hq.ne',
      ofReal_cpow_of_pos hp (s + b), ofReal_cpow_of_pos hq (s + b - 1),
      show ((p * q : ℝ) : ℂ) / (p : ℂ) = (q : ℂ) by push_cast; exact mul_div_cancel_left₀ _ hp0,
      ofReal_exp, ofReal_neg]
    conv_lhs => rw [show (p : ℂ) = exp (Real.log p : ℂ) by rw [← ofReal_exp, Real.exp_log hp]]
    simp only [← exp_add]; congr 1; push_cast; ring
  have houter : (∫ p in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), H x p) =
      (∫ p in Ioi (0 : ℝ), (Real.exp (-p) : ℂ) * (p : ℂ) ^ (s + a - 1)) * Gamma (s + b) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun p (hp : 0 < p) ↦ ?_
    dsimp only [H]
    rw [integral_const_mul, dinner p hp, ofReal_exp, ofReal_neg,
      ofReal_cpow_of_pos hp (a - b - 1), ofReal_cpow_of_pos hp (s + b),
      ofReal_cpow_of_pos hp (s + a - 1)]
    have he : exp ((Real.log p : ℂ) * (a - b - 1)) * exp ((Real.log p : ℂ) * (s + b)) =
        exp ((Real.log p : ℂ) * (s + a - 1)) := by rw [← exp_add]; congr 1; ring
    linear_combination exp (-(p : ℂ)) * Gamma (s + b) * he
  rw [houter, Gamma_eq_integral ha', GammaIntegral]

private lemma exists_Gamma_add_exp_decay (a : ℂ) {c θ : ℝ} (ha : -a.re < c)
    (hθ : θ < Real.pi / 2) :
    Continuous (fun t : ℝ ↦ Gamma ((c : ℂ) + (t : ℂ) * I + a)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖Gamma ((c : ℂ) + (t : ℂ) * I + a)‖ ≤ M * Real.exp (-θ * |t|) := by
  have hcont : Continuous (fun t : ℝ ↦ Gamma ((c : ℂ) + (t : ℂ) * I + a)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := Gamma) (f := fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * I + a)
        (differentiableAt_Gamma _ fun n h ↦ by
          have hre := congrArg Complex.re h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, neg_re, natCast_re] at hre
          linarith).continuousAt (by fun_prop)
  refine ⟨hcont, ?_⟩
  set σ : ℝ := c + a.re
  obtain ⟨_, C, _, hC_pos, hG⟩ := exists_vertical_Gamma_bounds σ
  set N : ℕ := Nat.ceil |σ - 1 / 2|
  set η : ℝ := Real.pi / 2 - θ
  have hη : 0 < η := sub_pos.mpr hθ
  have htend : Tendsto (fun u : ℝ ↦ C * Real.exp (Real.pi * |a.im| / 2) * (2 / η) ^ N *
      ((η * u) ^ N * Real.exp (-(η * u)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (Filter.tendsto_id.const_mul_atTop hη)).const_mul _
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  set T : ℝ := max (|a.im| + 1) (max T₀ 1)
  have htail : ∀ t : ℝ, T ≤ |t| →
      ‖Gamma ((c : ℂ) + (t : ℂ) * I + a)‖ * Real.exp (θ * |t|) ≤ 1 := fun t ht ↦ by
    have ht_a : |a.im| + 1 ≤ |t| := (le_max_left _ _).trans ht
    have ht_T₀ : T₀ ≤ |t| := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    have htri : |t| - |a.im| ≤ |t + a.im| := by
      have h := abs_add_le (t + a.im) (-a.im); rw [add_neg_cancel_right, abs_neg] at h; linarith
    have hy_lo : 1 ≤ |t + a.im| := by linarith
    have hy_hi : |t + a.im| ≤ 2 * |t| := by linarith [abs_add_le t a.im]
    have hrew : (c : ℂ) + (t : ℂ) * I + a = (σ : ℂ) + ((t + a.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [σ]
    have hp : |t + a.im| ^ (σ - 1 / 2) ≤ (2 * |t|) ^ N := by
      have h1 : |t + a.im| ^ (σ - 1 / 2) ≤ (2 * |t|) ^ |σ - 1 / 2| := by
        rcases le_or_gt 0 (σ - 1 / 2) with hr0 | hr0
        · rw [abs_of_nonneg hr0]; exact Real.rpow_le_rpow (by linarith) hy_hi hr0
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hy_lo hr0.le).trans
            (Real.one_le_rpow (by linarith) (abs_nonneg _))
      exact h1.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)).trans_eq
        (Real.rpow_natCast _ N))
    have hexp : Real.exp (-Real.pi * |t + a.im| / 2) * Real.exp (θ * |t|) ≤
        Real.exp (Real.pi * |a.im| / 2) * Real.exp (-(η * |t|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp [η]; nlinarith [Real.pi_pos])
    have hpow_eq : (2 * |t|) ^ N = (2 / η) ^ N * (η * |t|) ^ N := by
      rw [← mul_pow]; congr 1; field_simp [hη.ne']
    have hstep := hT₀ |t| ht_T₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hstep
    rw [hrew]
    calc ‖Gamma ((σ : ℂ) + ((t + a.im : ℝ) : ℂ) * I)‖ * Real.exp (θ * |t|)
        ≤ (C * |t + a.im| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |t + a.im| / 2)) *
            Real.exp (θ * |t|) :=
          mul_le_mul_of_nonneg_right (hG (t + a.im) hy_lo).2 (Real.exp_pos _).le
      _ = C * |t + a.im| ^ (σ - 1 / 2) *
            (Real.exp (-Real.pi * |t + a.im| / 2) * Real.exp (θ * |t|)) := by ring
      _ ≤ C * (2 * |t|) ^ N * (Real.exp (Real.pi * |a.im| / 2) * Real.exp (-(η * |t|))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hp hC_pos.le) hexp (by positivity) (by positivity)
      _ = C * Real.exp (Real.pi * |a.im| / 2) * (2 / η) ^ N *
            ((η * |t|) ^ N * Real.exp (-(η * |t|))) := by rw [hpow_eq]; ring
      _ ≤ 1 := hstep.le
  have hcomp_c :
      Continuous (fun t : ℝ ↦ ‖Gamma ((c : ℂ) + (t : ℂ) * I + a)‖ * Real.exp (θ * |t|)) :=
    hcont.norm.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-T) T)
    hcomp_c.continuousOn
  refine ⟨max M₀ 1, le_max_of_le_right zero_le_one, fun t ↦ ?_⟩
  have hbd : ‖Gamma ((c : ℂ) + (t : ℂ) * I + a)‖ * Real.exp (θ * |t|) ≤ max M₀ 1 := by
    rcases le_or_gt T |t| with ht | ht
    · exact (htail t ht).trans (le_max_right _ _)
    · have h1 := hM₀ t (abs_lt.mp ht |>.imp le_of_lt le_of_lt)
      rw [Real.norm_of_nonneg (by positivity)] at h1; exact h1.trans (le_max_left _ _)
  calc ‖Gamma ((c : ℂ) + (t : ℂ) * I + a)‖
      = (‖Gamma ((c : ℂ) + (t : ℂ) * I + a)‖ * Real.exp (θ * |t|)) * Real.exp (-θ * |t|) := by
        rw [mul_assoc, ← Real.exp_add, show θ * |t| + -θ * |t| = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ max M₀ 1 * Real.exp (-θ * |t|) := mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le

private lemma exists_Gamma_mul_Gamma_exp_decay (a b : ℂ) {c θ₀ : ℝ}
    (ha : -a.re < c) (hb : -b.re < c) (hθ : θ₀ < Real.pi) :
    Continuous (fun t : ℝ ↦
      Gamma ((c : ℂ) + (t : ℂ) * I + a) * Gamma ((c : ℂ) + (t : ℂ) * I + b)) ∧
    ∃ M : ℝ, ∀ t : ℝ,
      ‖Gamma ((c : ℂ) + (t : ℂ) * I + a) * Gamma ((c : ℂ) + (t : ℂ) * I + b)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  obtain ⟨hc₁, M₁, hM₁_nn, hbd₁⟩ := exists_Gamma_add_exp_decay a ha
    (θ := θ₀ / 2) (by linarith)
  obtain ⟨hc₂, M₂, _, hbd₂⟩ := exists_Gamma_add_exp_decay b hb (θ := θ₀ / 2) (by linarith)
  refine ⟨hc₁.mul hc₂, M₁ * M₂, fun t ↦ ?_⟩
  rw [norm_mul]
  calc ‖Gamma ((c : ℂ) + (t : ℂ) * I + a)‖ * ‖Gamma ((c : ℂ) + (t : ℂ) * I + b)‖
      ≤ (M₁ * Real.exp (-(θ₀ / 2) * |t|)) * (M₂ * Real.exp (-(θ₀ / 2) * |t|)) :=
        mul_le_mul (hbd₁ t) (hbd₂ t) (norm_nonneg _) (by positivity)
    _ = M₁ * M₂ * (Real.exp (-(θ₀ / 2) * |t|) * Real.exp (-(θ₀ / 2) * |t|)) := by ring
    _ = M₁ * M₂ * Real.exp (-θ₀ * |t|) := by rw [← Real.exp_add]; congr 2; ring

private lemma abs_arg_lt_pi_of_mem_slitPlane {w : ℂ} (hw : w ∈ slitPlane) : |w.arg| < Real.pi :=
  abs_lt.mpr ⟨neg_pi_lt_arg w, lt_of_le_of_ne (arg_le_pi w) (mem_slitPlane_iff_arg.mp hw).1⟩

private lemma exp_mem_slitPlane_of_abs_im_lt_pi {u : ℂ} (hu : |u.im| < Real.pi) :
    exp u ∈ slitPlane := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu
  rw [mem_slitPlane_iff]
  rcases eq_or_ne u.im 0 with him0 | him0
  · left; rw [exp_re, him0, Real.cos_zero, mul_one]; exact Real.exp_pos u.re
  · right; rw [exp_im]; refine mul_ne_zero (Real.exp_pos u.re).ne' ?_
    exact (lt_or_gt_of_ne him0).elim (fun h ↦ (Real.sin_neg_of_neg_of_neg_pi_lt h hu_lo).ne)
      (fun h ↦ (Real.sin_pos_of_pos_of_lt_pi h hu_hi).ne')

private lemma isPreconnected_slitPlane : IsPreconnected slitPlane := by
  have hconv : Convex ℝ {u : ℂ | u.im ∈ Ioo (-Real.pi) Real.pi} :=
    (convex_Ioo (-Real.pi) Real.pi).linear_preimage Complex.imLm
  have himg : exp '' {u : ℂ | u.im ∈ Ioo (-Real.pi) Real.pi} = slitPlane := by
    ext w; simp only [mem_image, mem_ofPred, mem_Ioo]
    exact ⟨fun ⟨u, ⟨hu1, hu2⟩, hwu⟩ ↦
      hwu ▸ exp_mem_slitPlane_of_abs_im_lt_pi (abs_lt.mpr ⟨hu1, hu2⟩), fun hw ↦
        ⟨log w, by rw [log_im]; exact abs_lt.mp (abs_arg_lt_pi_of_mem_slitPlane hw),
          exp_log (slitPlane_ne_zero hw)⟩⟩
  exact himg ▸ hconv.isPreconnected.image exp continuous_exp.continuousOn

private lemma re_two_mul_cpow_one_half_pos {w : ℂ} (hw : w ∈ slitPlane) :
    0 < (2 * w ^ (1 / 2 : ℂ)).re := by
  have harg := abs_lt.mp (abs_arg_lt_pi_of_mem_slitPlane hw)
  have hrew : (2 * w ^ (1 / 2 : ℂ)).re =
      2 * Real.exp ((log w).re / 2) * Real.cos (w.arg / 2) := by
    rw [cpow_def_of_ne_zero (slitPlane_ne_zero hw), show log w * (1 / 2 : ℂ) = log w / 2 by ring,
      show (2 * exp (log w / 2)).re = 2 * (exp (log w / 2)).re by simp, exp_re,
      div_ofNat_re, div_ofNat_im, log_im, mul_assoc]
  rw [hrew]
  have hcos : 0 < Real.cos (w.arg / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith [harg.2]⟩
  positivity

/-- **Sectorial Mellin–Barnes representation** on `Complex.slitPlane`: for `-a.re < c`,
`-b.re < c`, and `w ∈ slitPlane`, `holomorphicMellinInv c (fun s ↦ Γ(s + a) * Γ(s + b)) w`
equals `2 * w ^ ((a + b) / 2) * besselKC (a - b) (2 * w ^ (1 / 2))`. -/
theorem holomorphicMellinInv_Gamma_mul_Gamma_eq_besselKC (a b : ℂ) {c : ℝ}
    (ha : -a.re < c) (hb : -b.re < c) {w : ℂ} (hw : w ∈ slitPlane) :
    MeasureTheory.holomorphicMellinInv c (fun s : ℂ ↦ Gamma (s + a) * Gamma (s + b)) w =
      2 * w ^ ((a + b) / 2) * besselKC (a - b) (2 * w ^ (1 / 2 : ℂ)) := by
  let φ : ℂ → ℂ := fun s ↦ Gamma (s + a) * Gamma (s + b)
  let RHS : ℂ → ℂ := fun z ↦ 2 * z ^ ((a + b) / 2) * besselKC (a - b) (2 * z ^ (1 / 2 : ℂ))
  have hlhs_ana : AnalyticOnNhd ℂ (MeasureTheory.holomorphicMellinInv c φ) slitPlane :=
    fun z₀ hz₀ ↦ by
      have hz₀_arg := abs_arg_lt_pi_of_mem_slitPlane hz₀
      set θ₀ : ℝ := (|z₀.arg| + Real.pi) / 2
      obtain ⟨hcont, M, hM⟩ := exists_Gamma_mul_Gamma_exp_decay a b ha hb
        (θ₀ := θ₀) (by dsimp [θ₀]; linarith)
      exact MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay
        hcont.aestronglyMeasurable hM z₀ ⟨hz₀, by dsimp [θ₀]; linarith⟩
  have hrhs_ana : AnalyticOnNhd ℂ RHS slitPlane := fun z₀ hz₀ ↦
    (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz₀)).mul
      (AnalyticAt.comp (g := besselKC (a - b)) (f := fun z : ℂ ↦ 2 * z ^ (1 / 2 : ℂ))
        (analyticOnNhd_besselKC_right (a - b) _ (re_two_mul_cpow_one_half_pos hz₀))
        (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz₀)))
  have hpos : ∀ x : ℝ, 0 < x → MeasureTheory.holomorphicMellinInv c φ (x : ℂ) = RHS (x : ℂ) :=
    fun x hx ↦ by
      rw [MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv c φ hx]
      let f : ℝ → ℂ := fun y ↦
        2 * (y : ℂ) ^ ((a + b) / 2) * besselKC (a - b) (2 * (Real.sqrt y : ℂ))
      have hf_eq : ∀ y : ℝ, 0 < y → f y = RHS (y : ℂ) := fun y hy ↦ by
        dsimp only [f, RHS]
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hy.le,
          Real.sqrt_eq_rpow]
      have hm_line : ∀ t : ℝ, mellin f ((c : ℂ) + (t : ℂ) * I) = φ ((c : ℂ) + (t : ℂ) * I) :=
        fun t ↦ (hasMellin_besselKC_kernel a b
          (s := (c : ℂ) + (t : ℂ) * I) (by simpa using ha) (by simpa using hb)).2
      have hmc : MellinConvergent f c :=
        (hasMellin_besselKC_kernel a b (s := (c : ℂ)) (by simpa using ha) (by simpa using hb)).1
      obtain ⟨hcont, M, hM⟩ := exists_Gamma_mul_Gamma_exp_decay a b ha hb
        (θ₀ := Real.pi / 2) (by linarith [Real.pi_pos])
      have hvi : VerticalIntegrable (mellin f) c := by
        rw [VerticalIntegrable]; simp_rw [hm_line]
        refine ((TauCeti.integrable_exp_neg_mul_abs (half_pos Real.pi_pos)).const_mul M).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
        simpa only [φ, neg_mul] using hM t
      have hfx : ContinuousAt f x :=
        ((hrhs_ana (x : ℂ) (ofReal_mem_slitPlane.mpr hx)).continuousAt.comp
          continuous_ofReal.continuousAt).congr (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioi 0, Ioi_mem_nhds hx, fun y hy ↦ (hf_eq y hy).symm⟩)
      rw [show mellinInv c φ x = mellinInv c (mellin f) x by simp only [mellinInv, hm_line],
        mellinInv_mellin_eq c f hx hmc hvi hfx, hf_eq x hx]
  exact hlhs_ana.eqOn_of_preconnected_of_frequently_eq hrhs_ana isPreconnected_slitPlane
    (ofReal_one ▸ ofReal_mem_slitPlane.mpr zero_lt_one)
    (tendsto_one_add_inv_nhdsNE.frequently
      (Frequently.of_forall fun n ↦ hpos _ (by positivity))) hw

/-- **Vertical-line Mellin–Barnes representation** on the open horizontal strip `{|u.im| < π}`:
for `-a.re < c`, `-b.re < c`, and `|u.im| < π`,
`verticalLineIntegral c (fun s ↦ Γ(s + a) * Γ(s + b) * exp (-s * u))` equals
`2 * exp (((a + b) / 2) * u) * besselKC (a - b) (2 * exp (u / 2))`. -/
theorem verticalLineIntegral_Gamma_mul_Gamma_eq_besselKC (a b : ℂ) {c : ℝ}
    (ha : -a.re < c) (hb : -b.re < c) {u : ℂ} (hu : |u.im| < Real.pi) :
    verticalLineIntegral c (fun s : ℂ ↦ Gamma (s + a) * Gamma (s + b) * exp (-s * u)) =
      2 * exp (((a + b) / 2) * u) * besselKC (a - b) (2 * exp (u / 2)) := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu
  have hlog : log (exp u) = u := log_exp hu_lo hu_hi.le
  have hmain := holomorphicMellinInv_Gamma_mul_Gamma_eq_besselKC a b ha hb
    (exp_mem_slitPlane_of_abs_im_lt_pi hu)
  rw [MeasureTheory.holomorphicMellinInv_apply, hlog, cpow_def_of_ne_zero (exp_ne_zero u), hlog,
    cpow_def_of_ne_zero (exp_ne_zero u), hlog, show u * ((a + b) / 2) = ((a + b) / 2) * u by ring,
    show u * (1 / 2 : ℂ) = u / 2 by ring] at hmain
  rw [verticalLineIntegral_def, one_div]; refine Eq.trans ?_ hmain
  simp only [smul_eq_mul]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)

end Complex
