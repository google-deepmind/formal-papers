module

public import PaperLib.Analysis.SectorialCalculus.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Operator.Resolvent.Analytic
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Dunford–Riesz $H^\infty$-Functional Calculus for Sectorial Operators

Primary Dunford–Riesz contour-integral functional calculus on $H^\infty_0(\Sigma_\theta)$:
resolvent holomorphicity and continuity, absolute Bochner integrability and explicit norm bounds,
Cauchy angle-independence, restriction invariance, multiplicativity, and resolvent multiplication.

## Main declarations

- `LinearPMap.IsSectorialOfAngle.differentiableOn_resolvent`,
  `LinearPMap.IsSectorialOfAngle.continuousOn_resolvent`
- `LinearPMap.dunfordSectorIntegral`, `LinearPMap.sectorCalc`, `LinearPMap.sectorCalc_zero`,
  `LinearPMap.sectorCalc_smul`, `LinearPMap.sectorCalc_add`, `LinearPMap.sectorCalc_neg`,
  `LinearPMap.sectorCalc_sub`, `LinearPMap.sectorCalc_congr`
- `LinearPMap.IsSectorialOfAngle.integrableOn_dunfordRay`,
  `LinearPMap.IsSectorialOfAngle.norm_dunfordSectorIntegral_le`
- `LinearPMap.IsSectorialOfAngle.dunfordSectorIntegral_eq_of_mem_Ioo`,
  `LinearPMap.IsSectorialOfAngle.sectorCalc_eq_dunfordSectorIntegral`,
  `LinearPMap.IsSectorialOfAngle.sectorCalc_eq_of_angle`,
  `LinearPMap.IsSectorialOfAngle.sectorCalc_hInftyRestrict`,
  `LinearPMap.IsSectorialOfAngle.sectorCalc_mul`,
  `LinearPMap.IsSectorialOfAngle.sectorCalc_mul_resolvent`

## References

- M. Haase, *The Functional Calculus for Sectorial Operators*, Operator Theory: Advances and
  Applications, Vol. 169, Birkhäuser, 2006, Chapter 2 (DOI: `10.1007/3-7643-7698-8`).
- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. II:
  Probabilistic Methods and Operator Theory, Springer, 2017, Chapter 10.
- E. Hille and R. S. Phillips, *Functional Analysis and Semi-groups*, AMS Colloquium Publications,
  Vol. 31, American Mathematical Society, 1996 (DOI: `10.1090/coll/031`).
- E. B. Davies, *The Functional Calculus*, Journal of the London Mathematical Society (1995)
  (DOI: `10.1112/jlms/52.1.166`).
- F. Lancien, G. Lancien, and C. Le Merdy, *A Joint Functional Calculus for Sectorial Operators
  with Commuting Resolvents*, Proceedings of the London Mathematical Society **77** (1998),
  no. 2, 387–414 (DOI: `10.1112/s0024611598000501`).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace LinearPMap

/-! ### Private analytic and contour-integration helpers -/

section PrivateHelpers

private noncomputable abbrev rayScalar (γ : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)

private noncomputable abbrev rayOp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) (t : ℝ) : X →L[ℂ] X :=
  rayScalar γ f t • A.resolvent (Complex.sectorRay γ t)

private lemma continuous_sectorRay (γ : ℝ) : Continuous (Complex.sectorRay γ) := by
  have heq : Complex.sectorRay γ = fun t : ℝ ↦ (t : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) :=
    funext fun t ↦ Complex.sectorRay_def γ t
  rw [heq]; exact Complex.continuous_ofReal.mul continuous_const

private lemma exp_neg_ofReal_mul_I (γ : ℝ) :
    Complex.exp (((-γ : ℝ) : ℂ) * Complex.I) = Complex.exp (-(γ : ℂ) * Complex.I) := by
  push_cast; rfl

private lemma sectorRay_eq_exp (x y : ℝ) :
    Complex.sectorRay y (Real.exp x) = Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I) := by
  rw [Complex.sectorRay_def, Complex.exp_add, Complex.ofReal_exp]

private lemma integrableOn_min_rpow_div {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ min (t ^ s) (t ^ (-s)) / t) (Set.Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := s - 1) (by linarith))).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioc,
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) zero_lt_one).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi⟩
  · dsimp only
    rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)),
      Real.rpow_sub ht.1, Real.rpow_one]
  · dsimp only
    rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)),
      Real.rpow_sub (zero_lt_one.trans ht), Real.rpow_one]

private lemma integral_min_rpow_div_eq {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioi (0 : ℝ), min (t ^ s) (t ^ (-s)) / t = 2 / s := by
  have hsp : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hi := integrableOn_min_rpow_div hs
  rw [hsp, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set (hsp ▸ Set.subset_union_left)) (hi.mono_set (hsp ▸ Set.subset_union_right))]
  have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, min (t ^ s) (t ^ (-s)) / t = 1 / s := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ t ^ (s - 1)) fun t ht ↦ by
        dsimp only
        rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)),
          Real.rpow_sub ht.1, Real.rpow_one],
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < s - 1)), sub_add_cancel,
      Real.one_rpow, Real.zero_rpow hs.ne', sub_zero]
  have h2 : ∫ t in Set.Ioi (1 : ℝ), min (t ^ s) (t ^ (-s)) / t = 1 / s := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ t ^ (-s - 1)) fun t ht ↦ by
        dsimp only
        rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith)),
          Real.rpow_sub (zero_lt_one.trans ht), Real.rpow_one],
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, show -s - 1 + 1 = -s by ring,
      Real.one_rpow]
    field_simp [hs.ne']
  rw [h1, h2]; ring

private lemma norm_sectorRay_sub_ge {α β η s t : ℝ} (hη0 : 0 < η) (hηπ : η < Real.pi)
    (hcos : Real.cos (β - α) ≤ Real.cos η) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.sin (η / 2) * (s + t) ≤ ‖Complex.sectorRay β s - Complex.sectorRay α t‖ := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < η / 2) (by linarith)
  have hnsq : ‖Complex.sectorRay β s - Complex.sectorRay α t‖ ^ 2 =
      s ^ 2 + t ^ 2 - 2 * s * t * Real.cos (β - α) := by
    simp only [Complex.sectorRay_def, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero,
      Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq β, Real.sin_sq_add_cos_sq α]
  have hhalf : Real.cos η = Real.cos (η / 2) ^ 2 - Real.sin (η / 2) ^ 2 := by
    simpa [mul_div_cancel₀ η two_ne_zero] using Real.cos_two_mul' (η / 2)
  have hsq : (Real.sin (η / 2) * (s + t)) ^ 2 ≤
      ‖Complex.sectorRay β s - Complex.sectorRay α t‖ ^ 2 := by
    rw [hnsq]
    have h1 : s ^ 2 + t ^ 2 - 2 * s * t * Real.cos η =
        (s - t) ^ 2 * Real.cos (η / 2) ^ 2 + (s + t) ^ 2 * Real.sin (η / 2) ^ 2 := by
      rw [hhalf]; nlinarith [Real.sin_sq_add_cos_sq (η / 2)]
    nlinarith [sq_nonneg ((s - t) * Real.cos (η / 2)),
      mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2 * s * t by positivity)]
  nlinarith [norm_nonneg (Complex.sectorRay β s - Complex.sectorRay α t),
    mul_nonneg hsin.le (add_nonneg hs ht)]

private lemma cos_sub_le_of_abs_eq {γ₁ γ₂ α β : ℝ} (hγ₁ : 0 ≤ γ₁) (h12 : γ₁ < γ₂)
    (hγ₂ : γ₂ < Real.pi) (hα : |α| = γ₁) (hβ : |β| = γ₂) :
    Real.cos (β - α) ≤ Real.cos (min (γ₂ - γ₁) (Real.pi - γ₂)) := by
  set η : ℝ := min (γ₂ - γ₁) (Real.pi - γ₂)
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ γ₂ - γ₁ := min_le_left _ _
  have hη2 : η ≤ Real.pi - γ₂ := min_le_right _ _
  have hfold : ∀ x : ℝ, η ≤ x → x ≤ 2 * Real.pi - η → Real.cos x ≤ Real.cos η := fun x hx1 hx2 ↦ by
    rcases le_total x Real.pi with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hη0.le h hx1
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hη0.le (by linarith) (by linarith)
  rcases eq_or_eq_neg_of_abs_eq hα with rfl | _ <;>
  rcases eq_or_eq_neg_of_abs_eq hβ with rfl | _
  · exact hfold _ (by linarith) (by linarith)
  · rw [show β = -γ₂ by linarith, show -γ₂ - α = -(γ₂ + α) by ring, Real.cos_neg]
    exact hfold _ (by linarith) (by linarith)
  · rw [show α = -γ₁ by linarith, sub_neg_eq_add]; exact hfold _ (by linarith) (by linarith)
  · rw [show α = -γ₁ by linarith, show β = -γ₂ by linarith,
      show -γ₂ - -γ₁ = -(γ₂ - γ₁) by ring, Real.cos_neg]
    exact hfold _ (by linarith) (by linarith)

private lemma exists_ray_dist_bound_outside {γ : ℝ} (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    {ζ : ℂ} (hζ : ζ ∉ Complex.closedSector γ) :
    ∃ δ > 0, ∀ α : ℝ, |α| = γ → ∀ t : ℝ, 0 < t → δ * t ≤ ‖Complex.sectorRay α t - ζ‖ := by
  have hζ_arg : γ < |ζ.arg| :=
    lt_of_not_ge (not_or.mp (Complex.mem_closedSector_iff.not.mp hζ)).2
  by_cases hpi : |ζ.arg| < Real.pi
  · set η := min (|ζ.arg| - γ) (Real.pi - |ζ.arg|)
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hηπ : η < Real.pi := (min_le_right _ _).trans_lt (by linarith)
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < η / 2) (by linarith)
    refine ⟨Real.sin (η / 2), hsin, fun α hα t ht ↦ ?_⟩
    have hge := norm_sectorRay_sub_ge hη0 hηπ
      (cos_sub_le_of_abs_eq hγ0.le hζ_arg hpi hα rfl) (norm_nonneg ζ) ht.le
    rw [show Complex.sectorRay ζ.arg ‖ζ‖ = ζ by
      rw [Complex.sectorRay_def, Complex.norm_mul_exp_arg_mul_I], norm_sub_rev] at hge
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ζ]) hsin.le).trans hge
  · have harg_pi : ζ.arg = Real.pi := by
      rcases le_or_gt 0 ζ.arg with h | h
      · linarith [abs_of_nonneg h, Complex.abs_arg_le_pi ζ]
      · exfalso; linarith [Complex.neg_pi_lt_arg ζ, abs_of_neg h]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (Real.pi - γ) / 2) (by linarith)
    refine ⟨Real.sin ((Real.pi - γ) / 2), hsin, fun α hα t ht ↦ ?_⟩
    have hcos : Real.cos (Real.pi - α) ≤ Real.cos (Real.pi - γ) := by
      rcases eq_or_eq_neg_of_abs_eq hα with rfl | _
      · exact le_rfl
      · rw [show α = -γ by linarith, sub_neg_eq_add, ← Real.cos_two_pi_sub,
          show 2 * Real.pi - (Real.pi + γ) = Real.pi - γ by ring]
    have hge := norm_sectorRay_sub_ge (by linarith) (by linarith) hcos (norm_nonneg ζ) ht.le
    rw [show Complex.sectorRay Real.pi ‖ζ‖ = ζ by
      rw [Complex.sectorRay_def, ← harg_pi, Complex.norm_mul_exp_arg_mul_I], norm_sub_rev] at hge
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ζ]) hsin.le).trans hge

private lemma integrableOn_scalar_ray_div_sub {α θ : ℝ} (hα : |α| < θ) {ζ : ℂ} {f : ℂ → ℂ}
    (hfc : ContinuousOn f (Complex.openSector θ)) (hf : Complex.IsSectorDecay θ f)
    (hdist : ∃ δ > 0, ∀ t : ℝ, 0 < t → δ * t ≤ ‖Complex.sectorRay α t - ζ‖) :
    IntegrableOn (fun t : ℝ ↦ rayScalar α (fun z ↦ f z * (z - ζ)⁻¹) t) (Set.Ioi 0) := by
  obtain ⟨s, hs, c, hc, hfb⟩ := Complex.isSectorDecay_iff_min_rpow.mp hf
  obtain ⟨δ, hδ, hdb⟩ := hdist
  have hcont : ContinuousOn (fun t : ℝ ↦ rayScalar α (fun z ↦ f z * (z - ζ)⁻¹) t) (Set.Ioi 0) :=
    ((hfc.comp (continuous_sectorRay α).continuousOn fun t ht ↦
      Complex.sectorRay_mem_openSector ht hα).mul
      (((continuous_sectorRay α).continuousOn.sub continuousOn_const).inv₀ fun t ht h0 ↦ by
        have h := hdb t ht; change Complex.sectorRay α t - ζ = 0 at h0
        rw [h0, norm_zero] at h; linarith [mul_pos hδ ht])).mul continuousOn_const
  refine Integrable.mono' ((integrableOn_min_rpow_div hs).const_mul (c / δ))
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have h1 : ‖f (Complex.sectorRay α t)‖ ≤ c * min (t ^ s) (t ^ (-s)) := by
    simpa only [Complex.norm_sectorRay α ht.le] using hfb _ (Complex.sectorRay_mem_openSector ht hα)
  have h2 : ‖(Complex.sectorRay α t - ζ)⁻¹‖ ≤ (δ * t)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ (mul_pos hδ ht) (hdb t ht)
  dsimp only [rayScalar]; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc ‖f _‖ * ‖(_ - ζ)⁻¹‖ ≤ (c * min (t ^ s) (t ^ (-s))) * (δ * t)⁻¹ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (c / δ) * (min (t ^ s) (t ^ (-s)) / t) := by ring

private noncomputable def rectBoundaryInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (a b c d : ℝ) : E :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * Complex.I))

private lemma rectBoundaryInt_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b c d : ℝ} (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectBoundaryInt f a b c d = 0 := by
  simpa [rectBoundaryInt] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) + (c : ℂ) * Complex.I) ((b : ℂ) + (d : ℂ) * Complex.I) (by simpa using hf)

private lemma rectBoundaryInt_inv {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (hd : 0 < d) :
    rectBoundaryInt (fun w : ℂ ↦ w⁻¹) a b c d = 2 * Real.pi * Complex.I := by
  have hh : ∀ {y : ℝ}, y ≠ 0 → ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      Complex.log ((b : ℂ) + (y : ℂ) * Complex.I) -
        Complex.log ((a : ℂ) + (y : ℂ) * Complex.I) := fun {y} hy ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by
        simpa using (Complex.hasDerivAt_log (Or.inr (by simpa using hy))).comp x
          ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)))
      (((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀ fun x _ h0 ↦
        hy (by have h := congrArg Complex.im h0; simpa using h)).intervalIntegrable)
  have hv : ∀ {x : ℝ} {σ : ℂ}, σ = 1 ∨ σ = -1 → 0 < (σ * (x : ℂ)).re →
      Complex.I * ∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        Complex.log (σ * ((x : ℂ) + (d : ℂ) * Complex.I)) -
          Complex.log (σ * ((x : ℂ) + (c : ℂ) * Complex.I)) := fun {x σ} hσ hre ↦ by
    rw [← intervalIntegral.integral_const_mul]
    have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hxne : x ≠ 0 := fun h0 ↦ by simp [h0] at hre
    have hint_v : IntervalIntegrable (fun y : ℝ ↦ Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹)
        volume c d :=
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
        fun y _ h0 ↦ hxne (by have h := congrArg Complex.re h0; simpa using h)).intervalIntegrable
        (a := c) (b := d)).const_mul Complex.I
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ Complex.log (σ * ((x : ℂ) + (y : ℂ) * Complex.I)))
      (fun y _ ↦ by
        have hslit : σ * ((x : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := Or.inl (by
          rcases hσ with rfl | rfl <;> simpa using hre)
        have hd1 := (Complex.hasDerivAt_log hslit).comp y
          ((((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
            (x : ℂ)).const_mul σ)
        have hne : (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 ↦
          hxne (by have h := congrArg Complex.re h0; simpa using h)
        have hder : (σ * ((x : ℂ) + (y : ℂ) * Complex.I))⁻¹ *
            (σ * (Complex.ofRealCLM 1 * Complex.I)) =
            Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by
          simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
          field_simp [hσne, hne]
        rw [hder] at hd1
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hd1)
      hint_v
  dsimp only [rectBoundaryInt]
  rw [hh hc.ne, hh hd.ne', smul_eq_mul, smul_eq_mul,
    hv (Or.inl rfl) (by simpa using hb), hv (Or.inr rfl) (by simp; linarith), one_mul, one_mul,
    neg_one_mul, neg_one_mul]
  have hp : Complex.log ((a : ℂ) + (d : ℂ) * Complex.I) -
      Complex.log (-((a : ℂ) + (d : ℂ) * Complex.I)) = Real.pi * Complex.I := by
    rw [Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hd)]; push_cast; ring
  have hn : Complex.log ((a : ℂ) + (c : ℂ) * Complex.I) -
      Complex.log (-((a : ℂ) + (c : ℂ) * Complex.I)) = -(Real.pi * Complex.I) := by
    rw [Complex.log, Complex.log, norm_neg,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hc)]; push_cast; ring
  linear_combination hp - hn

private lemma rectBoundaryInt_div_sub {f : ℂ → ℂ} {a b c d : ℝ} {w₀ : ℂ}
    (hx : w₀.re ∈ Set.Ioo a b) (hy : w₀.im ∈ Set.Ioo c d)
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectBoundaryInt (fun w : ℂ ↦ (w - w₀)⁻¹ * f w) a b c d = 2 * Real.pi * Complex.I * f w₀ := by
  have hnhds : (Set.uIcc a b ×ℂ Set.uIcc c d) ∈ 𝓝 w₀ := by
    rw [Set.uIcc_of_le (hx.1.trans hx.2).le, Set.uIcc_of_le (hy.1.trans hy.2).le]
    exact Filter.mem_of_superset ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨hx, hy⟩)
      fun _ hw ↦ ⟨Set.Ioo_subset_Icc_self hw.1, Set.Ioo_subset_Icc_self hw.2⟩
  have hds := (Complex.differentiableOn_dslope hnhds).mpr hf
  have hds_h : ∀ y ∈ Set.uIcc c d, IntervalIntegrable
      (fun x : ℝ ↦ dslope f w₀ ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b := fun y hy' ↦
    (hds.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      fun _ hx' ↦ ⟨by simpa using hx', by simpa using hy'⟩).intervalIntegrable
  have hds_v : ∀ x ∈ Set.uIcc a b, IntervalIntegrable
      (fun y : ℝ ↦ dslope f w₀ ((x : ℂ) + (y : ℂ) * Complex.I)) volume c d := fun x hx' ↦
    (hds.continuousOn.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun _ hy' ↦ ⟨by simpa using hx', by simpa using hy'⟩).intervalIntegrable
  have hinv_h : ∀ y : ℝ, y ≠ w₀.im → IntervalIntegrable
      (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ * f w₀) volume a b := fun y hyne ↦
    ((((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
      fun _ _ hsub ↦ hyne (by simpa using congrArg Complex.im (sub_eq_zero.mp hsub))).mul
      continuousOn_const).intervalIntegrable
  have hinv_v : ∀ x : ℝ, x ≠ w₀.re → IntervalIntegrable
      (fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ * f w₀) volume c d := fun x hxne ↦
    ((((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
      continuous_const).continuousOn.inv₀
      fun _ _ hsub ↦ hxne (by simpa using congrArg Complex.re (sub_eq_zero.mp hsub))).mul
      continuousOn_const).intervalIntegrable
  have hsp : ∀ w : ℂ, w ≠ w₀ → (w - w₀)⁻¹ * f w = dslope f w₀ w + (w - w₀)⁻¹ * f w₀ :=
    fun w hw ↦ by rw [dslope_of_ne f hw, slope_def_field]; ring
  have hdecomp : rectBoundaryInt (fun w : ℂ ↦ (w - w₀)⁻¹ * f w) a b c d =
      rectBoundaryInt (dslope f w₀) a b c d +
        rectBoundaryInt (fun w : ℂ ↦ (w - w₀)⁻¹ * f w₀) a b c d := by
    dsimp only [rectBoundaryInt]
    rw [intervalIntegral.integral_congr fun _ _ ↦ hsp _ fun h ↦
          hy.1.ne (by simpa using congrArg Complex.im h),
        intervalIntegral.integral_congr fun _ _ ↦ hsp _ fun h ↦
          hy.2.ne' (by simpa using congrArg Complex.im h),
        intervalIntegral.integral_congr fun _ _ ↦ hsp _ fun h ↦
          hx.2.ne' (by simpa using congrArg Complex.re h),
        intervalIntegral.integral_congr fun _ _ ↦ hsp _ fun h ↦
          hx.1.ne (by simpa using congrArg Complex.re h),
        intervalIntegral.integral_add (hds_h c Set.left_mem_uIcc) (hinv_h c hy.1.ne),
        intervalIntegral.integral_add (hds_h d Set.right_mem_uIcc) (hinv_h d hy.2.ne'),
        intervalIntegral.integral_add (hds_v b Set.right_mem_uIcc) (hinv_v b hx.2.ne'),
        intervalIntegral.integral_add (hds_v a Set.left_mem_uIcc) (hinv_v a hx.1.ne),
        smul_add, smul_add]; abel
  rw [hdecomp, rectBoundaryInt_eq_zero hds, zero_add]
  have hsub_h : ∀ y : ℝ, ∫ x : ℝ in a..b, (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ * f w₀ =
      (∫ x : ℝ in a - w₀.re..b - w₀.re, ((x : ℂ) + ((y - w₀.im : ℝ) : ℂ) * Complex.I)⁻¹) *
        f w₀ := fun y ↦ by
    rw [intervalIntegral.integral_mul_const]; congr 1
    have hc := intervalIntegral.integral_comp_add_left (a := a - w₀.re) (b := b - w₀.re)
      (f := fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹) w₀.re
    simp only [add_sub_cancel] at hc
    rw [← hc]; congr 1; ext x; congr 1; apply Complex.ext <;> simp
  have hsub_v : ∀ x : ℝ, ∫ y : ℝ in c..d, (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹ * f w₀ =
      (∫ y : ℝ in c - w₀.im..d - w₀.im, (((x - w₀.re : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹) *
        f w₀ := fun x ↦ by
    rw [intervalIntegral.integral_mul_const]; congr 1
    have hc := intervalIntegral.integral_comp_add_left (a := c - w₀.im) (b := d - w₀.im)
      (f := fun y : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I) - w₀)⁻¹) w₀.im
    simp only [add_sub_cancel] at hc
    rw [← hc]; congr 1; ext y; congr 1; apply Complex.ext <;> simp
  have hshift : rectBoundaryInt (fun w : ℂ ↦ (w - w₀)⁻¹ * f w₀) a b c d =
      rectBoundaryInt (fun w : ℂ ↦ w⁻¹) (a - w₀.re) (b - w₀.re) (c - w₀.im) (d - w₀.im) * f w₀ := by
    dsimp only [rectBoundaryInt]
    rw [hsub_h c, hsub_h d, hsub_v b, hsub_v a, smul_eq_mul, smul_eq_mul]; ring
  rw [hshift, rectBoundaryInt_inv (sub_neg.mpr hx.1) (sub_pos.mpr hx.2)
    (sub_neg.mpr hy.1) (sub_pos.mpr hy.2)]

private lemma tendsto_intervalIntegral_exp_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntegrableOn g (Set.Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), g t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), g t)) := by
  have heq : ∀ n : ℕ, ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), g t =
      ∫ t in Set.Ioi (0 : ℝ),
        (Set.Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))).indicator g t := fun n ↦ by
    rw [intervalIntegral.integral_of_le (Real.exp_le_exp.mpr (by linarith)),
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr fun t (ht : t ∈ Set.Ioc _ _) ↦ lt_trans (Real.exp_pos _) ht.1,
      MeasureTheory.integral_indicator measurableSet_Ioc]
  simp_rw [heq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
    (Eventually.of_forall fun n ↦ hg.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ))
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
    hg.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds ht),
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop t)] with n hn1 hn2
  exact (Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hn1, hn2⟩) g).symm

private lemma integral_exp_smul_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (a b : ℝ) :
    ∫ x in a..b, Real.exp x • g (Real.exp x) = ∫ t in Real.exp a..Real.exp b, g t :=
  intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg Real.continuous_exp.continuousOn
    (fun x _ ↦ Real.hasDerivAt_exp x) (fun x _ ↦ (Real.exp_pos x).le)

private lemma rectBoundaryInt_exp_div_exp_sub {f : ℂ → ℂ} {a b c d α : ℝ} {ζ : ℂ}
    (hζ0 : ζ ≠ 0) (hx : Real.log ‖ζ‖ ∈ Set.Ioo a b) (hy : α ∈ Set.Ioo c d)
    (hwidth : d - c < 2 * Real.pi)
    (hexp : Complex.exp ((Real.log ‖ζ‖ : ℂ) + (α : ℂ) * Complex.I) = ζ)
    (hf : DifferentiableOn ℂ (fun w ↦ f (Complex.exp w)) (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectBoundaryInt (fun w ↦ (Complex.exp w - ζ)⁻¹ * (f (Complex.exp w) * Complex.exp w))
      a b c d = 2 * Real.pi * Complex.I * f ζ := by
  set w₀ : ℂ := (Real.log ‖ζ‖ : ℂ) + (α : ℂ) * Complex.I
  have hw₀_re : w₀.re = Real.log ‖ζ‖ := by simp [w₀]
  have hw₀_im : w₀.im = α := by simp [w₀]
  have hdslope_ne : ∀ w ∈ Set.uIcc a b ×ℂ Set.uIcc c d, dslope Complex.exp w₀ w ≠ 0 := by
    intro w hw h0
    by_cases hweq : w = w₀
    · subst hweq; rw [dslope_same, Complex.deriv_exp] at h0; exact Complex.exp_ne_zero w₀ h0
    · rw [dslope_of_ne _ hweq, slope_def_field, div_eq_zero_iff] at h0
      rcases h0 with hsub | hsub
      · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (sub_eq_zero.mp hsub)
        have him : w.im - α = k * (2 * Real.pi) := by
          have := congrArg Complex.im hk; simp [hw₀_im] at this; linarith
        have hwm : w.im ∈ Set.Icc c d := by
          simpa [Set.uIcc_of_le (hy.1.trans hy.2).le] using hw.2
        have hlt : |w.im - α| < 2 * Real.pi :=
          abs_lt.mpr ⟨by linarith [hwm.1, hy.2], by linarith [hwm.2, hy.1]⟩
        rw [him, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
        have hk0 : k = 0 := Int.abs_lt_one_iff.mp
          (by exact_mod_cast (by nlinarith [Real.two_pi_pos] : |(k : ℝ)| < 1))
        subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hk; exact hweq hk
      · exact sub_ne_zero.mpr hweq hsub
  set h : ℂ → ℂ := fun w ↦ (dslope Complex.exp w₀ w)⁻¹ * (f (Complex.exp w) * Complex.exp w)
  have hh_diff : DifferentiableOn ℂ h (Set.uIcc a b ×ℂ Set.uIcc c d) :=
    ((((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_exp.differentiableOn).mono (Set.subset_univ _)).inv hdslope_ne).mul
      (hf.mul Complex.differentiable_exp.differentiableOn)
  have hmain := rectBoundaryInt_div_sub (f := h) (a := a) (b := b) (c := c) (d := d) (w₀ := w₀)
    (by rwa [hw₀_re]) (by rwa [hw₀_im]) hh_diff
  rw [show h w₀ = f ζ by
    dsimp only [h]; rw [dslope_same, Complex.deriv_exp, hexp]; field_simp [hζ0]] at hmain
  rw [← hmain]
  have hcongr : ∀ w : ℂ, w ≠ w₀ →
      (Complex.exp w - ζ)⁻¹ * (f (Complex.exp w) * Complex.exp w) = (w - w₀)⁻¹ * h w := by
    intro w hne; dsimp only [h]
    rw [dslope_of_ne _ hne, slope_def_field, hexp, inv_div]; field_simp [sub_ne_zero.mpr hne]
  dsimp only [rectBoundaryInt]
  rw [intervalIntegral.integral_congr fun _ _ ↦ hcongr _ fun heq ↦ by
        have := congrArg Complex.im heq; simp [hw₀_im] at this; linarith [hy.1],
      intervalIntegral.integral_congr fun _ _ ↦ hcongr _ fun heq ↦ by
        have := congrArg Complex.im heq; simp [hw₀_im] at this; linarith [hy.2],
      intervalIntegral.integral_congr fun _ _ ↦ hcongr _ fun heq ↦ by
        have := congrArg Complex.re heq; simp [hw₀_re] at this; linarith [hx.2],
      intervalIntegral.integral_congr fun _ _ ↦ hcongr _ fun heq ↦ by
        have := congrArg Complex.re heq; simp [hw₀_re] at this; linarith [hx.1]]

private lemma tendsto_rectBoundaryInt_scalar_div_sub {γ θ : ℝ} (hγ0 : 0 < γ) (hγθ : γ < θ)
    {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hdist : ∃ δ > 0, ∀ α : ℝ, |α| = γ → ∀ t : ℝ, 0 < t → δ * t ≤ ‖Complex.sectorRay α t - ζ‖)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ))
    (hf_dec : Complex.IsSectorDecay θ f) :
    Tendsto (fun n : ℕ ↦ rectBoundaryInt
        (fun w ↦ (Complex.exp w - ζ)⁻¹ * (f (Complex.exp w) * Complex.exp w))
        (-(n : ℝ)) (n : ℝ) (-γ) γ) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ),
        (rayScalar (-γ) (fun z ↦ f z * (z - ζ)⁻¹) t -
          rayScalar γ (fun z ↦ f z * (z - ζ)⁻¹) t))) := by
  obtain ⟨s, hs, c, hc, hfb⟩ := Complex.isSectorDecay_iff_min_rpow.mp hf_dec
  obtain ⟨δ, hδ, hdb⟩ := hdist
  have hri : ∀ α : ℝ, |α| = γ →
      IntegrableOn (rayScalar α (fun z ↦ f z * (z - ζ)⁻¹)) (Set.Ioi 0) := fun α hα ↦
    integrableOn_scalar_ray_div_sub (by linarith) hf_diff.continuousOn hf_dec ⟨δ, hδ, hdb α hα⟩
  have h1i := hri (-γ) (by rw [abs_neg, abs_of_pos hγ0])
  have h2i := hri γ (abs_of_pos hγ0)
  set F : ℂ → ℂ := fun w ↦ (Complex.exp w - ζ)⁻¹ * (f (Complex.exp w) * Complex.exp w)
  have hhoriz : Tendsto (fun n : ℕ ↦
      (∫ x : ℝ in -(n : ℝ)..(n : ℝ), F ((x : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in -(n : ℝ)..(n : ℝ), F ((x : ℂ) + (γ : ℂ) * Complex.I))) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), (rayScalar (-γ) (fun z ↦ f z * (z - ζ)⁻¹) t -
        rayScalar γ (fun z ↦ f z * (z - ζ)⁻¹) t))) := by
    refine (tendsto_intervalIntegral_exp_Ioi (h1i.sub h2i)).congr fun n ↦ ?_
    have hcomp : ∀ α : ℝ, ∫ x : ℝ in -(n : ℝ)..(n : ℝ), F ((x : ℂ) + (α : ℂ) * Complex.I) =
        ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ),
          rayScalar α (fun z ↦ f z * (z - ζ)⁻¹) t := fun α ↦ by
      rw [← integral_exp_smul_comp]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [F, rayScalar]; rw [← sectorRay_eq_exp, Complex.real_smul, Complex.sectorRay_def]
      ring
    have hsub : Set.Ioc (Real.exp (-(n : ℝ))) (Real.exp (n : ℝ)) ⊆ Set.Ioi (0 : ℝ) :=
      fun _ ht ↦ (Real.exp_pos _).trans ht.1
    rw [hcomp (-γ), hcomp γ]
    exact intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.exp_le_exp.mpr (by linarith))).mpr
        (h1i.mono_set hsub))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.exp_le_exp.mpr (by linarith))).mpr
        (h2i.mono_set hsub))
  have ht0 : Tendsto (fun n : ℕ ↦ (2 * γ) * (2 * c) * Real.exp (-(s * (n : ℝ)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hs)))).const_mul ((2 * γ) * (2 * c))
  have hvert : ∀ σ : Bool, Tendsto (fun n : ℕ ↦ Complex.I • ∫ y : ℝ in -γ..γ,
      F (((if σ then (n : ℝ) else -(n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro σ; rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht0
    have hev : ∀ᶠ n : ℕ in atTop,
        2 * ‖ζ‖ ≤ Real.exp (n : ℝ) ∧ Real.exp (-(n : ℝ)) ≤ ‖ζ‖ / 2 :=
      ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (2 * ‖ζ‖))).and
        (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
          tendsto_natCast_atTop_atTop).eventually
          (eventually_le_nhds (half_pos (norm_pos_iff.mpr hζ0))))
    filter_upwards [hev] with n ⟨hnR, hnr⟩
    rw [norm_smul, Complex.norm_I, one_mul]
    set x : ℝ := if σ then (n : ℝ) else -(n : ℝ)
    have hbd : ∀ y ∈ Set.uIoc (-γ) γ, ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (2 * c) * Real.exp (-(s * (n : ℝ))) := fun y hy ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hy
      dsimp only [F]; rw [← sectorRay_eq_exp, norm_mul, norm_mul, norm_inv,
        Complex.norm_sectorRay y (Real.exp_pos _).le]
      have hf1 : ‖f (Complex.sectorRay y (Real.exp x))‖ ≤ c * Real.exp (-(s * (n : ℝ))) := by
        have h := hfb _ (Complex.sectorRay_mem_openSector (Real.exp_pos x)
          ((abs_le.mpr ⟨hy.1.le, hy.2⟩).trans_lt hγθ))
        rw [Complex.norm_sectorRay y (Real.exp_pos _).le] at h
        refine h.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
        cases σ <;> dsimp only [x] <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact (min_le_left _ _).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
        · exact (min_le_right _ _).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
      have hinv : ‖Complex.sectorRay y (Real.exp x) - ζ‖⁻¹ * Real.exp x ≤ 2 := by
        cases σ <;> dsimp only [x] <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have hsub : ‖ζ‖ / 2 ≤ ‖Complex.sectorRay y (Real.exp (-(n : ℝ))) - ζ‖ := by
            have htri := norm_sub_norm_le ζ (Complex.sectorRay y (Real.exp (-(n : ℝ))))
            rw [norm_sub_rev, Complex.norm_sectorRay y (Real.exp_pos _).le] at htri; linarith
          have hpos := half_pos (norm_pos_iff.mpr hζ0)
          calc ‖_ - ζ‖⁻¹ * Real.exp (-(n : ℝ)) ≤ (‖ζ‖ / 2)⁻¹ * (‖ζ‖ / 2) :=
                mul_le_mul (inv_anti₀ hpos hsub) hnr (Real.exp_pos _).le (inv_nonneg.mpr hpos.le)
            _ = 1 := inv_mul_cancel₀ hpos.ne'
            _ ≤ 2 := by norm_num
        · have hsub : Real.exp (n : ℝ) / 2 ≤ ‖Complex.sectorRay y (Real.exp (n : ℝ)) - ζ‖ := by
            have htri := norm_sub_norm_le (Complex.sectorRay y (Real.exp (n : ℝ))) ζ
            rw [Complex.norm_sectorRay y (Real.exp_pos _).le] at htri; linarith
          calc ‖_ - ζ‖⁻¹ * Real.exp (n : ℝ) ≤ (Real.exp (n : ℝ) / 2)⁻¹ * Real.exp (n : ℝ) :=
                mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos (Real.exp_pos _)) hsub)
                  (Real.exp_pos _).le
            _ = 2 := by field_simp [(Real.exp_pos _).ne']
      calc ‖_ - ζ‖⁻¹ * (‖f _‖ * Real.exp x) = ‖f _‖ * (‖_ - ζ‖⁻¹ * Real.exp x) := by ring
        _ ≤ (c * Real.exp (-(s * (n : ℝ)))) * 2 :=
            mul_le_mul hf1 hinv (by positivity) (by positivity)
        _ = (2 * c) * Real.exp (-(s * (n : ℝ))) := by ring
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq
      (by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring)
  have hvt := hvert true; have hvf := hvert false
  simp only [↓reduceIte, Bool.false_eq_true] at hvt hvf
  simpa only [rectBoundaryInt, add_zero, sub_zero] using (hhoriz.add hvt).sub hvf

private lemma scalar_dunford_div_sub_eq_zero {γ θ : ℝ} (hγ0 : 0 < γ) (hγθ : γ < θ)
    (hθ : θ ≤ Real.pi) {ζ : ℂ} (hζ : ζ ∉ Complex.closedSector γ)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ))
    (hf_dec : Complex.IsSectorDecay θ f) :
    ∫ t in Set.Ioi (0 : ℝ), (rayScalar (-γ) (fun z ↦ f z * (z - ζ)⁻¹) t -
      rayScalar γ (fun z ↦ f z * (z - ζ)⁻¹) t) = 0 := by
  have hζ0 : ζ ≠ 0 := fun h ↦ hζ (h ▸ Complex.zero_mem_closedSector γ)
  have hlim := tendsto_rectBoundaryInt_scalar_div_sub hγ0 hγθ hζ0
    (exists_ray_dist_bound_outside hγ0 (hγθ.trans_le hθ) hζ) hf_diff hf_dec
  have hrect : ∀ n : ℕ, rectBoundaryInt
      (fun w ↦ (Complex.exp w - ζ)⁻¹ * (f (Complex.exp w) * Complex.exp w))
      (-(n : ℝ)) (n : ℝ) (-γ) γ = 0 := fun n ↦ by
    refine rectBoundaryInt_eq_zero ?_
    have hmap : ∀ w ∈ Set.uIcc (-(n : ℝ)) (n : ℝ) ×ℂ Set.uIcc (-γ) γ,
        Complex.exp w ∈ Complex.openSector θ ∧ Complex.exp w ≠ ζ := fun w hw ↦ by
      have habs : |w.im| ≤ γ :=
        abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -γ ≤ γ)] using hw.2)
      rw [show Complex.exp w = Complex.sectorRay w.im (Real.exp w.re) by
        rw [sectorRay_eq_exp, Complex.re_add_im]]
      refine ⟨Complex.sectorRay_mem_openSector (Real.exp_pos _) (habs.trans_lt hγθ), fun h0 ↦ hζ ?_⟩
      rw [← h0, Complex.mem_closedSector_iff]; right
      have harg : (Complex.sectorRay w.im (Real.exp w.re)).arg = w.im := by
        rw [Complex.sectorRay_def, Complex.arg_ofReal_mul (Real.exp_pos _), Complex.exp_mul_I]
        have hlt := abs_lt.mp (habs.trans_lt (hγθ.trans_le hθ))
        exact Complex.arg_cos_add_sin_mul_I ⟨hlt.1, hlt.2.le⟩
      rwa [harg]
    exact ((Complex.differentiable_exp.differentiableOn.sub (differentiableOn_const ζ)).inv
      fun w hw ↦ sub_ne_zero.mpr (hmap w hw).2).mul
      ((hf_diff.comp Complex.differentiable_exp.differentiableOn fun w hw ↦ (hmap w hw).1).mul
        Complex.differentiable_exp.differentiableOn)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hrect n).symm)

private lemma scalar_dunford_div_sub_eq_val {γ θ : ℝ} (hγ0 : 0 < γ) (hγθ : γ < θ)
    (hθ : θ ≤ Real.pi) {ζ : ℂ} (hζ : ζ ∈ Complex.openSector γ)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ))
    (hf_dec : Complex.IsSectorDecay θ f) :
    ∫ t in Set.Ioi (0 : ℝ), (rayScalar (-γ) (fun z ↦ f z * (z - ζ)⁻¹) t -
      rayScalar γ (fun z ↦ f z * (z - ζ)⁻¹) t) = 2 * Real.pi * Complex.I * f ζ := by
  obtain ⟨hζ0, hζ_arg⟩ := Complex.mem_openSector_iff.mp hζ
  have hdist : ∃ δ > 0, ∀ α : ℝ, |α| = γ → ∀ t : ℝ, 0 < t →
      δ * t ≤ ‖Complex.sectorRay α t - ζ‖ := by
    set η := min (γ - |ζ.arg|) (Real.pi - γ)
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hηπ : η < Real.pi := (min_le_right _ _).trans_lt (by linarith)
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < η / 2) (by linarith)
    refine ⟨Real.sin (η / 2), hsin, fun α hα t ht ↦ ?_⟩
    have hge := norm_sectorRay_sub_ge hη0 hηπ
      (cos_sub_le_of_abs_eq (abs_nonneg _) hζ_arg (hγθ.trans_le hθ) rfl hα) ht.le (norm_nonneg ζ)
    rw [show Complex.sectorRay ζ.arg ‖ζ‖ = ζ by
      rw [Complex.sectorRay_def, Complex.norm_mul_exp_arg_mul_I]] at hge
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ζ]) hsin.le).trans hge
  have hlim := tendsto_rectBoundaryInt_scalar_div_sub hγ0 hγθ hζ0 hdist hf_diff hf_dec
  have hrect : ∀ᶠ n : ℕ in atTop,
      rectBoundaryInt (fun w ↦ (Complex.exp w - ζ)⁻¹ * (f (Complex.exp w) * Complex.exp w))
        (-(n : ℝ)) (n : ℝ) (-γ) γ = 2 * Real.pi * Complex.I * f ζ := by
    filter_upwards [eventually_gt_atTop (Nat.ceil |Real.log ‖ζ‖|)] with n hn
    refine rectBoundaryInt_exp_div_exp_sub hζ0
      (abs_lt.mp (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)))
      (abs_lt.mp hζ_arg) (by linarith) ?_ ?_
    · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hζ0),
        Complex.norm_mul_exp_arg_mul_I]
    · exact hf_diff.comp Complex.differentiable_exp.differentiableOn fun w hw ↦ by
        rw [show Complex.exp w = Complex.sectorRay w.im (Real.exp w.re) by
          rw [sectorRay_eq_exp, Complex.re_add_im]]
        exact Complex.sectorRay_mem_openSector (Real.exp_pos _)
          ((abs_le.mpr (by simpa [Set.uIcc_of_le (by linarith : -γ ≤ γ)] using hw.2)).trans_lt hγθ)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hrect.mono fun _ h ↦ h.symm))

end PrivateHelpers

/-! ### Resolvent holomorphicity and the primary Dunford–Riesz integral -/

section DunfordDefinition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- The resolvent of a sectorial operator $A$ of angle $\omega$ on a Banach space is complex
differentiable on $\mathbb{C} \setminus \overline{\Sigma}_\omega$. -/
theorem differentiableOn_resolvent [CompleteSpace X] (hA : A.IsSectorialOfAngle ω) :
    DifferentiableOn ℂ A.resolvent (Complex.closedSector ω)ᶜ :=
  A.analyticOnNhd_resolvent.differentiableOn.mono fun _ hz ↦ hA.mem_resolventSet hz

/-- The resolvent of a sectorial operator $A$ of angle $\omega$ is continuous on
$\mathbb{C} \setminus \overline{\Sigma}_\omega$. -/
theorem continuousOn_resolvent (hA : A.IsSectorialOfAngle ω) :
    ContinuousOn A.resolvent (Complex.closedSector ω)ᶜ := fun z hz ↦ by
  have hz' : z ∉ Complex.closedSector ω := hz
  rw [Complex.mem_closedSector_iff, not_or, not_le] at hz'
  set θ₀ : ℝ := (ω + |z.arg|) / 2
  have hωθ₀ : ω < θ₀ := by dsimp only [θ₀]; linarith [hz'.2]
  obtain ⟨K, hK, hKbound⟩ := hA.exists_resolvent_bound hωθ₀
    (by dsimp only [θ₀]; linarith [hz'.2, Complex.abs_arg_le_pi z])
  have hz_not : z ∉ Complex.closedSector θ₀ := by
    rw [Complex.mem_closedSector_iff, not_or, not_le]
    exact ⟨hz'.1, by dsimp only [θ₀]; linarith [hz'.2]⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz'.1
  have hC : 0 < (2 * K / ‖z‖) * ‖A.resolvent z‖ + 1 := by positivity
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  have hev : ∀ᶠ w in 𝓝 z, ‖A.resolvent w - A.resolvent z‖ < ε := by
    filter_upwards [(Complex.isClosed_closedSector θ₀).isOpen_compl.mem_nhds hz_not,
      Metric.ball_mem_nhds z (half_pos hz_pos),
      Metric.ball_mem_nhds z (div_pos hε hC)] with w hw_c hw_b hw_s
    have hwn : ‖z‖ / 2 ≤ ‖w‖ := by
      have h1 : ‖w - z‖ < ‖z‖ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw_b
      linarith [norm_sub_norm_le z w, norm_sub_rev z w]
    have hKw : ‖w‖ * ‖A.resolvent w‖ ≤ K := by simpa only [norm_smul] using hKbound w hw_c
    have hwb : ‖A.resolvent w‖ ≤ 2 * K / ‖z‖ :=
      ((le_div_iff₀' (lt_of_lt_of_le (half_pos hz_pos) hwn)).mpr hKw).trans
        ((div_le_div_of_nonneg_left hK.le (half_pos hz_pos) hwn).trans_eq
          (by field_simp [hz_pos.ne']))
    rw [resolvent_sub_resolvent
      (hA.mem_resolventSet fun hm ↦ hw_c (Complex.closedSector_mono hωθ₀.le hm))
      (hA.mem_resolventSet hz), norm_smul, norm_sub_rev]
    have hd : ‖w - z‖ < ε / ((2 * K / ‖z‖) * ‖A.resolvent z‖ + 1) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw_s
    calc ‖w - z‖ * ‖A.resolvent w ∘L A.resolvent z‖
        ≤ ‖w - z‖ * ((2 * K / ‖z‖) * ‖A.resolvent z‖ + 1) :=
          mul_le_mul_of_nonneg_left ((((A.resolvent w).opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_right hwb (norm_nonneg _))).trans (by linarith)) (norm_nonneg _)
      _ < ε := (lt_div_iff₀ hC).mp hd
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun {w} hw ↦ by simpa [dist_eq_norm] using hb hw⟩

end IsSectorialOfAngle

/-- Primary Dunford–Riesz contour integral
$(2\pi i)^{-1} \int_{\Gamma_\gamma} f(z) R(z, A)\,dz$ along the counterclockwise sector boundary
$\Gamma_\gamma$ at opening angle $\gamma \in \mathbb{R}$. -/
noncomputable def dunfordSectorIntegral (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) : X →L[ℂ] X :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∫ t in Set.Ioi (0 : ℝ),
      (f (Complex.sectorRay (-γ) t) * Complex.exp (-(γ : ℂ) * Complex.I)) •
          A.resolvent (Complex.sectorRay (-γ) t) -
        (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
          A.resolvent (Complex.sectorRay γ t)

lemma dunfordSectorIntegral_def (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) :
    dunfordSectorIntegral A γ f =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ t in Set.Ioi (0 : ℝ),
          (f (Complex.sectorRay (-γ) t) * Complex.exp (-(γ : ℂ) * Complex.I)) •
              A.resolvent (Complex.sectorRay (-γ) t) -
            (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
              A.resolvent (Complex.sectorRay γ t) := by rfl

private lemma dunfordSectorIntegral_eq_rayOp (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) :
    dunfordSectorIntegral A γ f =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) f t - rayOp A γ f t := by
  simp only [dunfordSectorIntegral_def, rayOp, rayScalar, exp_neg_ofReal_mul_I]

/-- Primary sectorial functional calculus $f(A)$ for a sectorial operator $A$ of angle $\omega$
and a symbol $f$ on $\Sigma_\theta$, evaluated along the midpoint angle $(\omega + \theta) / 2$. -/
noncomputable def sectorCalc (A : X →ₗ.[ℂ] X) (ω θ : ℝ) (f : ℂ → ℂ) : X →L[ℂ] X :=
  dunfordSectorIntegral A ((ω + θ) / 2) f

lemma sectorCalc_def (A : X →ₗ.[ℂ] X) (ω θ : ℝ) (f : ℂ → ℂ) :
    sectorCalc A ω θ f = dunfordSectorIntegral A ((ω + θ) / 2) f := by rfl

@[simp]
lemma dunfordSectorIntegral_zero (A : X →ₗ.[ℂ] X) (γ : ℝ) :
    dunfordSectorIntegral A γ 0 = 0 := by simp [dunfordSectorIntegral_def]

@[simp]
lemma sectorCalc_zero (A : X →ₗ.[ℂ] X) (ω θ : ℝ) :
    sectorCalc A ω θ 0 = 0 := dunfordSectorIntegral_zero A ((ω + θ) / 2)

lemma dunfordSectorIntegral_smul (A : X →ₗ.[ℂ] X) (γ : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    dunfordSectorIntegral A γ (fun z ↦ c * f z) = c • dunfordSectorIntegral A γ f := by
  rw [dunfordSectorIntegral_eq_rayOp, dunfordSectorIntegral_eq_rayOp]
  have hrew : ∀ t : ℝ, rayOp A (-γ) (fun z ↦ c * f z) t - rayOp A γ (fun z ↦ c * f z) t =
      c • (rayOp A (-γ) f t - rayOp A γ f t) := fun _ ↦ by
    dsimp only [rayOp, rayScalar]; rw [smul_sub, smul_smul, smul_smul, mul_assoc, mul_assoc]
  simp_rw [hrew]; rw [integral_smul, smul_comm]

lemma sectorCalc_smul (A : X →ₗ.[ℂ] X) (ω θ : ℝ) (c : ℂ) (f : ℂ → ℂ) :
    sectorCalc A ω θ (fun z ↦ c * f z) = c • sectorCalc A ω θ f :=
  dunfordSectorIntegral_smul A ((ω + θ) / 2) c f

lemma dunfordSectorIntegral_neg (A : X →ₗ.[ℂ] X) (γ : ℝ) (f : ℂ → ℂ) :
    dunfordSectorIntegral A γ (-f) = -dunfordSectorIntegral A γ f := by
  rw [show (-f : ℂ → ℂ) = fun z ↦ (-1 : ℂ) * f z by ext; simp,
    dunfordSectorIntegral_smul, neg_one_smul]

lemma sectorCalc_neg (A : X →ₗ.[ℂ] X) (ω θ : ℝ) (f : ℂ → ℂ) :
    sectorCalc A ω θ (-f) = -sectorCalc A ω θ f := dunfordSectorIntegral_neg A ((ω + θ) / 2) f

lemma dunfordSectorIntegral_congr {A : X →ₗ.[ℂ] X} {γ θ : ℝ} {f g : ℂ → ℂ}
    (hγ : |γ| < θ) (hfg : ∀ z ∈ Complex.openSector θ, f z = g z) :
    dunfordSectorIntegral A γ f = dunfordSectorIntegral A γ g := by
  rw [dunfordSectorIntegral_eq_rayOp, dunfordSectorIntegral_eq_rayOp]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  dsimp only [rayOp, rayScalar]
  rw [hfg _ (Complex.sectorRay_mem_openSector ht (by rwa [abs_neg])),
    hfg _ (Complex.sectorRay_mem_openSector ht hγ)]

lemma sectorCalc_congr {A : X →ₗ.[ℂ] X} {ω θ : ℝ} {f g : ℂ → ℂ}
    (hω : 0 ≤ ω) (hωθ : ω < θ) (hfg : ∀ z ∈ Complex.openSector θ, f z = g z) :
    sectorCalc A ω θ f = sectorCalc A ω θ g :=
  dunfordSectorIntegral_congr (by rw [abs_of_pos (by linarith)]; linarith) hfg

end DunfordDefinition

/-! ### Absolute integrability and explicit norm bounds -/

section IntegrabilityAndBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

/-- Absolute Bochner integrability along a single oriented ray $t \mapsto t e^{i\gamma}$
($t > 0$) for $\omega < |\gamma| < \theta \le \pi$ and continuous $f$ with sector decay. -/
theorem integrableOn_dunfordRay (hA : A.IsSectorialOfAngle ω) {γ θ : ℝ}
    (hωγ : ω < |γ|) (hγθ : |γ| < θ) (hθ : θ ≤ Real.pi)
    {f : ℂ → ℂ} (hf : Complex.IsSectorDecay θ f) (hcont : ContinuousOn f (Complex.openSector θ)) :
    IntegrableOn
      (fun t : ℝ ↦ (f (Complex.sectorRay γ t) * Complex.exp ((γ : ℂ) * Complex.I)) •
        A.resolvent (Complex.sectorRay γ t)) (Set.Ioi 0) := by
  obtain ⟨s, hs, c, hc, hfb⟩ := Complex.isSectorDecay_iff_min_rpow.mp hf
  obtain ⟨K, _, hKbound⟩ := hA.exists_resolvent_bound (θ := (ω + |γ|) / 2)
    (by linarith) (by linarith)
  have hci : ContinuousOn (rayOp A γ f) (Set.Ioi 0) :=
    ((hcont.comp (continuous_sectorRay γ).continuousOn fun t ht ↦
      Complex.sectorRay_mem_openSector ht hγθ).mul continuousOn_const).smul
      (hA.continuousOn_resolvent.comp (continuous_sectorRay γ).continuousOn fun t ht ↦
        Complex.sectorRay_notMem_closedSector ht hωγ (hγθ.le.trans hθ))
  refine Integrable.mono' ((integrableOn_min_rpow_div hs).const_mul (c * K))
    (hci.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
  have hn : ‖Complex.sectorRay γ t‖ = t := Complex.norm_sectorRay γ ht0.le
  have hres := hKbound _ (Complex.sectorRay_notMem_closedSector ht0 (by linarith) (hγθ.le.trans hθ))
  rw [norm_smul, hn] at hres
  have hf_le : ‖f (Complex.sectorRay γ t)‖ ≤ c * min (t ^ s) (t ^ (-s)) := by
    simpa only [hn] using hfb _ (Complex.sectorRay_mem_openSector ht0 hγθ)
  rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc ‖f _‖ * ‖A.resolvent _‖ ≤ (c * min (t ^ s) (t ^ (-s))) * (K / t) :=
        mul_le_mul hf_le ((le_div_iff₀' ht0).mpr hres) (norm_nonneg _) (by positivity)
    _ = c * K * (min (t ^ s) (t ^ (-s)) / t) := by ring

private lemma integrableOn_dunfordIntegrand (hA : A.IsSectorialOfAngle ω) {γ θ : ℝ}
    (hωγ : ω < γ) (hγθ : γ < θ) (hθ : θ ≤ Real.pi)
    {f : ℂ → ℂ} (hf : Complex.IsSectorDecay θ f) (hcont : ContinuousOn f (Complex.openSector θ)) :
    IntegrableOn (fun t : ℝ ↦ rayOp A (-γ) f t - rayOp A γ f t) (Set.Ioi 0) := by
  have hγpos : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  exact (hA.integrableOn_dunfordRay (γ := -γ) (by rwa [abs_neg, abs_of_pos hγpos])
      (by rwa [abs_neg, abs_of_pos hγpos]) hθ hf hcont).sub
    (hA.integrableOn_dunfordRay (γ := γ) (by rwa [abs_of_pos hγpos])
      (by rwa [abs_of_pos hγpos]) hθ hf hcont)

/-- Explicit operator-norm bound for the Dunford contour integral under
$\|f(z)\| \le c \min(\|z\|^s, \|z\|^{-s})$ and uniform resolvent bound $K$ on $\pm \gamma$. -/
theorem norm_dunfordSectorIntegral_le (hA : A.IsSectorialOfAngle ω)
    {γ θ s c K : ℝ} (hωγ : ω < γ) (hγθ : γ < θ) (hθ : θ ≤ Real.pi)
    (hs : 0 < s) (hc : 0 ≤ c)
    {f : ℂ → ℂ} (hcont : ContinuousOn f (Complex.openSector θ))
    (hf : ∀ z ∈ Complex.openSector θ, ‖f z‖ ≤ c * min (‖z‖ ^ s) (‖z‖ ^ (-s)))
    (hres_pos : ∀ t : ℝ, 0 < t →
      ‖Complex.sectorRay γ t • A.resolvent (Complex.sectorRay γ t)‖ ≤ K)
    (hres_neg : ∀ t : ℝ, 0 < t →
      ‖Complex.sectorRay (-γ) t • A.resolvent (Complex.sectorRay (-γ) t)‖ ≤ K) :
    ‖dunfordSectorIntegral A γ f‖ ≤ 2 * c * K / (Real.pi * s) := by
  have hγpos : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hK : 0 ≤ K := (norm_nonneg _).trans (hres_pos 1 zero_lt_one)
  have hdec : Complex.IsSectorDecay θ f := Complex.isSectorDecay_iff_min_rpow.mpr
    ⟨s, hs, c + 1, by linarith, fun z hz ↦ (hf z hz).trans
      (mul_le_mul_of_nonneg_right (by linarith) (le_min (by positivity) (by positivity)))⟩
  have hint := hA.integrableOn_dunfordIntegrand hωγ hγθ hθ hdec hcont
  rw [dunfordSectorIntegral_eq_rayOp, norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ‖rayOp A (-γ) f t - rayOp A γ f t‖ ≤
      (2 * c * K) * (min (t ^ s) (t ^ (-s)) / t) := fun t (ht0 : 0 < t) ↦ by
    have hrb : ∀ (α : ℝ), |α| < θ →
        (‖Complex.sectorRay α t • A.resolvent (Complex.sectorRay α t)‖ ≤ K) →
        ‖rayOp A α f t‖ ≤ c * K * (min (t ^ s) (t ^ (-s)) / t) := fun α hα hresα ↦ by
      have hn : ‖Complex.sectorRay α t‖ = t := Complex.norm_sectorRay α ht0.le
      rw [norm_smul, hn] at hresα
      have hfz : ‖f (Complex.sectorRay α t)‖ ≤ c * min (t ^ s) (t ^ (-s)) := by
        simpa only [hn] using hf _ (Complex.sectorRay_mem_openSector ht0 hα)
      dsimp only [rayOp, rayScalar]
      rw [norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖f _‖ * ‖A.resolvent _‖ ≤ (c * min (t ^ s) (t ^ (-s))) * (K / t) :=
            mul_le_mul hfz ((le_div_iff₀' ht0).mpr hresα) (norm_nonneg _) (by positivity)
        _ = c * K * (min (t ^ s) (t ^ (-s)) / t) := by ring
    exact (norm_sub_le _ _).trans (by
      linarith [hrb (-γ) (by rwa [abs_neg, abs_of_pos hγpos]) (hres_neg t ht0),
        hrb γ (by rwa [abs_of_pos hγpos]) (hres_pos t ht0)])
  have hint_le : ‖∫ t in Set.Ioi (0 : ℝ), rayOp A (-γ) f t - rayOp A γ f t‖ ≤
      (2 * c * K) * (2 / s) :=
    (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on hint.norm ((integrableOn_min_rpow_div hs).const_mul _)
        measurableSet_Ioi hpt).trans_eq (by rw [integral_const_mul, integral_min_rpow_div_eq hs]))
  calc (2 * Real.pi)⁻¹ * ‖∫ t in Set.Ioi (0 : ℝ), _‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * c * K) * (2 / s)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 2 * c * K / (Real.pi * s) := by field_simp [Real.pi_pos.ne', hs.ne']

end IsSectorialOfAngle

lemma dunfordSectorIntegral_add {A : X →ₗ.[ℂ] X} {ω γ θ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγθ : γ < θ) (hθ : θ ≤ Real.pi)
    {f g : ℂ → ℂ} (hf : Complex.IsSectorDecay θ f) (hfc : ContinuousOn f (Complex.openSector θ))
    (hg : Complex.IsSectorDecay θ g) (hgc : ContinuousOn g (Complex.openSector θ)) :
    dunfordSectorIntegral A γ (f + g) =
      dunfordSectorIntegral A γ f + dunfordSectorIntegral A γ g := by
  rw [dunfordSectorIntegral_eq_rayOp, dunfordSectorIntegral_eq_rayOp,
    dunfordSectorIntegral_eq_rayOp, ← smul_add,
    ← integral_add (hA.integrableOn_dunfordIntegrand hωγ hγθ hθ hf hfc)
      (hA.integrableOn_dunfordIntegrand hωγ hγθ hθ hg hgc)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
  dsimp only [rayOp, rayScalar]; simp only [Pi.add_apply, add_mul, add_smul]; abel

lemma sectorCalc_add {A : X →ₗ.[ℂ] X} {ω θ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {f g : ℂ → ℂ} (hf : Complex.IsSectorDecay θ f) (hfc : ContinuousOn f (Complex.openSector θ))
    (hg : Complex.IsSectorDecay θ g) (hgc : ContinuousOn g (Complex.openSector θ)) :
    sectorCalc A ω θ (f + g) = sectorCalc A ω θ f + sectorCalc A ω θ g :=
  dunfordSectorIntegral_add hA (by linarith) (by linarith) hθ hf hfc hg hgc

lemma dunfordSectorIntegral_sub {A : X →ₗ.[ℂ] X} {ω γ θ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωγ : ω < γ) (hγθ : γ < θ) (hθ : θ ≤ Real.pi)
    {f g : ℂ → ℂ} (hf : Complex.IsSectorDecay θ f) (hfc : ContinuousOn f (Complex.openSector θ))
    (hg : Complex.IsSectorDecay θ g) (hgc : ContinuousOn g (Complex.openSector θ)) :
    dunfordSectorIntegral A γ (f - g) =
      dunfordSectorIntegral A γ f - dunfordSectorIntegral A γ g := by
  obtain ⟨s, hs, c, hc, hb⟩ := Complex.isSectorDecay_iff.mp hg
  have hneg : Complex.IsSectorDecay θ (-g) := Complex.isSectorDecay_iff.mpr
    ⟨s, hs, c, hc, fun z hz ↦ by simpa only [Pi.neg_apply, norm_neg] using hb z hz⟩
  rw [sub_eq_add_neg, dunfordSectorIntegral_add hA hωγ hγθ hθ hf hfc hneg hgc.neg,
    dunfordSectorIntegral_neg, sub_eq_add_neg]

lemma sectorCalc_sub {A : X →ₗ.[ℂ] X} {ω θ : ℝ}
    (hA : A.IsSectorialOfAngle ω) (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {f g : ℂ → ℂ} (hf : Complex.IsSectorDecay θ f) (hfc : ContinuousOn f (Complex.openSector θ))
    (hg : Complex.IsSectorDecay θ g) (hgc : ContinuousOn g (Complex.openSector θ)) :
    sectorCalc A ω θ (f - g) = sectorCalc A ω θ f - sectorCalc A ω θ g :=
  dunfordSectorIntegral_sub hA (by linarith) (by linarith) hθ hf hfc hg hgc

end IntegrabilityAndBounds

/-! ### Cauchy angle-independence, multiplicativity, and resolvent multiplication -/

section CauchyAndAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace IsSectorialOfAngle

variable {A : X →ₗ.[ℂ] X} {ω : ℝ}

private lemma rayIntegral_eq_of_Icc [CompleteSpace X] (hA : A.IsSectorialOfAngle ω) {a₁ a₂ θ : ℝ}
    (ha : a₁ ≤ a₂) (hθ : θ ≤ Real.pi) (hIcc : ∀ y ∈ Set.Icc a₁ a₂, ω < |y| ∧ |y| < θ)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ))
    (hf_dec : Complex.IsSectorDecay θ f) :
    ∫ t in Set.Ioi (0 : ℝ), rayOp A a₁ f t = ∫ t in Set.Ioi (0 : ℝ), rayOp A a₂ f t := by
  obtain ⟨s, hs, c, hc, hfb⟩ := Complex.isSectorDecay_iff_min_rpow.mp hf_dec
  have hm1 := hIcc a₁ ⟨le_rfl, ha⟩; have hm2 := hIcc a₂ ⟨ha, le_rfl⟩
  set m := min |a₁| |a₂|
  have hωm : ω < m := lt_min hm1.1 hm2.1
  have hm_le : ∀ y ∈ Set.Icc a₁ a₂, m ≤ |y| := fun y hy ↦ by
    rcases le_or_gt 0 a₁ with h1 | h1
    · exact (min_le_left _ _).trans
        (by rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans hy.1)]; exact hy.1)
    · have h2 : a₂ < 0 := by
        by_contra h2; push Not at h2
        have h0 := hIcc 0 ⟨h1.le, h2⟩; rw [abs_zero] at h0; linarith [hA.nonneg]
      exact (min_le_right _ _).trans
        (by rw [abs_of_neg h2, abs_of_neg (lt_of_le_of_lt hy.2 h2)]; linarith [hy.2])
  obtain ⟨K, _, hKbound⟩ := hA.exists_resolvent_bound (θ := (ω + m) / 2)
    (by linarith) (by have := (min_le_left |a₁| |a₂|).trans_lt hm1.2; linarith)
  set F : ℂ → X →L[ℂ] X := fun w ↦ (f (Complex.exp w) * Complex.exp w) • A.resolvent (Complex.exp w)
  have hrect : ∀ n : ℕ, rectBoundaryInt F (-(n : ℝ)) (n : ℝ) a₁ a₂ = 0 := fun n ↦ by
    refine rectBoundaryInt_eq_zero ?_
    have hmap : ∀ w ∈ Set.uIcc (-(n : ℝ)) (n : ℝ) ×ℂ Set.uIcc a₁ a₂,
        Complex.exp w ∈ Complex.openSector θ ∧ Complex.exp w ∉ Complex.closedSector ω := by
      intro w hw
      have hy : w.im ∈ Set.Icc a₁ a₂ := by simpa [Set.uIcc_of_le ha] using hw.2
      rw [show Complex.exp w = Complex.sectorRay w.im (Real.exp w.re) by
        rw [sectorRay_eq_exp, Complex.re_add_im]]
      exact ⟨Complex.sectorRay_mem_openSector (Real.exp_pos _) (hIcc w.im hy).2,
        Complex.sectorRay_notMem_closedSector (Real.exp_pos _) (hIcc w.im hy).1
          ((hIcc w.im hy).2.le.trans hθ)⟩
    exact ((hf_diff.comp Complex.differentiable_exp.differentiableOn fun w hw ↦ (hmap w hw).1).mul
      Complex.differentiable_exp.differentiableOn).smul
      (hA.differentiableOn_resolvent.comp Complex.differentiable_exp.differentiableOn
        fun w hw ↦ (hmap w hw).2)
  have hcomp : ∀ α : ℝ, ∀ n : ℕ, ∫ x : ℝ in -(n : ℝ)..(n : ℝ), F ((x : ℂ) + (α : ℂ) * Complex.I) =
      ∫ t in Real.exp (-(n : ℝ))..Real.exp (n : ℝ), rayOp A α f t := fun α n ↦ by
    rw [← integral_exp_smul_comp]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [F, rayOp, rayScalar]
    rw [← sectorRay_eq_exp, Complex.sectorRay_def, ← Complex.coe_smul, smul_smul]; congr 1; ring
  have h1 := (tendsto_intervalIntegral_exp_Ioi
    (hA.integrableOn_dunfordRay hm1.1 hm1.2 hθ hf_dec hf_diff.continuousOn)).congr fun n ↦
      (hcomp a₁ n).symm
  have h2 := (tendsto_intervalIntegral_exp_Ioi
    (hA.integrableOn_dunfordRay hm2.1 hm2.2 hθ hf_dec hf_diff.continuousOn)).congr fun n ↦
      (hcomp a₂ n).symm
  have hvert : ∀ (σ : ℝ), |σ| = 1 → Tendsto (fun n : ℕ ↦ Complex.I • ∫ y : ℝ in a₁..a₂,
      F (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hs)))).const_mul ((a₂ - a₁) * (c * K)))
    rw [norm_smul, Complex.norm_I, one_mul]
    have hbd : ∀ y ∈ Set.uIoc a₁ a₂, ‖F (((σ * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (c * K) * Real.exp (-(s * (n : ℝ))) := fun y hy ↦ by
      rw [Set.uIoc_of_le ha] at hy; have hyI : y ∈ Set.Icc a₁ a₂ := ⟨hy.1.le, hy.2⟩
      dsimp only [F]; rw [← sectorRay_eq_exp, ← smul_smul, norm_smul]
      have hres := hKbound _ (Complex.sectorRay_notMem_closedSector (γ := y)
        (t := Real.exp (σ * (n : ℝ))) (Real.exp_pos _) (lt_of_lt_of_le (by linarith) (hm_le y hyI))
        ((hIcc y hyI).2.le.trans hθ))
      have hf1 := hfb _ (Complex.sectorRay_mem_openSector (t := Real.exp (σ * (n : ℝ)))
        (Real.exp_pos _) (hIcc y hyI).2)
      rw [Complex.norm_sectorRay y (Real.exp_pos _).le] at hf1
      have hmin : min (Real.exp (σ * (n : ℝ)) ^ s) (Real.exp (σ * (n : ℝ)) ^ (-s)) ≤
          Real.exp (-(s * (n : ℝ))) := by
        rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl
        · exact (min_le_right _ _).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
        · exact (min_le_left _ _).trans_eq (by rw [← Real.exp_mul]; congr 1; ring)
      calc ‖f _‖ * ‖Complex.sectorRay y _ • A.resolvent _‖
          ≤ (c * Real.exp (-(s * (n : ℝ)))) * K :=
            mul_le_mul (hf1.trans (mul_le_mul_of_nonneg_left hmin hc.le)) hres (norm_nonneg _)
              (by positivity)
        _ = (c * K) * Real.exp (-(s * (n : ℝ))) := by ring
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr ha)]; ring)
  have hvR := hvert 1 (by simp); simp only [one_mul] at hvR
  have hvr := hvert (-1) (by simp); simp only [neg_one_mul] at hvr
  have hlim : Tendsto (fun n : ℕ ↦ rectBoundaryInt F (-(n : ℝ)) (n : ℝ) a₁ a₂) atTop
      (𝓝 ((∫ t in Set.Ioi (0 : ℝ), rayOp A a₁ f t) -
        (∫ t in Set.Ioi (0 : ℝ), rayOp A a₂ f t))) := by
    simpa only [rectBoundaryInt, add_zero, sub_zero] using ((h1.sub h2).add hvR).sub hvr
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hrect n).symm))

/-- **Cauchy angle-independence** of the Dunford–Riesz contour integral for
$\gamma \in (\omega, \theta)$. -/
theorem dunfordSectorIntegral_eq_of_mem_Ioo [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ γ₁ γ₂ : ℝ} (hθ : θ ≤ Real.pi) (hγ₁ : γ₁ ∈ Set.Ioo ω θ) (hγ₂ : γ₂ ∈ Set.Ioo ω θ)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ))
    (hf_dec : Complex.IsSectorDecay θ f) :
    dunfordSectorIntegral A γ₁ f = dunfordSectorIntegral A γ₂ f := by
  have hray_pos : ∀ {u v : ℝ}, u ≤ v → u ∈ Set.Ioo ω θ → v ∈ Set.Ioo ω θ →
      dunfordSectorIntegral A u f = dunfordSectorIntegral A v f := fun {u v} huv hu hv ↦ by
    have hu0 : 0 < u := lt_of_le_of_lt hA.nonneg hu.1
    have hv0 : 0 < v := hu0.trans_le huv
    have hpos := hA.rayIntegral_eq_of_Icc huv hθ (fun y hy ↦ by
      rw [abs_of_pos (lt_of_lt_of_le hu0 hy.1)]
      exact ⟨lt_of_lt_of_le hu.1 hy.1, lt_of_le_of_lt hy.2 hv.2⟩) hf_diff hf_dec
    have hneg := hA.rayIntegral_eq_of_Icc (neg_le_neg huv) hθ (fun y hy ↦ by
      rw [abs_of_neg (lt_of_le_of_lt hy.2 (neg_lt_zero.mpr hu0))]
      exact ⟨by linarith [hu.1, hy.2], by linarith [hv.2, hy.1]⟩) hf_diff hf_dec
    rw [dunfordSectorIntegral_eq_rayOp, dunfordSectorIntegral_eq_rayOp,
      integral_sub
        (hA.integrableOn_dunfordRay (γ := -u) (by rw [abs_neg, abs_of_pos hu0]; exact hu.1)
          (by rw [abs_neg, abs_of_pos hu0]; exact hu.2) hθ hf_dec hf_diff.continuousOn)
        (hA.integrableOn_dunfordRay (γ := u) (by rw [abs_of_pos hu0]; exact hu.1)
          (by rw [abs_of_pos hu0]; exact hu.2) hθ hf_dec hf_diff.continuousOn),
      integral_sub
        (hA.integrableOn_dunfordRay (γ := -v) (by rw [abs_neg, abs_of_pos hv0]; exact hv.1)
          (by rw [abs_neg, abs_of_pos hv0]; exact hv.2) hθ hf_dec hf_diff.continuousOn)
        (hA.integrableOn_dunfordRay (γ := v) (by rw [abs_of_pos hv0]; exact hv.1)
          (by rw [abs_of_pos hv0]; exact hv.2) hθ hf_dec hf_diff.continuousOn),
      hpos, hneg]
  rcases le_total γ₁ γ₂ with h | h
  · exact hray_pos h hγ₁ hγ₂
  · exact (hray_pos h hγ₂ hγ₁).symm

/-- For $f \in H^\infty_0(\Sigma_\theta)$ and $\gamma \in (\omega, \theta)$,
`sectorCalc A ω θ (bcfZeroExtend f.1)` equals `dunfordSectorIntegral A γ (bcfZeroExtend f.1)`. -/
theorem sectorCalc_eq_dunfordSectorIntegral [CompleteSpace X] (hA : A.IsSectorialOfAngle ω)
    {θ γ : ℝ} (hωθ : ω < θ) (hθ : θ ≤ Real.pi) (hγ : γ ∈ Set.Ioo ω θ)
    {f : Complex.HInftyBanachAlg (Complex.openSector θ)} (hf : f ∈ Complex.HInftyZeroIdeal θ) :
    sectorCalc A ω θ (Complex.bcfZeroExtend f.val) =
      dunfordSectorIntegral A γ (Complex.bcfZeroExtend f.val) :=
  hA.dunfordSectorIntegral_eq_of_mem_Ioo hθ ⟨by linarith, by linarith⟩ hγ f.property
    (Complex.mem_hInftyZeroIdeal_iff.mp hf)

/-- Independence of `sectorCalc` from the choice of sectorial angle $\omega$ and domain angle
$\theta$. -/
theorem sectorCalc_eq_of_angle [CompleteSpace X] (hA : A.IsSectorialOfAngle ω) {ω' θ₁ θ₂ : ℝ}
    (hω : ω ≤ ω') (hωθ₁ : ω < θ₁) (hω'θ₂ : ω' < θ₂) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ Real.pi)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ₂))
    (hf_dec : Complex.IsSectorDecay θ₂ f) :
    sectorCalc A ω θ₁ f = sectorCalc A ω' θ₂ f :=
  hA.dunfordSectorIntegral_eq_of_mem_Ioo hθ₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    hf_diff hf_dec

/-- Compatibility of `sectorCalc` with restriction `Complex.hInftyRestrict` to a narrower sector. -/
theorem sectorCalc_hInftyRestrict [CompleteSpace X] (hA : A.IsSectorialOfAngle ω) {θ₁ θ₂ : ℝ}
    (hωθ₁ : ω < θ₁) (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ Real.pi)
    {f : Complex.HInftyBanachAlg (Complex.openSector θ₂)} (hf : f ∈ Complex.HInftyZeroIdeal θ₂) :
    sectorCalc A ω θ₁ (Complex.bcfZeroExtend (Complex.hInftyRestrict hθ₁₂ f).val) =
      sectorCalc A ω θ₂ (Complex.bcfZeroExtend f.val) := by
  have hc : sectorCalc A ω θ₁ (Complex.bcfZeroExtend (Complex.hInftyRestrict hθ₁₂ f).val) =
      sectorCalc A ω θ₁ (Complex.bcfZeroExtend f.val) :=
    sectorCalc_congr hA.nonneg hωθ₁ fun z hz ↦ by
      rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.coe_hInftyRestrict_apply,
        Complex.bcfZeroExtend_of_mem _ (Complex.openSector_mono hθ₁₂ hz)]
  rw [hc]
  exact hA.sectorCalc_eq_of_angle le_rfl hωθ₁ (hωθ₁.trans_le hθ₁₂) hθ₁₂ hθ₂ f.property
    (Complex.mem_hInftyZeroIdeal_iff.mp hf)

/-- **Multiplicativity** of the primary Dunford–Riesz calculus on $H^\infty_0(\Sigma_\theta)$:
$(fg)(A) = f(A) \circ g(A)$ on any complex Banach space. -/
theorem sectorCalc_mul [CompleteSpace X] (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi)
    {f g : Complex.HInftyBanachAlg (Complex.openSector θ)}
    (hf : f ∈ Complex.HInftyZeroIdeal θ) (hg : g ∈ Complex.HInftyZeroIdeal θ) :
    sectorCalc A ω θ (Complex.bcfZeroExtend (f * g).val) =
      (sectorCalc A ω θ (Complex.bcfZeroExtend f.val)).comp
        (sectorCalc A ω θ (Complex.bcfZeroExtend g.val)) := by
  set F : ℂ → ℂ := Complex.bcfZeroExtend f.val
  set G : ℂ → ℂ := Complex.bcfZeroExtend g.val
  set γ₁ : ℝ := (2 * ω + θ) / 3
  set γ₂ : ℝ := (ω + 2 * θ) / 3
  have hω1 : ω < γ₁ := by dsimp only [γ₁]; linarith
  have h12 : γ₁ < γ₂ := by dsimp only [γ₁, γ₂]; linarith
  have h2θ : γ₂ < θ := by dsimp only [γ₂]; linarith
  have hγ₁0 : 0 < γ₁ := lt_of_le_of_lt hA.nonneg hω1
  have hγ₂0 : 0 < γ₂ := hγ₁0.trans h12
  have hγ₂π : γ₂ < Real.pi := h2θ.trans_le hθ
  have hF_dec : Complex.IsSectorDecay θ F := Complex.mem_hInftyZeroIdeal_iff.mp hf
  have hG_dec : Complex.IsSectorDecay θ G := Complex.mem_hInftyZeroIdeal_iff.mp hg
  rw [hA.sectorCalc_eq_dunfordSectorIntegral hωθ hθ ⟨hω1, h12.trans h2θ⟩
      (Ideal.mul_mem_left _ f hg),
    hA.sectorCalc_eq_dunfordSectorIntegral hωθ hθ ⟨hω1, h12.trans h2θ⟩ hf,
    hA.sectorCalc_eq_dunfordSectorIntegral hωθ hθ ⟨hω1.trans h12, h2θ⟩ hg,
    dunfordSectorIntegral_congr (by rw [abs_of_pos hγ₁0]; exact h12.trans h2θ) fun z hz ↦
      Complex.bcfZeroExtend_mul_of_mem f g hz]
  set Φ₁ : ℝ → X →L[ℂ] X := fun t ↦ rayOp A (-γ₁) F t - rayOp A γ₁ F t
  set Φ₂ : ℝ → X →L[ℂ] X := fun s ↦ rayOp A (-γ₂) G s - rayOp A γ₂ G s
  have hΦ₁_int :=
    hA.integrableOn_dunfordIntegrand hω1 (h12.trans h2θ) hθ hF_dec f.property.continuousOn
  have hΦ₂_int :=
    hA.integrableOn_dunfordIntegrand (hω1.trans h12) h2θ hθ hG_dec g.property.continuousOn
  set c2pi : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹
  have hcomp_eq : (dunfordSectorIntegral A γ₁ F).comp (dunfordSectorIntegral A γ₂ G) =
      (c2pi * c2pi) • ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), (Φ₁ t).comp (Φ₂ s) := by
    rw [dunfordSectorIntegral_eq_rayOp, dunfordSectorIntegral_eq_rayOp,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]; congr 1
    change (ContinuousLinearMap.compL ℂ X X X (∫ t in Set.Ioi (0 : ℝ), Φ₁ t))
      (∫ s in Set.Ioi (0 : ℝ), Φ₂ s) = _
    rw [← (ContinuousLinearMap.compL ℂ X X X _).integral_comp_comm hΦ₂_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦
      ((ContinuousLinearMap.compL ℂ X X X).flip (Φ₂ s)).integral_comp_comm hΦ₁_int |>.symm
  rw [hcomp_eq]
  set ψ : ℝ → ℝ → ℝ → ℝ → X →L[ℂ] X := fun α β t s ↦
    (rayScalar α F t * rayScalar β G s * (Complex.sectorRay β s - Complex.sectorRay α t)⁻¹) •
      A.resolvent (Complex.sectorRay α t)
  set χ : ℝ → ℝ → ℝ → ℝ → X →L[ℂ] X := fun α β t s ↦
    (rayScalar α F t * rayScalar β G s * (Complex.sectorRay β s - Complex.sectorRay α t)⁻¹) •
      A.resolvent (Complex.sectorRay β s)
  set η : ℝ := min (γ₂ - γ₁) (Real.pi - γ₂)
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηπ : η < Real.pi := (min_le_right _ _).trans_lt (by linarith)
  have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < η / 2) (by linarith)
  have hpair_eq : ∀ (α β : ℝ), |α| = γ₁ → |β| = γ₂ → ∀ t ∈ Set.Ioi (0 : ℝ),
      ∀ s ∈ Set.Ioi (0 : ℝ), (rayOp A α F t).comp (rayOp A β G s) = ψ α β t s - χ α β t s := by
    intro α β hα hβ t ht s hs
    have htz := hA.mem_resolventSet (Complex.sectorRay_notMem_closedSector (γ := α) ht
      (by linarith) (by linarith))
    have hsw := hA.mem_resolventSet (Complex.sectorRay_notMem_closedSector (γ := β) hs
      (by linarith) (by linarith))
    have hne : Complex.sectorRay β s - Complex.sectorRay α t ≠ 0 := norm_pos_iff.mp
      (lt_of_lt_of_le (mul_pos hsin (add_pos hs ht))
        (norm_sectorRay_sub_ge hη0 hηπ (cos_sub_le_of_abs_eq hγ₁0.le h12 hγ₂π hα hβ) hs.le ht.le))
    have hres_id :
        (A.resolvent (Complex.sectorRay α t)).comp (A.resolvent (Complex.sectorRay β s)) =
        (Complex.sectorRay β s - Complex.sectorRay α t)⁻¹ •
          (A.resolvent (Complex.sectorRay α t) - A.resolvent (Complex.sectorRay β s)) := by
      rw [resolvent_sub_resolvent htz hsw, smul_smul, inv_mul_cancel₀ hne, one_smul]
    dsimp only [rayOp, ψ, χ]
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hres_id,
      smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  obtain ⟨s₁, hs₁, c₁, hc₁, hF_bd⟩ := Complex.isSectorDecay_iff_min_rpow.mp hF_dec
  obtain ⟨s₂, hs₂, c₂, hc₂, hG_bd⟩ := Complex.isSectorDecay_iff_min_rpow.mp hG_dec
  obtain ⟨K, _, hKbound⟩ := hA.exists_resolvent_bound (θ := (ω + γ₁) / 2)
    (by linarith) (by linarith)
  set μ0 : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hμprod : μ0.prod μ0 = volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    dsimp only [μ0]; rw [Measure.prod_restrict]; rfl
  have hdom_prod : Integrable (fun p : ℝ × ℝ ↦
      ((c₁ * c₂ * K / Real.sin (η / 2)) * (min (p.1 ^ s₁) (p.1 ^ (-s₁)) / p.1)) *
        (min (p.2 ^ s₂) (p.2 ^ (-s₂)) / p.2)) (μ0.prod μ0) :=
    ((integrableOn_min_rpow_div hs₁).const_mul (c₁ * c₂ * K / Real.sin (η / 2))).mul_prod
      (integrableOn_min_rpow_div hs₂)
  have hjoint : ∀ (α β : ℝ), |α| = γ₁ → |β| = γ₂ →
      Integrable (Function.uncurry (ψ α β)) (μ0.prod μ0) ∧
      Integrable (Function.uncurry (χ α β)) (μ0.prod μ0) := fun α β hα hβ ↦ by
    have hcos := cos_sub_le_of_abs_eq hγ₁0.le h12 hγ₂π hα hβ
    have hαθ : |α| < θ := by linarith
    have hβθ : |β| < θ := by linarith
    have hsc_c : ContinuousOn (fun p : ℝ × ℝ ↦ rayScalar α F p.1 * rayScalar β G p.2 *
        (Complex.sectorRay β p.2 - Complex.sectorRay α p.1)⁻¹) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
      (((f.property.continuousOn.comp ((continuous_sectorRay α).comp continuous_fst).continuousOn
          fun p (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ Complex.sectorRay_mem_openSector hp.1 hαθ).mul
        continuousOn_const).mul
        ((g.property.continuousOn.comp ((continuous_sectorRay β).comp continuous_snd).continuousOn
          fun p (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦ Complex.sectorRay_mem_openSector hp.2 hβθ).mul
        continuousOn_const)).mul
        ((((continuous_sectorRay β).comp continuous_snd).sub
          ((continuous_sectorRay α).comp continuous_fst)).continuousOn.inv₀
            fun p (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
              norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hsin (add_pos hp.2 hp.1))
                (norm_sectorRay_sub_ge hη0 hηπ hcos hp.2.le hp.1.le)))
    have hmeas : ∀ {h : ℝ × ℝ → X →L[ℂ] X}, ContinuousOn h (Set.Ioi 0 ×ˢ Set.Ioi 0) →
        AEStronglyMeasurable h (μ0.prod μ0) := fun hc ↦ by
      rw [hμprod]; exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
    have hpt_bd : ∀ᵐ p : ℝ × ℝ ∂(μ0.prod μ0),
        ‖Function.uncurry (ψ α β) p‖ ≤ ((c₁ * c₂ * K / Real.sin (η / 2)) *
          (min (p.1 ^ s₁) (p.1 ^ (-s₁)) / p.1)) * (min (p.2 ^ s₂) (p.2 ^ (-s₂)) / p.2) ∧
        ‖Function.uncurry (χ α β) p‖ ≤ ((c₁ * c₂ * K / Real.sin (η / 2)) *
          (min (p.1 ^ s₁) (p.1 ^ (-s₁)) / p.1)) * (min (p.2 ^ s₂) (p.2 ^ (-s₂)) / p.2) := by
      rw [hμprod]; filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
        with p ⟨(ht0 : 0 < p.1), (hs0 : 0 < p.2)⟩
      have hge := norm_sectorRay_sub_ge hη0 hηπ hcos hs0.le ht0.le
      have hF1 : ‖F (Complex.sectorRay α p.1)‖ ≤ c₁ * min (p.1 ^ s₁) (p.1 ^ (-s₁)) := by
        simpa only [Complex.norm_sectorRay α ht0.le] using
          hF_bd _ (Complex.sectorRay_mem_openSector ht0 hαθ)
      have hG1 : ‖G (Complex.sectorRay β p.2)‖ ≤ c₂ * min (p.2 ^ s₂) (p.2 ^ (-s₂)) := by
        simpa only [Complex.norm_sectorRay β hs0.le] using
          hG_bd _ (Complex.sectorRay_mem_openSector hs0 hβθ)
      have hR1 : ‖A.resolvent (Complex.sectorRay α p.1)‖ ≤ K / p.1 := by
        have h := hKbound _ (Complex.sectorRay_notMem_closedSector (γ := α) ht0
          (by linarith) (by linarith))
        rw [norm_smul, Complex.norm_sectorRay α ht0.le] at h; exact (le_div_iff₀' ht0).mpr h
      have hR2 : ‖A.resolvent (Complex.sectorRay β p.2)‖ ≤ K / p.2 := by
        have h := hKbound _ (Complex.sectorRay_notMem_closedSector (γ := β) hs0
          (by linarith) (by linarith))
        rw [norm_smul, Complex.norm_sectorRay β hs0.le] at h; exact (le_div_iff₀' hs0).mpr h
      have hinv2 : ‖(Complex.sectorRay β p.2 - Complex.sectorRay α p.1)⁻¹‖ ≤
          (Real.sin (η / 2) * p.2)⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ (mul_pos hsin hs0)
          ((mul_le_mul_of_nonneg_left (by linarith) hsin.le).trans hge)
      have hinv1 : ‖(Complex.sectorRay β p.2 - Complex.sectorRay α p.1)⁻¹‖ ≤
          (Real.sin (η / 2) * p.1)⁻¹ := by
        rw [norm_inv]; exact inv_anti₀ (mul_pos hsin ht0)
          ((mul_le_mul_of_nonneg_left (by linarith) hsin.le).trans hge)
      refine ⟨?_, ?_⟩ <;>
        (dsimp only [Function.uncurry, ψ, χ, rayScalar]
         rw [norm_smul, norm_mul, norm_mul, norm_mul, norm_mul,
           Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one])
      · calc ‖F _‖ * ‖G _‖ * ‖(_ - _)⁻¹‖ * ‖A.resolvent _‖
            ≤ ((c₁ * min (p.1 ^ s₁) (p.1 ^ (-s₁))) * (c₂ * min (p.2 ^ s₂) (p.2 ^ (-s₂)))) *
                (Real.sin (η / 2) * p.2)⁻¹ * (K / p.1) :=
              mul_le_mul (mul_le_mul (mul_le_mul hF1 hG1 (norm_nonneg _) (by positivity)) hinv2
                (norm_nonneg _) (by positivity)) hR1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · calc ‖F _‖ * ‖G _‖ * ‖(_ - _)⁻¹‖ * ‖A.resolvent _‖
            ≤ ((c₁ * min (p.1 ^ s₁) (p.1 ^ (-s₁))) * (c₂ * min (p.2 ^ s₂) (p.2 ^ (-s₂)))) *
                (Real.sin (η / 2) * p.1)⁻¹ * (K / p.2) :=
              mul_le_mul (mul_le_mul (mul_le_mul hF1 hG1 (norm_nonneg _) (by positivity)) hinv1
                (norm_nonneg _) (by positivity)) hR2 (norm_nonneg _) (by positivity)
          _ = _ := by ring
    exact ⟨Integrable.mono' hdom_prod (hmeas (hsc_c.smul
        (hA.continuousOn_resolvent.comp ((continuous_sectorRay α).comp continuous_fst).continuousOn
          fun p (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
            Complex.sectorRay_notMem_closedSector (γ := α) hp.1 (by linarith) (by linarith))))
        (hpt_bd.mono fun _ h ↦ h.1),
      Integrable.mono' hdom_prod (hmeas (hsc_c.smul
        (hA.continuousOn_resolvent.comp ((continuous_sectorRay β).comp continuous_snd).continuousOn
          fun p (hp : p ∈ Set.Ioi 0 ×ˢ Set.Ioi 0) ↦
            Complex.sectorRay_notMem_closedSector (γ := β) hp.2 (by linarith) (by linarith))))
        (hpt_bd.mono fun _ h ↦ h.2)⟩
  set Ψ : ℝ → ℝ → X →L[ℂ] X := fun t s ↦
    (ψ (-γ₁) (-γ₂) t s - ψ (-γ₁) γ₂ t s) - (ψ γ₁ (-γ₂) t s - ψ γ₁ γ₂ t s)
  set Χ : ℝ → ℝ → X →L[ℂ] X := fun t s ↦
    (χ (-γ₁) (-γ₂) t s - χ (-γ₁) γ₂ t s) - (χ γ₁ (-γ₂) t s - χ γ₁ γ₂ t s)
  have h1a : |-γ₁| = γ₁ := by rw [abs_neg, abs_of_pos hγ₁0]
  have h1b : |γ₁| = γ₁ := abs_of_pos hγ₁0
  have h2a : |-γ₂| = γ₂ := by rw [abs_neg, abs_of_pos hγ₂0]
  have h2b : |γ₂| = γ₂ := abs_of_pos hγ₂0
  have hΨ_int : Integrable (Function.uncurry Ψ) (μ0.prod μ0) :=
    ((hjoint _ _ h1a h2a).1.sub (hjoint _ _ h1a h2b).1).sub
      ((hjoint _ _ h1b h2a).1.sub (hjoint _ _ h1b h2b).1)
  have hΧ_int : Integrable (Function.uncurry Χ) (μ0.prod μ0) :=
    ((hjoint _ _ h1a h2a).2.sub (hjoint _ _ h1a h2b).2).sub
      ((hjoint _ _ h1b h2a).2.sub (hjoint _ _ h1b h2b).2)
  have hinner_split : ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), (Φ₁ t).comp (Φ₂ s) =
      (∫ t in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ), Ψ t s) -
        (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), Χ t s) := by
    have heq1 : ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), (Φ₁ t).comp (Φ₂ s) =
        ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), (Ψ t s - Χ t s) :=
      setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          dsimp only [Φ₁, Φ₂]
          rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.comp_sub, hpair_eq _ _ h1a h2a t ht s hs,
            hpair_eq _ _ h1a h2b t ht s hs, hpair_eq _ _ h1b h2a t ht s hs,
            hpair_eq _ _ h1b h2b t ht s hs]
          dsimp only [Ψ, Χ]; abel
    rw [heq1]
    change ∫ s, (∫ t, (Ψ t s - Χ t s) ∂μ0) ∂μ0 =
      (∫ t, (∫ s, Ψ t s ∂μ0) ∂μ0) - (∫ s, (∫ t, Χ t s ∂μ0) ∂μ0)
    have hswap : ∫ s, (∫ t, (Ψ t s - Χ t s) ∂μ0) ∂μ0 =
        ∫ s, ((∫ t, Ψ t s ∂μ0) - (∫ t, Χ t s ∂μ0)) ∂μ0 := by
      refine integral_congr_ae ?_
      filter_upwards [(hΨ_int.swap.prod_right_ae).and (hΧ_int.swap.prod_right_ae)]
        with s ⟨hs1, hs2⟩
      exact integral_sub hs1 hs2
    have hsplit_s : ∫ s, ((∫ t, Ψ t s ∂μ0) - (∫ t, Χ t s ∂μ0)) ∂μ0 =
        (∫ s, (∫ t, Ψ t s ∂μ0) ∂μ0) - (∫ s, (∫ t, Χ t s ∂μ0) ∂μ0) :=
      integral_sub hΨ_int.swap.integral_prod_left hΧ_int.swap.integral_prod_left
    change ∫ s, (∫ t, (Ψ t s - Χ t s) ∂μ0) ∂μ0 =
      (∫ t, (∫ s, Ψ t s ∂μ0) ∂μ0) - (∫ s, (∫ t, Χ t s ∂μ0) ∂μ0)
    rw [hswap, hsplit_s]; congr 1; exact integral_integral_swap hΨ_int.swap
  have hΧ_zero : ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), Χ t s = 0 := by
    have hae_s : ∀ᵐ s ∂μ0,
        IntegrableOn (fun t ↦ χ (-γ₁) (-γ₂) t s - χ γ₁ (-γ₂) t s) (Set.Ioi 0) ∧
        IntegrableOn (fun t ↦ χ (-γ₁) γ₂ t s - χ γ₁ γ₂ t s) (Set.Ioi 0) :=
      (((hjoint _ _ h1a h2a).2.sub (hjoint _ _ h1b h2a).2).swap.prod_right_ae).and
        (((hjoint _ _ h1a h2b).2.sub (hjoint _ _ h1b h2b).2).swap.prod_right_ae)
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_s] with s (hs : 0 < s) ⟨hi1, hi2⟩
    have hβ : ∀ β : ℝ, |β| = γ₂ → ∫ t in Set.Ioi (0 : ℝ), (χ (-γ₁) β t s - χ γ₁ β t s) = 0 :=
      fun β hβ ↦ by
        have hnot := Complex.sectorRay_notMem_closedSector (γ := β) (ω := γ₁) hs
          (by linarith) (by linarith)
        have hrew : ∀ t : ℝ, χ (-γ₁) β t s - χ γ₁ β t s =
            (-(rayScalar (-γ₁) (fun z ↦ F z * (z - Complex.sectorRay β s)⁻¹) t -
              rayScalar γ₁ (fun z ↦ F z * (z - Complex.sectorRay β s)⁻¹) t)) •
              rayOp A β G s := fun t ↦ by
          dsimp only [χ, rayOp, rayScalar]; rw [smul_smul, ← sub_smul]; congr 1
          rw [show (Complex.sectorRay β s - Complex.sectorRay (-γ₁) t)⁻¹ =
              -(Complex.sectorRay (-γ₁) t - Complex.sectorRay β s)⁻¹ by rw [← inv_neg, neg_sub],
            show (Complex.sectorRay β s - Complex.sectorRay γ₁ t)⁻¹ =
              -(Complex.sectorRay γ₁ t - Complex.sectorRay β s)⁻¹ by rw [← inv_neg, neg_sub]]
          ring
        simp_rw [hrew]
        rw [integral_smul_const, integral_neg,
          scalar_dunford_div_sub_eq_zero hγ₁0 (h12.trans h2θ) hθ hnot f.property hF_dec,
          neg_zero, zero_smul]
    change ∫ t in Set.Ioi (0 : ℝ), Χ t s = 0
    simp_rw [show ∀ t, Χ t s = (χ (-γ₁) (-γ₂) t s - χ γ₁ (-γ₂) t s) -
      (χ (-γ₁) γ₂ t s - χ γ₁ γ₂ t s) by intro t; dsimp only [Χ]; abel]
    rw [integral_sub hi1 hi2, hβ (-γ₂) h2a, hβ γ₂ h2b, sub_self]
  have hΨ_eval : ∫ t in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ), Ψ t s =
      (2 * Real.pi * Complex.I : ℂ) • ∫ t in Set.Ioi (0 : ℝ),
        (rayOp A (-γ₁) (fun z ↦ F z * G z) t - rayOp A γ₁ (fun z ↦ F z * G z) t) := by
    have hae_t : ∀ᵐ t ∂μ0,
        IntegrableOn (fun s ↦ ψ (-γ₁) (-γ₂) t s - ψ (-γ₁) γ₂ t s) (Set.Ioi 0) ∧
        IntegrableOn (fun s ↦ ψ γ₁ (-γ₂) t s - ψ γ₁ γ₂ t s) (Set.Ioi 0) :=
      (((hjoint _ _ h1a h2a).1.sub (hjoint _ _ h1a h2b).1).prod_right_ae).and
        (((hjoint _ _ h1b h2a).1.sub (hjoint _ _ h1b h2b).1).prod_right_ae)
    rw [← integral_smul]; refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_t] with t (ht : 0 < t) ⟨hi1, hi2⟩
    have hα : ∀ α : ℝ, |α| = γ₁ → ∫ s in Set.Ioi (0 : ℝ), (ψ α (-γ₂) t s - ψ α γ₂ t s) =
        (2 * Real.pi * Complex.I : ℂ) • rayOp A α (fun z ↦ F z * G z) t := fun α hα ↦ by
      have hrew : ∀ s : ℝ, ψ α (-γ₂) t s - ψ α γ₂ t s =
          (rayScalar (-γ₂) (fun w ↦ G w * (w - Complex.sectorRay α t)⁻¹) s -
            rayScalar γ₂ (fun w ↦ G w * (w - Complex.sectorRay α t)⁻¹) s) •
            rayOp A α F t := fun _ ↦ by
        dsimp only [ψ, rayOp, rayScalar]; rw [smul_smul, ← sub_smul]; congr 1; ring
      simp_rw [hrew]
      rw [integral_smul_const,
        scalar_dunford_div_sub_eq_val hγ₂0 h2θ hθ
          (Complex.sectorRay_mem_openSector ht (by linarith)) g.property hG_dec,
        smul_smul, smul_smul]
      dsimp only [rayOp, rayScalar]; congr 1; ring
    dsimp only [Ψ]; rw [integral_sub hi1 hi2, hα (-γ₁) h1a, hα γ₁ h1b, ← smul_sub]
  rw [hinner_split, hΧ_zero, sub_zero, hΨ_eval, smul_smul, dunfordSectorIntegral_eq_rayOp]
  congr 1; dsimp only [c2pi]
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  field_simp [h2pi_ne]

/-- Multiplying a decaying holomorphic symbol $f$ by the scalar resolvent $(\zeta - z)^{-1}$
($\zeta \notin \overline{\Sigma}_\theta$) corresponds to post-composition with $R(\zeta, A)$. -/
theorem sectorCalc_mul_resolvent [CompleteSpace X] (hA : A.IsSectorialOfAngle ω) {θ : ℝ}
    (hωθ : ω < θ) (hθ : θ ≤ Real.pi) {ζ : ℂ} (hζ : ζ ∉ Complex.closedSector θ)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Complex.openSector θ))
    (hf_dec : Complex.IsSectorDecay θ f) :
    sectorCalc A ω θ (fun z ↦ f z * (ζ - z)⁻¹) =
      (sectorCalc A ω θ f).comp (A.resolvent ζ) := by
  set γ : ℝ := (ω + θ) / 2
  have hωγ : ω < γ := by dsimp only [γ]; linarith
  have hγθ : γ < θ := by dsimp only [γ]; linarith
  have hγ0 : 0 < γ := lt_of_le_of_lt hA.nonneg hωγ
  have hζ_res := hA.mem_resolventSet fun h ↦ hζ (Complex.closedSector_mono hωθ.le h)
  have hζ_notγ : ζ ∉ Complex.closedSector γ := fun h ↦ hζ (Complex.closedSector_mono hγθ.le h)
  have hf_int := hA.integrableOn_dunfordIntegrand hωγ hγθ hθ hf_dec hf_diff.continuousOn
  rw [sectorCalc_def, sectorCalc_def, dunfordSectorIntegral_eq_rayOp,
    dunfordSectorIntegral_eq_rayOp, ContinuousLinearMap.smul_comp]; congr 1
  change _ = (ContinuousLinearMap.compL ℂ X X X).flip (A.resolvent ζ) _
  rw [← ((ContinuousLinearMap.compL ℂ X X X).flip (A.resolvent ζ)).integral_comp_comm hf_int]
  obtain ⟨δ, hδ, hdb⟩ := exists_ray_dist_bound_outside hγ0 (hγθ.trans_le hθ) hζ_notγ
  have hri : ∀ α : ℝ, |α| = γ →
      IntegrableOn (rayScalar α (fun z ↦ f z * (z - ζ)⁻¹)) (Set.Ioi 0) := fun α hα ↦
    integrableOn_scalar_ray_div_sub (by linarith) hf_diff.continuousOn hf_dec ⟨δ, hδ, hdb α hα⟩
  have hsc_int : IntegrableOn (fun t : ℝ ↦
      -(rayScalar (-γ) (fun z ↦ f z * (z - ζ)⁻¹) t -
        rayScalar γ (fun z ↦ f z * (z - ζ)⁻¹) t)) (Set.Ioi 0) :=
    ((hri (-γ) (by rw [abs_neg, abs_of_pos hγ0])).sub (hri γ (abs_of_pos hγ0))).neg
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      rayOp A (-γ) (fun z ↦ f z * (ζ - z)⁻¹) t - rayOp A γ (fun z ↦ f z * (ζ - z)⁻¹) t =
      ((ContinuousLinearMap.compL ℂ X X X).flip (A.resolvent ζ))
        (rayOp A (-γ) f t - rayOp A γ f t) +
      (-(rayScalar (-γ) (fun z ↦ f z * (z - ζ)⁻¹) t -
          rayScalar γ (fun z ↦ f z * (z - ζ)⁻¹) t)) • A.resolvent ζ := fun t ht ↦ by
    have hsp : ∀ α : ℝ, |α| = γ → rayOp A α (fun z ↦ f z * (ζ - z)⁻¹) t =
        (rayOp A α f t).comp (A.resolvent ζ) -
          rayScalar α (fun z ↦ f z * (z - ζ)⁻¹) t • A.resolvent ζ := fun α hα ↦ by
      have hne : ζ - Complex.sectorRay α t ≠ 0 := sub_ne_zero.mpr fun h ↦
        hζ (h ▸ Complex.openSector_subset_closedSector θ
          (Complex.sectorRay_mem_openSector ht (by linarith)))
      have h1 := congrArg (fun T : X →L[ℂ] X ↦ (ζ - Complex.sectorRay α t)⁻¹ • T)
        (resolvent_sub_resolvent (hA.mem_resolventSet
          (Complex.sectorRay_notMem_closedSector (γ := α) ht (by linarith) (by linarith))) hζ_res)
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul] at h1
      have hsplit := sub_eq_iff_eq_add.mp h1
      have hinv_neg : (ζ - Complex.sectorRay α t)⁻¹ = -(Complex.sectorRay α t - ζ)⁻¹ := by
        rw [← inv_neg, neg_sub]
      dsimp only [rayOp, rayScalar]
      rw [ContinuousLinearMap.smul_comp,
        show (f (Complex.sectorRay α t) * (ζ - Complex.sectorRay α t)⁻¹ *
            Complex.exp ((α : ℂ) * Complex.I)) • A.resolvent (Complex.sectorRay α t) =
          (f (Complex.sectorRay α t) * Complex.exp ((α : ℂ) * Complex.I)) •
            ((ζ - Complex.sectorRay α t)⁻¹ • A.resolvent (Complex.sectorRay α t)) by
          rw [smul_smul]; congr 1; ring,
        hsplit, smul_add, smul_smul, hinv_neg]
      rw [show f (Complex.sectorRay α t) * Complex.exp ((α : ℂ) * Complex.I) *
          -(Complex.sectorRay α t - ζ)⁻¹ =
        -(f (Complex.sectorRay α t) * (Complex.sectorRay α t - ζ)⁻¹ *
          Complex.exp ((α : ℂ) * Complex.I)) by ring, _root_.neg_smul, ← sub_eq_add_neg]
    change _ = (rayOp A (-γ) f t - rayOp A γ f t).comp (A.resolvent ζ) + _
    rw [hsp (-γ) (by rw [abs_neg, abs_of_pos hγ0]), hsp γ (abs_of_pos hγ0),
      ContinuousLinearMap.sub_comp, neg_sub, sub_smul]; abel
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_add (((ContinuousLinearMap.compL ℂ X X X).flip (A.resolvent ζ)).integrable_comp hf_int)
      (hsc_int.smul_const (A.resolvent ζ)),
    integral_smul_const, integral_neg,
    scalar_dunford_div_sub_eq_zero hγ0 hγθ hθ hζ_notγ hf_diff hf_dec, neg_zero, zero_smul, add_zero]

end IsSectorialOfAngle

end CauchyAndAlgebra

end LinearPMap
