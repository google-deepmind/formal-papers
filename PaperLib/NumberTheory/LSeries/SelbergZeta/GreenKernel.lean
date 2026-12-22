module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.NumberTheory.LSeries.SelbergZeta.OrbitCounting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure

/-!
# The Free Hyperbolic Green's Function on `ℍ`

This module develops the free resolvent kernel (Green's function) $G_s(\rho)$ on the hyperbolic
upper half-plane $\mathbb{H}$ for real spectral parameters $s > 1$, entirely under standard Lean
axioms and without differential operators or elliptic PDE theory.

## Main definitions and results

Inside `namespace PaperLib.NumberTheory.SelbergZeta`:

- `upperHalfPlaneOfProd`, `lintegral_upperHalfPlane`, `integral_upperHalfPlane`: Cartesian
  coordinate integration formulas for the hyperbolic invariant measure `dx dy / y²` on `ℍ`.
- `greenKernel s ρ`: the free hyperbolic Green's function for `s > 1` and `ρ > 0`,
  $$G_s(\rho) = \frac{e^{-s\rho}}{2\pi} \int_0^\infty
    \frac{e^{-st}}{\sqrt{(1 - e^{-t})(1 - e^{-2\rho - t})}}\, dt.$$
- `greenDiff s a ρ`: the regularized difference `G_s(ρ) - G_a(ρ)` extended continuously to `ρ = 0`
  by `(Real.digamma a - Real.digamma s) / (2 * Real.pi)`.
- `greenKernel_eq_cosh_integral`: the equivalent `cosh` representation
  $G_s(\rho) = (2\pi\sqrt{2})^{-1} \int_\rho^\infty
    e^{-(s - 1/2) u} (\cosh u - \cosh \rho)^{-1/2}\, du$.
- `continuousOn_greenDiff`: continuity of `greenDiff s a` on `[0, ∞)` (via
  `Real.digamma_sub_digamma_eq_integral`).
- `integrable_greenKernel_dist`, `integrable_greenKernel_dist_sq`: `L¹(ℍ)` and `L²(ℍ)`
  integrability of `w ↦ greenKernel s (dist z w)` for every `s > 1` and `z : ℍ`.

## References

- D. A. Hejhal, *The Selberg Trace Formula for $\mathrm{PSL}(2, \mathbb{R})$, Vol. 1*,
  Lecture Notes in Mathematics **548**, Springer (1976), Chapter 1, §3–§4.
- H. Iwaniec, *Spectral Methods of Automorphic Forms*, Graduate Studies in Mathematics **53**,
  AMS (2002), Chapters 1 and 10, DOI `10.1090/gsm/053`.
- A. Selberg, *Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces
  with applications to Dirichlet series*, J. Indian Math. Soc. (N.S.) **20** (1956), 47–87.
* Shin-ya Koyama, Nobushige Kurokawa, *Functional equations for Selberg zeta functions with Tate
  motives*, arXiv:2011.08429 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology UpperHalfPlane
open scoped ENNReal MatrixGroups NNReal Real

namespace PaperLib.NumberTheory.SelbergZeta

/-! ### 1. Cartesian Coordinate Integration on `ℍ` -/

/-- Construct a point of `ℍ` from `(x, y) ∈ ℝ × ℝ`, defaulting to `I` when `y ≤ 0`. -/
noncomputable def upperHalfPlaneOfProd (p : ℝ × ℝ) : ℍ :=
  if h : 0 < p.2 then ⟨Complex.mk p.1 p.2, h⟩ else UpperHalfPlane.I

@[simp]
theorem upperHalfPlaneOfProd_re {x y : ℝ} (hy : 0 < y) :
    (upperHalfPlaneOfProd (x, y)).re = x := by
  simp [upperHalfPlaneOfProd, hy]

@[simp]
theorem upperHalfPlaneOfProd_im {x y : ℝ} (hy : 0 < y) :
    (upperHalfPlaneOfProd (x, y)).im = y := by
  simp [upperHalfPlaneOfProd, hy]

@[simp]
theorem upperHalfPlaneOfProd_re_im (z : ℍ) :
    upperHalfPlaneOfProd (z.re, z.im) = z := by
  apply UpperHalfPlane.coe_injective
  simp [upperHalfPlaneOfProd, z.im_pos, Complex.ext_iff]

@[fun_prop]
theorem measurable_upperHalfPlaneOfProd : Measurable upperHalfPlaneOfProd := by
  refine UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.1 ?_
  have hfun : (UpperHalfPlane.coe ∘ upperHalfPlaneOfProd) =
      (univ ×ˢ Ioi (0 : ℝ)).piecewise (fun p ↦ Complex.mk p.1 p.2) (fun _ ↦ Complex.I) := by
    funext p
    by_cases hp : 0 < p.2
    · have hm : p ∈ univ ×ˢ Ioi (0 : ℝ) := ⟨trivial, hp⟩
      simp [Function.comp_apply, upperHalfPlaneOfProd, hp, Set.piecewise, hm]
    · have hm : p ∉ univ ×ˢ Ioi (0 : ℝ) := fun h ↦ hp h.2
      simp [Function.comp_apply, upperHalfPlaneOfProd, hp, Set.piecewise, hm]
  rw [hfun]
  refine Measurable.piecewise (MeasurableSet.univ.prod measurableSet_Ioi) ?_ measurable_const
  exact Complex.measurableEquivRealProd.symm.measurable

private def upperHalfPlaneToProd (z : ℍ) : ℝ × ℝ := (z.re, z.im)

private theorem measurableEmbedding_upperHalfPlaneToProd :
    MeasurableEmbedding upperHalfPlaneToProd := by
  have heq : upperHalfPlaneToProd =
      (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) ∘ UpperHalfPlane.coe := by
    funext z; rfl
  rw [heq]
  exact Complex.measurableEquivRealProd.measurableEmbedding.comp
    UpperHalfPlane.measurableEmbedding_coe

private noncomputable def upperHalfPlaneProdMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (univ ×ˢ Ioi (0 : ℝ))).withDensity fun p ↦ ENNReal.ofReal ((p.2 ^ 2)⁻¹)

private theorem measurePreserving_upperHalfPlaneToProd :
    MeasurePreserving upperHalfPlaneToProd (volume : Measure ℍ) upperHalfPlaneProdMeasure := by
  refine ⟨measurableEmbedding_upperHalfPlaneToProd.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply measurableEmbedding_upperHalfPlaneToProd.measurable hs,
    UpperHalfPlane.volume_eq_lintegral]
  have himg : UpperHalfPlane.coe '' (upperHalfPlaneToProd ⁻¹' s) =
      Complex.measurableEquivRealProd ⁻¹' (s ∩ (univ ×ˢ Ioi (0 : ℝ))) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, trivial, z.im_pos⟩
    · rintro ⟨hw, -, him⟩
      exact ⟨⟨w, him⟩, hw, rfl⟩
  rw [himg]
  have hcomp : ∫⁻ z : ℂ in Complex.measurableEquivRealProd ⁻¹' (s ∩ (univ ×ˢ Ioi (0 : ℝ))),
        (((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) =
      ∫⁻ p : ℝ × ℝ in s ∩ (univ ×ˢ Ioi (0 : ℝ)), (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [Complex.measurableEquivRealProd_apply] using
      Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ ↦ (((1 / ‖p.2‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞)) (s ∩ (univ ×ˢ Ioi (0 : ℝ)))
  rw [hcomp, upperHalfPlaneProdMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]
  refine setLIntegral_congr_fun (hs.inter (MeasurableSet.univ.prod measurableSet_Ioi)) fun p hp ↦ ?_
  have hy : 0 < p.2 := hp.2.2
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rw [Real.norm_eq_abs, abs_of_pos hy, one_div, inv_pow]

/-- Tonelli/Cartesian formula for Lebesgue integrals on `ℍ`. -/
theorem lintegral_upperHalfPlane {f : ℍ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℍ, f z =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        f (upperHalfPlaneOfProd (x, y)) * ENNReal.ofReal ((y ^ 2)⁻¹) := by
  have hcomp : ∀ z : ℍ, f (upperHalfPlaneOfProd (upperHalfPlaneToProd z)) = f z := fun z ↦ by
    simp [upperHalfPlaneToProd]
  calc ∫⁻ z : ℍ, f z
      = ∫⁻ z : ℍ, (f ∘ upperHalfPlaneOfProd) (upperHalfPlaneToProd z) := by
        simp only [Function.comp_apply, hcomp]
    _ = ∫⁻ p : ℝ × ℝ, (f ∘ upperHalfPlaneOfProd) p ∂upperHalfPlaneProdMeasure := by
        exact measurePreserving_upperHalfPlaneToProd.lintegral_comp_emb
          measurableEmbedding_upperHalfPlaneToProd (f ∘ upperHalfPlaneOfProd)
    _ = ∫⁻ p in univ ×ˢ Ioi (0 : ℝ),
          ENNReal.ofReal ((p.2 ^ 2)⁻¹) * f (upperHalfPlaneOfProd p) := by
        rw [upperHalfPlaneProdMeasure,
          lintegral_withDensity_eq_lintegral_mul _
            (by fun_prop) (hf.comp measurable_upperHalfPlaneOfProd)]
        rfl
    _ = ∫⁻ p : ℝ × ℝ, (univ ×ˢ Ioi (0 : ℝ)).indicator
          (fun q : ℝ × ℝ ↦ f (upperHalfPlaneOfProd q) * ENNReal.ofReal ((q.2 ^ 2)⁻¹)) p := by
        rw [lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioi)]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ univ ×ˢ Ioi (0 : ℝ) <;> simp [mul_comm]
    _ = ∫⁻ y : ℝ, ∫⁻ x : ℝ, (univ ×ˢ Ioi (0 : ℝ)).indicator
          (fun q : ℝ × ℝ ↦ f (upperHalfPlaneOfProd q) * ENNReal.ofReal ((q.2 ^ 2)⁻¹)) (x, y) := by
        rw [Measure.volume_eq_prod, lintegral_prod_symm]
        exact (Measurable.indicator ((hf.comp measurable_upperHalfPlaneOfProd).mul (by fun_prop))
          (MeasurableSet.univ.prod measurableSet_Ioi)).aemeasurable
    _ = ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          f (upperHalfPlaneOfProd (x, y)) * ENNReal.ofReal ((y ^ 2)⁻¹) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hy]
          refine lintegral_congr fun x ↦ ?_
          rw [Set.indicator_of_mem (⟨trivial, hy⟩ : (x, y) ∈ univ ×ˢ Ioi (0 : ℝ))]
        · rw [Set.indicator_of_notMem hy]
          have h0 : ∀ x : ℝ, (univ ×ˢ Ioi (0 : ℝ)).indicator
              (fun q : ℝ × ℝ ↦ f (upperHalfPlaneOfProd q) * ENNReal.ofReal ((q.2 ^ 2)⁻¹))
              (x, y) = 0 := fun x ↦
            Set.indicator_of_notMem (fun h : (x, y) ∈ univ ×ˢ Ioi (0 : ℝ) ↦ hy h.2) _
          simp only [h0, lintegral_zero]

/-- Integrability criterion on `ℍ` in Cartesian `(x, y)` coordinates. -/
theorem integrable_upperHalfPlane_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℍ → E} :
    Integrable f (volume : Measure ℍ) ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ • f (upperHalfPlaneOfProd p))
        (univ ×ˢ Ioi (0 : ℝ)) volume := by
  have h1 : Integrable f (volume : Measure ℍ) ↔
      Integrable (f ∘ upperHalfPlaneOfProd) upperHalfPlaneProdMeasure := by
    have heq : (f ∘ upperHalfPlaneOfProd) ∘ upperHalfPlaneToProd = f := by
      funext z; simp [upperHalfPlaneToProd]
    rw [← measurePreserving_upperHalfPlaneToProd.integrable_comp_emb
      measurableEmbedding_upperHalfPlaneToProd, heq]
  rw [h1, upperHalfPlaneProdMeasure,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p _
  simp [Function.comp_apply, ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg p.2))]

/-- Bochner integral on `ℍ` expressed as an iterated integral over `y ∈ (0, ∞)` and `x ∈ ℝ`. -/
theorem integral_upperHalfPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℍ → E} (hf : Integrable f (volume : Measure ℍ)) :
    ∫ z : ℍ, f z =
      ∫ y in Ioi (0 : ℝ), (y ^ 2)⁻¹ • ∫ x : ℝ, f (upperHalfPlaneOfProd (x, y)) := by
  have hf_prod : IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ • f (upperHalfPlaneOfProd p))
      (univ ×ˢ Ioi (0 : ℝ)) volume := integrable_upperHalfPlane_iff.1 hf
  have hcomp : ∫ z : ℍ, f z =
      ∫ p : ℝ × ℝ, (f ∘ upperHalfPlaneOfProd) p ∂upperHalfPlaneProdMeasure := by
    have heq : ∀ z : ℍ, (f ∘ upperHalfPlaneOfProd) (upperHalfPlaneToProd z) = f z := fun z ↦ by
      simp [upperHalfPlaneToProd]
    rw [← measurePreserving_upperHalfPlaneToProd.integral_comp
      measurableEmbedding_upperHalfPlaneToProd (f ∘ upperHalfPlaneOfProd)]
    simp only [heq]
  rw [hcomp, upperHalfPlaneProdMeasure,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : ∫ p in univ ×ˢ Ioi (0 : ℝ),
      (ENNReal.ofReal (p.2 ^ 2)⁻¹).toReal • (f ∘ upperHalfPlaneOfProd) p =
      ∫ p in univ ×ˢ Ioi (0 : ℝ), (p.2 ^ 2)⁻¹ • f (upperHalfPlaneOfProd p) := by
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ioi) fun p _ ↦ ?_
    simp [Function.comp_apply, ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg p.2))]
  rw [hcongr]
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) =
      (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hf_prod' : Integrable (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ • f (upperHalfPlaneOfProd p))
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rwa [← hprod_eq]
  rw [hprod_eq, integral_prod_symm _ hf_prod']
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact integral_smul (y ^ 2)⁻¹ (fun x : ℝ ↦ f (upperHalfPlaneOfProd (x, y)))

/-! ### 2. Elementary Real Integrals and Inequalities -/

private theorem one_sub_exp_neg_ge {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ 1 - Real.exp (-u) := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  have h2 : Real.exp (-u) ≤ (1 + u)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hpos h1
  have h3 : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp
    ring
  linarith

private theorem integrableOn_Ioi_rpow_mul_exp {α s : ℝ} (hα : -1 < α) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * Real.exp (-s * t)) (Ioi (0 : ℝ)) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hpow : IntegrableOn (fun t : ℝ ↦ t ^ α) (Ioc (0 : ℝ) 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' hα
    refine hpow.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-s * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    nlinarith [Real.rpow_nonneg ht.1.le α]
  · have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s / 2) * t)) (Ioi (1 : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (show -(s / 2) < 0 by linarith) 1)
    have hpow_le : ∃ C > 0, ∀ t : ℝ, 1 ≤ t → t ^ α * Real.exp (-s * t) ≤
        C * Real.exp (-(s / 2) * t) := by
      by_cases hα0 : α ≤ 0
      · refine ⟨1, one_pos, fun t ht ↦ ?_⟩
        have h1 : t ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht hα0
        have h2 : Real.exp (-s * t) ≤ Real.exp (-(s / 2) * t) :=
          Real.exp_le_exp.2 (by nlinarith)
        nlinarith [Real.exp_pos (-s * t)]
      · push Not at hα0
        set k : ℕ := Nat.ceil α
        have hk : α ≤ (k : ℝ) := Nat.le_ceil α
        set C : ℝ := (k.factorial : ℝ) / (s / 2) ^ k
        refine ⟨C, by positivity, fun t ht ↦ ?_⟩
        have h1 : t ^ α ≤ t ^ k := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le ht hk
        have h2 : ((s / 2) * t) ^ k / (k.factorial : ℝ) ≤ Real.exp ((s / 2) * t) :=
          Real.pow_div_factorial_le_exp ((s / 2) * t) (by positivity) k
        have h3 : t ^ k ≤ C * Real.exp ((s / 2) * t) := by
          rw [mul_pow, div_le_iff₀ (by positivity)] at h2
          dsimp only [C]
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        have h4 : Real.exp (-s * t) = Real.exp (-(s / 2) * t) * Real.exp (-((s / 2) * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h5 : t ^ k * Real.exp (-((s / 2) * t)) ≤ C := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          exact h3
        calc t ^ α * Real.exp (-s * t)
            ≤ t ^ k * Real.exp (-s * t) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (t ^ k * Real.exp (-((s / 2) * t))) * Real.exp (-(s / 2) * t) := by rw [h4]; ring
          _ ≤ C * Real.exp (-(s / 2) * t) :=
              mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    obtain ⟨C, _, hC⟩ := hpow_le
    refine (hexp.const_mul C).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
      (Real.exp_pos _).le)]
    exact hC t ht.le

/-- Elementary arcsin integral: `∫_{-A}^{A} (A² - x²)^{-1/2} dx = π` for every `A > 0`. -/
theorem integral_Ioo_inv_sqrt_sq_sub_sq {A : ℝ} (hA : 0 < A) :
    ∫ x in Ioo (-A) A, (Real.sqrt (A ^ 2 - x ^ 2))⁻¹ = Real.pi := by
  have h1 : ∫ u in Ioo (-1 : ℝ) 1, (Real.sqrt (1 - u ^ 2))⁻¹ = Real.pi := by
    have hderiv : ∀ u ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt Real.arcsin ((Real.sqrt (1 - u ^ 2))⁻¹) u := fun u hu ↦ by
      simpa [one_div] using Real.hasDerivAt_arcsin hu.1.ne' hu.2.ne
    have hnonneg : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ (Real.sqrt (1 - u ^ 2))⁻¹ := fun _ _ ↦
      inv_nonneg.2 (Real.sqrt_nonneg _)
    have hint_on : IntegrableOn (fun u : ℝ ↦ (Real.sqrt (1 - u ^ 2))⁻¹) (Ioc (-1 : ℝ) 1) volume :=
      intervalIntegral.integrableOn_deriv_of_nonneg Real.continuous_arcsin.continuousOn
        hderiv hnonneg
    have hint_iv : IntervalIntegrable (fun u : ℝ ↦ (Real.sqrt (1 - u ^ 2))⁻¹) volume (-1 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hint_on
    have hlo : Tendsto Real.arcsin (𝓝[>] (-1 : ℝ)) (𝓝 (-(Real.pi / 2))) := by
      have hc := Real.continuous_arcsin.continuousAt (x := -1)
      simpa [Real.arcsin_neg_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hhi : Tendsto Real.arcsin (𝓝[<] (1 : ℝ)) (𝓝 (Real.pi / 2)) := by
      have hc := Real.continuous_arcsin.continuousAt (x := 1)
      simpa [Real.arcsin_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by norm_num : (-1 : ℝ) < 1) hderiv hint_iv hlo hhi
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo] at hval
    linarith
  have hscale : ∫ x in Ioo (-A) A, (Real.sqrt (A ^ 2 - x ^ 2))⁻¹ =
      ∫ u in Ioo (-1 : ℝ) 1, (Real.sqrt (1 - u ^ 2))⁻¹ := by
    have himg : (fun u : ℝ ↦ A * u) '' Ioo (-1 : ℝ) 1 = Ioo (-A) A := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      · intro hx
        refine ⟨x / A, ⟨by rw [lt_div_iff₀ hA]; linarith [hx.1],
          by rw [div_lt_iff₀ hA]; linarith [hx.2]⟩, mul_div_cancel₀ x hA.ne'⟩
    have hd : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ A * t) A (Ioo (-1 : ℝ) 1) u :=
      fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul A).hasDerivWithinAt
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
      (mul_right_injective₀ hA.ne').injOn]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [smul_eq_mul, abs_of_pos hA]
    have hsq : A ^ 2 - (A * u) ^ 2 = A ^ 2 * (1 - u ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le, mul_inv, mul_comm A⁻¹,
      ← mul_assoc, mul_right_comm, mul_inv_cancel₀ hA.ne', one_mul]
  rw [hscale, h1]

/-- Change of variables `y = exp r` for `Ioi 0`: `∫ y in Ioi 0, f y / y = ∫ r : ℝ, f (exp r)`. -/
theorem integral_Ioi_div_eq_integral_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ y in Ioi (0 : ℝ), y⁻¹ • f y = ∫ r : ℝ, f (Real.exp r) := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi (0 : ℝ) := by
    rw [Set.image_univ, Real.range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun r _ ↦ (Real.hasDerivAt_exp r).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos r), smul_smul, mul_inv_cancel₀ (Real.exp_pos r).ne', one_smul]

/-! ### 3. The Free Hyperbolic Green's Function `greenKernel` and `greenDiff` -/

/-- **Free hyperbolic Green's function** on `ℍ` at distance `ρ > 0` for real spectral parameter
`s > 1`:
$$G_s(\rho) = \frac{e^{-s\rho}}{2\pi} \int_0^\infty
  \frac{e^{-st}}{\sqrt{(1 - e^{-t})(1 - e^{-2\rho - t})}}\, dt.$$
By convention, `greenKernel s ρ = 0` for `ρ ≤ 0`. -/
noncomputable def greenKernel (s ρ : ℝ) : ℝ :=
  if 0 < ρ then
    (Real.exp (-s * ρ) / (2 * Real.pi)) *
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))
  else 0

/-- **Regularized Green's function difference**: `G_s(ρ) - G_a(ρ)` for `ρ ≠ 0`, extended
continuously to `ρ = 0` by `(Real.digamma a - Real.digamma s) / (2 * Real.pi)`. -/
noncomputable def greenDiff (s a ρ : ℝ) : ℝ :=
  if ρ = 0 then (Real.digamma a - Real.digamma s) / (2 * Real.pi)
  else greenKernel s ρ - greenKernel a ρ

theorem greenDiff_zero (s a : ℝ) :
    greenDiff s a 0 = (Real.digamma a - Real.digamma s) / (2 * Real.pi) := by
  simp [greenDiff]

theorem greenDiff_of_ne_zero {s a ρ : ℝ} (hρ : ρ ≠ 0) :
    greenDiff s a ρ = greenKernel s ρ - greenKernel a ρ := by
  simp [greenDiff, hρ]

private theorem integrableOn_greenKernel_base {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) / (1 - Real.exp (-t)) ^ (3 / 4 : ℝ))
      (Ioi (0 : ℝ)) volume := by
  have h1 := integrableOn_Ioi_rpow_mul_exp (α := -(3 / 4 : ℝ)) (by norm_num) hs
  have h2 := integrableOn_exp_mul_Ioi (show -s < 0 by linarith) 0
  have hdom : IntegrableOn (fun t : ℝ ↦
      Real.exp (-s * t) + t ^ (-(3 / 4 : ℝ)) * Real.exp (-s * t)) (Ioi (0 : ℝ)) volume :=
    h2.add h1
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hden : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hpos : 0 ≤ Real.exp (-s * t) / (1 - Real.exp (-t)) ^ (3 / 4 : ℝ) :=
    div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hden.le _)
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  have hge := one_sub_exp_neg_ge ht.le
  have hinv : (1 - Real.exp (-t))⁻¹ ≤ 1 + t⁻¹ := by
    have hdiv : (t / (1 + t))⁻¹ = 1 + t⁻¹ := by field_simp; ring
    rw [← hdiv]
    exact inv_anti₀ (by positivity) hge
  have hrpow : ((1 - Real.exp (-t)) ^ (3 / 4 : ℝ))⁻¹ ≤ 1 + t ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.inv_rpow hden.le]
    have hle : (1 - Real.exp (-t))⁻¹ ^ (3 / 4 : ℝ) ≤ (1 + t⁻¹) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (inv_nonneg.2 hden.le) hinv (by norm_num)
    have hsubadd : (1 + t⁻¹) ^ (3 / 4 : ℝ) ≤ 1 + (t⁻¹) ^ (3 / 4 : ℝ) := by
      have hsub := Real.rpow_add_le_add_rpow (a := 1) (b := t⁻¹) zero_le_one (inv_nonneg.2 ht.le)
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      simpa using hsub
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hsubadd
    exact hle.trans hsubadd
  rw [div_eq_mul_inv]
  calc Real.exp (-s * t) * ((1 - Real.exp (-t)) ^ (3 / 4 : ℝ))⁻¹
      ≤ Real.exp (-s * t) * (1 + t ^ (-(3 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
    _ = Real.exp (-s * t) + t ^ (-(3 / 4 : ℝ)) * Real.exp (-s * t) := by ring

private theorem sqrt_mul_ge_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    a ^ (3 / 4 : ℝ) * b ^ (1 / 4 : ℝ) ≤ Real.sqrt (a * b) := by
  rw [Real.sqrt_eq_rpow, Real.mul_rpow ha.le hb.le]
  have h1 : a ^ (3 / 4 : ℝ) = a ^ (1 / 2 : ℝ) * a ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add ha]; norm_num
  have h2 : b ^ (1 / 2 : ℝ) = b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hb]; norm_num
  rw [h1, h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le hab (by norm_num))
      (Real.rpow_nonneg hb.le _))
    (Real.rpow_nonneg ha.le _)

/-- Integrability of the defining integrand of `greenKernel s ρ` on `(0, ∞)`. -/
theorem integrableOn_greenKernel_integrand {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    IntegrableOn
      (fun t : ℝ ↦
        Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))))
      (Ioi (0 : ℝ)) volume := by
  have hρ_den : 0 < 1 - Real.exp (-2 * ρ) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hbase := (integrableOn_greenKernel_base hs).div_const ((1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ))
  refine hbase.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have ht_den : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hrt_den : 0 < 1 - Real.exp (-2 * ρ - t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hle1 : 1 - Real.exp (-t) ≤ 1 - Real.exp (-2 * ρ - t) := by
    linarith [Real.exp_le_exp.2 (show -2 * ρ - t ≤ -t by linarith)]
  have hle2 : 1 - Real.exp (-2 * ρ) ≤ 1 - Real.exp (-2 * ρ - t) := by
    linarith [Real.exp_le_exp.2 (show -2 * ρ - t ≤ -2 * ρ by linarith)]
  have hden_ge : (1 - Real.exp (-t)) ^ (3 / 4 : ℝ) * (1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ) ≤
      Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ_den.le hle2 (by norm_num))
      (Real.rpow_nonneg ht_den.le _)).trans (sqrt_mul_ge_rpow ht_den hrt_den hle1)
  have hnn : 0 ≤ Real.exp (-s * t) /
      Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) :=
    div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_div]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge

/-- Strict positivity of `greenKernel s ρ` for `s > 0` and `ρ > 0`. -/
theorem greenKernel_pos {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) : 0 < greenKernel s ρ := by
  simp only [greenKernel, hρ, ↓reduceIte]
  refine mul_pos (by positivity) ?_
  have hint := integrableOn_greenKernel_integrand hs hρ
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦
        Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))) := by
      intro t (ht : 0 < t)
      have h1 : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have h2 : 0 < 1 - Real.exp (-2 * ρ - t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      exact ne_of_gt (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (mul_pos h1 h2)))
    rw [Set.inter_eq_right.2 hsub]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · exact hint

/-- Nonnegativity of `greenKernel s ρ` for all `s > 0` and `ρ : ℝ`. -/
theorem greenKernel_nonneg {s ρ : ℝ} (hs : 0 < s) : 0 ≤ greenKernel s ρ := by
  by_cases hρ : 0 < ρ
  · exact (greenKernel_pos hs hρ).le
  · simp [greenKernel, hρ]

/-- Uniform upper bound `G_s(ρ) ≤ C_s e^{-sρ} (1 - e^{-2ρ})^{-1/4}` for all `ρ > 0`. -/
theorem exists_greenKernel_le {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ ρ : ℝ, 0 < ρ →
      greenKernel s ρ ≤ C * Real.exp (-s * ρ) / (1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ) := by
  set I0 : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) / (1 - Real.exp (-t)) ^ (3 / 4 : ℝ)
  have hI0_pos : 0 < I0 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support
          (fun t : ℝ ↦ Real.exp (-s * t) / (1 - Real.exp (-t)) ^ (3 / 4 : ℝ)) := by
        intro t (ht : 0 < t)
        have h1 : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
        exact ne_of_gt (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1 _))
      rw [Set.inter_eq_right.2 hsub]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have h1 : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      exact div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1.le _)
    · exact integrableOn_greenKernel_base hs
  refine ⟨I0 / (2 * Real.pi), by positivity, fun ρ hρ ↦ ?_⟩
  simp only [greenKernel, hρ, ↓reduceIte]
  have hρ_den : 0 < 1 - Real.exp (-2 * ρ) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hle_int : (∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))) ≤
      I0 / (1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ) := by
    rw [← integral_div]
    refine setIntegral_mono_on (integrableOn_greenKernel_integrand hs hρ)
      ((integrableOn_greenKernel_base hs).div_const _) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have ht_den : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
    have hrt_den : 0 < 1 - Real.exp (-2 * ρ - t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
    have hle1 : 1 - Real.exp (-t) ≤ 1 - Real.exp (-2 * ρ - t) := by
      linarith [Real.exp_le_exp.2 (show -2 * ρ - t ≤ -t by linarith)]
    have hle2 : 1 - Real.exp (-2 * ρ) ≤ 1 - Real.exp (-2 * ρ - t) := by
      linarith [Real.exp_le_exp.2 (show -2 * ρ - t ≤ -2 * ρ by linarith)]
    have hden_ge : (1 - Real.exp (-t)) ^ (3 / 4 : ℝ) * (1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ) ≤
        Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ_den.le hle2 (by norm_num))
        (Real.rpow_nonneg ht_den.le _)).trans (sqrt_mul_ge_rpow ht_den hrt_den hle1)
    rw [div_div]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge
  calc (Real.exp (-s * ρ) / (2 * Real.pi)) *
          (∫ t in Ioi (0 : ℝ),
            Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))))
      ≤ (Real.exp (-s * ρ) / (2 * Real.pi)) * (I0 / (1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = I0 / (2 * Real.pi) * Real.exp (-s * ρ) / (1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ) := by ring

/-- Exponential decay of `greenKernel s ρ` away from `ρ = 0`. -/
theorem exists_greenKernel_exp_le {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ C > 0, ∀ ρ : ℝ, δ ≤ ρ → greenKernel s ρ ≤ C * Real.exp (-s * ρ) := by
  obtain ⟨C₀, hC₀, hle⟩ := exists_greenKernel_le hs
  have hδ_den : 0 < 1 - Real.exp (-2 * δ) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  refine ⟨C₀ / (1 - Real.exp (-2 * δ)) ^ (1 / 4 : ℝ), by positivity, fun ρ hρ ↦ ?_⟩
  have hρ_pos : 0 < ρ := hδ.trans_le hρ
  have hmono : (1 - Real.exp (-2 * δ)) ^ (1 / 4 : ℝ) ≤ (1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hδ_den.le (by linarith [Real.exp_le_exp.2 (show -2 * ρ ≤ -2 * δ by linarith)])
      (by norm_num)
  calc greenKernel s ρ
      ≤ C₀ * Real.exp (-s * ρ) / (1 - Real.exp (-2 * ρ)) ^ (1 / 4 : ℝ) := hle ρ hρ_pos
    _ ≤ C₀ * Real.exp (-s * ρ) / (1 - Real.exp (-2 * δ)) ^ (1 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hmono
    _ = C₀ / (1 - Real.exp (-2 * δ)) ^ (1 / 4 : ℝ) * Real.exp (-s * ρ) := by ring

/-- Monotonicity shift bound: for `0 < a ≤ s` and `0 < ρ`,
`greenKernel s ρ ≤ exp (-(s - a) * ρ) * greenKernel a ρ`. -/
theorem greenKernel_le_exp_mul_greenKernel {a s ρ : ℝ} (ha : 0 < a) (has : a ≤ s) (hρ : 0 < ρ) :
    greenKernel s ρ ≤ Real.exp (-(s - a) * ρ) * greenKernel a ρ := by
  have hs : 0 < s := ha.trans_le has
  simp only [greenKernel, hρ, ↓reduceIte]
  have hint_le : (∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))) ≤
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-a * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) := by
    refine setIntegral_mono_on (integrableOn_greenKernel_integrand hs hρ)
      (integrableOn_greenKernel_integrand ha hρ) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (Real.sqrt_nonneg _)
  have hexp : Real.exp (-s * ρ) = Real.exp (-(s - a) * ρ) * Real.exp (-a * ρ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, mul_div_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity))
    (Real.exp_pos _).le

/-- Algebraic identity:
`cosh (t + ρ) - cosh ρ = (exp (t + ρ) / 2) (1 - e^{-t})(1 - e^{-2ρ - t})`. -/
theorem cosh_add_sub_cosh (ρ t : ℝ) :
    Real.cosh (t + ρ) - Real.cosh ρ =
      Real.exp (t + ρ) * ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) / 2 := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (t + ρ) * Real.exp (-t) = Real.exp ρ := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (t + ρ) * Real.exp (-2 * ρ - t) = Real.exp (-ρ) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (t + ρ) * (Real.exp (-t) * Real.exp (-2 * ρ - t)) = Real.exp (-(t + ρ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (h1 + h2 - h3) / 2

/-- Alternative `cosh` representation of `greenKernel s ρ` for `ρ > 0`. -/
theorem greenKernel_eq_cosh_integral {s ρ : ℝ} (hρ : 0 < ρ) :
    greenKernel s ρ =
      (1 / (2 * Real.pi * Real.sqrt 2)) *
        ∫ u in Ioi ρ, Real.exp (-(s - 1 / 2) * u) / Real.sqrt (Real.cosh u - Real.cosh ρ) := by
  simp only [greenKernel, hρ, ↓reduceIte]
  let f : ℝ → ℝ := fun u ↦ Real.exp (-(s - 1 / 2) * u) / Real.sqrt (Real.cosh u - Real.cosh ρ)
  have hshift : ∫ u in Ioi ρ, f u = ∫ t in Ioi (0 : ℝ), f (t + ρ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self (fun u ↦ (Ioi ρ).indicator f u) ρ]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    by_cases ht : 0 < t
    · have ht' : t + ρ ∈ Ioi ρ := by change ρ < t + ρ; linarith
      rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]
    · have ht' : t + ρ ∉ Ioi ρ := by change ¬(ρ < t + ρ); linarith
      rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
  rw [hshift]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      f (t + ρ) = Real.sqrt 2 * Real.exp (-s * ρ) *
        (Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))) := by
    intro t (ht : 0 < t)
    dsimp only [f]
    rw [cosh_add_sub_cosh, Real.sqrt_div (by
      have h1 : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have h2 : 0 < 1 - Real.exp (-2 * ρ - t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      positivity), Real.sqrt_mul (Real.exp_pos _).le]
    have hsq_exp : Real.sqrt (Real.exp (t + ρ)) = Real.exp ((t + ρ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hexp_split : Real.exp (-(s - 1 / 2) * (t + ρ)) =
        Real.exp (-s * ρ) * Real.exp (-s * t) * Real.exp ((t + ρ) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hsq_exp, hexp_split]
    have hne : Real.exp ((t + ρ) / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  field_simp

/-- Continuity of `greenKernel s` on `(0, ∞)` for `s > 0`. -/
theorem continuousOn_greenKernel {s : ℝ} (hs : 0 < s) :
    ContinuousOn (greenKernel s) (Ioi (0 : ℝ)) := by
  intro ρ₀ (hρ₀ : 0 < ρ₀)
  set δ : ℝ := ρ₀ / 2
  have hδ : 0 < δ := half_pos hρ₀
  have hδ_lt : δ < ρ₀ := by dsimp only [δ]; linarith
  have hδ_den : 0 < 1 - Real.exp (-2 * δ) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hcont_int : ContinuousAt
      (fun ρ : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))) ρ₀ := by
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun t : ℝ ↦
        Real.exp (-s * t) / (1 - Real.exp (-t)) ^ (3 / 4 : ℝ) /
          (1 - Real.exp (-2 * δ)) ^ (1 / 4 : ℝ))
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ρ ↦ Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [Ioi_mem_nhds hδ_lt] with ρ (hρ : δ < ρ)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have ht_den : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hrt_den : 0 < 1 - Real.exp (-2 * ρ - t) :=
        sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hle1 : 1 - Real.exp (-t) ≤ 1 - Real.exp (-2 * ρ - t) := by
        linarith [Real.exp_le_exp.2 (show -2 * ρ - t ≤ -t by linarith)]
      have hle2 : 1 - Real.exp (-2 * δ) ≤ 1 - Real.exp (-2 * ρ - t) := by
        linarith [Real.exp_le_exp.2 (show -2 * ρ - t ≤ -2 * δ by linarith)]
      have hden_ge : (1 - Real.exp (-t)) ^ (3 / 4 : ℝ) * (1 - Real.exp (-2 * δ)) ^ (1 / 4 : ℝ) ≤
          Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ_den.le hle2 (by norm_num))
          (Real.rpow_nonneg ht_den.le _)).trans (sqrt_mul_ge_rpow ht_den hrt_den hle1)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)),
        div_div]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge
    · exact (integrableOn_greenKernel_base hs).div_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have h1 : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have h2 : 0 < 1 - Real.exp (-2 * ρ₀ - t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hne : Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ₀ - t))) ≠ 0 :=
        (Real.sqrt_pos.2 (mul_pos h1 h2)).ne'
      fun_prop (disch := assumption)
  have hprod : ContinuousAt (fun ρ : ℝ ↦ (Real.exp (-s * ρ) / (2 * Real.pi)) *
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))) ρ₀ :=
    (by fun_prop : ContinuousAt (fun ρ : ℝ ↦ Real.exp (-s * ρ) / (2 * Real.pi)) ρ₀).mul hcont_int
  refine (hprod.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hρ₀] with ρ (hρ : 0 < ρ)
  simp [greenKernel, hρ]

/-- Measurability of `greenKernel s` on `ℝ` for `s > 0`. -/
theorem measurable_greenKernel {s : ℝ} (hs : 0 < s) : Measurable (greenKernel s) := by
  have heq : greenKernel s = (Ioi (0 : ℝ)).piecewise (greenKernel s) 0 := by
    funext ρ
    by_cases hρ : 0 < ρ
    · have hm : ρ ∈ Ioi (0 : ℝ) := hρ
      simp [Set.piecewise, hm]
    · have hm : ρ ∉ Ioi (0 : ℝ) := hρ
      simp [Set.piecewise, hm, greenKernel, hρ]
  rw [heq]
  exact (continuousOn_greenKernel hs).measurable_piecewise continuousOn_const measurableSet_Ioi

/-- Limit of `greenKernel s ρ - greenKernel a ρ` as `ρ → 0⁺` equals `(ψ(a) - ψ(s)) / (2π)`. -/
theorem tendsto_greenKernel_sub_zero {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    Tendsto (fun ρ : ℝ ↦ greenKernel s ρ - greenKernel a ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.digamma a - Real.digamma s) / (2 * Real.pi))) := by
  set m : ℝ := min s a
  have hm : 0 < m := lt_min hs ha
  have hms : m ≤ s := min_le_left s a
  have hma : m ≤ a := min_le_right s a
  -- Dominating function on `(0, ∞)` valid for all `0 < ρ < 1`.
  let bound : ℝ → ℝ := fun t ↦
    4 * |s - a| * (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 2) * Real.exp (-m * t) +
      4 * Real.exp (-m * t)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_Ioi_rpow_mul_exp (α := -(1 / 2 : ℝ)) (by norm_num) hm
    have h2 := integrableOn_exp_mul_Ioi (show -m < 0 by linarith) 0
    have hcomb : IntegrableOn (fun t : ℝ ↦
        (4 * |s - a| * Real.sqrt 2) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-m * t)) +
        (8 * |s - a| + 4) * Real.exp (-m * t)) (Ioi (0 : ℝ)) volume :=
      (h1.const_mul _).add (h2.const_mul _)
    exact hcomb.congr_fun (fun t _ ↦ by dsimp only [bound]; ring) measurableSet_Ioi
  let F : ℝ → ℝ → ℝ := fun ρ t ↦
    (Real.exp (-s * (ρ + t)) - Real.exp (-a * (ρ + t))) /
      Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))
  let F0 : ℝ → ℝ := fun t ↦ (Real.exp (-s * t) - Real.exp (-a * t)) / (1 - Real.exp (-t))
  have hF_lim : Tendsto (fun ρ : ℝ ↦ ∫ t in Ioi (0 : ℝ), F ρ t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioi (0 : ℝ), F0 t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun ρ ↦ Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
      have hρ0 : 0 < ρ := hρ.1
      have hρ1 : ρ < 1 := hρ.2
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have ht_den : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hrt_den : 0 < 1 - Real.exp (-2 * ρ - t) :=
        sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hnum_le : |Real.exp (-s * (ρ + t)) - Real.exp (-a * (ρ + t))| ≤
          |s - a| * (ρ + t) * Real.exp (-m * t) := by
        have h1 : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
            Real.exp (-u) - Real.exp (-v) ≤ (v - u) * Real.exp (-u) := by
          intro u v _ huv
          have hsub : Real.exp (-u) - Real.exp (-v) =
              Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [hsub]
          have hle : 1 - Real.exp (-(v - u)) ≤ v - u := by
            linarith [Real.add_one_le_exp (-(v - u))]
          nlinarith [Real.exp_pos (-u)]
        rcases le_total s a with hsa | has
        · have hm_eq : m = s := min_eq_left hsa
          rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))),
            abs_of_nonpos (sub_nonpos.2 hsa), neg_sub]
          have h := h1 (s * (ρ + t)) (a * (ρ + t)) (by positivity) (by nlinarith)
          have he : Real.exp (-(s * (ρ + t))) ≤ Real.exp (-m * t) := by
            rw [hm_eq]; exact Real.exp_le_exp.2 (by nlinarith)
          have hmul : (a * (ρ + t) - s * (ρ + t)) = (a - s) * (ρ + t) := by ring
          rw [show -s * (ρ + t) = -(s * (ρ + t)) by ring,
            show -a * (ρ + t) = -(a * (ρ + t)) by ring]
          calc Real.exp (-(s * (ρ + t))) - Real.exp (-(a * (ρ + t)))
              ≤ (a - s) * (ρ + t) * Real.exp (-(s * (ρ + t))) := by rwa [hmul] at h
            _ ≤ (a - s) * (ρ + t) * Real.exp (-m * t) :=
                mul_le_mul_of_nonneg_left he (by nlinarith)
        · have hm_eq : m = a := min_eq_right has
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))),
            abs_of_nonneg (sub_nonneg.2 has)]
          have h := h1 (a * (ρ + t)) (s * (ρ + t)) (by positivity) (by nlinarith)
          have he : Real.exp (-(a * (ρ + t))) ≤ Real.exp (-m * t) := by
            rw [hm_eq]; exact Real.exp_le_exp.2 (by nlinarith)
          have hmul : (s * (ρ + t) - a * (ρ + t)) = (s - a) * (ρ + t) := by ring
          rw [show -s * (ρ + t) = -(s * (ρ + t)) by ring,
            show -a * (ρ + t) = -(a * (ρ + t)) by ring]
          calc Real.exp (-(a * (ρ + t))) - Real.exp (-(s * (ρ + t)))
              ≤ (s - a) * (ρ + t) * Real.exp (-(a * (ρ + t))) := by rwa [hmul] at h
            _ ≤ (s - a) * (ρ + t) * Real.exp (-m * t) :=
                mul_le_mul_of_nonneg_left he (by nlinarith)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.2 (mul_pos ht_den hrt_den))]
      by_cases ht1 : t ≤ 1
      · have hden1 : t / 4 ≤ 1 - Real.exp (-t) := by
          have := one_sub_exp_neg_ge ht.le
          have h4 : t / 4 ≤ t / (1 + t) := by
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
          exact h4.trans this
        have hden2 : (2 * ρ + t) / 4 ≤ 1 - Real.exp (-2 * ρ - t) := by
          have h2ρt : 0 ≤ 2 * ρ + t := by linarith
          have := one_sub_exp_neg_ge h2ρt
          rw [show -(2 * ρ + t) = -2 * ρ - t by ring] at this
          have h4 : (2 * ρ + t) / 4 ≤ (2 * ρ + t) / (1 + (2 * ρ + t)) := by
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
          exact h4.trans this
        have hsq_ge : Real.sqrt (t * (2 * ρ + t)) / 4 ≤
            Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) := by
          have hprod : t * (2 * ρ + t) / 16 ≤
              (1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)) := by
            have := mul_le_mul hden1 hden2 (by positivity) ht_den.le
            linarith
          have h16 : Real.sqrt (t * (2 * ρ + t) / 16) = Real.sqrt (t * (2 * ρ + t)) / 4 := by
            rw [Real.sqrt_div (by positivity), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
          rw [← h16]
          exact Real.sqrt_le_sqrt hprod
        have hfrac_le : (ρ + t) / Real.sqrt (t * (2 * ρ + t)) ≤
            Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 2 := by
          by_cases htr : t ≤ ρ
          · have h1 : ρ + t ≤ 2 * ρ := by linarith
            have h2 : Real.sqrt (2 * ρ * t) ≤ Real.sqrt (t * (2 * ρ + t)) :=
              Real.sqrt_le_sqrt (by nlinarith)
            have h3 : (2 * ρ) / Real.sqrt (2 * ρ * t) =
                Real.sqrt (2 * ρ) * t ^ (-(1 / 2 : ℝ)) := by
              rw [Real.sqrt_mul (by positivity), Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
              have hsq : Real.sqrt (2 * ρ) * Real.sqrt (2 * ρ) = 2 * ρ :=
                Real.mul_self_sqrt (by positivity)
              have hne1 : Real.sqrt (2 * ρ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
              have hne2 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
              field_simp
              linarith
            have h4 : Real.sqrt (2 * ρ) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
            calc (ρ + t) / Real.sqrt (t * (2 * ρ + t))
                ≤ (2 * ρ) / Real.sqrt (2 * ρ * t) :=
                  div_le_div₀ (by positivity) h1 (Real.sqrt_pos.2 (by positivity)) h2
              _ = Real.sqrt (2 * ρ) * t ^ (-(1 / 2 : ℝ)) := h3
              _ ≤ Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg ht.le _)
              _ ≤ Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 2 := by linarith
          · push Not at htr
            have h1 : ρ + t ≤ 2 * t := by linarith
            have h2 : t ≤ Real.sqrt (t * (2 * ρ + t)) := by
              calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
                _ ≤ Real.sqrt (t * (2 * ρ + t)) := Real.sqrt_le_sqrt (by nlinarith)
            calc (ρ + t) / Real.sqrt (t * (2 * ρ + t))
                ≤ (2 * t) / t := div_le_div₀ (by positivity) h1 ht h2
              _ = 2 := mul_div_cancel_right₀ 2 ht.ne'
              _ ≤ Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 2 := by
                  linarith [mul_nonneg (Real.sqrt_nonneg 2) (Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)))]
        have hstep : |Real.exp (-s * (ρ + t)) - Real.exp (-a * (ρ + t))| /
            Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) ≤
            4 * |s - a| * ((ρ + t) / Real.sqrt (t * (2 * ρ + t))) * Real.exp (-m * t) := by
          calc |Real.exp (-s * (ρ + t)) - Real.exp (-a * (ρ + t))| /
                  Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))
              ≤ (|s - a| * (ρ + t) * Real.exp (-m * t)) / (Real.sqrt (t * (2 * ρ + t)) / 4) :=
                div_le_div₀ (by positivity) hnum_le (by positivity) hsq_ge
            _ = 4 * |s - a| * ((ρ + t) / Real.sqrt (t * (2 * ρ + t))) * Real.exp (-m * t) := by
                ring
        have hstep2 : 4 * |s - a| * ((ρ + t) / Real.sqrt (t * (2 * ρ + t))) * Real.exp (-m * t) ≤
            4 * |s - a| * (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 2) * Real.exp (-m * t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfrac_le (by positivity)) (Real.exp_pos _).le
        dsimp only [bound]
        linarith [Real.exp_pos (-m * t)]
      · push Not at ht1
        have h1 : 1 / 2 ≤ 1 - Real.exp (-t) := by
          have := one_sub_exp_neg_ge ht.le
          have hle : (1 : ℝ) / 2 ≤ t / (1 + t) := by
            rw [div_le_div_iff₀ two_pos (by linarith)]; linarith
          exact hle.trans this
        have h2 : 1 / 2 ≤ 1 - Real.exp (-2 * ρ - t) :=
          h1.trans (by linarith [Real.exp_le_exp.2 (show -2 * ρ - t ≤ -t by linarith)])
        have hden : 1 / 2 ≤ Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t))) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hnum :
            |Real.exp (-s * (ρ + t)) - Real.exp (-a * (ρ + t))| ≤ 2 * Real.exp (-m * t) := by
          have h1e : Real.exp (-s * (ρ + t)) ≤ Real.exp (-m * t) := Real.exp_le_exp.2 (by nlinarith)
          have h2e : Real.exp (-a * (ρ + t)) ≤ Real.exp (-m * t) := Real.exp_le_exp.2 (by nlinarith)
          rw [abs_le]
          constructor <;> linarith [Real.exp_pos (-s * (ρ + t)), Real.exp_pos (-a * (ρ + t))]
        calc |Real.exp (-s * (ρ + t)) - Real.exp (-a * (ρ + t))| /
                Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))
            ≤ (2 * Real.exp (-m * t)) / (1 / 2) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hden
          _ = 4 * Real.exp (-m * t) := by ring
          _ ≤ bound t := by
              dsimp only [bound]
              have hnn : 0 ≤ 4 * |s - a| * (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 2) *
                  Real.exp (-m * t) := by positivity
              linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hden : 0 < 1 - Real.exp (-t) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hcont : ContinuousAt (fun ρ : ℝ ↦ F ρ t) 0 := by
        dsimp only [F]
        have hne : Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * 0 - t))) ≠ 0 := by
          simp only [mul_zero, zero_sub]
          exact (Real.sqrt_pos.2 (mul_pos hden hden)).ne'
        fun_prop (disch := assumption)
      have hval : F 0 t = F0 t := by
        dsimp only [F, F0]
        simp only [zero_add, mul_zero, zero_sub, Real.sqrt_mul_self hden.le]
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hdig : (∫ t in Ioi (0 : ℝ), F0 t) / (2 * Real.pi) =
      (Real.digamma a - Real.digamma s) / (2 * Real.pi) := by
    rw [Real.digamma_sub_digamma_eq_integral hs ha]
  rw [← hdig]
  have hlim_div := hF_lim.div_const (2 * Real.pi)
  refine hlim_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  simp only [greenKernel, hρ, ↓reduceIte]
  have hs_int := (integrableOn_greenKernel_integrand hs hρ).const_mul (Real.exp (-s * ρ))
  have ha_int := (integrableOn_greenKernel_integrand ha hρ).const_mul (Real.exp (-a * ρ))
  have hsub_int : ∫ t in Ioi (0 : ℝ), F ρ t =
      Real.exp (-s * ρ) * (∫ t in Ioi (0 : ℝ),
        Real.exp (-s * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))) -
      Real.exp (-a * ρ) * (∫ t in Ioi (0 : ℝ),
        Real.exp (-a * t) / Real.sqrt ((1 - Real.exp (-t)) * (1 - Real.exp (-2 * ρ - t)))) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hs_int ha_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [F]
    have h1 : Real.exp (-s * (ρ + t)) = Real.exp (-s * ρ) * Real.exp (-s * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-a * (ρ + t)) = Real.exp (-a * ρ) * Real.exp (-a * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2]
    ring
  rw [hsub_int]
  ring

/-- Continuity of `greenDiff s a` on `[0, ∞)` for `s, a > 0`. -/
theorem continuousOn_greenDiff {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ContinuousOn (greenDiff s a) (Ici (0 : ℝ)) := by
  intro ρ (hρ : 0 ≤ ρ)
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlim := Metric.tendsto_nhdsWithin_nhds.1 (tendsto_greenKernel_sub_zero hs ha) ε hε
    obtain ⟨δ, hδ, hclose⟩ := hlim
    refine ⟨δ, hδ, fun r (hr0 : 0 ≤ r) hrδ ↦ ?_⟩
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simpa [dist_self] using hε
    · simp only [greenDiff, hr_pos.ne', ↓reduceIte]
      exact hclose hr_pos hrδ
  · have hcont : ContinuousAt (fun r : ℝ ↦ greenKernel s r - greenKernel a r) ρ :=
      ((continuousOn_greenKernel hs).continuousAt (Ioi_mem_nhds hρ_pos)).sub
        ((continuousOn_greenKernel ha).continuousAt (Ioi_mem_nhds hρ_pos))
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hρ_pos] with r (hr : 0 < r)
    simp [greenDiff, hr.ne']

/-- Global exponential bound on `|greenDiff s a ρ|` for `ρ ≥ 0` and `s, a > 0`. -/
theorem exists_abs_greenDiff_exp_le {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∃ C > 0, ∀ ρ : ℝ, 0 ≤ ρ → |greenDiff s a ρ| ≤ C * Real.exp (-min s a * ρ) := by
  set m : ℝ := min s a
  have hms : m ≤ s := min_le_left s a
  have hma : m ≤ a := min_le_right s a
  have hbdd : BddAbove ((fun ρ : ℝ ↦ |greenDiff s a ρ|) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image
      (((continuousOn_greenDiff hs ha).mono Icc_subset_Ici_self).abs)
  obtain ⟨M₁, hM₁⟩ := hbdd
  obtain ⟨Cs, hCs, hle_s⟩ := exists_greenKernel_exp_le hs zero_lt_one
  obtain ⟨Ca, hCa, hle_a⟩ := exists_greenKernel_exp_le ha zero_lt_one
  set C : ℝ := max (max M₁ 0 * Real.exp m) (Cs + Ca) + 1
  refine ⟨C, by positivity, fun ρ hρ ↦ ?_⟩
  by_cases hρ1 : ρ ≤ 1
  · have h1 : |greenDiff s a ρ| ≤ M₁ := hM₁ ⟨ρ, ⟨hρ, hρ1⟩, rfl⟩
    have h2 : M₁ ≤ max M₁ 0 := le_max_left _ _
    have h3 : 1 ≤ Real.exp m * Real.exp (-m * ρ) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [lt_min hs ha]
    have h4 : max M₁ 0 * Real.exp m ≤ C := by
      dsimp only [C]
      linarith [le_max_left (max M₁ 0 * Real.exp m) (Cs + Ca)]
    calc |greenDiff s a ρ|
        ≤ max M₁ 0 := h1.trans h2
      _ ≤ max M₁ 0 * (Real.exp m * Real.exp (-m * ρ)) := by
          nlinarith [le_max_right M₁ 0]
      _ = (max M₁ 0 * Real.exp m) * Real.exp (-m * ρ) := by ring
      _ ≤ C * Real.exp (-m * ρ) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  · push Not at hρ1
    simp only [greenDiff, (zero_lt_one.trans hρ1).ne', ↓reduceIte]
    have h1 : |greenKernel s ρ - greenKernel a ρ| ≤ greenKernel s ρ + greenKernel a ρ := by
      have hgs := greenKernel_nonneg (ρ := ρ) hs
      have hga := greenKernel_nonneg (ρ := ρ) ha
      rw [abs_le]
      constructor <;> linarith
    have hs_e : Real.exp (-s * ρ) ≤ Real.exp (-m * ρ) := Real.exp_le_exp.2 (by nlinarith)
    have ha_e : Real.exp (-a * ρ) ≤ Real.exp (-m * ρ) := Real.exp_le_exp.2 (by nlinarith)
    have hC_ge : Cs + Ca ≤ C := by
      dsimp only [C]
      linarith [le_max_right (max M₁ 0 * Real.exp m) (Cs + Ca)]
    calc |greenKernel s ρ - greenKernel a ρ|
        ≤ greenKernel s ρ + greenKernel a ρ := h1
      _ ≤ Cs * Real.exp (-s * ρ) + Ca * Real.exp (-a * ρ) :=
          add_le_add (hle_s ρ hρ1.le) (hle_a ρ hρ1.le)
      _ ≤ Cs * Real.exp (-m * ρ) + Ca * Real.exp (-m * ρ) :=
          add_le_add (mul_le_mul_of_nonneg_left hs_e hCs.le)
            (mul_le_mul_of_nonneg_left ha_e hCa.le)
      _ = (Cs + Ca) * Real.exp (-m * ρ) := by ring
      _ ≤ C * Real.exp (-m * ρ) := mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le

/-! ### 4. `L¹(ℍ)` and `L²(ℍ)` Integrability of `G_s(d(z, ·))` -/

/-- For every `σ > 1` and `z : ℍ`, `w ↦ exp (-σ * dist z w)` is integrable on `ℍ`. -/
theorem integrable_exp_neg_mul_dist {σ : ℝ} (hσ : 1 < σ) (z : ℍ) :
    Integrable (fun w : ℍ ↦ Real.exp (-σ * dist z w)) (volume : Measure ℍ) := by
  refine ⟨(Continuous.aestronglyMeasurable (by fun_prop)), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w ↦ (Real.exp_pos _).le)]
  let A : ℕ → Set ℍ := fun n ↦ {w : ℍ | (n : ℝ) ≤ dist z w ∧ dist z w < (n + 1 : ℝ)}
  have hcover : (univ : Set ℍ) ⊆ ⋃ n : ℕ, A n := by
    intro w _
    refine mem_iUnion.2 ⟨Nat.floor (dist z w), ?_⟩
    exact ⟨Nat.floor_le dist_nonneg, Nat.lt_floor_add_one (dist z w)⟩
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable).inter
      (measurableSet_lt (continuous_const.dist continuous_id).measurable measurable_const)
  have hle : (∫⁻ w : ℍ, ENNReal.ofReal (Real.exp (-σ * dist z w))) ≤
      ∑' n : ℕ, ENNReal.ofReal (6 * Real.exp 1 * Real.exp (1 - σ) ^ n) := by
    calc ∫⁻ w : ℍ, ENNReal.ofReal (Real.exp (-σ * dist z w))
        = ∫⁻ w in (univ : Set ℍ), ENNReal.ofReal (Real.exp (-σ * dist z w)) := by
          rw [Measure.restrict_univ]
      _ ≤ ∫⁻ w in ⋃ n : ℕ, A n, ENNReal.ofReal (Real.exp (-σ * dist z w)) :=
          lintegral_mono_set hcover
      _ ≤ ∑' n : ℕ, ∫⁻ w in A n, ENNReal.ofReal (Real.exp (-σ * dist z w)) :=
          lintegral_iUnion_le A _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (6 * Real.exp 1 * Real.exp (1 - σ) ^ n) := by
          refine tsum_le_tsum fun n ↦ ?_
          have hsub : A n ⊆ Metric.closedBall z (n + 1 : ℝ) := fun w hw ↦ by
            rw [Metric.mem_closedBall, dist_comm]
            exact hw.2.le
          calc ∫⁻ w in A n, ENNReal.ofReal (Real.exp (-σ * dist z w))
              ≤ ∫⁻ _ in A n, ENNReal.ofReal (Real.exp (-σ * (n : ℝ))) := by
                refine setLIntegral_mono' (hA_meas n) fun w hw ↦ ?_
                exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hw.1]))
            _ = ENNReal.ofReal (Real.exp (-σ * (n : ℝ))) * volume (A n) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (Real.exp (-σ * (n : ℝ))) *
                  volume (Metric.closedBall z (n + 1 : ℝ)) := by
                gcongr
            _ ≤ ENNReal.ofReal (Real.exp (-σ * (n : ℝ))) *
                  ENNReal.ofReal (6 * Real.exp (n + 1 : ℝ)) := by
                gcongr
                exact volume_closedBall_le z (by positivity)
            _ = ENNReal.ofReal (6 * Real.exp 1 * Real.exp (1 - σ) ^ n) := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
                congr 1
                rw [← Real.exp_natCast_mul]
                calc Real.exp (-σ * (n : ℝ)) * (6 * Real.exp ((n : ℝ) + 1))
                    = 6 * (Real.exp (-σ * (n : ℝ)) * Real.exp ((n : ℝ) + 1)) := by ring
                  _ = 6 * Real.exp (-σ * (n : ℝ) + ((n : ℝ) + 1)) := by rw [← Real.exp_add]
                  _ = 6 * Real.exp (1 + (n : ℝ) * (1 - σ)) := by congr 2; ring
                  _ = 6 * Real.exp 1 * Real.exp ((n : ℝ) * (1 - σ)) := by rw [Real.exp_add]; ring
  refine hle.trans_lt ?_
  have hr : Real.exp (1 - σ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hsum : Summable fun n : ℕ ↦ 6 * Real.exp 1 * Real.exp (1 - σ) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

/-- Transitivity of `PSL(2, ℝ)` on `ℍ`: every point `z : ℍ` is `g • I` for some upper-triangular
`g : PSL(2, ℝ)`. -/
theorem exists_psl_smul_I_eq (z : ℍ) : ∃ g : PSL(2, ℝ), g • UpperHalfPlane.I = z := by
  refine ⟨Matrix.ProjectiveSpecialLinearGroup.upperRightHom z.re *
    ((Matrix.SpecialLinearGroup.dilation (Real.log z.im) : SL(2, ℝ)) : PSL(2, ℝ)), ?_⟩
  apply UpperHalfPlane.coe_injective
  rw [mul_smul, UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.upperRightHom_smul,
    UpperHalfPlane.coe_vadd, TauCeti.UpperHalfPlane.coe_dilation_smul,
    Real.exp_log z.im_pos, UpperHalfPlane.coe_I]
  apply Complex.ext <;> simp

/-- `L²(ℍ)` integrability of `w ↦ greenKernel s (dist z w)` for every `s > 1` and `z : ℍ`. -/
theorem integrable_greenKernel_dist_sq {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Integrable (fun w : ℍ ↦ greenKernel s (dist z w) ^ 2) (volume : Measure ℍ) := by
  obtain ⟨g, rfl⟩ := exists_psl_smul_I_eq z
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hmeas : Measurable (fun w : ℍ ↦ greenKernel s (dist UpperHalfPlane.I w) ^ 2) :=
    ((measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable).pow_const 2
  suffices hI : Integrable (fun w : ℍ ↦ greenKernel s (dist UpperHalfPlane.I w) ^ 2)
      (volume : Measure ℍ) by
    refine ⟨(((measurable_greenKernel hs0).comp
      (continuous_const.dist continuous_id).measurable).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hmp_inv : MeasurePreserving (fun w : ℍ ↦ g⁻¹ • w) (volume : Measure ℍ) volume :=
      measurePreserving_smul g⁻¹ volume
    have heq : (∫⁻ w : ℍ, ENNReal.ofReal (greenKernel s (dist (g • UpperHalfPlane.I) w) ^ 2)) =
        ∫⁻ w : ℍ, ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I w) ^ 2) := by
      have h1 := hmp_inv.lintegral_comp
        (f := fun w : ℍ ↦ ENNReal.ofReal (greenKernel s (dist UpperHalfPlane.I w) ^ 2))
        (ENNReal.measurable_ofReal.comp hmeas)
      rw [← h1]
      refine lintegral_congr fun w ↦ ?_
      rw [← dist_smul g UpperHalfPlane.I (g⁻¹ • w), smul_inv_smul]
    rw [heq, ← hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact hI.hasFiniteIntegral
  rw [← integrableOn_univ, ← union_compl_self (Metric.closedBall UpperHalfPlane.I 1),
    integrableOn_union]
  constructor
  · -- Near `I`: `w ∈ closedBall I 1` lies in `{e⁻¹ ≤ y ≤ e, |x| ≤ √(2 e²)}` where
    -- `greenKernel s (dist I w) ^ 2 ≤ C * |x| ^ (-1/2)`.
    obtain ⟨C₀, hC₀, hle⟩ := exists_greenKernel_le hs0
    set M : ℝ := Real.sqrt (2 * Real.exp 1 * Real.exp 1)
    have hM_pos : 0 < M := Real.sqrt_pos.2 (by positivity)
    set K : ℝ := C₀ ^ 2 / (2 * Real.exp (-(3 / 2 : ℝ))) ^ (1 / 2 : ℝ)
    -- Bound on `closedBall I 1` via `indicator`.
    rw [← integrable_indicator_iff measurableSet_closedBall, integrable_upperHalfPlane_iff]
    have hbox_int : IntegrableOn
        (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * (K * |p.1| ^ (-(1 / 2 : ℝ))))
        (Icc (-M) M ×ˢ Icc (Real.exp (-1)) (Real.exp 1)) volume := by
      have hx_int : IntegrableOn (fun x : ℝ ↦ K * |x| ^ (-(1 / 2 : ℝ))) (Icc (-M) M) volume := by
        have hpos_on : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ioc 0 M) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hM_pos.le).1
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
        have hpos_abs : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (Icc 0 M) volume := by
          rw [integrableOn_Icc_iff_integrableOn_Ioc]
          exact hpos_on.congr_fun (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
        have hneg_abs : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (Icc (-M) 0) volume := by
          have hmp_neg := Measure.measurePreserving_neg (volume : Measure ℝ)
          have hcomp := hmp_neg.integrableOn_comp_preimage
            (Homeomorph.neg ℝ).measurableEmbedding (s := Icc 0 M)
            (f := fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ)))
          have hpre : (Neg.neg ⁻¹' Icc 0 M : Set ℝ) = Icc (-M) 0 := by
            ext x; simp [and_comm]
          rw [hpre] at hcomp
          refine (hcomp.2 hpos_abs).congr_fun (fun x _ ↦ by simp [Function.comp_apply])
            measurableSet_Icc
        have hunion : Icc (-M) M = Icc (-M) 0 ∪ Icc 0 M :=
          (Icc_union_Icc_eq_Icc (by linarith) hM_pos.le).symm
        rw [hunion]
        exact (hneg_abs.union hpos_abs).const_mul K
      have hy_int : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹)
          (Icc (Real.exp (-1)) (Real.exp 1)) volume := by
        refine ContinuousOn.integrableOn_Icc fun y hy ↦ ?_
        have hy_pos : 0 < y := (Real.exp_pos (-1)).trans_le hy.1
        have hne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy_pos.ne'
        exact (continuousAt_id.pow 2 |>.inv₀ hne).continuousWithinAt
      have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ (K * |p.1| ^ (-(1 / 2 : ℝ))) * (p.2 ^ 2)⁻¹)
          (Icc (-M) M ×ˢ Icc (Real.exp (-1)) (Real.exp 1)) volume := by
        simpa [IntegrableOn, Measure.volume_eq_prod, Measure.prod_restrict] using
          hx_int.mul_prod hy_int
      exact hprod.congr_fun (fun p _ ↦ by ring) (measurableSet_Icc.prod measurableSet_Icc)
    have hbox_sub : Icc (-M) M ×ˢ Icc (Real.exp (-1)) (Real.exp 1) ⊆ univ ×ˢ Ioi (0 : ℝ) := by
      rintro ⟨x, y⟩ ⟨_, hy⟩
      exact ⟨trivial, (Real.exp_pos (-1)).trans_le hy.1⟩
    have hind_box : IntegrableOn
        ((Icc (-M) M ×ˢ Icc (Real.exp (-1)) (Real.exp 1)).indicator
          (fun p : ℝ × ℝ ↦ (p.2 ^ 2)⁻¹ * (K * |p.1| ^ (-(1 / 2 : ℝ)))))
        (univ ×ˢ Ioi (0 : ℝ)) volume := by
      rw [integrableOn_indicator_iff (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
        inter_eq_left.2 hbox_sub]
      exact hbox_int
    refine hind_box.mono' (Measurable.aestronglyMeasurable (by
      exact (Measurable.inv (measurable_snd.pow_const 2)).smul
        ((hmeas.indicator measurableSet_closedBall).comp measurable_upperHalfPlaneOfProd))) ?_
    -- Exclude the null line `x = 0` in `ℝ × ℝ`.
    have hline_null : volume {p : ℝ × ℝ | p.1 = 0} = 0 := by
      have heq : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
        ext ⟨x, y⟩; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hline_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (univ ×ˢ Ioi (0 : ℝ))), p.1 ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simpa using hline_null
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi), hline_ae]
      with p hp hp1
    have hy : 0 < p.2 := hp.2
    set w : ℍ := upperHalfPlaneOfProd p
    have hw_re : w.re = p.1 := upperHalfPlaneOfProd_re hy
    have hw_im : w.im = p.2 := upperHalfPlaneOfProd_im hy
    rw [smul_eq_mul, Real.norm_eq_abs]
    by_cases hw : w ∈ Metric.closedBall UpperHalfPlane.I 1
    · rw [Set.indicator_of_mem hw]
      have hdist_le : dist UpperHalfPlane.I w ≤ 1 := by
        rw [Metric.mem_closedBall, dist_comm] at hw; exact hw
      have hdist_pos : 0 < dist UpperHalfPlane.I w := by
        refine dist_pos.2 fun h ↦ hp1 ?_
        have := congrArg UpperHalfPlane.re h
        simp [hw_re] at this
        exact this.symm
      -- Show `p ∈ Icc (-M) M ×ˢ Icc (e⁻¹) e`.
      have hcosh : Real.cosh (dist UpperHalfPlane.I w) ≤ Real.cosh 1 :=
        Real.cosh_le_cosh.2
          (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg zero_le_one]; exact hdist_le)
      rw [dist_comm, UpperHalfPlane.cosh_dist'] at hcosh
      simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, mul_one, hw_re, hw_im] at hcosh
      have hcosh_le : Real.cosh 1 ≤ Real.exp 1 := by
        rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (show (-1 : ℝ) ≤ 1 by norm_num)]
      have hbound : p.1 ^ 2 + p.2 ^ 2 + 1 ≤ 2 * p.2 * Real.cosh 1 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p.2)] at hcosh; linarith
      have hquad : (p.2 - Real.exp (-1)) * (Real.exp 1 - p.2) ≥ 0 := by
        have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
        have h2 : 2 * Real.cosh 1 = Real.exp 1 + Real.exp (-1) := by rw [Real.cosh_eq]; ring
        nlinarith [sq_nonneg p.1, h1, h2]
      have hy_lo : Real.exp (-1) ≤ p.2 := by
        by_contra hlt; push Not at hlt
        have : p.2 < Real.exp 1 := hlt.trans_le (Real.exp_le_exp.2 (by norm_num))
        nlinarith
      have hy_hi : p.2 ≤ Real.exp 1 := by
        by_contra hgt; push Not at hgt
        have : Real.exp (-1) < p.2 := (Real.exp_le_exp.2 (by norm_num)).trans_lt hgt
        nlinarith
      have hx_le : |p.1| ≤ M := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2, hcosh_le, hy_hi])
      have hp_box : p ∈ Icc (-M) M ×ˢ Icc (Real.exp (-1)) (Real.exp 1) :=
        ⟨abs_le.1 hx_le, ⟨hy_lo, hy_hi⟩⟩
      rw [Set.indicator_of_mem hp_box, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (sq_nonneg p.2))
        (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg p.2))
      -- Lower bound `1 - exp (-2 * d) ≥ 2 * exp (-3/2) * |p.1|`.
      set d : ℝ := dist UpperHalfPlane.I w
      have hden_ge : 2 * Real.exp (-(3 / 2 : ℝ)) * |p.1| ≤ 1 - Real.exp (-2 * d) := by
        have hsinh_eq : 1 - Real.exp (-2 * d) = 2 * Real.exp (-d) * Real.sinh d := by
          rw [Real.sinh_eq]
          have h1 : Real.exp (-d) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
          have h2 : Real.exp (-d) ^ 2 = Real.exp (-2 * d) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          have h3 : 2 * Real.exp (-d) * ((Real.exp d - Real.exp (-d)) / 2) =
              Real.exp (-d) * Real.exp d - Real.exp (-d) ^ 2 := by ring
          linarith
        have hcosh_sub : p.1 ^ 2 / (2 * Real.exp 1) ≤ Real.cosh d - 1 := by
          have hc : Real.cosh d = (p.1 ^ 2 + p.2 ^ 2 + 1) / (2 * p.2) := by
            dsimp only [d]; rw [dist_comm, UpperHalfPlane.cosh_dist']
            simp [hw_re, hw_im]
          have hsub : Real.cosh d - 1 = (p.1 ^ 2 + (p.2 - 1) ^ 2) / (2 * p.2) := by
            rw [hc]; field_simp; ring
          rw [hsub]
          calc p.1 ^ 2 / (2 * Real.exp 1)
              ≤ p.1 ^ 2 / (2 * p.2) :=
                div_le_div_of_nonneg_left (sq_nonneg p.1) (by positivity) (by linarith)
            _ ≤ (p.1 ^ 2 + (p.2 - 1) ^ 2) / (2 * p.2) :=
                div_le_div_of_nonneg_right (by linarith [sq_nonneg (p.2 - 1)]) (by positivity)
        have hsinh_ge : |p.1| / Real.exp (1 / 2 : ℝ) ≤ Real.sinh d := by
          have hsq : (|p.1| / Real.exp (1 / 2 : ℝ)) ^ 2 ≤ Real.sinh d ^ 2 := by
            have h1 : Real.sinh d ^ 2 = (Real.cosh d - 1) * (Real.cosh d + 1) := by
              nlinarith [Real.cosh_sq_sub_sinh_sq d]
            have h2 : 2 ≤ Real.cosh d + 1 := by linarith [Real.one_le_cosh d]
            have h3 : p.1 ^ 2 / Real.exp 1 ≤ Real.sinh d ^ 2 := by
              rw [h1]
              calc p.1 ^ 2 / Real.exp 1
                  = (p.1 ^ 2 / (2 * Real.exp 1)) * 2 := by ring
                _ ≤ (Real.cosh d - 1) * (Real.cosh d + 1) :=
                    mul_le_mul hcosh_sub h2 zero_le_two (sub_nonneg.2 (Real.one_le_cosh d))
            have h4 : (|p.1| / Real.exp (1 / 2 : ℝ)) ^ 2 = p.1 ^ 2 / Real.exp 1 := by
              rw [div_pow, sq_abs, ← Real.exp_natCast_mul]
              congr 2; norm_num
            rwa [h4]
          have hsn : 0 ≤ Real.sinh d := Real.sinh_nonneg_iff.2 hdist_pos.le
          nlinarith [abs_nonneg p.1, Real.exp_pos (1 / 2 : ℝ)]
        have hexp_ge : Real.exp (-1) ≤ Real.exp (-d) := Real.exp_le_exp.2 (by linarith)
        rw [hsinh_eq]
        have hcombine : 2 * Real.exp (-1) * (|p.1| / Real.exp (1 / 2 : ℝ)) =
            2 * Real.exp (-(3 / 2 : ℝ)) * |p.1| := by
          calc 2 * Real.exp (-1) * (|p.1| / Real.exp (1 / 2 : ℝ))
              = 2 * (Real.exp (-1) / Real.exp (1 / 2 : ℝ)) * |p.1| := by ring
            _ = 2 * Real.exp (-1 - 1 / 2) * |p.1| := by rw [← Real.exp_sub]
            _ = 2 * Real.exp (-(3 / 2 : ℝ)) * |p.1| := by norm_num
        rw [← hcombine]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge two_pos.le) hsinh_ge
          (by positivity) (by positivity)
      have hgk := hle d hdist_pos
      have hexp1 : Real.exp (-s * d) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hgk' : greenKernel s d ≤ C₀ / (1 - Real.exp (-2 * d)) ^ (1 / 4 : ℝ) := by
        calc greenKernel s d
            ≤ C₀ * Real.exp (-s * d) / (1 - Real.exp (-2 * d)) ^ (1 / 4 : ℝ) := hgk
          _ ≤ C₀ * 1 / (1 - Real.exp (-2 * d)) ^ (1 / 4 : ℝ) := by
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hC₀.le)
                (Real.rpow_nonneg (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))).le _)
          _ = C₀ / (1 - Real.exp (-2 * d)) ^ (1 / 4 : ℝ) := by rw [mul_one]
      have hden_pos : 0 < 1 - Real.exp (-2 * d) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hp1_pos : 0 < |p.1| := abs_pos.2 hp1
      have hsq_gk : greenKernel s d ^ 2 ≤ C₀ ^ 2 / (1 - Real.exp (-2 * d)) ^ (1 / 2 : ℝ) := by
        calc greenKernel s d ^ 2
            ≤ (C₀ / (1 - Real.exp (-2 * d)) ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (greenKernel_nonneg hs0) hgk' 2
          _ = C₀ ^ 2 / ((1 - Real.exp (-2 * d)) ^ (1 / 4 : ℝ)) ^ 2 := div_pow _ _ _
          _ = C₀ ^ 2 / (1 - Real.exp (-2 * d)) ^ (1 / 2 : ℝ) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul hden_pos.le]
              norm_num
      calc greenKernel s d ^ 2
          ≤ C₀ ^ 2 / (1 - Real.exp (-2 * d)) ^ (1 / 2 : ℝ) := hsq_gk
        _ ≤ C₀ ^ 2 / (2 * Real.exp (-(3 / 2 : ℝ)) * |p.1|) ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg C₀) (by positivity)
              (Real.rpow_le_rpow (by positivity) hden_ge (by norm_num))
        _ = K * |p.1| ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) hp1_pos.le, Real.rpow_neg hp1_pos.le]
            dsimp only [K]
            ring
    · rw [Set.indicator_of_notMem hw, mul_zero, abs_zero]
      exact Set.indicator_nonneg (fun q _ ↦ by positivity) p
  · -- Away from `I`: `1 < dist I w` gives `G_s(d(I, w))² ≤ C² exp (-2s d(I, w))`.
    obtain ⟨C, hC, hle⟩ := exists_greenKernel_exp_le hs0 zero_lt_one
    have hexp_int : IntegrableOn (fun w : ℍ ↦ C ^ 2 * Real.exp (-(2 * s) * dist UpperHalfPlane.I w))
        (Metric.closedBall UpperHalfPlane.I 1)ᶜ volume := by
      have h := (integrable_exp_neg_mul_dist (by linarith : 1 < 2 * s) UpperHalfPlane.I).const_mul
        (C ^ 2)
      exact h.integrableOn
    refine hexp_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hw
    have hd : 1 < dist UpperHalfPlane.I w := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_comm, not_le] at hw; exact hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc greenKernel s (dist UpperHalfPlane.I w) ^ 2
        ≤ (C * Real.exp (-s * dist UpperHalfPlane.I w)) ^ 2 :=
          pow_le_pow_left₀ (greenKernel_nonneg hs0) (hle _ hd.le) 2
      _ = C ^ 2 * Real.exp (-(2 * s) * dist UpperHalfPlane.I w) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring

/-- `L¹(ℍ)` integrability of `w ↦ greenKernel s (dist z w)` for every `s > 1` and `z : ℍ`. -/
theorem integrable_greenKernel_dist {s : ℝ} (hs : 1 < s) (z : ℍ) :
    Integrable (fun w : ℍ ↦ greenKernel s (dist z w)) (volume : Measure ℍ) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hmeas : Measurable (fun w : ℍ ↦ greenKernel s (dist z w)) :=
    (measurable_greenKernel hs0).comp (continuous_const.dist continuous_id).measurable
  rw [← integrableOn_univ, ← union_compl_self (Metric.closedBall z 1), integrableOn_union]
  constructor
  · have h1 : IntegrableOn (fun _ : ℍ ↦ (1 : ℝ)) (Metric.closedBall z 1) volume :=
      integrableOn_const (isCompact_closedBall z 1).measure_lt_top.ne
    have h2 : IntegrableOn (fun w : ℍ ↦ greenKernel s (dist z w) ^ 2)
        (Metric.closedBall z 1) volume :=
      (integrable_greenKernel_dist_sq hs z).integrableOn
    refine (h1.add h2).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (greenKernel_nonneg hs0)]
    change greenKernel s (dist z w) ≤ 1 + greenKernel s (dist z w) ^ 2
    nlinarith [sq_nonneg (greenKernel s (dist z w) - 1)]
  · obtain ⟨C, hC, hle⟩ := exists_greenKernel_exp_le hs0 zero_lt_one
    have hexp := ((integrable_exp_neg_mul_dist hs z).const_mul C).integrableOn
      (s := (Metric.closedBall z 1)ᶜ)
    refine hexp.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hw
    have hd : 1 < dist z w := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_comm, not_le] at hw; exact hw
    rw [Real.norm_eq_abs, abs_of_nonneg (greenKernel_nonneg hs0)]
    exact hle _ hd.le


end PaperLib.NumberTheory.SelbergZeta
