module

public import PaperLib.Analysis.PDE.Green.FluxDivergence
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Pompeiu.Disc.Basic
public import TauCeti.Analysis.Green.Examples.CurveArea.Winding

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Convex.Segment
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Banach-Valued Complex Green–Stokes, Holomorphic Homology, and Cauchy–Pompeiu Formulas

This module develops Banach-valued complex Green–Stokes and Cauchy–Pompeiu theory on `ℂ`:
1. `complexContourFun` (`f dz`) and `conjContourFun` (`f d z̄`) bridged to `vectorCirculationFun`
   and `vectorCurl` via `conjWirtingerDeriv` (`∂̄f`) and `wirtingerDeriv` (`∂f`).
2. Winding-weighted, global, Jordan, finite-sum, and `Contour.Cycle` complex and conjugate
   Green–Stokes theorems in any complex Banach space `F` (`[CompleteSpace F]`).
3. Holomorphic homology vanishing and `∫_a^b γ' conj(γ) = 2i · signedArea γ a b` for all `a, b`.
4. Winding-weighted, Jordan, and `Contour.Cycle` Cauchy–Pompeiu formulas via `ε`-free smooth bump
   partitions, plus a disc separation witness for `f = conj`.

## Main declarations

- `PaperLib.Green.complexContourFun`, `PaperLib.Green.conjContourFun`,
  `PaperLib.Green.vectorCurl_I_smul`, `PaperLib.Green.vectorCurl_neg_I_smul`
- `PaperLib.Green.green_ac_complex_winding`, `PaperLib.Green.green_ac_complex`,
  `PaperLib.Green.green_ac_complex_jordan`, `PaperLib.Green.green_ac_complex_winding_sum`,
  `PaperLib.Contour.Cycle.green_complex_winding`, `PaperLib.Green.green_ac_conj_winding`,
  `PaperLib.Green.green_ac_conj`, `PaperLib.Green.green_ac_conj_jordan`
- `PaperLib.Green.integral_complexContourFun_eq_zero_of_differentiableOn`,
  `PaperLib.Contour.Cycle.integral_eq_zero_of_differentiableOn_nullHomologous`,
  `PaperLib.Green.integral_deriv_mul_conj_eq_signedArea`
- `PaperLib.Green.cauchy_pompeiu_ac_winding`, `PaperLib.Green.cauchy_pompeiu_ac_jordan`,
  `PaperLib.Contour.Cycle.cauchy_pompeiu_winding`,
  `PaperLib.Green.cauchy_integral_ac_winding_of_differentiableOn`,
  `PaperLib.Green.pompeiu_conj_circleMap_separation`

## References

* Gentian Zavalani, *Cubature from rational approximation*, arXiv:2607.17851 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section
open Complex MeasureTheory Set Filter Function Metric TauCeti TauCeti.Green
open scoped Topology

namespace PaperLib

/-! ### Part 1: Complex and conjugate-complex contour integrands -/
section ComplexContour

namespace Green

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
/-- The raw complex contour integrand `deriv γ t • f (γ t)` (`f(z) dz`) along `γ : ℝ → ℂ`. -/
def complexContourFun (f : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) : F := deriv γ t • f (γ t)

/-- Evaluation formula for `complexContourFun`. -/
@[simp, grind =]
theorem complexContourFun_apply (f : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    complexContourFun f γ t = deriv γ t • f (γ t) := by rfl

/-- The complex contour integrand of the zero field vanishes identically. -/
@[simp] theorem complexContourFun_zero (γ : ℝ → ℂ) : complexContourFun (0 : ℂ → F) γ = 0 := by
  ext t; simp

/-- Pointwise additivity of `complexContourFun` in `f`. -/
theorem complexContourFun_add (f₁ f₂ : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    complexContourFun (f₁ + f₂) γ t = complexContourFun f₁ γ t + complexContourFun f₂ γ t := by
  simp only [complexContourFun_apply, Pi.add_apply, smul_add]

/-- Pointwise subtraction of `complexContourFun` in `f`. -/
theorem complexContourFun_sub (f₁ f₂ : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    complexContourFun (f₁ - f₂) γ t = complexContourFun f₁ γ t - complexContourFun f₂ γ t := by
  simp only [complexContourFun_apply, Pi.sub_apply, smul_sub]

/-- Pointwise negation of `complexContourFun` in `f`. -/
theorem complexContourFun_neg (f : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    complexContourFun (-f) γ t = -complexContourFun f γ t := by
  simp only [complexContourFun_apply, Pi.neg_apply, smul_neg]

/-- Complex-scalar homogeneity of `complexContourFun`. -/
theorem complexContourFun_const_smul (c : ℂ) (f : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    complexContourFun (fun z ↦ c • f z) γ t = c • complexContourFun f γ t := by
  rw [complexContourFun_apply, complexContourFun_apply, smul_comm]

/-- Decomposition of `f(z) dz = f(z) dx + (I • f(z)) dy` as `vectorCirculationFun`. -/
theorem complexContourFun_eq_vectorCirculationFun (f : ℂ → F) (γ : ℝ → ℂ) :
    complexContourFun f γ = vectorCirculationFun f (fun z ↦ Complex.I • f z) γ := by
  ext t
  rw [complexContourFun_apply, vectorCirculationFun_apply]
  conv_lhs => rw [(Complex.re_add_im (deriv γ t)).symm]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- At any real-differentiable point `z`, `vectorCurl f (I • f) z = (2 * I) • ∂̄f(z)(1)`. -/
theorem vectorCurl_I_smul {f : ℂ → F} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    vectorCurl f (fun w ↦ Complex.I • f w) z =
      (2 * Complex.I) • TauCeti.conjWirtingerDeriv f z 1 := by
  have hIf : fderiv ℝ (fun w ↦ Complex.I • f w) z = Complex.I • fderiv ℝ f z :=
    (hf.hasFDerivAt.const_smul Complex.I).fderiv
  have hc1 : (2 * Complex.I) * (2 : ℂ)⁻¹ = Complex.I := by ring
  have hc2 : (2 * Complex.I) * ((2 : ℂ)⁻¹ * Complex.I) = -1 := by
    calc (2 * Complex.I) * ((2 : ℂ)⁻¹ * Complex.I) = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  rw [vectorCurl_apply, hIf, TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_apply, smul_eq_mul, mul_one, smul_add, smul_smul, hc1, hc2, neg_one_smul]
  abel

/-- The raw conjugate-complex contour integrand `conj(deriv γ t) • f (γ t)` (`f(z) d z̄`). -/
def conjContourFun (f : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) : F := starRingEnd ℂ (deriv γ t) • f (γ t)

/-- Evaluation formula for `conjContourFun`. -/
@[simp, grind =]
theorem conjContourFun_apply (f : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    conjContourFun f γ t = starRingEnd ℂ (deriv γ t) • f (γ t) := by rfl

/-- The conjugate-complex contour integrand of the zero field vanishes identically. -/
@[simp] theorem conjContourFun_zero (γ : ℝ → ℂ) : conjContourFun (0 : ℂ → F) γ = 0 := by
  ext t; simp

/-- Pointwise additivity of `conjContourFun` in `f`. -/
theorem conjContourFun_add (f₁ f₂ : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    conjContourFun (f₁ + f₂) γ t = conjContourFun f₁ γ t + conjContourFun f₂ γ t := by
  simp only [conjContourFun_apply, Pi.add_apply, smul_add]

/-- Pointwise subtraction of `conjContourFun` in `f`. -/
theorem conjContourFun_sub (f₁ f₂ : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    conjContourFun (f₁ - f₂) γ t = conjContourFun f₁ γ t - conjContourFun f₂ γ t := by
  simp only [conjContourFun_apply, Pi.sub_apply, smul_sub]

/-- Pointwise negation of `conjContourFun` in `f`. -/
theorem conjContourFun_neg (f : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    conjContourFun (-f) γ t = -conjContourFun f γ t := by
  simp only [conjContourFun_apply, Pi.neg_apply, smul_neg]

/-- Complex-scalar homogeneity of `conjContourFun`. -/
theorem conjContourFun_const_smul (c : ℂ) (f : ℂ → F) (γ : ℝ → ℂ) (t : ℝ) :
    conjContourFun (fun z ↦ c • f z) γ t = c • conjContourFun f γ t := by
  rw [conjContourFun_apply, conjContourFun_apply, smul_comm]

/-- Decomposition of `f(z) d z̄ = f(z) dx - (I • f(z)) dy` as `vectorCirculationFun`. -/
theorem conjContourFun_eq_vectorCirculationFun (f : ℂ → F) (γ : ℝ → ℂ) :
    conjContourFun f γ = vectorCirculationFun f (fun z ↦ -(Complex.I • f z)) γ := by
  ext t
  rw [conjContourFun_apply, vectorCirculationFun_apply]
  have hv : starRingEnd ℂ (deriv γ t) = (deriv γ t).re - (deriv γ t).im * Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [sub_eq_add_neg, add_smul, neg_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, smul_neg]

/-- At any real-differentiable point `z`, `vectorCurl f (-(I • f)) z = -(2 * I) • ∂f(z)(1)`. -/
theorem vectorCurl_neg_I_smul {f : ℂ → F} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    vectorCurl f (fun w ↦ -(Complex.I • f w)) z =
      -(2 * Complex.I) • TauCeti.wirtingerDeriv f z 1 := by
  have hIf : fderiv ℝ (fun w ↦ -(Complex.I • f w)) z = -(Complex.I • fderiv ℝ f z) :=
    (hf.hasFDerivAt.const_smul Complex.I).neg.fderiv
  have hc1 : -(2 * Complex.I) * (2 : ℂ)⁻¹ = -Complex.I := by ring
  have hc2 : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [vectorCurl_apply, hIf, TauCeti.wirtingerDeriv_apply]
  simp only [neg_apply, smul_apply, smul_eq_mul, mul_one]
  rw [smul_sub, smul_sub, ← mul_smul, ← mul_smul, hc1, ← mul_smul, hc2, one_smul, neg_smul]

private lemma integrableOn_of_const_smul {c : ℂ} (hc : c ≠ 0) {g : ℂ → F} {s : Set ℂ}
    (hs : MeasurableSet s) (h : IntegrableOn (fun z ↦ c • g z) s) : IntegrableOn g s :=
  IntegrableOn.congr_fun (Integrable.smul c⁻¹ h)
    (fun z _ ↦ by dsimp only [Pi.smul_apply]; rw [← mul_smul, inv_mul_cancel₀ hc, one_smul]) hs

private lemma measurableSet_filledHull_sdiff_image {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    MeasurableSet (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
  (IsClosed.isOpen_filledHull_sdiff
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed).measurableSet

end Green

end ComplexContour
/-! ### Part 2: Banach-valued complex and conjugate-complex Green–Stokes identities -/
section ComplexGreen

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace Green
/-- **Banach-valued complex Green–Stokes theorem for finite `ℤ`-weighted families** of closed
absolutely continuous curves whose total winding number vanishes outside `U`. -/
theorem green_ac_complex_winding_sum {ι : Type*} {s : Finset ι} {γ : ι → ℝ → ℂ} {a b : ι → ℝ}
    {w : ι → ℤ} {U : Set ℂ} {f : ℂ → F} (hab : ∀ i ∈ s, a i < b i)
    (hγ : ∀ i ∈ s, AbsolutelyContinuousOnInterval (γ i) (a i) (b i))
    (hclosed : ∀ i ∈ s, γ i (a i) = γ i (b i)) (hU : IsOpen U)
    (htrace : ∀ i ∈ s, γ i '' uIcc (a i) (b i) ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hindex : ∀ z ∉ U, ∑ i ∈ s, (w i : ℂ) * Contour.windingNumber (γ i) (a i) (b i) z = 0) :
    (∀ i ∈ s, IntervalIntegrable (complexContourFun f (γ i)) volume (a i) (b i)) ∧
      IntegrableOn (fun z ↦
        ((∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z : ℝ) : ℂ) •
          TauCeti.conjWirtingerDeriv f z 1) U ∧
      (∑ i ∈ s, (w i : ℂ) • ∫ t in a i..b i, deriv (γ i) t • f (γ i t)) =
        (2 * Complex.I) • ∫ z in U,
          ((∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z : ℝ) : ℂ) •
            TauCeti.conjWirtingerDeriv f z 1 := by
  have h := green_ac_winding_sum_banach hab hγ hclosed hU htrace hf (hf.const_smul Complex.I) hindex
  simp_rw [← complexContourFun_eq_vectorCirculationFun] at h
  have hcurl : EqOn (fun z ↦ (∑ i ∈ s, (w i : ℝ) * windingWeight (γ i) (a i) (b i) z) •
        vectorCurl f (fun y ↦ Complex.I • f y) z)
      (fun z ↦ (2 * Complex.I) • (((∑ i ∈ s, (w i : ℝ) *
        windingWeight (γ i) (a i) (b i) z : ℝ) : ℂ) • TauCeti.conjWirtingerDeriv f z 1)) U :=
    fun z hz ↦ by
      dsimp only
      rw [vectorCurl_I_smul (((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero),
        ← Complex.coe_smul, smul_comm]
  refine ⟨h.1, integrableOn_of_const_smul (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    hU.measurableSet (h.2.1.congr_fun hcurl hU.measurableSet), ?_⟩
  have hlhs : (∑ i ∈ s, (w i : ℂ) • ∫ t in a i..b i, deriv (γ i) t • f (γ i t)) =
      ∑ i ∈ s, (w i : ℝ) • ∫ t in a i..b i, complexContourFun f (γ i) t :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_intCast, Complex.coe_smul]; rfl
  rw [hlhs, h.2.2, setIntegral_congr_fun hU.measurableSet hcurl, integral_smul]

/-- **Banach-valued complex Green–Stokes theorem** (`∮ f dz = 2i ∬ w_γ ∂̄f`) on `U`. -/
theorem green_ac_complex_winding {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {f : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (complexContourFun f γ) volume a b ∧
      IntegrableOn (fun z ↦ (windingWeight γ a b z : ℂ) • TauCeti.conjWirtingerDeriv f z 1) U ∧
      (∫ t in a..b, deriv γ t • f (γ t)) =
        (2 * Complex.I) • ∫ z in U, (windingWeight γ a b z : ℂ) •
          TauCeti.conjWirtingerDeriv f z 1 := by
  have h := green_ac_complex_winding_sum (s := {()}) (γ := fun _ : Unit ↦ γ)
    (a := fun _ ↦ a) (b := fun _ ↦ b) (w := fun _ ↦ (1 : ℤ))
    (fun _ _ ↦ hab) (fun _ _ ↦ hγ) (fun _ _ ↦ hclosed) hU (fun _ _ ↦ htrace) hf
    (fun z hz ↦ by simpa using hindex z hz)
  simpa only [Finset.sum_singleton, Int.cast_one, one_mul, one_smul, Finset.mem_singleton,
    forall_eq, forall_const, true_implies] using h

/-- **Global Banach-valued complex Green–Stokes theorem** for globally `C¹` fields `f : ℂ → F`. -/
theorem green_ac_complex {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hf : ContDiff ℝ 1 f) :
    IntervalIntegrable (complexContourFun f γ) volume a b ∧
      Integrable (fun z ↦ (windingWeight γ a b z : ℂ) • TauCeti.conjWirtingerDeriv f z 1) ∧
      (∫ t in a..b, deriv γ t • f (γ t)) =
        (2 * Complex.I) • ∫ z : ℂ, (windingWeight γ a b z : ℂ) •
          TauCeti.conjWirtingerDeriv f z 1 := by
  simpa only [IntegrableOn, Measure.restrict_univ, setIntegral_univ] using
    green_ac_complex_winding hab hγ hclosed isOpen_univ (subset_univ _) hf.contDiffOn
      (fun z hz ↦ False.elim (hz (mem_univ z)))

/-- **Banach-valued complex Jordan–Green–Stokes theorem** for a simple closed AC curve. -/
theorem green_ac_complex_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {f : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) :
    IntervalIntegrable (complexContourFun f γ) volume a b ∧
      IntegrableOn (fun z ↦ TauCeti.conjWirtingerDeriv f z 1)
        (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ t in a..b, deriv γ t • f (γ t)) =
        (2 * Complex.I * Contour.jordanSign γ a b) •
          ∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
            TauCeti.conjWirtingerDeriv f z 1 := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have hD := measurableSet_filledHull_sdiff_image hγ
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have h := green_ac_jordan_banach hab hγ hclosed hinj hU hregion hf (hf.const_smul Complex.I)
  rw [← complexContourFun_eq_vectorCirculationFun] at h
  have hcurl : EqOn (vectorCurl f (fun w ↦ Complex.I • f w))
      (fun z ↦ (2 * Complex.I) • TauCeti.conjWirtingerDeriv f z 1) D := fun z hz ↦
    vectorCurl_I_smul
      (((hf z (hDU hz)).contDiffAt (hU.mem_nhds (hDU hz))).differentiableAt one_ne_zero)
  refine ⟨h.1, integrableOn_of_const_smul (mul_ne_zero two_ne_zero Complex.I_ne_zero) hD
    (h.2.1.congr_fun hcurl hD), ?_⟩
  change (∫ t in a..b, complexContourFun f γ t) = _
  rw [h.2.2, setIntegral_congr_fun hD hcurl, integral_smul, ← Complex.coe_smul,
    Complex.ofReal_intCast, ← mul_smul, mul_comm (Contour.jordanSign γ a b : ℂ)]
end Green

/-- **Banach-valued complex Green–Stokes theorem for null-homologous contour cycles** in `U`. -/
theorem Contour.Cycle.green_complex_winding (C : Contour.Cycle) {U : Set ℂ}
    {f : ℂ → F} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U) (hf : ContDiffOn ℝ 1 f U)
    (hindex : Contour.Cycle.IsNullHomologous C U) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (Green.complexContourFun f γ) volume γ.a γ.b) ∧
      IntegrableOn (fun z ↦ (C.windingWeight z : ℂ) • TauCeti.conjWirtingerDeriv f z 1) U ∧
      C.integral f =
        (2 * Complex.I) • ∫ z in U, (C.windingWeight z : ℂ) •
          TauCeti.conjWirtingerDeriv f z 1 := by
  have h := PaperLib.Contour.Cycle.green_winding_banach C hU htrace hf (hf.const_smul Complex.I)
    hindex
  simp_rw [← Green.complexContourFun_eq_vectorCirculationFun] at h
  have hcurl : EqOn
      (fun z ↦ C.windingWeight z • Green.vectorCurl f (fun w ↦ Complex.I • f w) z)
      (fun z ↦ (2 * Complex.I) • ((C.windingWeight z : ℂ) • TauCeti.conjWirtingerDeriv f z 1))
      U := fun z hz ↦ by
    dsimp only
    rw [Green.vectorCurl_I_smul
        (((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero),
      ← Complex.coe_smul, smul_comm]
  refine ⟨h.1, Green.integrableOn_of_const_smul (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    hU.measurableSet (h.2.1.congr_fun hcurl hU.measurableSet), ?_⟩
  rw [Contour.Cycle.integral_eq_sum_support]
  have hlhs : (∑ γ ∈ FreeAddCommGroup.support C,
        FreeAddCommGroup.coeff γ C • ∫ t in γ.a..γ.b, deriv (⇑γ) t • f (γ t)) =
      ∑ γ ∈ FreeAddCommGroup.support C,
        (FreeAddCommGroup.coeff γ C : ℝ) • ∫ t in γ.a..γ.b, Green.complexContourFun f γ t :=
    Finset.sum_congr rfl fun γ _ ↦ by rw [← Int.cast_smul_eq_zsmul ℝ]; rfl
  rw [hlhs, h.2.2, setIntegral_congr_fun hU.measurableSet hcurl, integral_smul]

namespace Green

/-- **Banach-valued conjugate-complex Green–Stokes theorem** (`∮ f d z̄ = -2i ∬ w_γ ∂f`) on `U`. -/
theorem green_ac_conj_winding {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {f : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (conjContourFun f γ) volume a b ∧
      IntegrableOn (fun z ↦ (windingWeight γ a b z : ℂ) • TauCeti.wirtingerDeriv f z 1) U ∧
      (∫ t in a..b, starRingEnd ℂ (deriv γ t) • f (γ t)) =
        -(2 * Complex.I) • ∫ z in U, (windingWeight γ a b z : ℂ) •
          TauCeti.wirtingerDeriv f z 1 := by
  have h := green_ac_winding_banach hab hγ hclosed hU htrace hf
    (hf.const_smul Complex.I).neg hindex
  rw [← conjContourFun_eq_vectorCirculationFun] at h
  have hcurl : EqOn (fun z ↦ windingWeight γ a b z • vectorCurl f (fun w ↦ -(Complex.I • f w)) z)
      (fun z ↦ (-(2 * Complex.I)) • ((windingWeight γ a b z : ℂ) • TauCeti.wirtingerDeriv f z 1))
      U := fun z hz ↦ by
    dsimp only; rw [vectorCurl_neg_I_smul
      (((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero),
      ← Complex.coe_smul, smul_comm]
  have hn2I : -(2 * Complex.I : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  refine ⟨h.1, integrableOn_of_const_smul hn2I hU.measurableSet
    (h.2.1.congr_fun hcurl hU.measurableSet), ?_⟩
  change (∫ t in a..b, conjContourFun f γ t) = _
  rw [h.2.2, setIntegral_congr_fun hU.measurableSet hcurl, integral_smul, neg_smul]

/-- **Global Banach-valued conjugate-complex Green–Stokes theorem** for globally `C¹` fields. -/
theorem green_ac_conj {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hf : ContDiff ℝ 1 f) :
    IntervalIntegrable (conjContourFun f γ) volume a b ∧
      Integrable (fun z ↦ (windingWeight γ a b z : ℂ) • TauCeti.wirtingerDeriv f z 1) ∧
      (∫ t in a..b, starRingEnd ℂ (deriv γ t) • f (γ t)) =
        -(2 * Complex.I) • ∫ z : ℂ, (windingWeight γ a b z : ℂ) •
          TauCeti.wirtingerDeriv f z 1 := by
  simpa only [IntegrableOn, Measure.restrict_univ, setIntegral_univ] using
    green_ac_conj_winding hab hγ hclosed isOpen_univ (subset_univ _) hf.contDiffOn
      (fun z hz ↦ False.elim (hz (mem_univ z)))

/-- **Banach-valued conjugate-complex Jordan–Green–Stokes theorem** for a simple closed AC curve. -/
theorem green_ac_conj_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {f : ℂ → F}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) :
    IntervalIntegrable (conjContourFun f γ) volume a b ∧
      IntegrableOn (fun z ↦ TauCeti.wirtingerDeriv f z 1)
        (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ t in a..b, starRingEnd ℂ (deriv γ t) • f (γ t)) =
        -(2 * Complex.I * Contour.jordanSign γ a b) •
          ∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
            TauCeti.wirtingerDeriv f z 1 := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  have hD := measurableSet_filledHull_sdiff_image hγ
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have h := green_ac_jordan_banach hab hγ hclosed hinj hU hregion hf
    (hf.const_smul Complex.I).neg
  rw [← conjContourFun_eq_vectorCirculationFun] at h
  have hcurl : EqOn (vectorCurl f (fun w ↦ -(Complex.I • f w)))
      (fun z ↦ (-(2 * Complex.I)) • TauCeti.wirtingerDeriv f z 1) D := fun z hz ↦
    vectorCurl_neg_I_smul
      (((hf z (hDU hz)).contDiffAt (hU.mem_nhds (hDU hz))).differentiableAt one_ne_zero)
  have hn2I : -(2 * Complex.I : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  refine ⟨h.1, integrableOn_of_const_smul hn2I hD (h.2.1.congr_fun hcurl hD), ?_⟩
  change (∫ t in a..b, conjContourFun f γ t) = _
  rw [h.2.2, setIntegral_congr_fun hD hcurl, integral_smul, ← Complex.coe_smul,
    Complex.ofReal_intCast, ← mul_smul, mul_neg, mul_comm (Contour.jordanSign γ a b : ℂ), neg_smul]

end Green

end ComplexGreen
/-! ### Part 3: Holomorphic homology vanishing and complex signed-area identity -/
section HolomorphicAndSignedArea

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace Green

/-- **Holomorphic Cauchy vanishing for closed AC curves** via `green_ac_complex_winding`. -/
theorem integral_complexContourFun_eq_zero_of_differentiableOn {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    {f : ℂ → F} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (complexContourFun f γ) volume a b ∧
      (∫ t in a..b, deriv γ t • f (γ t)) = 0 := by
  have h := green_ac_complex_winding hab hγ hclosed hU htrace
    ((hf.contDiffOn (n := 1) hU).restrict_scalars ℝ) hindex
  refine ⟨h.1, h.2.2.trans ?_⟩
  have hzero : EqOn (fun z ↦ (windingWeight γ a b z : ℂ) • TauCeti.conjWirtingerDeriv f z 1) 0 U :=
    fun z hz ↦ by
      dsimp only [Pi.zero_apply]
      rw [(hf.differentiableAt (hU.mem_nhds hz)).conjWirtingerDeriv_eq_zero, zero_apply, smul_zero]
  rw [setIntegral_congr_fun hU.measurableSet hzero]
  simp only [Pi.zero_apply, integral_zero, smul_zero]

end Green

/-- **Holomorphic homology Cauchy vanishing for cycles** via `green_complex_winding`. -/
theorem Contour.Cycle.integral_eq_zero_of_differentiableOn_nullHomologous
    (C : Contour.Cycle) {U : Set ℂ} {f : ℂ → F} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hf : DifferentiableOn ℂ f U) (hindex : Contour.Cycle.IsNullHomologous C U) :
    C.integral f = 0 := by
  have h := (PaperLib.Contour.Cycle.green_complex_winding C hU htrace
    ((hf.contDiffOn (n := 1) hU).restrict_scalars ℝ) hindex).2.2
  have hzero : EqOn (fun z ↦ (C.windingWeight z : ℂ) • TauCeti.conjWirtingerDeriv f z 1) 0 U :=
    fun z hz ↦ by
      dsimp only [Pi.zero_apply]
      rw [(hf.differentiableAt (hU.mem_nhds hz)).conjWirtingerDeriv_eq_zero, zero_apply,
        smul_zero]
  rw [h, setIntegral_congr_fun hU.measurableSet hzero]
  simp only [Pi.zero_apply, integral_zero, smul_zero]

end HolomorphicAndSignedArea
section SignedArea

namespace Green

/-- The conjugate Wirtinger derivative `∂̄(conj)(z)(1)` equals `1` at every `z ∈ ℂ`. -/
theorem conjWirtingerDeriv_conj_apply_one (z : ℂ) :
    TauCeti.conjWirtingerDeriv (starRingEnd ℂ) z 1 = 1 := by
  have h : fderiv ℝ (starRingEnd ℂ) z = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.hasFDerivAt.fderiv
  rw [TauCeti.conjWirtingerDeriv_apply, h]
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, mul_one,
    map_one, Complex.conj_I]
  norm_num [Complex.I_mul_I]

private lemma integral_deriv_mul_conj_eq_signedArea_of_lt {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    (∫ t in a..b, deriv γ t * starRingEnd ℂ (γ t)) =
      (2 * Complex.I) * (TauCeti.signedArea γ a b : ℂ) := by
  have h := (green_ac_complex (f := fun z : ℂ ↦ starRingEnd ℂ z) hab hγ hclosed
    Complex.conjCLE.contDiff).2.2
  simp only [smul_eq_mul, conjWirtingerDeriv_conj_apply_one, mul_one] at h
  rw [h, integral_complex_ofReal, TauCeti.signedArea_eq_integral_windingWeight hγ hclosed]

/-- **Complex contour formula for signed area**: for any closed absolutely continuous curve `γ` on
`uIcc a b` (`a, b : ℝ` arbitrary, allowing `a < b`, `a = b`, and `b < a`),
`∫ t in a..b, deriv γ t * conj (γ t) = 2i · signedArea γ a b`. -/
theorem integral_deriv_mul_conj_eq_signedArea {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b) :
    (∫ t in a..b, deriv γ t * starRingEnd ℂ (γ t)) =
      (2 * Complex.I) * (TauCeti.signedArea γ a b : ℂ) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact integral_deriv_mul_conj_eq_signedArea_of_lt hab hγ hclosed
  · simp
  · rw [intervalIntegral.integral_symm, integral_deriv_mul_conj_eq_signedArea_of_lt hba hγ.symm
      hclosed.symm, TauCeti.signedArea_symm γ b a]; push_cast; ring

end Green

end SignedArea
/-! ### Part 4: Winding-weighted, Jordan, and `Contour.Cycle` Cauchy–Pompeiu formulas -/
section CauchyPompeiu

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace Green

/-- Bump-partition engine for planar Cauchy–Pompeiu formulas against a compactly supported weight
`W : ℂ → ℝ` vanishing off `U` and locally equal to `nw` near `w ∉ T`. -/
private lemma cauchy_pompeiu_of_weight_operator
    {U T : Set ℂ} {W : ℂ → ℝ} {f : ℂ → F} {w nw : ℂ} {B : (ℂ → F) → F}
    (hU : IsOpen U) (hT_cpt : IsCompact T) (hTU : T ⊆ U)
    (hW_cpt : HasCompactSupport W) (hWU : tsupport W ⊆ U) (hW_compl : ∀ z ∉ U, W z = 0)
    (hf : ContDiffOn ℝ 1 f U) (hwU : w ∈ U) (hwT : w ∉ T)
    (hgreen : ∀ H : ℂ → F, ContDiff ℝ 1 H → (∀ᶠ z in 𝓝 w, H z = 0) →
      Integrable (fun z ↦ (W z : ℂ) • TauCeti.conjWirtingerDeriv H z 1) ∧
        B H = (2 * Complex.I) • ∫ z : ℂ, (W z : ℂ) • TauCeti.conjWirtingerDeriv H z 1)
    (hW_ball : ∀ δ > 0, closedBall w δ ⊆ Tᶜ → ∀ z ∈ closedBall w δ, (W z : ℂ) = nw) :
    ∃ H : ℂ → F, ContDiff ℝ 1 H ∧ EqOn H (fun z ↦ (z - w)⁻¹ • f z) T ∧
      IntegrableOn (fun z ↦ (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)) U ∧
      nw • f w = (2 * Real.pi * Complex.I)⁻¹ • B H +
        (Real.pi : ℂ)⁻¹ • ∫ z in U, (W z : ℂ) •
          ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1) := by
  let K : Set ℂ := (T ∪ tsupport W) ∪ {w}
  have hK : IsCompact K := (hT_cpt.union hW_cpt).union isCompact_singleton
  have hKU : K ⊆ U := union_subset (union_subset hTU hWU) (singleton_subset_iff.mpr hwU)
  obtain ⟨g, hg, _, -, -, hgf⟩ := hf.exists_contDiff_eventuallyEq_on_isCompact hK hU hKU
  obtain ⟨ε, hε, hball_tr⟩ := Metric.isOpen_iff.mp hT_cpt.isClosed.isOpen_compl w hwT
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hcball_tr : closedBall w (2 * δ) ⊆ Tᶜ :=
    (closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball_tr
  let ψ : ContDiffBump w := ⟨δ, 2 * δ, hδ, by linarith⟩
  let g₁ : ℂ → F := fun z ↦ ψ z • g z
  let g₂ : ℂ → F := fun z ↦ (1 - ψ z) • g z
  have hg₁ : ContDiff ℝ 1 g₁ := (ψ.contDiff (n := 1)).smul hg
  have hg₂ : ContDiff ℝ 1 g₂ := (contDiff_const.sub (ψ.contDiff (n := 1))).smul hg
  have hg_split : g₁ + g₂ = g := by
    ext z; simp only [Pi.add_apply, g₁, g₂, ← add_smul, add_sub_cancel, one_smul]
  let H : ℂ → F := fun z ↦ (z - w)⁻¹ • g₂ z
  have hg₂_zero (z) (hz : z ∈ ball w δ) : g₂ z = 0 := by
    simp [g₂, ψ.one_of_mem_closedBall (ball_subset_closedBall hz)]
  have hH_ev : ∀ᶠ z in 𝓝 w, H z = 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ))
      fun y hy ↦ by simp [H, hg₂_zero y hy]
  have hH : ContDiff ℝ 1 H := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzw : z = w
    · subst hzw; exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq hH_ev
    · exact ((((contDiffAt_id (𝕜 := ℂ)).sub contDiffAt_const).inv
        (sub_ne_zero.mpr hzw)).restrict_scalars ℝ).smul hg₂.contDiffAt
  have hH_dbar : ∀ z, TauCeti.conjWirtingerDeriv H z 1 =
      (z - w)⁻¹ • TauCeti.conjWirtingerDeriv g₂ z 1 := fun z ↦ by
    by_cases hz : z ∈ ball w δ
    · have hevH : H =ᶠ[𝓝 z] (0 : ℂ → F) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ by simp [H, hg₂_zero y hy]
      have hevg₂ : g₂ =ᶠ[𝓝 z] (0 : ℂ → F) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ hg₂_zero y hy
      rw [hevH.conjWirtingerDeriv_eq, hevg₂.conjWirtingerDeriv_eq]; simp
    · have hzw : z ≠ w := fun h ↦ hz (h ▸ mem_ball_self hδ)
      have hhol : DifferentiableAt ℂ (fun y : ℂ ↦ (y - w)⁻¹) z :=
        (differentiableAt_id.sub (differentiableAt_const w)).inv (sub_ne_zero.mpr hzw)
      rw [TauCeti.conjWirtingerDeriv_smul_apply (hhol.restrictScalars ℝ)
        (hg₂.differentiable one_ne_zero z) 1, hhol.conjWirtingerDeriv_eq_zero,
        zero_apply, zero_smul, add_zero]
  have hgreenH := hgreen H hH hH_ev
  have hgc₁ : HasCompactSupport g₁ := ψ.hasCompactSupport.smul_right
  have hpomp := hgc₁.cauchyTransform_conjWirtingerDeriv hg₁ w
  rw [TauCeti.cauchyTransform_apply] at hpomp
  have hg₁_w : g₁ w = f w := by
    simp [g₁, ψ.one_of_mem_closedBall (mem_closedBall_self (by positivity)),
      (hgf w (Or.inr (mem_singleton w))).eq_of_nhds]
  have hwind_ball : ∀ z ∈ closedBall w (2 * δ), (W z : ℂ) = nw :=
    hW_ball (2 * δ) (by positivity) hcball_tr
  have hg₁_dbar_supp : ∀ z ∉ closedBall w (2 * δ), TauCeti.conjWirtingerDeriv g₁ z 1 = 0 :=
    fun z hz ↦ by
      have hev : g₁ =ᶠ[𝓝 z] (0 : ℂ → F) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
        simp [g₁, ψ.zero_of_le_dist (le_of_not_ge (by simpa [mem_closedBall] using hy))]
      rw [hev.conjWirtingerDeriv_eq]; simp
  have hint_g₁_raw : Integrable (fun z ↦ (w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₁ z 1) := by
    have hcont : Continuous (fun z ↦ TauCeti.conjWirtingerDeriv g₁ z 1) := by
      have hf1 : Continuous (fderiv ℝ g₁) := hg₁.continuous_fderiv one_ne_zero
      simp only [TauCeti.conjWirtingerDeriv_apply]; fun_prop
    exact (Complex.locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport hcont
      (HasCompactSupport.intro (isCompact_closedBall w (2 * δ)) hg₁_dbar_supp)
  have hpt_g₁ (z : ℂ) : (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₁ z 1) =
      nw • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₁ z 1) := by
    by_cases hz : z ∈ closedBall w (2 * δ)
    · rw [hwind_ball z hz]
    · simp [hg₁_dbar_supp z hz]
  have hint_g₁_wind : Integrable (fun z ↦ (W z : ℂ) •
      ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₁ z 1)) :=
    (hint_g₁_raw.smul nw).congr (ae_of_all _ fun z ↦ (hpt_g₁ z).symm)
  have heq_g₁ : (∫ z : ℂ, (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₁ z 1)) =
      nw • ∫ z : ℂ, (w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₁ z 1 := by
    rw [← integral_smul]; exact integral_congr_ae (ae_of_all _ hpt_g₁)
  have hinv_neg (z : ℂ) : (z - w)⁻¹ = -(w - z)⁻¹ := by rw [← inv_neg, neg_sub]
  have hint_g₂_wind : Integrable (fun z ↦ (W z : ℂ) •
      ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₂ z 1)) :=
    hgreenH.1.neg.congr (ae_of_all _ fun z ↦ by
      dsimp only [Pi.neg_apply]; rw [hH_dbar z, hinv_neg z, neg_smul, smul_neg, neg_neg])
  have hdbar_add (z : ℂ) : TauCeti.conjWirtingerDeriv g₁ z 1 +
      TauCeti.conjWirtingerDeriv g₂ z 1 = TauCeti.conjWirtingerDeriv g z 1 := by
    have h := TauCeti.conjWirtingerDeriv_add (hg₁.differentiable one_ne_zero z)
      (hg₂.differentiable one_ne_zero z)
    exact hg_split ▸ (congrArg (fun L ↦ L 1) h).symm
  have hint_g_wind : Integrable (fun z ↦ (W z : ℂ) •
      ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g z 1)) :=
    (hint_g₁_wind.add hint_g₂_wind).congr
      (ae_of_all _ fun z ↦ by simp only [Pi.add_apply, ← smul_add, hdbar_add z])
  have hpoint_gf : ∀ z, (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g z 1) =
      (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1) := fun z ↦ by
    by_cases hW : W z = 0
    · simp [hW]
    · rw [(hgf z (Or.inl (Or.inr (subset_tsupport _ hW)))).conjWirtingerDeriv_eq]
  have hH_T : EqOn H (fun z ↦ (z - w)⁻¹ • f z) T := fun z hz ↦ by
    have hz_ball : z ∉ closedBall w (2 * δ) := fun h ↦ hcball_tr h hz
    have hψ0 : ψ z = 0 :=
      ψ.zero_of_le_dist (le_of_not_ge (by simpa [mem_closedBall] using hz_ball))
    simp [H, g₂, hψ0, (hgf z (Or.inl (Or.inl hz))).eq_of_nhds]
  refine ⟨H, hH, hH_T, hint_g_wind.integrableOn.congr (ae_of_all _ hpoint_gf), ?_⟩
  have harea_H : (∫ z : ℂ, (W z : ℂ) • TauCeti.conjWirtingerDeriv H z 1) =
      -∫ z : ℂ, (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₂ z 1) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [hH_dbar z, hinv_neg z, neg_smul, smul_neg])
  have harea_split : (∫ z : ℂ, (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g z 1)) =
      (∫ z : ℂ, (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₁ z 1)) +
      ∫ z : ℂ, (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g₂ z 1) :=
    (integral_congr_ae (ae_of_all _ fun z ↦ by simp only [← smul_add, hdbar_add z])).trans
      (integral_add hint_g₁_wind hint_g₂_wind)
  have harea_U : (∫ z in U, (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)) =
      ∫ z : ℂ, (W z : ℂ) • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv g z 1) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [hW_compl z hz]]
    exact integral_congr_ae (ae_of_all _ fun z ↦ (hpoint_gf z).symm)
  rw [hgreenH.2, harea_H, harea_U, harea_split, heq_g₁, ← hg₁_w, ← hpomp]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * Complex.I) = (Real.pi : ℂ)⁻¹ := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [Complex.I_ne_zero]
  rw [smul_neg, smul_neg, ← mul_smul (2 * (Real.pi : ℂ) * Complex.I)⁻¹ (2 * Complex.I),
    h2piI, smul_add, smul_comm (Real.pi : ℂ)⁻¹]
  abel

/-- **Banach-valued winding-weighted Cauchy–Pompeiu integral formula** for a closed AC curve `γ`
in an open `C¹` domain `U` with index vanishing outside `U`, at `w ∈ U \ (γ '' uIcc a b)`. -/
theorem cauchy_pompeiu_ac_winding {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {f : ℂ → F} {w : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0)
    (hwU : w ∈ U) (hw_notMem : w ∉ γ '' uIcc a b) :
    IntervalIntegrable (fun t ↦ (γ t - w)⁻¹ • (deriv γ t • f (γ t))) volume a b ∧
      IntegrableOn (fun z ↦ (windingWeight γ a b z : ℂ) •
        ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)) U ∧
      Contour.windingNumber γ a b w • f w =
        (2 * Real.pi * Complex.I)⁻¹ • (∫ t in a..b, (γ t - w)⁻¹ • (deriv γ t • f (γ t))) +
          (Real.pi : ℂ)⁻¹ • ∫ z in U, (windingWeight γ a b z : ℂ) •
            ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1) := by
  obtain ⟨H, hH, hH_T, hint_U, hformula⟩ := cauchy_pompeiu_of_weight_operator
    (nw := Contour.windingNumber γ a b w) (B := fun H ↦ ∫ t in a..b, deriv γ t • H (γ t))
    hU (isCompact_uIcc.image_of_continuousOn hγ.continuousOn) htrace
    (hγ.hasCompactSupport_windingWeight hclosed)
    (hγ.tsupport_windingWeight_subset hclosed htrace hindex)
    (fun z hz ↦ by
      rw [windingWeight_eq_of_notMem (fun h ↦ hz (htrace h)), hindex z hz, Complex.zero_re])
    hf hwU hw_notMem
    (fun H hH _ ↦ ⟨(green_ac_complex hab hγ hclosed hH).2.1,
      (green_ac_complex hab hγ hclosed hH).2.2⟩)
    (fun δ hδ hcball z hz ↦ by
      have hconn : z ∈ connectedComponentIn ((γ '' uIcc a b)ᶜ) w :=
        (convex_closedBall w δ).isPreconnected.subset_connectedComponentIn
          (mem_closedBall_self hδ.le) hcball hz
      obtain ⟨n, hn⟩ := hγ.exists_int_windingNumber hclosed hw_notMem
      rw [windingWeight_eq_of_notMem (hcball hz),
        hγ.windingNumber_eq_of_mem_connectedComponentIn hclosed hconn, hn]
      simp)
  have hbnd_eq : EqOn (complexContourFun H γ)
      (fun t ↦ (γ t - w)⁻¹ • (deriv γ t • f (γ t))) (uIcc a b) := fun t ht ↦ by
    rw [complexContourFun_apply, hH_T ⟨t, ht, rfl⟩, smul_comm]
  refine ⟨(green_ac_complex hab hγ hclosed hH).1.congr (hbnd_eq.mono uIoc_subset_uIcc),
    hint_U, hformula.trans ?_⟩
  congr 2
  exact intervalIntegral.integral_congr hbnd_eq

/-- **Banach-valued Jordan Cauchy–Pompeiu formula** at `w ∈ filledHull (γ '' uIcc a b) \ trace`. -/
theorem cauchy_pompeiu_ac_jordan {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {f : ℂ → F} {w : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hU : IsOpen U) (hregion : filledHull (γ '' uIcc a b) ⊆ U)
    (hf : ContDiffOn ℝ 1 f U)
    (hw : w ∈ filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :
    IntervalIntegrable (fun t ↦ (γ t - w)⁻¹ • (deriv γ t • f (γ t))) volume a b ∧
      IntegrableOn (fun z ↦ (w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)
        (filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (Contour.jordanSign γ a b : ℂ) • f w =
        (2 * Real.pi * Complex.I)⁻¹ • (∫ t in a..b, (γ t - w)⁻¹ • (deriv γ t • f (γ t))) +
          ((Contour.jordanSign γ a b : ℂ) * (Real.pi : ℂ)⁻¹) •
            ∫ z in filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
              (w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1 := by
  let D := filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)
  let σ : ℂ := Contour.jordanSign γ a b
  have hD := measurableSet_filledHull_sdiff_image hγ
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hzero (z) (hz : z ∉ U) : Contour.windingNumber γ a b z = 0 :=
    hγ.windingNumber_eq_zero_of_notMem_filledHull hclosed (mt (hregion ·) hz)
  have h := cauchy_pompeiu_ac_winding hab hγ hclosed hU (subset_filledHull.trans hregion) hf hzero
    (hDU hw) hw.2
  have hw_wind : Contour.windingNumber γ a b w = σ :=
    hγ.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hab hclosed hinj hw
  have hw_weight : (fun z ↦ (windingWeight γ a b z : ℂ) •
      ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)) =
      D.indicator (fun z ↦ σ • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)) := by
    rw [hγ.windingWeight_eq_indicator_jordanSign hab hclosed hinj]
    ext z; by_cases hz : z ∈ D <;> simp [D, σ, hz]
  have hintσ : IntegrableOn (fun z ↦ σ • ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)) D :=
    (h.2.1.mono_set hDU).congr_fun (fun z hz ↦ by rw [hw_weight, indicator_of_mem hz]) hD
  have hσ_ne : σ ≠ 0 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  refine ⟨h.1, integrableOn_of_const_smul hσ_ne hD hintσ, ?_⟩
  rw [hw_wind] at h
  rw [h.2.2, hw_weight, setIntegral_indicator hD, inter_eq_right.mpr hDU, integral_smul,
    ← mul_smul, mul_comm (Real.pi : ℂ)⁻¹ σ]

end Green

/-- **Banach-valued Cauchy–Pompeiu formula for null-homologous cycles** at `w ∈ U \ C.trace`. -/
theorem Contour.Cycle.cauchy_pompeiu_winding (C : Contour.Cycle) {U : Set ℂ}
    {f : ℂ → F} {w : ℂ} (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hf : ContDiffOn ℝ 1 f U) (hindex : Contour.Cycle.IsNullHomologous C U)
    (hwU : w ∈ U) (hw_trace : w ∉ C.trace) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (fun t ↦ deriv γ t • ((γ t - w)⁻¹ • f (γ t))) volume γ.a γ.b) ∧
      IntegrableOn (fun z ↦ (C.windingWeight z : ℂ) •
        ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)) U ∧
      C.windingNumber w • f w =
        (2 * Real.pi * Complex.I)⁻¹ • C.integral (fun z ↦ (z - w)⁻¹ • f z) +
          (Real.pi : ℂ)⁻¹ • ∫ z in U, (C.windingWeight z : ℂ) •
            ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1) := by
  have htsuppU : tsupport C.windingWeight ⊆ U := fun z hz ↦ by
    by_contra hzU
    have hz_tr : z ∉ C.trace := fun h ↦ hzU (Contour.Cycle.isIn_iff.mp htrace h)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp C.isCompact_trace.isClosed.isOpen_compl z hz_tr
    have hev : C.windingWeight =ᶠ[𝓝 z] 0 := by
      filter_upwards [ball_mem_nhds z hr] with y hy
      have hconn : y ∈ connectedComponentIn (C.trace)ᶜ z :=
        (convex_ball z r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) hball hy
      rw [C.windingWeight_eq_of_notMem (hball hy),
        Contour.Cycle.windingNumber_eq_of_mem_connectedComponentIn hconn,
        Contour.Cycle.isNullHomologous_iff.mp hindex z hzU, Complex.zero_re]
      rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
  obtain ⟨H, hH, hH_T, hint_U, hformula⟩ := Green.cauchy_pompeiu_of_weight_operator
    (nw := C.windingNumber w) (B := fun H ↦ C.integral H)
    hU C.isCompact_trace (Contour.Cycle.isIn_iff.mp htrace)
    C.hasCompactSupport_windingWeight htsuppU
    (fun z hz ↦ by rw [← C.indicator_windingWeight_eq_self hindex, indicator_of_notMem hz])
    hf hwU hw_trace
    (fun H hH _ ↦ by
      have hg := PaperLib.Contour.Cycle.green_complex_winding C isOpen_univ
        (Contour.Cycle.isIn_iff.mpr (subset_univ _)) hH.contDiffOn
        (Contour.Cycle.isNullHomologous_univ C)
      exact ⟨by simpa only [IntegrableOn, Measure.restrict_univ] using hg.2.1,
        by simpa only [setIntegral_univ] using hg.2.2⟩)
    (fun δ hδ hcball z hz ↦ by
      have hconn : z ∈ connectedComponentIn (C.trace)ᶜ w :=
        (convex_closedBall w δ).isPreconnected.subset_connectedComponentIn
          (mem_closedBall_self hδ.le) hcball hz
      obtain ⟨n, hn⟩ := C.exists_int_windingNumber_of_not_mem_trace hw_trace
      rw [C.windingWeight_eq_of_notMem (hcball hz),
        Contour.Cycle.windingNumber_eq_of_mem_connectedComponentIn hconn, hn]
      simp)
  have hgH := PaperLib.Contour.Cycle.green_complex_winding C isOpen_univ
    (Contour.Cycle.isIn_iff.mpr (subset_univ _)) hH.contDiffOn
    (Contour.Cycle.isNullHomologous_univ C)
  have hbnd_int : ∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (fun t ↦ deriv γ t • ((γ t - w)⁻¹ • f (γ t))) volume γ.a γ.b :=
    fun γ hγ ↦ (hgH.1 γ hγ).congr fun t ht ↦ by
      simp only [Green.complexContourFun_apply,
        hH_T (Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, t, uIoc_subset_uIcc ht, rfl⟩)]
  refine ⟨hbnd_int, hint_U, hformula.trans ?_⟩
  rw [Contour.Cycle.integral_congr hH_T]

namespace Green

/-- **Holomorphic Cauchy integral formula for closed AC curves** on an open domain `U`. -/
theorem cauchy_integral_ac_winding_of_differentiableOn {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    {f : ℂ → F} {w : ℂ} (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0)
    (hwU : w ∈ U) (hw_notMem : w ∉ γ '' uIcc a b) :
    IntervalIntegrable (fun t ↦ (γ t - w)⁻¹ • (deriv γ t • f (γ t))) volume a b ∧
      Contour.windingNumber γ a b w • f w =
        (2 * Real.pi * Complex.I)⁻¹ • ∫ t in a..b, (γ t - w)⁻¹ • (deriv γ t • f (γ t)) := by
  have h := cauchy_pompeiu_ac_winding hab hγ hclosed hU htrace
    ((hf.contDiffOn (n := 1) hU).restrict_scalars ℝ) hindex hwU hw_notMem
  refine ⟨h.1, h.2.2.trans ?_⟩
  have hzero : EqOn (fun z ↦ (windingWeight γ a b z : ℂ) •
      ((w - z)⁻¹ • TauCeti.conjWirtingerDeriv f z 1)) 0 U := fun z hz ↦ by
    dsimp only [Pi.zero_apply]
    rw [(hf.differentiableAt (hU.mem_nhds hz)).conjWirtingerDeriv_eq_zero, zero_apply,
      smul_zero, smul_zero]
  rw [setIntegral_congr_fun hU.measurableSet hzero]
  simp only [Pi.zero_apply, integral_zero, smul_zero, add_zero]

end Green

end CauchyPompeiu
/-! ### Part 5: Non-holomorphic Cauchy–Pompeiu separation witness on discs -/
section PompeiuWitness

namespace Green

/-- **Non-holomorphic separation witness**: on `circleMap 0 R` (`0 < R`) for `f = conj` and
`w ∈ ball 0 R`, the `∂̄` area integral equals `conj w` while the Cauchy contour integral is `0`. -/
theorem pompeiu_conj_circleMap_separation {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) R) :
    (Real.pi : ℂ)⁻¹ * (∫ z in ball (0 : ℂ) R, (w - z)⁻¹) = starRingEnd ℂ w ∧
      (2 * Real.pi * Complex.I)⁻¹ *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          (circleMap 0 R t - w)⁻¹ *
            (deriv (circleMap 0 R) t * starRingEnd ℂ (circleMap 0 R t))) = 0 := by
  have hw_lt : dist w 0 < R := mem_ball.mp hw
  have h1 : (Real.pi : ℂ)⁻¹ * (∫ z in ball (0 : ℂ) R, (w - z)⁻¹) = starRingEnd ℂ w := by
    rw [TauCeti.pi_inv_mul_integral_sub_inv_ball_zero hR.le w,
      ite_eq_left (mem_ball_zero_iff.mp hw).le]
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 R 0 (2 * Real.pi)
  have hclosed : circleMap 0 R 0 = circleMap 0 R (2 * Real.pi) :=
    by simpa using ((periodic_circleMap 0 R) 0).symm
  have hw_not_tr : w ∉ circleMap 0 R '' uIcc 0 (2 * Real.pi) := by
    rintro ⟨t, -, rfl⟩
    exact hw_lt.ne (by simp [norm_circleMap_zero, abs_of_pos hR])
  have hcp := (cauchy_pompeiu_ac_winding Real.two_pi_pos hac hclosed isOpen_univ (subset_univ _)
    (f := starRingEnd ℂ) (Complex.conjCLE.contDiff (n := 1)).contDiffOn
    (fun z hz ↦ False.elim (hz (mem_univ z))) (mem_univ w) hw_not_tr).2.2
  rw [Contour.windingNumber_circleMap_eq_one_of_dist_lt hw_lt, one_smul] at hcp
  simp only [smul_eq_mul, conjWirtingerDeriv_conj_apply_one, mul_one, setIntegral_univ] at hcp
  have harea_eq : (∫ z : ℂ, (windingWeight (circleMap 0 R) 0 (2 * Real.pi) z : ℂ) * (w - z)⁻¹) =
      ∫ z in ball (0 : ℂ) R, (w - z)⁻¹ := by
    rw [show (fun z : ℂ ↦ (windingWeight (circleMap 0 R) 0 (2 * Real.pi) z : ℂ) * (w - z)⁻¹) =
      (ball (0 : ℂ) R).indicator (fun z ↦ (w - z)⁻¹) from funext fun z ↦ by
        rw [Examples.windingWeight_circleMap hR]; by_cases hz : z ∈ ball (0 : ℂ) R <;> simp [hz],
      integral_indicator measurableSet_ball]
  rw [harea_eq, h1] at hcp
  exact ⟨h1, by linear_combination -hcp⟩

/-- Explicit non-zero evaluation at `w = (R / 2 : ℂ) ∈ ball 0 R` (`0 < R`): the `∂̄` area term
equals `(R / 2 : ℂ) ≠ 0` while the Cauchy contour integral vanishes. -/
theorem pompeiu_conj_circleMap_half_radius_ne_zero {R : ℝ} (hR : 0 < R) :
    (Real.pi : ℂ)⁻¹ * (∫ z in ball (0 : ℂ) R, ((R / 2 : ℂ) - z)⁻¹) = (R / 2 : ℂ) ∧
      ((R / 2 : ℂ) : ℂ) ≠ 0 ∧
      (2 * Real.pi * Complex.I)⁻¹ *
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          (circleMap 0 R t - (R / 2 : ℂ))⁻¹ *
            (deriv (circleMap 0 R) t * starRingEnd ℂ (circleMap 0 R t))) = 0 := by
  have hw : ((R / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hsep := pompeiu_conj_circleMap_separation hR hw
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, map_div₀, Complex.conj_ofReal, map_ofNat]
    at hsep
  exact ⟨hsep.1, div_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') two_ne_zero, hsep.2⟩

end Green

end PompeiuWitness

end PaperLib
