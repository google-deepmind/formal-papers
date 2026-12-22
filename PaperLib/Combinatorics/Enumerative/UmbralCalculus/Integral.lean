module

public import PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Umbral Calculus: Contour and Interval Integral Representations

This module connects the algebraic polynomial antiderivative `PaperLib.Polynomial.antideriv` and
the exponential difference quotient `PaperLib.PowerSeries.expSubOneDivX` from
`PaperLib.Combinatorics.Enumerative.UmbralCalculus.Basic` with analytic Bochner interval integrals
and straight-line contour integrals over complete normed `ℝ`-algebra fields (in particular `ℝ`
and `ℂ`), under standard Lean axioms.

## Main declarations

* `PaperLib.Polynomial.integrableOn_segment`,
  `PaperLib.Polynomial.intervalIntegrable_segment`,
  `PaperLib.Polynomial.intervalIntegral_segment_eq_sub_antideriv`,
  `PaperLib.Polynomial.intervalIntegral_algebraMap_eq_sub_antideriv`,
  `PaperLib.PowerSeries.umbralPair_expSubOneDivX_eq_segmentIntegral`,
  `PaperLib.PowerSeries.umbralAct_expSubOneDivX_eval_eq_segmentIntegral`.
* `PaperLib.Polynomial.intervalIntegral_real_eq_sub_antideriv`,
  `PaperLib.PowerSeries.umbralPair_expSubOneDivX_real_eq_intervalIntegral`,
  `PaperLib.PowerSeries.umbralAct_expSubOneDivX_real_eval_eq_intervalIntegral`.
* `PaperLib.Polynomial.complexContourIntegral_eq_sub_antideriv`,
  `PaperLib.PowerSeries.umbralPair_expSubOneDivX_complex_eq_contourIntegral`,
  `PaperLib.PowerSeries.umbralAct_expSubOneDivX_complex_eval_eq_contourIntegral`,
  `PaperLib.PowerSeries.umbralPair_expSubOneDivX_complex_realEndpoints`,
  `PaperLib.PowerSeries.umbralAct_expSubOneDivX_complex_realEndpoints`.

## References

* S. Roman, *The theory of the umbral calculus. I*, J. Math. Anal. Appl. **87** (1982), 58–115.
  `doi:10.1016/0022-247X(82)90154-8`
* G.-C. Rota and B. D. Taylor, *The Classical Umbral Calculus*, SIAM J. Math. Anal. **25** (1994),
  694–711. `doi:10.1137/S0036141093245616`
* I. M. Gessel, *Applications of the classical umbral calculus*, Algebra Universalis **49** (2003),
  397–434. `doi:10.1007/s00012-003-1813-5`
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2011.
  `doi:10.1017/CBO9781139058520`
* F. A. Costabile, *Modern Umbral Calculus*, De Gruyter, 2019.
  `doi:10.1515/9783110652925`
* Serkan Araci, Xiangxing Kong, Mehmet Acikgoz, Erdoğan Şen, *A New Approach to Multivariate
  q-Euler polynomials by using Umbral calculus*, arXiv:1211.4062 (2012) (source licensed under
  CC BY 3.0).
-/

public section

noncomputable section

open scoped Polynomial

section SegmentIntegrability

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

namespace PaperLib.Polynomial

private lemma continuous_segment (p : 𝕜[X]) (a b : 𝕜) :
    Continuous (fun s : ℝ ↦ (b - a) * p.eval (a + s • (b - a))) :=
  continuous_const.mul (p.differentiable.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const)))

/-- Along any affine segment `[a, b]` in a normed `ℝ`-algebra field `𝕜`, the map
`s ↦ (b - a) * p.eval (a + s • (b - a))` is Bochner-integrable on `Set.Icc (0 : ℝ) 1`. -/
theorem integrableOn_segment (p : 𝕜[X]) (a b : 𝕜) :
    MeasureTheory.IntegrableOn (fun s : ℝ ↦ (b - a) * p.eval (a + s • (b - a)))
      (Set.Icc (0 : ℝ) 1) :=
  (continuous_segment p a b).integrableOn_Icc

/-- Along any affine segment `[a, b]` in a normed `ℝ`-algebra field `𝕜`, the map
`s ↦ (b - a) * p.eval (a + s • (b - a))` is interval-integrable on `(0 : ℝ)..1`. -/
theorem intervalIntegrable_segment (p : 𝕜[X]) (a b : 𝕜) :
    IntervalIntegrable (fun s : ℝ ↦ (b - a) * p.eval (a + s • (b - a)))
      MeasureTheory.volume 0 1 :=
  (continuous_segment p a b).intervalIntegrable 0 1

end PaperLib.Polynomial

end SegmentIntegrability

section NormedAlgebraBridge

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
  [Algebra ℚ 𝕜]

namespace PaperLib.Polynomial

/-- Straight-line Bochner contour integral of a polynomial `p ∈ 𝕜[X]` along the segment `[a, b]`
in a complete normed `ℝ`-algebra field `𝕜` with an `Algebra ℚ 𝕜` structure equals
`(antideriv p).eval b - (antideriv p).eval a`. -/
theorem intervalIntegral_segment_eq_sub_antideriv (p : 𝕜[X]) (a b : 𝕜) :
    ∫ s in (0 : ℝ)..1, (b - a) * p.eval (a + s • (b - a)) =
      (antideriv p).eval b - (antideriv p).eval a := by
  let γ : ℝ → 𝕜 := fun s ↦ a + s • (b - a)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (antideriv p).eval (γ t)) ((b - a) * p.eval (γ s)) s := by
    intro s _
    have hγ : HasDerivAt γ (b - a) s := by
      simp [γ, hasDerivAt_iff_isLittleO, sub_smul]
    simpa [Function.comp_def, smul_eq_mul, derivative_antideriv] using
      ((antideriv p).hasDerivAt (γ s)).scomp s hγ
  simpa [γ] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_segment p a b)

/-- Bochner interval integral of a polynomial `p ∈ 𝕜[X]` along the real line `algebraMap ℝ 𝕜`
from `a` to `b` in a complete normed `ℝ`-algebra field `𝕜` with an `Algebra ℚ 𝕜` structure
equals `(antideriv p).eval (algebraMap ℝ 𝕜 b) - (antideriv p).eval (algebraMap ℝ 𝕜 a)`. -/
theorem intervalIntegral_algebraMap_eq_sub_antideriv (p : 𝕜[X]) (a b : ℝ) :
    ∫ u in a..b, p.eval (algebraMap ℝ 𝕜 u) =
      (antideriv p).eval (algebraMap ℝ 𝕜 b) - (antideriv p).eval (algebraMap ℝ 𝕜 a) := by
  have hl : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ algebraMap ℝ 𝕜 t) (1 : 𝕜) u := fun u ↦ by
    simp [hasDerivAt_iff_isLittleO, Algebra.algebraMap_eq_smul_one, sub_smul]
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (antideriv p).eval (algebraMap ℝ 𝕜 t))
        (p.eval (algebraMap ℝ 𝕜 u)) u := by
    intro u _
    simpa [Function.comp_def, one_smul, derivative_antideriv] using
      ((antideriv p).hasDerivAt (algebraMap ℝ 𝕜 u)).scomp u (hl u)
  have hint : IntervalIntegrable (fun u : ℝ ↦ p.eval (algebraMap ℝ 𝕜 u))
      MeasureTheory.volume a b := by
    have hcont : Continuous (fun u : ℝ ↦ p.eval (algebraMap ℝ 𝕜 u)) := by
      simp_rw [Algebra.algebraMap_eq_smul_one]
      exact p.differentiable.continuous.comp (continuous_id.smul continuous_const)
    exact hcont.intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

end PaperLib.Polynomial

namespace PaperLib.PowerSeries

/-- Umbral pairing with `(e^{yX} - 1) / X` equals the straight-line Bochner contour integral
`∫ s in (0 : ℝ)..1, y * p.eval (s • y)` over any complete normed `ℝ`-algebra field `𝕜` with an
`Algebra ℚ 𝕜` structure. -/
theorem umbralPair_expSubOneDivX_eq_segmentIntegral (y : 𝕜) (p : 𝕜[X]) :
    umbralPair (expSubOneDivX y) p = ∫ s in (0 : ℝ)..1, y * p.eval (s • y) := by
  have hseg := PaperLib.Polynomial.intervalIntegral_segment_eq_sub_antideriv p 0 y
  simp only [sub_zero, zero_add, PaperLib.Polynomial.eval_zero_antideriv] at hseg
  rw [umbralPair_expSubOneDivX, hseg]

/-- Evaluating the umbral action of `(e^{yX} - 1) / X` on `p` at `x` equals the straight-line
Bochner contour integral `∫ s in (0 : ℝ)..1, y * p.eval (x + s • y)` over any complete normed
`ℝ`-algebra field `𝕜` with an `Algebra ℚ 𝕜` structure. -/
theorem umbralAct_expSubOneDivX_eval_eq_segmentIntegral (x y : 𝕜) (p : 𝕜[X]) :
    (umbralAct (expSubOneDivX y) p).eval x = ∫ s in (0 : ℝ)..1, y * p.eval (x + s • y) := by
  have hseg := PaperLib.Polynomial.intervalIntegral_segment_eq_sub_antideriv p x (x + y)
  simp only [add_sub_cancel_left] at hseg
  rw [umbralAct_expSubOneDivX, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_comp,
    _root_.Polynomial.eval_add, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C, hseg]

end PaperLib.PowerSeries

end NormedAlgebraBridge

section RealSpecializations

namespace PaperLib.Polynomial

/-- Real interval integral of `p ∈ ℝ[X]` from `a` to `b` equals
`(antideriv p).eval b - (antideriv p).eval a`. -/
theorem intervalIntegral_real_eq_sub_antideriv (p : ℝ[X]) (a b : ℝ) :
    ∫ u in a..b, p.eval u = (antideriv p).eval b - (antideriv p).eval a := by
  simpa using intervalIntegral_algebraMap_eq_sub_antideriv p a b

end PaperLib.Polynomial

namespace PaperLib.PowerSeries

/-- Over `ℝ`, the umbral pairing `umbralPair (expSubOneDivX y) p` equals the interval integral
`∫ u in (0 : ℝ)..y, p.eval u`. -/
theorem umbralPair_expSubOneDivX_real_eq_intervalIntegral (y : ℝ) (p : ℝ[X]) :
    umbralPair (expSubOneDivX y) p = ∫ u in (0 : ℝ)..y, p.eval u := by
  have h := PaperLib.Polynomial.intervalIntegral_real_eq_sub_antideriv p 0 y
  rw [PaperLib.Polynomial.eval_zero_antideriv, sub_zero] at h
  rw [umbralPair_expSubOneDivX, h]

/-- Over `ℝ`, `(umbralAct (expSubOneDivX y) p).eval x` equals the interval integral
`∫ u in x..(x + y), p.eval u`. -/
theorem umbralAct_expSubOneDivX_real_eval_eq_intervalIntegral (x y : ℝ) (p : ℝ[X]) :
    (umbralAct (expSubOneDivX y) p).eval x = ∫ u in x..(x + y), p.eval u := by
  have h := PaperLib.Polynomial.intervalIntegral_real_eq_sub_antideriv p x (x + y)
  rw [umbralAct_expSubOneDivX, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_comp,
    _root_.Polynomial.eval_add, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C, h]

end PaperLib.PowerSeries

end RealSpecializations

section ComplexSpecializations

namespace PaperLib.Polynomial

/-- Straight-line complex contour integral of `p ∈ ℂ[X]` from `a` to `b` equals
`(antideriv p).eval b - (antideriv p).eval a`. -/
theorem complexContourIntegral_eq_sub_antideriv (p : ℂ[X]) (a b : ℂ) :
    ∫ s in (0 : ℝ)..1, (b - a) * p.eval (a + (s : ℂ) * (b - a)) =
      (antideriv p).eval b - (antideriv p).eval a := by
  simpa [Complex.real_smul] using intervalIntegral_segment_eq_sub_antideriv p a b

end PaperLib.Polynomial

namespace PaperLib.PowerSeries

/-- Over `ℂ`, the umbral pairing `umbralPair (expSubOneDivX y) p` equals the straight-line
complex contour integral `∫ s in (0 : ℝ)..1, y * p.eval ((s : ℂ) * y)`. -/
theorem umbralPair_expSubOneDivX_complex_eq_contourIntegral (y : ℂ) (p : ℂ[X]) :
    umbralPair (expSubOneDivX y) p = ∫ s in (0 : ℝ)..1, y * p.eval ((s : ℂ) * y) := by
  simpa [Complex.real_smul] using umbralPair_expSubOneDivX_eq_segmentIntegral y p

/-- Over `ℂ`, `(umbralAct (expSubOneDivX y) p).eval x` equals the straight-line complex contour
integral `∫ s in (0 : ℝ)..1, y * p.eval (x + (s : ℂ) * y)`. -/
theorem umbralAct_expSubOneDivX_complex_eval_eq_contourIntegral (x y : ℂ) (p : ℂ[X]) :
    (umbralAct (expSubOneDivX y) p).eval x = ∫ s in (0 : ℝ)..1, y * p.eval (x + (s : ℂ) * y) := by
  simpa [Complex.real_smul] using umbralAct_expSubOneDivX_eval_eq_segmentIntegral x y p

/-- Over `ℂ` at real endpoint `y : ℝ`, `umbralPair (expSubOneDivX (y : ℂ)) p` equals the
complex-valued real interval integral `∫ u in (0 : ℝ)..y, p.eval (u : ℂ)`. -/
theorem umbralPair_expSubOneDivX_complex_realEndpoints (y : ℝ) (p : ℂ[X]) :
    umbralPair (expSubOneDivX (y : ℂ)) p = ∫ u in (0 : ℝ)..y, p.eval (u : ℂ) := by
  have h := PaperLib.Polynomial.intervalIntegral_algebraMap_eq_sub_antideriv p 0 y
  simp only [Complex.coe_algebraMap, Complex.ofReal_zero, PaperLib.Polynomial.eval_zero_antideriv,
    sub_zero] at h
  rw [umbralPair_expSubOneDivX, h]

/-- Over `ℂ` at real endpoints `x y : ℝ`, `(umbralAct (expSubOneDivX (y : ℂ)) p).eval (x : ℂ)`
equals the complex-valued real interval integral `∫ u in x..(x + y), p.eval (u : ℂ)`. -/
theorem umbralAct_expSubOneDivX_complex_realEndpoints (x y : ℝ) (p : ℂ[X]) :
    (umbralAct (expSubOneDivX (y : ℂ)) p).eval (x : ℂ) = ∫ u in x..(x + y), p.eval (u : ℂ) := by
  have h := PaperLib.Polynomial.intervalIntegral_algebraMap_eq_sub_antideriv p x (x + y)
  simp only [Complex.coe_algebraMap, Complex.ofReal_add] at h
  rw [umbralAct_expSubOneDivX, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_comp,
    _root_.Polynomial.eval_add, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C, h]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness over `ℂ` for `p = X ^ 2` and `y = Complex.I`:
`umbralPair (expSubOneDivX Complex.I) (X ^ 2 : ℂ[X]) = -(Complex.I / 3)`. -/
private theorem umbralPair_expSubOneDivX_complex_witness :
    umbralPair (expSubOneDivX Complex.I) (_root_.Polynomial.X ^ 2 : ℂ[X]) = -(Complex.I / 3) := by
  rw [umbralPair_expSubOneDivX, PaperLib.Polynomial.antideriv_X_pow]
  norm_num [_root_.Polynomial.eval_smul, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
    Complex.I_sq]
  ring

/-- Non-vacuity witness for the complex contour integral on `p = X ^ 2` from `0` to `Complex.I`:
`∫ s in (0 : ℝ)..1, Complex.I * (Polynomial.X ^ 2 : ℂ[X]).eval ((s : ℂ) * Complex.I)` equals
`-(Complex.I / 3)`. -/
private theorem umbralPair_expSubOneDivX_complex_contour_witness :
    ∫ s in (0 : ℝ)..1, Complex.I * (_root_.Polynomial.X ^ 2 : ℂ[X]).eval ((s : ℂ) * Complex.I) =
      -(Complex.I / 3) := by
  rw [← umbralPair_expSubOneDivX_complex_eq_contourIntegral,
    umbralPair_expSubOneDivX_complex_witness]

/-- Non-vacuity witness over `ℝ` for `p = X ^ 2`, `x = 1`, `y = 2`:
`∫ u in (1 : ℝ)..(1 + 2), (Polynomial.X ^ 2 : ℝ[X]).eval u = 26 / 3`. -/
private theorem umbralAct_expSubOneDivX_real_witness :
    ∫ u in (1 : ℝ)..(1 + 2), (_root_.Polynomial.X ^ 2 : ℝ[X]).eval u = 26 / 3 := by
  rw [← umbralAct_expSubOneDivX_real_eval_eq_intervalIntegral 1 2 (_root_.Polynomial.X ^ 2 : ℝ[X]),
    umbralAct_expSubOneDivX, PaperLib.Polynomial.antideriv_X_pow]
  norm_num [_root_.Polynomial.eval_sub, _root_.Polynomial.eval_comp, _root_.Polynomial.eval_add,
    _root_.Polynomial.eval_X, _root_.Polynomial.eval_C, _root_.Polynomial.eval_smul,
    _root_.Polynomial.eval_pow]

end PaperLib.PowerSeries

end ComplexSpecializations

end
