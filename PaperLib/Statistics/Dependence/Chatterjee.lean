module

public import TauCeti.Probability.Moments.CondVar
public import PaperLib.Statistics.Dependence.Concordance.GradeCorrelation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.Real

/-!
# Dette–Siburg–Stoimenov Regression Dependence and Chatterjee's Coefficient

This module develops the Dette–Siburg–Stoimenov copula regression dependence coefficient
`ProbabilityTheory.Copula.detteSiburgStoimenov` and Chatterjee's population dependence coefficient
`ProbabilityTheory.chatterjeeXi`, proving their sharp `[0, 1]` bounds, independence and functional
dependence characterizations, canonical evaluations, and population coincidence under atom-free
marginals:

1. **Copula Horizontal Partials and Dette–Siburg–Stoimenov Dependence**: Pointwise horizontal
   derivative `ProbabilityTheory.Copula.firstPartial`, joint Borel measurability, `[0, 1]` bounds,
   horizontal fundamental theorem of calculus via `1`-Lipschitz absolute continuity, squared-partial
   energy `ProbabilityTheory.Copula.firstPartialSqIntegral`, iterated-integral representations,
   unconditional sharp `[0, 1]` bounds and independence characterization
   `C.detteSiburgStoimenov = 0 ↔ C = Copula.indep`, bivariate law wrapper
   `ProbabilityTheory.detteSiburgStoimenovCorr`, and closed-form evaluations on `indep`,
   `frechetUpper`, `frechetLower`, and `fgm`.
2. **Chatterjee's Population Dependence Coefficient**: Conditional-variance numerator
   `ProbabilityTheory.chatterjeeNumer`, marginal-variance denominator
   `ProbabilityTheory.chatterjeeDenom`, ratio `ProbabilityTheory.chatterjeeXi`, Pythagorean law of
   total variance and conditional variance contraction, `[0, 1]` range bounds, exact atom-free
   denominator `1 / 6`, vanishing under independence, and attainment of `1` under measurable
   functional dependence `Y =ᵐ[P] f ∘ X`.
3. **Coincidence with Dette–Siburg–Stoimenov Dependence**: Identification
   `chatterjeeXi P X Y = C.detteSiburgStoimenov` when `C.firstPartial` realizes the conditional CDF
   given `X` under atom-free marginals, instantiated unconditionally on independent atom-free pairs
   and on comonotonic `(X, X)`.

## Main declarations

* `ProbabilityTheory.Copula.firstPartial`, `ProbabilityTheory.Copula.firstPartialSqIntegral`,
  `ProbabilityTheory.Copula.detteSiburgStoimenov`, `ProbabilityTheory.detteSiburgStoimenovCorr`:
  horizontal copula partial derivative, squared-partial energy, and Dette–Siburg–Stoimenov
  regression dependence.
* `ProbabilityTheory.Copula.firstPartial_nonneg`, `ProbabilityTheory.Copula.firstPartial_le_one`,
  `ProbabilityTheory.Copula.setIntegral_firstPartial_Icc`,
  `ProbabilityTheory.Copula.detteSiburgStoimenov_mem_Icc`,
  `ProbabilityTheory.Copula.detteSiburgStoimenov_eq_zero_iff`: pointwise `[0, 1]` bounds,
  horizontal fundamental theorem of calculus, sharp `[0, 1]` range, and unconditional independence
  characterization.
* `ProbabilityTheory.Copula.detteSiburgStoimenov_indep`,
  `ProbabilityTheory.Copula.detteSiburgStoimenov_frechetUpper`,
  `ProbabilityTheory.Copula.detteSiburgStoimenov_frechetLower`,
  `ProbabilityTheory.Copula.detteSiburgStoimenov_fgm`: exact values on canonical copulas.
* `ProbabilityTheory.chatterjeeNumer`, `ProbabilityTheory.chatterjeeDenom`,
  `ProbabilityTheory.chatterjeeXi`: Chatterjee's population dependence coefficient.
* `ProbabilityTheory.variance_condExp_add_variance_sub`,
  `ProbabilityTheory.chatterjeeXi_mem_Icc`, `ProbabilityTheory.chatterjeeDenom_eq_one_div_six`,
  `ProbabilityTheory.IndepFun.chatterjeeXi_eq_zero`,
  `ProbabilityTheory.chatterjeeXi_eq_one_of_ae_eq_comp`: Pythagorean law of total variance,
  `[0, 1]` bounds, atom-free denominator `1 / 6`, independence vanishing, and functional
  dependence `= 1`.
* `ProbabilityTheory.chatterjeeXi_eq_detteSiburgStoimenov`,
  `ProbabilityTheory.chatterjeeXi_eq_detteSiburgStoimenov_of_indepFun`,
  `ProbabilityTheory.chatterjeeXi_self_eq_detteSiburgStoimenov_frechetUpper`: coincidence between
  Chatterjee's coefficient and Dette–Siburg–Stoimenov dependence with independent and comonotonic
  instantiations.

## References

* Mona Azadkia, Holger Dette, *Kernel Estimation Of Chatterjee's Dependence Coefficient*,
  arXiv:2602.14206 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Copula Horizontal Partials and Dette–Siburg–Stoimenov Regression Dependence -/

private lemma volume_Icc_zero_one_lt_top : (volume : Measure ℝ) (Set.Icc 0 1) < ∞ :=
  isCompact_Icc.measure_lt_top

private lemma setIntegral_Icc_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, f x) = ∫ x in (0 : ℝ)..1, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_pow_zero_one (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n) = 1 / ((n : ℝ) + 1) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := fun x _ ↦ by
    simpa [id_eq, mul_one, Pi.pow_def] using (hasDerivAt_id x).pow (n + 1)
  have hc : Continuous fun x : ℝ ↦ ((n : ℝ) + 1) * x ^ n :=
    continuous_const.mul (continuous_pow n)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hint
  have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_div_iff hnpos]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero] at hint
  linarith

private lemma intervalIntegral_id_zero_one : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
  have h := intervalIntegral_pow_zero_one 1
  simp only [pow_one] at h
  exact h.trans (by norm_num)

private lemma intervalIntegral_sq_zero_one : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
  rw [intervalIntegral_pow_zero_one 2]; norm_num

private lemma setIntegral_Icc_id : (∫ x in Set.Icc (0 : ℝ) 1, x) = 1 / 2 := by
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral_id_zero_one]

private lemma setIntegral_Icc_sq : (∫ x in Set.Icc (0 : ℝ) 1, x ^ 2) = 1 / 3 := by
  rw [setIntegral_Icc_eq_intervalIntegral, intervalIntegral_sq_zero_one]

private lemma integrableOn_of_measurable_bounded_Icc {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := by
  refine Integrable.mono' (integrableOn_const (hs := volume_Icc_zero_one_lt_top.ne) (C := M))
    hf.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact .of_forall fun x hx ↦ by simpa [Real.norm_eq_abs] using hb x hx

private lemma integrableOn_of_measurable_bounded_prod_Icc {F : ℝ × ℝ → ℝ} (hF : Measurable F)
    (M : ℝ) (hb : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, |F p| ≤ M) :
    IntegrableOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume := by
  have hfin : (volume : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) < ∞ := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    exact ENNReal.mul_lt_top volume_Icc_zero_one_lt_top volume_Icc_zero_one_lt_top
  refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := M))
    hF.aestronglyMeasurable ?_
  rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  exact .of_forall fun p hp ↦ by simpa [Real.norm_eq_abs] using hb p hp

namespace Copula

/-- The **horizontal first partial derivative** `∂₁ C̃(u, v) = d/ds|_{s = u} C.cdf s v` of the
clamped `ℝ × ℝ` extension of a bivariate copula `C` (taking value `0` where non-differentiable). -/
def firstPartial (C : Copula) (u v : ℝ) : ℝ := deriv (fun s ↦ C.cdf s v) u

/-- Definitional unfolding of `ProbabilityTheory.Copula.firstPartial`. -/
theorem firstPartial_def (C : Copula) :
    C.firstPartial = fun u v ↦ deriv (fun s ↦ C.cdf s v) u := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.Copula.firstPartial`. -/
@[simp, grind =] theorem firstPartial_apply (C : Copula) (u v : ℝ) :
    C.firstPartial u v = deriv (fun s ↦ C.cdf s v) u := (rfl)

/-- The **squared horizontal partial energy**
`I₁(C) = ∫_{(u, v) ∈ [0, 1]²} (∂₁ C̃(u, v))² du dv` of a bivariate copula `C`. -/
def firstPartialSqIntegral (C : Copula) : ℝ :=
  ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, (C.firstPartial p.1 p.2) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.Copula.firstPartialSqIntegral`. -/
theorem firstPartialSqIntegral_def (C : Copula) :
    C.firstPartialSqIntegral =
      ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, (C.firstPartial p.1 p.2) ^ 2 := (rfl)

/-- The **Dette–Siburg–Stoimenov copula regression dependence coefficient**
`r²_DSS(C) = 6 ∫_{[0, 1]²} (∂₁ C̃(u, v))² du dv - 2`. -/
def detteSiburgStoimenov (C : Copula) : ℝ := 6 * C.firstPartialSqIntegral - 2

/-- Definitional unfolding of `ProbabilityTheory.Copula.detteSiburgStoimenov`. -/
theorem detteSiburgStoimenov_def (C : Copula) :
    C.detteSiburgStoimenov = 6 * C.firstPartialSqIntegral - 2 := (rfl)

private lemma monotone_cdf_left (C : Copula) (v : ℝ) : Monotone (fun s ↦ C.cdf s v) := by
  intro s₁ s₂ hs
  dsimp only
  rw [cdf_def, cdf_def]
  exact C.mono_left (monotone_projIcc zero_le_one hs) _

private lemma lipschitzWith_cdf_left (C : Copula) (v : ℝ) :
    LipschitzWith 1 (fun s ↦ C.cdf s v) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  simpa [Real.dist_eq] using C.abs_sub_cdf_le s₂ s₁ v v

/-- Joint Borel measurability of `(u, v) ↦ C.firstPartial u v` on `ℝ × ℝ`. -/
theorem measurable_uncurry_firstPartial (C : Copula) :
    Measurable (Function.uncurry C.firstPartial) := by
  let g : ℝ → ℝ → ℝ := fun v s ↦ C.cdf s v
  have hg_cont : Continuous g.uncurry := by
    have heq : g.uncurry = Function.uncurry C.cdf ∘ Prod.swap := rfl
    rw [heq]
    exact C.continuous_uncurry_cdf.comp continuous_swap
  have hm : Measurable (fun p : ℝ × ℝ ↦ deriv (g p.1) p.2) := measurable_deriv_with_param hg_cont
  have hcomp : Function.uncurry C.firstPartial = (fun p : ℝ × ℝ ↦ deriv (g p.1) p.2) ∘ Prod.swap :=
    funext fun ⟨u, v⟩ ↦ rfl
  rw [hcomp]
  exact hm.comp measurable_swap

private lemma measurable_firstPartial_left (C : Copula) (v : ℝ) :
    Measurable (fun u ↦ C.firstPartial u v) :=
  C.measurable_uncurry_firstPartial.comp (measurable_id.prodMk measurable_const)

/-- Pointwise nonnegativity `0 ≤ C.firstPartial u v` for every copula `C` and `u, v : ℝ`. -/
theorem firstPartial_nonneg (C : Copula) (u v : ℝ) : 0 ≤ C.firstPartial u v := by
  rw [firstPartial_apply]
  exact (C.monotone_cdf_left v).deriv_nonneg

/-- Pointwise upper bound `C.firstPartial u v ≤ 1` for every copula `C` and `u, v : ℝ`,
from `1`-Lipschitz continuity in the first coordinate. -/
theorem firstPartial_le_one (C : Copula) (u v : ℝ) : C.firstPartial u v ≤ 1 := by
  rw [firstPartial_apply]
  have hnorm : ‖deriv (fun s ↦ C.cdf s v) u‖ ≤ (1 : ℝ≥0) :=
    norm_deriv_le_of_lipschitz (C.lipschitzWith_cdf_left v)
  rw [Real.norm_eq_abs, NNReal.coe_one] at hnorm
  exact (le_abs_self _).trans hnorm

/-- Pointwise unit-interval range `C.firstPartial u v ∈ Set.Icc 0 1` for all `u, v : ℝ`. -/
theorem firstPartial_mem_Icc (C : Copula) (u v : ℝ) : C.firstPartial u v ∈ Set.Icc 0 1 :=
  ⟨C.firstPartial_nonneg u v, C.firstPartial_le_one u v⟩

/-- **Horizontal fundamental theorem of calculus for copulas**: for every bivariate copula `C` and
all `a, b, v : ℝ`, `∫ u in a..b, C.firstPartial u v = C.cdf b v - C.cdf a v`. -/
theorem intervalIntegral_firstPartial_eq_sub (C : Copula) (a b v : ℝ) :
    (∫ u in a..b, C.firstPartial u v) = C.cdf b v - C.cdf a v := by
  have hac : AbsolutelyContinuousOnInterval (fun s ↦ C.cdf s v) a b :=
    (C.lipschitzWith_cdf_left v).lipschitzOnWith.absolutelyContinuousOnInterval
  simpa only [firstPartial_apply] using hac.integral_deriv_eq_sub

/-- Horizontal marginal integral identity: for every copula `C` and `v ∈ Set.Icc 0 1`,
`∫ u in Set.Icc 0 1, C.firstPartial u v = v`. -/
theorem setIntegral_firstPartial_Icc (C : Copula) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (∫ u in Set.Icc (0 : ℝ) 1, C.firstPartial u v) = v := by
  rw [setIntegral_Icc_eq_intervalIntegral, C.intervalIntegral_firstPartial_eq_sub,
    C.cdf_of_one_le_left le_rfl v, C.cdf_of_nonpos_left le_rfl v, sub_zero,
    projIcc_of_mem zero_le_one hv]

private lemma integrableOn_firstPartial_Icc (C : Copula) (v : ℝ) :
    IntegrableOn (fun u ↦ C.firstPartial u v) (Set.Icc (0 : ℝ) 1) volume :=
  integrableOn_of_measurable_bounded_Icc (C.measurable_firstPartial_left v) 1
    fun u _ ↦ abs_le.mpr ⟨by linarith [C.firstPartial_nonneg u v], C.firstPartial_le_one u v⟩

private lemma integrableOn_firstPartial_sq_Icc (C : Copula) (v : ℝ) :
    IntegrableOn (fun u ↦ (C.firstPartial u v) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
  integrableOn_of_measurable_bounded_Icc ((C.measurable_firstPartial_left v).pow_const 2) 1
    fun u _ ↦ abs_le.mpr ⟨by nlinarith [sq_nonneg (C.firstPartial u v)],
      by nlinarith [C.firstPartial_nonneg u v, C.firstPartial_le_one u v]⟩

private lemma integrableOn_firstPartial_sq_prod (C : Copula) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (C.firstPartial p.1 p.2) ^ 2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
  integrableOn_of_measurable_bounded_prod_Icc (C.measurable_uncurry_firstPartial.pow_const 2) 1
    fun p _ ↦ abs_le.mpr ⟨by nlinarith [sq_nonneg (C.firstPartial p.1 p.2)],
      by nlinarith [C.firstPartial_nonneg p.1 p.2, C.firstPartial_le_one p.1 p.2]⟩

/-- Iterated-integral representation of `Copula.firstPartialSqIntegral` integrating `v` inside
and `u` outside over `Set.Icc 0 1`. -/
theorem firstPartialSqIntegral_eq_iteratedIntegral (C : Copula) :
    C.firstPartialSqIntegral =
      ∫ u in Set.Icc (0 : ℝ) 1, ∫ v in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2 := by
  have hint := C.integrableOn_firstPartial_sq_prod
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint
  rw [firstPartialSqIntegral_def, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    integral_prod _ hint]

/-- Symmetric iterated-integral representation of `Copula.firstPartialSqIntegral` integrating `u`
inside and `v` outside over `Set.Icc 0 1`. -/
theorem firstPartialSqIntegral_eq_iteratedIntegral_symm (C : Copula) :
    C.firstPartialSqIntegral =
      ∫ v in Set.Icc (0 : ℝ) 1, ∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2 := by
  have hint := C.integrableOn_firstPartial_sq_prod
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint
  rw [firstPartialSqIntegral_def, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    integral_prod_symm _ hint]

private lemma setIntegral_firstPartial_sub_sq (C : Copula) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v - v) ^ 2) =
      (∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2) - v ^ 2 := by
  have h1 := C.integrableOn_firstPartial_sq_Icc v
  have h2 : IntegrableOn (fun u ↦ 2 * v * C.firstPartial u v) (Set.Icc (0 : ℝ) 1) volume :=
    (C.integrableOn_firstPartial_Icc v).const_mul (2 * v)
  have h12 : IntegrableOn (fun u ↦ (C.firstPartial u v) ^ 2 - 2 * v * C.firstPartial u v)
      (Set.Icc (0 : ℝ) 1) volume := h1.sub h2
  have h3 : IntegrableOn (fun _ : ℝ ↦ v ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_const (hs := volume_Icc_zero_one_lt_top.ne)
  have hexp : (fun u : ℝ ↦ (C.firstPartial u v - v) ^ 2) =
      fun u ↦ ((C.firstPartial u v) ^ 2 - 2 * v * C.firstPartial u v) + v ^ 2 :=
    funext fun _ ↦ by ring
  rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    C.setIntegral_firstPartial_Icc hv, setIntegral_const, Measure.real, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
  ring

/-- Sharp lower bound `1 / 3 ≤ C.firstPartialSqIntegral` for every bivariate copula `C`. -/
theorem one_div_three_le_firstPartialSqIntegral (C : Copula) :
    1 / 3 ≤ C.firstPartialSqIntegral := by
  have hint_prod := C.integrableOn_firstPartial_sq_prod
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint_prod
  have hint_outer : IntegrableOn
      (fun v ↦ ∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    hint_prod.integral_prod_right
  have hint_v2 : IntegrableOn (fun v : ℝ ↦ v ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_of_measurable_bounded_Icc (measurable_id.pow_const 2) 1 fun v hv ↦
      abs_le.mpr ⟨by nlinarith [sq_nonneg v], by nlinarith [hv.1, hv.2]⟩
  rw [C.firstPartialSqIntegral_eq_iteratedIntegral_symm, ← setIntegral_Icc_sq]
  refine setIntegral_mono_on hint_v2 hint_outer measurableSet_Icc fun v hv ↦ ?_
  have hnn : 0 ≤ ∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v - v) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [C.setIntegral_firstPartial_sub_sq hv] at hnn
  linarith

/-- Sharp upper bound `C.firstPartialSqIntegral ≤ 1 / 2` for every bivariate copula `C`. -/
theorem firstPartialSqIntegral_le_one_div_two (C : Copula) :
    C.firstPartialSqIntegral ≤ 1 / 2 := by
  have hint_prod := C.integrableOn_firstPartial_sq_prod
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint_prod
  have hint_outer : IntegrableOn
      (fun v ↦ ∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    hint_prod.integral_prod_right
  have hint_id : IntegrableOn (fun v : ℝ ↦ v) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_of_measurable_bounded_Icc measurable_id 1 fun v hv ↦
      abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
  rw [C.firstPartialSqIntegral_eq_iteratedIntegral_symm, ← setIntegral_Icc_id]
  refine setIntegral_mono_on hint_outer hint_id measurableSet_Icc fun v hv ↦ ?_
  conv_rhs => rw [← C.setIntegral_firstPartial_Icc hv]
  exact setIntegral_mono_on (C.integrableOn_firstPartial_sq_Icc v)
    (C.integrableOn_firstPartial_Icc v) measurableSet_Icc fun u _ ↦
      by nlinarith [C.firstPartial_nonneg u v, C.firstPartial_le_one u v]

/-- Nonnegativity `0 ≤ C.detteSiburgStoimenov` for every bivariate copula `C`. -/
theorem detteSiburgStoimenov_nonneg (C : Copula) : 0 ≤ C.detteSiburgStoimenov := by
  rw [detteSiburgStoimenov_def]
  linarith [C.one_div_three_le_firstPartialSqIntegral]

/-- Sharp upper bound `C.detteSiburgStoimenov ≤ 1` for every bivariate copula `C`. -/
theorem detteSiburgStoimenov_le_one (C : Copula) : C.detteSiburgStoimenov ≤ 1 := by
  rw [detteSiburgStoimenov_def]
  linarith [C.firstPartialSqIntegral_le_one_div_two]

/-- Unit-interval inclusion `C.detteSiburgStoimenov ∈ Set.Icc 0 1` for every copula `C`. -/
theorem detteSiburgStoimenov_mem_Icc (C : Copula) : C.detteSiburgStoimenov ∈ Set.Icc 0 1 :=
  ⟨C.detteSiburgStoimenov_nonneg, C.detteSiburgStoimenov_le_one⟩

private lemma firstPartial_indep_of_mem_Ioo {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : indep.firstPartial u v = v := by
  have hev : (fun s : ℝ ↦ indep.cdf s v) =ᶠ[𝓝 u] fun s ↦ s * v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    rw [cdf_of_mem_Icc indep (Set.Ioo_subset_Icc_self hs) hv, indep_apply]
  have hd : HasDerivAt (fun s : ℝ ↦ s * v) v u := by
    simpa [one_mul] using (hasDerivAt_id u).mul_const v
  rw [firstPartial_apply]
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- Exact squared-partial integral of `Copula.indep`: `indep.firstPartialSqIntegral = 1 / 3`. -/
theorem firstPartialSqIntegral_indep : indep.firstPartialSqIntegral = 1 / 3 := by
  rw [indep.firstPartialSqIntegral_eq_iteratedIntegral_symm, ← setIntegral_Icc_sq]
  refine setIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
  rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
  have hcongr : Set.EqOn (fun u : ℝ ↦ (indep.firstPartial u v) ^ 2) (fun _ ↦ v ^ 2)
      (Set.Ioo (0 : ℝ) 1) := fun u hu ↦ by
    simp only [firstPartial_indep_of_mem_Ioo hu hv]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]

/-- The Dette–Siburg–Stoimenov coefficient vanishes on the independence copula `Copula.indep`. -/
@[simp] theorem detteSiburgStoimenov_indep : indep.detteSiburgStoimenov = 0 := by
  rw [detteSiburgStoimenov_def, firstPartialSqIntegral_indep]; norm_num

private lemma eq_on_Icc_of_continuous_of_ae_eq {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hae : ∀ᵐ v ∂volume.restrict (Set.Icc (0 : ℝ) 1), g₁ v = g₂ v) :
    ∀ v ∈ Set.Icc (0 : ℝ) 1, g₁ v = g₂ v := by
  intro v₀ hv₀
  by_contra hne
  have hopen : IsOpen {v : ℝ | g₁ v ≠ g₂ v} := isOpen_ne_fun hg₁ hg₂
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen v₀ hne
  let a : ℝ := max 0 (v₀ - ε / 2)
  let b : ℝ := min 1 (v₀ + ε / 2)
  have hab : a < b := max_lt (lt_min zero_lt_one (by linarith [hv₀.1]))
    (lt_min (by linarith [hv₀.2]) (by linarith))
  have hsub_Icc : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := fun v hv ↦
    ⟨(le_max_left _ _).trans hv.1.le, hv.2.le.trans (min_le_left _ _)⟩
  have hsub_ne : Set.Ioo a b ⊆ {v : ℝ | g₁ v ≠ g₂ v} := fun v hv ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (v₀ - ε / 2), hv.1],
      by linarith [min_le_right 1 (v₀ + ε / 2), hv.2]⟩
  have hnull : (volume.restrict (Set.Icc (0 : ℝ) 1)) {v : ℝ | g₁ v ≠ g₂ v} = 0 := ae_iff.mp hae
  have hzero : volume (Set.Ioo a b) = 0 := by
    have hm := measure_mono_null hsub_ne hnull
    rwa [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr hsub_Icc] at hm
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- **Unconditional independence characterization of Dette–Siburg–Stoimenov dependence**:
for every bivariate copula `C`, `C.detteSiburgStoimenov = 0 ↔ C = Copula.indep`. -/
theorem detteSiburgStoimenov_eq_zero_iff (C : Copula) :
    C.detteSiburgStoimenov = 0 ↔ C = indep := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ detteSiburgStoimenov_indep⟩
  have hsq : C.firstPartialSqIntegral = 1 / 3 := by
    rw [detteSiburgStoimenov_def] at h0; linarith
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let G : ℝ × ℝ → ℝ := fun p ↦ (C.firstPartial p.1 p.2 - p.2) ^ 2
  have hG_meas : Measurable G :=
    (C.measurable_uncurry_firstPartial.sub measurable_snd).pow_const 2
  have hG_int_prod : IntegrableOn G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_of_measurable_bounded_prod_Icc hG_meas 1 fun p hp ↦ by
      have h1 : |C.firstPartial p.1 p.2 - p.2| ≤ 1 := abs_le.mpr
        ⟨by linarith [C.firstPartial_nonneg p.1 p.2, hp.2.2],
         by linarith [C.firstPartial_le_one p.1 p.2, hp.2.1]⟩
      have hsq1 : (C.firstPartial p.1 p.2 - p.2) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (C.firstPartial p.1 p.2 - p.2)]
      exact abs_le.mpr ⟨by linarith [sq_nonneg (C.firstPartial p.1 p.2 - p.2)], hsq1⟩
  have hG_int : Integrable G (μ₁.prod μ₁) := by
    rwa [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hG_int_prod
  have hG_zero : ∫ p, G p ∂(μ₁.prod μ₁) = 0 := by
    rw [integral_prod_symm G hG_int]
    have hcongr : ∀ v ∈ Set.Icc (0 : ℝ) 1,
        (∫ u, G (u, v) ∂μ₁) = (∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2) - v ^ 2 :=
      fun v hv ↦ C.setIntegral_firstPartial_sub_sq hv
    rw [setIntegral_congr_fun measurableSet_Icc hcongr]
    have hint_prod := C.integrableOn_firstPartial_sq_prod
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint_prod
    have hint_v2 : IntegrableOn (fun v : ℝ ↦ v ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
      integrableOn_of_measurable_bounded_Icc (measurable_id.pow_const 2) 1 fun v hv ↦
        abs_le.mpr ⟨by nlinarith [sq_nonneg v], by nlinarith [hv.1, hv.2]⟩
    rw [integral_sub hint_prod.integral_prod_right hint_v2,
      ← C.firstPartialSqIntegral_eq_iteratedIntegral_symm, hsq, setIntegral_Icc_sq, sub_self]
  have hae_prod : G =ᵐ[μ₁.prod μ₁] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hG_int).mp hG_zero
  have hae_swap : ∀ᵐ v ∂μ₁, ∀ᵐ u ∂μ₁, G (u, v) = 0 := by
    have hae' : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₁), G (p.2, p.1) = 0 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_prod
    exact Measure.ae_ae_of_ae_prod hae'
  have hae_cdf : ∀ᵐ v ∂μ₁, ∀ u : unitInterval, C.cdf u v = (u : ℝ) * v := by
    filter_upwards [hae_swap, ae_restrict_mem measurableSet_Icc] with v hv _ u
    have hu0 : (0 : ℝ) ≤ u := unitInterval.nonneg u
    have hu1 : (u : ℝ) ≤ 1 := unitInterval.le_one u
    have hftc := C.intervalIntegral_firstPartial_eq_sub 0 u v
    rw [C.cdf_of_nonpos_left le_rfl v, sub_zero] at hftc
    rw [← hftc, intervalIntegral.integral_of_le hu0]
    have hae_Ioc : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) u), C.firstPartial s v = v := by
      have hsub : Set.Ioc (0 : ℝ) u ⊆ Set.Icc (0 : ℝ) 1 :=
        fun s hs ↦ ⟨hs.1.le, hs.2.trans hu1⟩
      have hv' : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) 1 → G (s, v) = 0 :=
        (ae_restrict_iff' measurableSet_Icc).mp hv
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hv'] with s hs hs_mem
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hs (hsub hs_mem)))
    rw [integral_congr_ae hae_Ioc, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hu0, smul_eq_mul]
  ext u v
  have hae_u : ∀ᵐ t ∂μ₁, C.cdf u t = (u : ℝ) * t := by
    filter_upwards [hae_cdf] with t ht using ht u
  have hcont₁ : Continuous (fun t : ℝ ↦ C.cdf u t) :=
    C.continuous_uncurry_cdf.comp (continuous_const.prodMk continuous_id)
  have hcont₂ : Continuous (fun t : ℝ ↦ (u : ℝ) * t) := continuous_const.mul continuous_id
  have heq := eq_on_Icc_of_continuous_of_ae_eq hcont₁ hcont₂ hae_u v ⟨v.property.1, v.property.2⟩
  simpa only [cdf_coe, indep_apply] using heq

private lemma firstPartial_frechetUpper_of_lt {u v : ℝ} (hu0 : 0 < u) (huv : u < v)
    (hv1 : v < 1) : frechetUpper.firstPartial u v = 1 := by
  have hev : (fun s : ℝ ↦ frechetUpper.cdf s v) =ᶠ[𝓝 u] fun s ↦ s := by
    filter_upwards [Ioo_mem_nhds hu0 huv] with s hs
    rw [cdf_of_mem_Icc frechetUpper ⟨hs.1.le, (hs.2.trans hv1).le⟩ ⟨(hu0.trans huv).le, hv1.le⟩,
      frechetUpper_apply, min_eq_left hs.2.le]
  rw [firstPartial_apply]
  exact ((hasDerivAt_id u).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_frechetUpper_of_gt {u v : ℝ} (hv0 : 0 < v) (hvu : v < u)
    (hu1 : u < 1) : frechetUpper.firstPartial u v = 0 := by
  have hev : (fun s : ℝ ↦ frechetUpper.cdf s v) =ᶠ[𝓝 u] fun _ ↦ v := by
    filter_upwards [Ioo_mem_nhds hvu hu1] with s hs
    rw [cdf_of_mem_Icc frechetUpper ⟨(hv0.trans hs.1).le, hs.2.le⟩ ⟨hv0.le, (hvu.trans hu1).le⟩,
      frechetUpper_apply, min_eq_right hs.1.le]
  rw [firstPartial_apply]
  exact ((hasDerivAt_const u v).congr_of_eventuallyEq hev).deriv

private lemma ae_union_Ioo_eq_Icc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (Set.Ioo (0 : ℝ) c ∪ Set.Ioo c 1 : Set ℝ) =ᵐ[volume] Set.Icc (0 : ℝ) 1 := by
  have h1 : (Set.Ioo (0 : ℝ) c : Set ℝ) =ᵐ[volume] Set.Icc (0 : ℝ) c := Ioo_ae_eq_Icc
  have h2 : (Set.Ioo c 1 : Set ℝ) =ᵐ[volume] Set.Ioc c 1 := Ioo_ae_eq_Ioc
  exact (h1.union h2).trans (by rw [Icc_union_Ioc_eq_Icc hc0 hc1])

/-- Exact squared-partial integral of `Copula.frechetUpper`:
`frechetUpper.firstPartialSqIntegral = 1 / 2`. -/
theorem firstPartialSqIntegral_frechetUpper : frechetUpper.firstPartialSqIntegral = 1 / 2 := by
  rw [frechetUpper.firstPartialSqIntegral_eq_iteratedIntegral_symm, ← setIntegral_Icc_id,
    ← setIntegral_congr_set Ioo_ae_eq_Icc,
    ← setIntegral_congr_set (f := fun v : ℝ ↦ v) Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  rw [← setIntegral_congr_set (ae_union_Ioo_eq_Icc hv.1.le hv.2.le)]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) v) (Set.Ioo v 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2.1).false
  have hint_union : IntegrableOn (fun u ↦ (frechetUpper.firstPartial u v) ^ 2)
      (Set.Ioo (0 : ℝ) v ∪ Set.Ioo v 1) volume :=
    (frechetUpper.integrableOn_firstPartial_sq_Icc v).mono_set fun u hu ↦
      hu.elim (fun h ↦ ⟨h.1.le, (h.2.trans hv.2).le⟩) (fun h ↦ ⟨(hv.1.trans h.1).le, h.2.le⟩)
  rw [setIntegral_union hdisj measurableSet_Ioo hint_union.left_of_union hint_union.right_of_union]
  have hc1 : Set.EqOn (fun u : ℝ ↦ (frechetUpper.firstPartial u v) ^ 2) (fun _ ↦ 1)
      (Set.Ioo (0 : ℝ) v) := fun u hu ↦ by
    dsimp only; rw [firstPartial_frechetUpper_of_lt hu.1 hu.2 hv.2, one_pow]
  have hc2 : Set.EqOn (fun u : ℝ ↦ (frechetUpper.firstPartial u v) ^ 2) (fun _ ↦ 0)
      (Set.Ioo v 1) := fun u hu ↦ by
    dsimp only; rw [firstPartial_frechetUpper_of_gt hv.1 hu.1 hu.2]; norm_num
  rw [setIntegral_congr_fun measurableSet_Ioo hc1, setIntegral_congr_fun measurableSet_Ioo hc2,
    setIntegral_const, setIntegral_const, smul_zero, add_zero, Measure.real, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal hv.1.le, smul_eq_mul, mul_one]

/-- The Dette–Siburg–Stoimenov coefficient equals `1` on `Copula.frechetUpper`. -/
@[simp] theorem detteSiburgStoimenov_frechetUpper : frechetUpper.detteSiburgStoimenov = 1 := by
  rw [detteSiburgStoimenov_def, firstPartialSqIntegral_frechetUpper]; norm_num

private lemma firstPartial_frechetLower_of_lt {u v : ℝ} (hu0 : 0 < u) (huv : u < 1 - v)
    (hv0 : 0 < v) : frechetLower.firstPartial u v = 0 := by
  have hv1 : v < 1 := by linarith
  have hev : (fun s : ℝ ↦ frechetLower.cdf s v) =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hu0 huv] with s hs
    rw [cdf_of_mem_Icc frechetLower ⟨hs.1.le, by linarith [hs.2]⟩ ⟨hv0.le, hv1.le⟩,
      frechetLower_apply, max_eq_right (by linarith [hs.2])]
  rw [firstPartial_apply]
  exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev).deriv

private lemma firstPartial_frechetLower_of_gt {u v : ℝ} (hv1 : v < 1) (huv : 1 - v < u)
    (hu1 : u < 1) : frechetLower.firstPartial u v = 1 := by
  have hv0 : 0 < v := by linarith
  have hev : (fun s : ℝ ↦ frechetLower.cdf s v) =ᶠ[𝓝 u] fun s ↦ s + (v - 1) := by
    filter_upwards [Ioo_mem_nhds huv hu1] with s hs
    rw [cdf_of_mem_Icc frechetLower ⟨by linarith [hs.1], hs.2.le⟩ ⟨hv0.le, hv1.le⟩,
      frechetLower_apply, max_eq_left (by linarith [hs.1])]
    ring
  rw [firstPartial_apply]
  exact (((hasDerivAt_id u).add_const (v - 1)).congr_of_eventuallyEq hev).deriv

/-- Exact squared-partial integral of `Copula.frechetLower`:
`frechetLower.firstPartialSqIntegral = 1 / 2`. -/
theorem firstPartialSqIntegral_frechetLower : frechetLower.firstPartialSqIntegral = 1 / 2 := by
  rw [frechetLower.firstPartialSqIntegral_eq_iteratedIntegral_symm, ← setIntegral_Icc_id,
    ← setIntegral_congr_set Ioo_ae_eq_Icc,
    ← setIntegral_congr_set (f := fun v : ℝ ↦ v) Ioo_ae_eq_Icc]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  have hw0 : 0 ≤ 1 - v := by linarith [hv.2]
  have hw1 : 1 - v ≤ 1 := by linarith [hv.1]
  rw [← setIntegral_congr_set (ae_union_Ioo_eq_Icc hw0 hw1)]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - v)) (Set.Ioo (1 - v) 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2.1).false
  have hint_union : IntegrableOn (fun u ↦ (frechetLower.firstPartial u v) ^ 2)
      (Set.Ioo (0 : ℝ) (1 - v) ∪ Set.Ioo (1 - v) 1) volume :=
    (frechetLower.integrableOn_firstPartial_sq_Icc v).mono_set fun u hu ↦
      hu.elim (fun h ↦ ⟨h.1.le, h.2.le.trans hw1⟩) (fun h ↦ ⟨hw0.trans h.1.le, h.2.le⟩)
  rw [setIntegral_union hdisj measurableSet_Ioo hint_union.left_of_union hint_union.right_of_union]
  have hc1 : Set.EqOn (fun u : ℝ ↦ (frechetLower.firstPartial u v) ^ 2) (fun _ ↦ 0)
      (Set.Ioo (0 : ℝ) (1 - v)) := fun u hu ↦ by
    dsimp only; rw [firstPartial_frechetLower_of_lt hu.1 hu.2 hv.1]; norm_num
  have hc2 : Set.EqOn (fun u : ℝ ↦ (frechetLower.firstPartial u v) ^ 2) (fun _ ↦ 1)
      (Set.Ioo (1 - v) 1) := fun u hu ↦ by
    dsimp only; rw [firstPartial_frechetLower_of_gt hv.2 hu.1 hu.2, one_pow]
  rw [setIntegral_congr_fun measurableSet_Ioo hc1, setIntegral_congr_fun measurableSet_Ioo hc2,
    setIntegral_const, setIntegral_const, smul_zero, zero_add, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [hv.1]), smul_eq_mul, mul_one]
  ring

/-- The Dette–Siburg–Stoimenov coefficient equals `1` on `Copula.frechetLower`. -/
@[simp] theorem detteSiburgStoimenov_frechetLower : frechetLower.detteSiburgStoimenov = 1 := by
  rw [detteSiburgStoimenov_def, firstPartialSqIntegral_frechetLower]; norm_num

private lemma firstPartial_fgm_of_mem_Ioo (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {u v : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (fgm θ hθ).firstPartial u v = v + θ * v * (1 - v) * (1 - 2 * u) := by
  have hev : (fun s : ℝ ↦ (fgm θ hθ).cdf s v) =ᶠ[𝓝 u]
      fun s ↦ s * v + θ * v * (1 - v) * (s - s ^ 2) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    rw [cdf_of_mem_Icc (fgm θ hθ) (Set.Ioo_subset_Icc_self hs) hv, fgm_apply]
    dsimp only; ring
  have hd_quad : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * u) u := by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u) u := by
      simpa [pow_one] using hasDerivAt_pow 2 u
    exact (hasDerivAt_id u).sub h2
  have hd1 : HasDerivAt (fun s : ℝ ↦ s * v) v u := by
    simpa [id_eq, one_mul] using (hasDerivAt_id u).mul_const v
  have hd2 : HasDerivAt (fun s : ℝ ↦ θ * v * (1 - v) * (s - s ^ 2))
      (θ * v * (1 - v) * (1 - 2 * u)) u := hd_quad.const_mul (θ * v * (1 - v))
  have hd : HasDerivAt (fun s : ℝ ↦ s * v + θ * v * (1 - v) * (s - s ^ 2))
      (v + θ * v * (1 - v) * (1 - 2 * u)) u := hd1.add hd2
  rw [firstPartial_apply]
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma intervalIntegral_poly_fgm_u (v θ : ℝ) :
    (∫ u in (0 : ℝ)..1, (v + θ * v * (1 - v) * (1 - 2 * u)) ^ 2) =
      v ^ 2 + θ ^ 2 / 3 * (v ^ 2 - 2 * v ^ 3 + v ^ 4) := by
  let a := θ * v * (1 - v)
  have hexp : (fun u : ℝ ↦ (v + a * (1 - 2 * u)) ^ 2) =
      fun u ↦ ((v + a) ^ 2 - 4 * a * (v + a) * u) + 4 * a ^ 2 * u ^ 2 :=
    funext fun _ ↦ by ring
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (v + a) ^ 2) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hc2 : IntervalIntegrable (fun u : ℝ ↦ 4 * a * (v + a) * u) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hc12 : IntervalIntegrable (fun u : ℝ ↦ (v + a) ^ 2 - 4 * a * (v + a) * u) volume 0 1 :=
    hc1.sub hc2
  have hc3 : IntervalIntegrable (fun u : ℝ ↦ 4 * a ^ 2 * u ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  change (∫ u in (0 : ℝ)..1, (v + a * (1 - 2 * u)) ^ 2) = _
  rw [hexp, intervalIntegral.integral_add hc12 hc3, intervalIntegral.integral_sub hc1 hc2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_id_zero_one,
    intervalIntegral_sq_zero_one]
  simp only [sub_zero, one_smul, a]
  ring

/-- Closed-form squared-partial integral of the Farlie–Gumbel–Morgenstern copula:
`(fgm θ hθ).firstPartialSqIntegral = 1 / 3 + θ ^ 2 / 90`. -/
theorem firstPartialSqIntegral_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).firstPartialSqIntegral = 1 / 3 + θ ^ 2 / 90 := by
  rw [(fgm θ hθ).firstPartialSqIntegral_eq_iteratedIntegral_symm]
  have hinner : Set.EqOn
      (fun v : ℝ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ((fgm θ hθ).firstPartial u v) ^ 2)
      (fun v : ℝ ↦ v ^ 2 + θ ^ 2 / 3 * (v ^ 2 - 2 * v ^ 3 + v ^ 4))
      (Set.Icc (0 : ℝ) 1) := fun v hv ↦ by
    dsimp only
    rw [← setIntegral_congr_set Ioo_ae_eq_Icc]
    have hc : Set.EqOn (fun u : ℝ ↦ ((fgm θ hθ).firstPartial u v) ^ 2)
        (fun u : ℝ ↦ (v + θ * v * (1 - v) * (1 - 2 * u)) ^ 2) (Set.Ioo (0 : ℝ) 1) :=
      fun u hu ↦ by simp only [firstPartial_fgm_of_mem_Ioo θ hθ hu hv]
    rw [setIntegral_congr_fun measurableSet_Ioo hc, setIntegral_congr_set Ioo_ae_eq_Icc,
      setIntegral_Icc_eq_intervalIntegral, intervalIntegral_poly_fgm_u]
  rw [setIntegral_congr_fun measurableSet_Icc hinner, setIntegral_Icc_eq_intervalIntegral]
  have hi2 : IntervalIntegrable (fun v : ℝ ↦ v ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun v : ℝ ↦ 2 * v ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  have hi23 : IntervalIntegrable (fun v : ℝ ↦ v ^ 2 - 2 * v ^ 3) volume 0 1 := hi2.sub hi3
  have hi4 : IntervalIntegrable (fun v : ℝ ↦ v ^ 4) volume 0 1 :=
    (continuous_pow 4).intervalIntegrable 0 1
  have hipoly : IntervalIntegrable (fun v : ℝ ↦ (v ^ 2 - 2 * v ^ 3) + v ^ 4) volume 0 1 :=
    hi23.add hi4
  rw [intervalIntegral.integral_add hi2 (hipoly.const_mul (θ ^ 2 / 3)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi23 hi4,
    intervalIntegral.integral_sub hi2 hi3, intervalIntegral.integral_const_mul,
    intervalIntegral_pow_zero_one 2, intervalIntegral_pow_zero_one 3,
    intervalIntegral_pow_zero_one 4]
  norm_num; ring

/-- Closed-form Dette–Siburg–Stoimenov coefficient of the Farlie–Gumbel–Morgenstern copula:
`(fgm θ hθ).detteSiburgStoimenov = θ ^ 2 / 15`. -/
theorem detteSiburgStoimenov_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm θ hθ).detteSiburgStoimenov = θ ^ 2 / 15 := by
  rw [detteSiburgStoimenov_def, firstPartialSqIntegral_fgm]; ring

end Copula

/-- The **bivariate Dette–Siburg–Stoimenov regression dependence coefficient** of a probability
measure `π` on `ℝ × ℝ` with atomless marginals, defined via its Sklar copula `sklarCopula π`. -/
def detteSiburgStoimenovCorr (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] : ℝ :=
  (sklarCopula π).detteSiburgStoimenov

/-- Definitional unfolding of `ProbabilityTheory.detteSiburgStoimenovCorr`. -/
theorem detteSiburgStoimenovCorr_def (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    detteSiburgStoimenovCorr π = (sklarCopula π).detteSiburgStoimenov := (rfl)

/-- Unit-interval bounds `detteSiburgStoimenovCorr π ∈ Set.Icc 0 1`. -/
theorem detteSiburgStoimenovCorr_mem_Icc (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    detteSiburgStoimenovCorr π ∈ Set.Icc 0 1 :=
  (sklarCopula π).detteSiburgStoimenov_mem_Icc

/-- Product probability measures with atomless marginals have zero `detteSiburgStoimenovCorr`. -/
@[simp] theorem detteSiburgStoimenovCorr_prod (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    detteSiburgStoimenovCorr (μ.prod ν) = 0 := by
  rw [detteSiburgStoimenovCorr_def, sklarCopula_prod, Copula.detteSiburgStoimenov_indep]

/-- Monotone quantile couplings with atomless marginals attain `detteSiburgStoimenovCorr = 1`. -/
@[simp] theorem detteSiburgStoimenovCorr_quantileCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    detteSiburgStoimenovCorr (μ.quantileCoupling ν) = 1 := by
  rw [detteSiburgStoimenovCorr_def, sklarCopula_quantileCoupling,
    Copula.detteSiburgStoimenov_frechetUpper]

/-- Antithetic quantile couplings with atomless marginals attain `detteSiburgStoimenovCorr = 1`. -/
@[simp] theorem detteSiburgStoimenovCorr_antitheticCoupling (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] :
    detteSiburgStoimenovCorr (μ.antitheticCoupling ν) = 1 := by
  rw [detteSiburgStoimenovCorr_def, sklarCopula_antitheticCoupling,
    Copula.detteSiburgStoimenov_frechetLower]

/-- Independence characterization for `detteSiburgStoimenovCorr`: for atomless marginals,
`detteSiburgStoimenovCorr π = 0 ↔ π = π.fst.prod π.snd`. -/
theorem detteSiburgStoimenovCorr_eq_zero_iff (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] :
    detteSiburgStoimenovCorr π = 0 ↔ π = π.fst.prod π.snd := by
  rw [detteSiburgStoimenovCorr_def, Copula.detteSiburgStoimenov_eq_zero_iff]
  refine ⟨fun hcop ↦ eq_of_jointCdf_eq fun x y ↦ ?_,
    fun hprod ↦ (eq_sklarCopula_of_jointCdf_eq π fun x y ↦ ?_).symm⟩
  · rw [jointCdf_eq_sklarCopula π x y, hcop, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit,
      jointCdf_prod]
  · conv_lhs => rw [hprod]
    rw [jointCdf_prod, Copula.indep_apply, coe_cdfUnit, coe_cdfUnit]

/-- Strict monotone invariance of `detteSiburgStoimenovCorr` under `Prod.map φ ψ`. -/
theorem detteSiburgStoimenovCorr_map_prodMap (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {φ ψ : ℝ → ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ) :
    @detteSiburgStoimenovCorr (π.map (Prod.map φ ψ)) inferInstance
      (nullSingletonClass_fst_map_prodMap π hφ.monotone.measurable hφ.injective
        hψ.monotone.measurable)
      (nullSingletonClass_snd_map_prodMap π hφ.monotone.measurable hψ.monotone.measurable
        hψ.injective) = detteSiburgStoimenovCorr π := by
  rw [detteSiburgStoimenovCorr_def, detteSiburgStoimenovCorr_def, sklarCopula_map_prodMap π hφ hψ]

/-! ### 2. Chatterjee's Population Dependence Coefficient -/

section ChatterjeePopulation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Numerator of Chatterjee's population dependence coefficient:
`∫ y, Var(P[1_{Y ≥ y} | σ(X)]) d(P.map Y)(y)`. -/
def chatterjeeNumer (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ y, variance
    (P[fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω) | MeasurableSpace.comap X inferInstance])
    P ∂(P.map Y)

/-- Definitional unfolding of `ProbabilityTheory.chatterjeeNumer`. -/
theorem chatterjeeNumer_def (P : Measure Ω) (X Y : Ω → ℝ) :
    chatterjeeNumer P X Y = ∫ y, variance
      (P[fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω) |
        MeasurableSpace.comap X inferInstance]) P ∂(P.map Y) := (rfl)

/-- Denominator of Chatterjee's population dependence coefficient:
`∫ y, Var(1_{Y ≥ y}) d(P.map Y)(y)`. -/
def chatterjeeDenom (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  ∫ y, variance (fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)) P ∂(P.map Y)

/-- Definitional unfolding of `ProbabilityTheory.chatterjeeDenom`. -/
theorem chatterjeeDenom_def (P : Measure Ω) (Y : Ω → ℝ) :
    chatterjeeDenom P Y =
      ∫ y, variance (fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)) P ∂(P.map Y) := (rfl)

/-- **Chatterjee's population dependence coefficient**
`ξ(X, Y) = chatterjeeNumer P X Y / chatterjeeDenom P Y`. -/
def chatterjeeXi (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  chatterjeeNumer P X Y / chatterjeeDenom P Y

/-- Definitional unfolding of `ProbabilityTheory.chatterjeeXi`. -/
theorem chatterjeeXi_def (P : Measure Ω) (X Y : Ω → ℝ) :
    chatterjeeXi P X Y = chatterjeeNumer P X Y / chatterjeeDenom P Y := (rfl)

/-- **Pythagorean law of total variance**: for any probability measure `P`, sub-σ-algebra
`m ≤ mΩ`, and `Z ∈ L²(P)`, `Var(P[Z | m]) + Var(Z - P[Z | m]) = Var(Z)`. -/
theorem variance_condExp_add_variance_sub (P : Measure Ω) [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    variance (P[Z | m]) P + variance (Z - P[Z | m]) P = variance Z P := by
  let W : Ω → ℝ := P[Z | m]
  have hW : MemLp W 2 P := hZ.condExp one_le_two
  have hZ_int : Integrable Z P := hZ.integrable one_le_two
  have hW_int : Integrable W P := hW.integrable one_le_two
  have hEW : P[W] = P[Z] := integral_condExp hm
  have hEZsubW : P[Z - W] = 0 := by
    change (∫ ω, (Z - W) ω ∂P) = 0
    simp_rw [Pi.sub_apply]
    rw [integral_sub hZ_int hW_int, hEW, sub_self]
  have hWZ_int : Integrable (W * Z) P := hW.integrable_mul hZ
  have hpull : P[W * Z | m] =ᵐ[P] W * W :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hWZ_int hZ_int
  have horth : (∫ ω, W ω * Z ω ∂P) = ∫ ω, (W ω) ^ 2 ∂P := by
    calc (∫ ω, W ω * Z ω ∂P) = ∫ ω, P[W * Z | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, (W * W) ω ∂P := integral_congr_ae hpull
      _ = ∫ ω, (W ω) ^ 2 ∂P := by simp_rw [Pi.mul_apply, sq]
  have hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) P := hZ.integrable_sq
  have hW2 : Integrable (fun ω ↦ (W ω) ^ 2) P := hW.integrable_sq
  have h2WZ : Integrable (fun ω ↦ 2 * (W ω * Z ω)) P := hWZ_int.const_mul 2
  have hZ2_sub : Integrable (fun ω ↦ (Z ω) ^ 2 - 2 * (W ω * Z ω)) P := hZ2.sub h2WZ
  have hdiff_sq : (∫ ω, ((Z - W) ω) ^ 2 ∂P) = (∫ ω, (Z ω) ^ 2 ∂P) - ∫ ω, (W ω) ^ 2 ∂P := by
    have hexp : (fun ω ↦ ((Z - W) ω) ^ 2) =
        fun ω ↦ ((Z ω) ^ 2 - 2 * (W ω * Z ω)) + (W ω) ^ 2 :=
      funext fun ω ↦ by simp only [Pi.sub_apply]; ring
    rw [hexp, integral_add hZ2_sub hW2, integral_sub hZ2 h2WZ, integral_const_mul, horth]
    ring
  rw [variance_eq_sub hW, variance_of_integral_eq_zero (hZ.sub hW).aemeasurable hEZsubW,
    variance_eq_sub hZ, hEW, hdiff_sq]
  change ((∫ ω, (W ω) ^ 2 ∂P) - P[Z] ^ 2) + ((∫ ω, (Z ω) ^ 2 ∂P) - ∫ ω, (W ω) ^ 2 ∂P) =
    (∫ ω, (Z ω) ^ 2 ∂P) - P[Z] ^ 2
  ring

/-- Nonnegativity of `chatterjeeNumer`. -/
theorem chatterjeeNumer_nonneg (P : Measure Ω) (X Y : Ω → ℝ) : 0 ≤ chatterjeeNumer P X Y := by
  rw [chatterjeeNumer_def]
  exact integral_nonneg fun _ ↦ variance_nonneg _ P

/-- Nonnegativity of `chatterjeeDenom`. -/
theorem chatterjeeDenom_nonneg (P : Measure Ω) (Y : Ω → ℝ) : 0 ≤ chatterjeeDenom P Y := by
  rw [chatterjeeDenom_def]
  exact integral_nonneg fun _ ↦ variance_nonneg _ P

private lemma norm_indicator_Ici_one_le (y t : ℝ) : ‖(Set.Ici y).indicator (1 : ℝ → ℝ) t‖ ≤ 1 := by
  by_cases h : t ∈ Set.Ici y
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

private lemma memLp_indicator_Ici_comp {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (y : ℝ) :
    MemLp (fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)) 2 P := by
  have hm : AEMeasurable (fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)) P :=
    (measurable_const.indicator measurableSet_Ici).comp_aemeasurable hY
  exact MemLp.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun ω ↦ norm_indicator_Ici_one_le y (Y ω))

private lemma indicator_Ici_sq_eq (y t : ℝ) :
    ((Set.Ici y).indicator (1 : ℝ → ℝ) t) ^ 2 = (Set.Ici y).indicator (1 : ℝ → ℝ) t := by
  by_cases h : t ∈ Set.Ici y
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

private lemma variance_indicator_Ici_le_one {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) (y : ℝ) :
    variance (fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)) P ≤ 1 := by
  let Z : Ω → ℝ := fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)
  have hZ : MemLp Z 2 P := memLp_indicator_Ici_comp hY y
  rw [variance_eq_sub hZ]
  have hle1 : P[Z ^ 2] ≤ 1 := by
    calc (∫ ω, (Z ω) ^ 2 ∂P) ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
          refine integral_mono hZ.integrable_sq (integrable_const 1) fun ω ↦ ?_
          rw [indicator_Ici_sq_eq]
          by_cases h : Y ω ∈ Set.Ici y
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]
      _ = 1 := by simp
  linarith [sq_nonneg P[Z]]

private lemma measurable_variance_indicator_Ici {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    Measurable (fun y : ℝ ↦ variance (fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)) P) := by
  let Z : ℝ → Ω → ℝ := fun y ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)
  have hanti : Antitone (fun y : ℝ ↦ P[Z y]) := fun y₁ y₂ hy ↦ by
    refine integral_mono (memLp_indicator_Ici_comp hY y₂ |>.integrable one_le_two)
      (memLp_indicator_Ici_comp hY y₁ |>.integrable one_le_two) fun ω ↦ ?_
    exact Set.indicator_le_indicator_of_subset (Set.Ici_subset_Ici.mpr hy)
      (fun _ ↦ zero_le_one) (Y ω)
  have heq : (fun y : ℝ ↦ variance (Z y) P) = fun y ↦ P[Z y] - P[Z y] ^ 2 := by
    ext y
    rw [variance_eq_sub (memLp_indicator_Ici_comp hY y)]
    congr 1
    exact integral_congr_ae (.of_forall fun ω ↦ indicator_Ici_sq_eq y (Y ω))
  rw [heq]
  exact hanti.measurable.sub (hanti.measurable.pow_const 2)

private lemma measurable_variance_condExp_indicator_Ici {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    Measurable (fun y : ℝ ↦ variance
      (P[fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω) |
        MeasurableSpace.comap X inferInstance]) P) := by
  by_cases hm : MeasurableSpace.comap X inferInstance ≤ mΩ
  · let Z : ℝ → Ω → ℝ := fun y ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)
    have hanti_mean : Antitone (fun y : ℝ ↦
        P[P[Z y | MeasurableSpace.comap X inferInstance]]) := fun y₁ y₂ hy ↦ by
      dsimp only
      rw [integral_condExp hm, integral_condExp hm]
      refine integral_mono (memLp_indicator_Ici_comp hY y₂ |>.integrable one_le_two)
        (memLp_indicator_Ici_comp hY y₁ |>.integrable one_le_two) fun ω ↦ ?_
      exact Set.indicator_le_indicator_of_subset (Set.Ici_subset_Ici.mpr hy)
        (fun _ ↦ zero_le_one) (Y ω)
    have hanti_sq : Antitone (fun y : ℝ ↦
        ∫ ω, (P[Z y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂P) := fun y₁ y₂ hy ↦ by
      have hnn : 0 ≤ᵐ[P] P[Z y₂ | MeasurableSpace.comap X inferInstance] :=
        condExp_nonneg (.of_forall fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (Y ω))
      have hmono : P[Z y₂ | MeasurableSpace.comap X inferInstance] ≤ᵐ[P]
          P[Z y₁ | MeasurableSpace.comap X inferInstance] := condExp_mono
        (memLp_indicator_Ici_comp hY y₂ |>.integrable one_le_two)
        (memLp_indicator_Ici_comp hY y₁ |>.integrable one_le_two)
        (.of_forall fun ω ↦ Set.indicator_le_indicator_of_subset (Set.Ici_subset_Ici.mpr hy)
          (fun _ ↦ zero_le_one) (Y ω))
      refine integral_mono_ae ((memLp_indicator_Ici_comp hY y₂).condExp one_le_two).integrable_sq
        ((memLp_indicator_Ici_comp hY y₁).condExp one_le_two).integrable_sq ?_
      filter_upwards [hnn, hmono] with ω h0 h12
      have h0' : 0 ≤ P[Z y₂ | MeasurableSpace.comap X inferInstance] ω := h0
      have h12' : P[Z y₂ | MeasurableSpace.comap X inferInstance] ω ≤
          P[Z y₁ | MeasurableSpace.comap X inferInstance] ω := h12
      nlinarith
    have heq : (fun y : ℝ ↦ variance (P[Z y | MeasurableSpace.comap X inferInstance]) P) =
        fun y ↦ (∫ ω, (P[Z y | MeasurableSpace.comap X inferInstance] ω) ^ 2 ∂P) -
          P[P[Z y | MeasurableSpace.comap X inferInstance]] ^ 2 :=
      funext fun y ↦ variance_eq_sub ((memLp_indicator_Ici_comp hY y).condExp one_le_two)
    rw [heq]
    exact hanti_sq.measurable.sub (hanti_mean.measurable.pow_const 2)
  · have heq : (fun y : ℝ ↦ variance
        (P[fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω) |
          MeasurableSpace.comap X inferInstance]) P) =
        fun _ ↦ 0 := funext fun y ↦ by rw [condExp_of_not_le hm, variance_zero]
    rw [heq]
    exact measurable_const

/-- Upper bound `chatterjeeNumer P X Y ≤ chatterjeeDenom P Y` on any probability space. -/
theorem chatterjeeNumer_le_chatterjeeDenom (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) : chatterjeeNumer P X Y ≤ chatterjeeDenom P Y := by
  let Z : ℝ → Ω → ℝ := fun y ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)
  have hpt (y : ℝ) :
      variance (P[Z y | MeasurableSpace.comap X inferInstance]) P ≤ variance (Z y) P := by
    by_cases hZ_meas : AEStronglyMeasurable (Z y) P
    · have hZ_lp : MemLp (Z y) 2 P :=
        MemLp.of_bound hZ_meas 1 (.of_forall fun ω ↦ norm_indicator_Ici_one_le y (Y ω))
      exact variance_condExp_le hZ_lp
    · have hnot_int : ¬ Integrable (Z y) P := fun hi ↦ hZ_meas hi.aestronglyMeasurable
      rw [condExp_of_not_integrable hnot_int, variance_zero]
      exact variance_nonneg (Z y) P
  by_cases hY : AEMeasurable Y P
  · have hint_den : Integrable (fun y ↦ variance (Z y) P) (P.map Y) := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (measurable_variance_indicator_Ici hY).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ P)]
      exact variance_indicator_Ici_le_one hY y
    have hint_num : Integrable
        (fun y ↦ variance (P[Z y | MeasurableSpace.comap X inferInstance]) P) (P.map Y) := by
      refine Integrable.mono' hint_den
        (measurable_variance_condExp_indicator_Ici hY).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ P)]
      exact hpt y
    exact integral_mono hint_num hint_den hpt
  · have hne : P ≠ 0 := IsProbabilityMeasure.ne_zero P
    rw [chatterjeeNumer_def, chatterjeeDenom_def,
      Measure.map_of_not_aemeasurable_of_ne_zero hY hne, integral_dirac, integral_dirac]
    exact hpt _

/-- Nonnegativity `0 ≤ chatterjeeXi P X Y`. -/
theorem chatterjeeXi_nonneg (P : Measure Ω) (X Y : Ω → ℝ) : 0 ≤ chatterjeeXi P X Y :=
  div_nonneg (chatterjeeNumer_nonneg P X Y) (chatterjeeDenom_nonneg P Y)

/-- Upper bound `chatterjeeXi P X Y ≤ 1` on any probability space (including the degenerate
`0 / 0 = 0 ≤ 1` case when `chatterjeeDenom P Y = 0`). -/
theorem chatterjeeXi_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) :
    chatterjeeXi P X Y ≤ 1 :=
  div_le_one_of_le₀ (chatterjeeNumer_le_chatterjeeDenom P X Y) (chatterjeeDenom_nonneg P Y)

/-- Unit-interval bounds `chatterjeeXi P X Y ∈ Set.Icc 0 1` on any probability space. -/
theorem chatterjeeXi_mem_Icc (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) :
    chatterjeeXi P X Y ∈ Set.Icc 0 1 :=
  ⟨chatterjeeXi_nonneg P X Y, chatterjeeXi_le_one P X Y⟩

/-- Explicit survival-probability integral representation of `chatterjeeDenom`:
`chatterjeeDenom P Y = ∫ y, (P.map Y).real (Ici y) * (1 - (P.map Y).real (Ici y)) ∂(P.map Y)`. -/
theorem chatterjeeDenom_eq_integral (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) :
    chatterjeeDenom P Y =
      ∫ y, (P.map Y).real (Set.Ici y) * (1 - (P.map Y).real (Set.Ici y)) ∂(P.map Y) := by
  rw [chatterjeeDenom_def]
  congr 1; ext y
  let Z : Ω → ℝ := fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)
  have hZ : MemLp Z 2 P := memLp_indicator_Ici_comp hY y
  have hZ_sq : Z ^ 2 = Z := funext fun ω ↦ indicator_Ici_sq_eq y (Y ω)
  have hEZ : P[Z] = (P.map Y).real (Set.Ici y) := by
    have hm : Measurable ((Set.Ici y).indicator (1 : ℝ → ℝ)) :=
      measurable_const.indicator measurableSet_Ici
    rw [← integral_map hY hm.aestronglyMeasurable, integral_indicator_one measurableSet_Ici]
  change variance Z P = _
  rw [variance_eq_sub hZ, hZ_sq, hEZ]
  ring

/-- **Exact Chatterjee denominator for atomless `Y`**: when `P` is a probability measure, `Y` is
`P`-almost-everywhere measurable, and `P.map Y` has null singletons, `chatterjeeDenom P Y = 1 / 6`.
-/
theorem chatterjeeDenom_eq_one_div_six (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) [NullSingletonClass (P.map Y)] :
    chatterjeeDenom P Y = 1 / 6 := by
  have hIci_eq (y : ℝ) : (P.map Y).real (Set.Ici y) = 1 - cdf (P.map Y) y := by
    have hnull : (P.map Y).real (Set.Ici y \ Set.Ioi y) = 0 := by
      have hsdiff : Set.Ici y \ Set.Ioi y = {y} := by ext t; simp [le_antisymm_iff]
      rw [hsdiff, measureReal_def, measure_singleton, ENNReal.toReal_zero]
    rw [← measureReal_eq_measureReal_of_null_sdiff Set.Ioi_subset_Ici_self hnull,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  rw [chatterjeeDenom_eq_integral P hY]
  simp_rw [hIci_eq, sub_sub_cancel]
  have hg_meas : Measurable (fun u : ℝ ↦ (1 - u) * u) :=
    (measurable_const.sub measurable_id).mul measurable_id
  rw [← integral_map (f := fun u : ℝ ↦ (1 - u) * u)
      (monotone_cdf (P.map Y)).measurable.aemeasurable hg_meas.aestronglyMeasurable,
    (P.map Y).cdf_map_eq_volume_restrict, setIntegral_Icc_eq_intervalIntegral]
  have hexp : (fun u : ℝ ↦ (1 - u) * u) = fun u ↦ u - u ^ 2 := funext fun _ ↦ by ring
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ u) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  rw [hexp, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral_id_zero_one, intervalIntegral_sq_zero_one]
  norm_num

private lemma variance_const_eq_zero (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    variance (fun _ : Ω ↦ c) P = 0 := by
  rw [← covariance_self aemeasurable_const, covariance_const_left]

/-- Degeneracy at constants: `chatterjeeDenom P (fun _ ↦ c) = 0`. -/
@[simp] theorem chatterjeeDenom_const (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) :
    chatterjeeDenom P (fun _ : Ω ↦ c) = 0 := by
  rw [chatterjeeDenom_def]
  simp_rw [variance_const_eq_zero]
  simp

/-- Degeneracy at constants: `chatterjeeXi P X (fun _ ↦ c) = 0`. -/
@[simp] theorem chatterjeeXi_const_right (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (c : ℝ) : chatterjeeXi P X (fun _ : Ω ↦ c) = 0 := by
  rw [chatterjeeXi_def, chatterjeeDenom_const, div_zero]

/-- **Independence vanishing of Chatterjee's numerator**: if `X` and `Y` are independent measurable
real random variables on a probability space, then `chatterjeeNumer P X Y = 0`. -/
theorem IndepFun.chatterjeeNumer_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y) :
    chatterjeeNumer P X Y = 0 := by
  rw [chatterjeeNumer_def]
  have hzero (y : ℝ) : variance
      (P[fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω) |
        MeasurableSpace.comap X inferInstance]) P = 0 := by
    let f_y : Ω → ℝ := fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)
    have hf_meas : Measurable[MeasurableSpace.comap Y inferInstance] f_y :=
      (measurable_const.indicator measurableSet_Ici).comp (comap_measurable Y)
    have hce : P[f_y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun _ ↦ P[f_y] :=
      condExp_indep_eq hY.comap_le hX.comap_le hf_meas.stronglyMeasurable hXY.symm
    rw [variance_congr hce, variance_const_eq_zero]
  simp_rw [hzero]
  simp

/-- **Independence vanishing of Chatterjee's coefficient**: if `X` and `Y` are independent
measurable real random variables on a probability space, then `chatterjeeXi P X Y = 0`. -/
theorem IndepFun.chatterjeeXi_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y) :
    chatterjeeXi P X Y = 0 := by
  rw [chatterjeeXi_def, hXY.chatterjeeNumer_eq_zero hX hY, zero_div]

/-- **Functional dependence equality of numerator and denominator**: when `X` is measurable and
`Y =ᵐ[P] f ∘ X` for a Borel measurable `f : ℝ → ℝ`, `chatterjeeNumer P X Y = chatterjeeDenom P Y`.
-/
theorem chatterjeeNumer_eq_chatterjeeDenom_of_ae_eq_comp (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hdep : ∃ f : ℝ → ℝ, Measurable f ∧ Y =ᵐ[P] f ∘ X) :
    chatterjeeNumer P X Y = chatterjeeDenom P Y := by
  rcases hdep with ⟨f, hf, hYf⟩
  rw [chatterjeeNumer_def, chatterjeeDenom_def]
  congr 1; ext y
  let Z : Ω → ℝ := fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)
  let W : Ω → ℝ := fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (f (X ω))
  have hZW : Z =ᵐ[P] W := hYf.fun_comp ((Set.Ici y).indicator (1 : ℝ → ℝ))
  have hW_m : Measurable[MeasurableSpace.comap X inferInstance] W :=
    ((measurable_const.indicator measurableSet_Ici).comp hf).comp (comap_measurable X)
  have hW_int : Integrable W P :=
    (memLp_indicator_Ici_comp (hf.comp hX).aemeasurable y).integrable one_le_two
  have hce : P[Z | MeasurableSpace.comap X inferInstance] =ᵐ[P] Z := by
    calc P[Z | MeasurableSpace.comap X inferInstance]
        =ᵐ[P] P[W | MeasurableSpace.comap X inferInstance] := condExp_congr_ae hZW
      _ = W := condExp_of_stronglyMeasurable hX.comap_le hW_m.stronglyMeasurable hW_int
      _ =ᵐ[P] Z := hZW.symm
  exact variance_congr hce

/-- **Functional dependence attainment of `1`**: if `X` is measurable on a probability space with
`0 < chatterjeeDenom P Y` and `Y =ᵐ[P] f ∘ X` for some Borel measurable `f : ℝ → ℝ`, then
`chatterjeeXi P X Y = 1`. -/
theorem chatterjeeXi_eq_one_of_ae_eq_comp (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hden : 0 < chatterjeeDenom P Y)
    (hdep : ∃ f : ℝ → ℝ, Measurable f ∧ Y =ᵐ[P] f ∘ X) :
    chatterjeeXi P X Y = 1 := by
  rw [chatterjeeXi_def, chatterjeeNumer_eq_chatterjeeDenom_of_ae_eq_comp P hX hdep,
    div_self hden.ne']

/-- **Atom-free functional dependence attainment of `1`**: when `X` and `Y` are measurable on a
probability space, `P.map Y` has null singletons, and `Y =ᵐ[P] f ∘ X` for some Borel measurable
`f : ℝ → ℝ`, `chatterjeeXi P X Y = 1`. -/
theorem chatterjeeXi_eq_one_of_ae_eq_comp_of_noAtoms (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) [NullSingletonClass (P.map Y)]
    (hdep : ∃ f : ℝ → ℝ, Measurable f ∧ Y =ᵐ[P] f ∘ X) :
    chatterjeeXi P X Y = 1 := by
  refine chatterjeeXi_eq_one_of_ae_eq_comp P hX ?_ hdep
  rw [chatterjeeDenom_eq_one_div_six P hY.aemeasurable]
  norm_num

end ChatterjeePopulation

/-! ### 3. Coincidence with Dette–Siburg–Stoimenov Regression Dependence -/

section CopulaCoincidence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma map_cdf_comp_eq_volume_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) [NullSingletonClass (P.map X)] :
    P.map (cdf (P.map X) ∘ X) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [← AEMeasurable.map_map_of_aemeasurable (monotone_cdf (P.map X)).measurable.aemeasurable hX,
    (P.map X).cdf_map_eq_volume_restrict]

private lemma ae_cdf_comp_mem_Ioo {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) [NullSingletonClass (P.map X)] :
    ∀ᵐ ω ∂P, cdf (P.map X) (X ω) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hU : AEMeasurable (cdf (P.map X) ∘ X) P :=
    (monotone_cdf (P.map X)).measurable.comp_aemeasurable hX
  have hae_vol : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) 1), u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  rw [← map_cdf_comp_eq_volume_Icc hX] at hae_vol
  exact ae_of_ae_map hU hae_vol

private lemma indicator_Ici_ae_eq_one_sub_indicator_Iic {P : Measure Ω} {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) [NullSingletonClass (P.map Y)] (y : ℝ) :
    (fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω)) =ᵐ[P]
      fun ω ↦ 1 - (Set.Iic y).indicator (1 : ℝ → ℝ) (Y ω) := by
  have hne : ∀ᵐ ω ∂P, Y ω ≠ y := by
    have hmap : ∀ᵐ t ∂(P.map Y), t ≠ y := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton y
    exact ae_of_ae_map hY hmap
  filter_upwards [hne] with ω hω
  rcases lt_or_gt_of_ne hω with hlt | hgt
  · simp [Set.mem_Ici, Set.mem_Iic, hlt.le, not_le.mpr hlt]
  · simp [Set.mem_Ici, Set.mem_Iic, hgt.le, not_le.mpr hgt]

private lemma variance_firstPartial_cdf_comp {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) [NullSingletonClass (P.map X)] (C : Copula)
    {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    variance (fun ω ↦ C.firstPartial (cdf (P.map X) (X ω)) v) P =
      (∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2) - v ^ 2 := by
  let U : Ω → ℝ := cdf (P.map X) ∘ X
  let g : ℝ → ℝ := fun u ↦ C.firstPartial u v
  have hU : AEMeasurable U P := (monotone_cdf (P.map X)).measurable.comp_aemeasurable hX
  have hg_meas : Measurable g := C.measurable_firstPartial_left v
  have hgU_lp : MemLp (g ∘ U) 2 P := by
    refine MemLp.of_bound (hg_meas.comp_aemeasurable hU).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, g]
    rw [Real.norm_eq_abs, abs_of_nonneg (C.firstPartial_nonneg _ v)]
    exact C.firstPartial_le_one _ v
  have hEg : P[g ∘ U] = v := by
    change (∫ ω, g (U ω) ∂P) = v
    rw [← integral_map hU hg_meas.aestronglyMeasurable, map_cdf_comp_eq_volume_Icc hX]
    exact C.setIntegral_firstPartial_Icc hv
  have hEg2 : P[(g ∘ U) ^ 2] = ∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2 := by
    change (∫ ω, (g (U ω)) ^ 2 ∂P) = _
    rw [← integral_map (f := fun u ↦ (g u) ^ 2) hU (hg_meas.pow_const 2).aestronglyMeasurable,
      map_cdf_comp_eq_volume_Icc hX]
  change variance (g ∘ U) P = _
  rw [variance_eq_sub hgU_lp, hEg, hEg2]

/-- **Copula representation of Chatterjee's numerator**: when `(X, Y)` has atomless marginals and
`C.firstPartial` realizes the conditional CDF `P[1_{Y ≤ y} | σ(X)]` for `(P.map Y)`-a.e. `y`,
`chatterjeeNumer P X Y = C.firstPartialSqIntegral - 1 / 3`. -/
theorem chatterjeeNumer_eq_firstPartialSqIntegral_sub (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map X)] [NullSingletonClass (P.map Y)] {C : Copula}
    (hcond : ∀ᵐ y ∂(P.map Y),
      P[fun ω ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (Y ω) |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ C.firstPartial (cdf (P.map X) (X ω)) (cdf (P.map Y) y)) :
    chatterjeeNumer P X Y = C.firstPartialSqIntegral - 1 / 3 := by
  have hae_var : ∀ᵐ y ∂(P.map Y),
      variance (P[fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω) |
        MeasurableSpace.comap X inferInstance]) P =
        (∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u (cdf (P.map Y) y)) ^ 2) -
          (cdf (P.map Y) y) ^ 2 := by
    filter_upwards [hcond] with y hy
    let L : Ω → ℝ := fun ω ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (Y ω)
    have hL_int : Integrable L P := by
      refine Integrable.mono' (integrable_const (1 : ℝ))
        ((measurable_const.indicator measurableSet_Iic).comp hY).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      by_cases h : Y ω ∈ Set.Iic y
      · simp [L, Set.indicator_of_mem h]
      · simp [L, Set.indicator_of_notMem h]
    have hce_Ici : P[fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω) |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ 1 - C.firstPartial (cdf (P.map X) (X ω)) (cdf (P.map Y) y) := by
      calc P[fun ω ↦ (Set.Ici y).indicator (1 : ℝ → ℝ) (Y ω) |
            MeasurableSpace.comap X inferInstance]
          =ᵐ[P] P[(fun _ : Ω ↦ (1 : ℝ)) - L | MeasurableSpace.comap X inferInstance] :=
            condExp_congr_ae (indicator_Ici_ae_eq_one_sub_indicator_Iic hY.aemeasurable y)
        _ =ᵐ[P] P[fun _ : Ω ↦ (1 : ℝ) | MeasurableSpace.comap X inferInstance] -
            P[L | MeasurableSpace.comap X inferInstance] :=
            condExp_sub (integrable_const 1) hL_int (MeasurableSpace.comap X inferInstance)
        _ =ᵐ[P] (fun _ : Ω ↦ (1 : ℝ)) -
            fun ω ↦ C.firstPartial (cdf (P.map X) (X ω)) (cdf (P.map Y) y) := by
            rw [condExp_const hX.comap_le]
            exact EventuallyEq.rfl.sub hy
    have hfp_meas : Measurable
        (fun ω ↦ C.firstPartial (cdf (P.map X) (X ω)) (cdf (P.map Y) y)) :=
      C.measurable_uncurry_firstPartial.comp
        (((monotone_cdf (P.map X)).measurable.comp hX).prodMk measurable_const)
    rw [variance_congr hce_Ici, variance_const_sub hfp_meas.aestronglyMeasurable 1,
      variance_firstPartial_cdf_comp hX.aemeasurable C
        ⟨cdf_nonneg (P.map Y) y, cdf_le_one (P.map Y) y⟩]
  rw [chatterjeeNumer_def, integral_congr_ae hae_var]
  let H : ℝ → ℝ := fun v ↦ (∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2) - v ^ 2
  have hH_sm : StronglyMeasurable H := by
    have h1 : StronglyMeasurable (fun v ↦ ∫ u in Set.Icc (0 : ℝ) 1, (C.firstPartial u v) ^ 2) :=
      (C.measurable_uncurry_firstPartial.pow_const 2).stronglyMeasurable.integral_prod_left'
    exact h1.sub (measurable_id.pow_const 2).stronglyMeasurable
  change (∫ y, H (cdf (P.map Y) y) ∂(P.map Y)) = _
  rw [← integral_map (monotone_cdf (P.map Y)).measurable.aemeasurable hH_sm.aestronglyMeasurable,
    (P.map Y).cdf_map_eq_volume_restrict]
  have hint_prod := C.integrableOn_firstPartial_sq_prod
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hint_prod
  have hint_v2 : IntegrableOn (fun v : ℝ ↦ v ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    integrableOn_of_measurable_bounded_Icc (measurable_id.pow_const 2) 1 fun v hv ↦
      abs_le.mpr ⟨by nlinarith [sq_nonneg v], by nlinarith [hv.1, hv.2]⟩
  rw [integral_sub hint_prod.integral_prod_right hint_v2,
    ← C.firstPartialSqIntegral_eq_iteratedIntegral_symm, setIntegral_Icc_sq]

/-- **Coincidence of Chatterjee's coefficient with Dette–Siburg–Stoimenov dependence**:
when `(X, Y)` has atomless marginals `F_X = cdf (P.map X)`, `F_Y = cdf (P.map Y)` and Sklar copula
`C = sklarCopula (P.map (fun ω ↦ (X ω, Y ω)))` whose horizontal partial derivative `C.firstPartial`
realizes the conditional CDF `P[1_{Y ≤ y} | σ(X)]` for `(P.map Y)`-a.e. `y`,
`chatterjeeXi P X Y = C.detteSiburgStoimenov`. -/
theorem chatterjeeXi_eq_detteSiburgStoimenov (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map X)] [NullSingletonClass (P.map Y)]
    (hcond : ∀ᵐ y ∂(P.map Y),
      P[fun ω ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (Y ω) |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ (@sklarCopula (P.map fun ω ↦ (X ω, Y ω)) inferInstance
          (nullSingletonClass_fst_map_prodMk hX.aemeasurable hY.aemeasurable)
          (nullSingletonClass_snd_map_prodMk hX.aemeasurable hY.aemeasurable)).firstPartial
          (cdf (P.map X) (X ω)) (cdf (P.map Y) y)) :
    chatterjeeXi P X Y =
      (@sklarCopula (P.map fun ω ↦ (X ω, Y ω)) inferInstance
        (nullSingletonClass_fst_map_prodMk hX.aemeasurable hY.aemeasurable)
        (nullSingletonClass_snd_map_prodMk hX.aemeasurable hY.aemeasurable)).detteSiburgStoimenov :=
  by
  rw [chatterjeeXi_def, chatterjeeNumer_eq_firstPartialSqIntegral_sub P hX hY hcond,
    chatterjeeDenom_eq_one_div_six P hY.aemeasurable, Copula.detteSiburgStoimenov_def]
  ring

/-- Conditional CDF verification for independent atomless random variables `(X, Y)`: for every
`y : ℝ`, `P[1_{Y ≤ y} | σ(X)] =ᵐ[P] ∂₁ Π(F_X(X), F_Y(y))`. -/
theorem condExp_indicator_Iic_ae_eq_firstPartial_of_indepFun (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map X)] [NullSingletonClass (P.map Y)] (y : ℝ) :
    P[fun ω ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (Y ω) |
      MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ (@sklarCopula (P.map fun ω ↦ (X ω, Y ω)) inferInstance
        (nullSingletonClass_fst_map_prodMk hX.aemeasurable hY.aemeasurable)
        (nullSingletonClass_snd_map_prodMk hX.aemeasurable hY.aemeasurable)).firstPartial
        (cdf (P.map X) (X ω)) (cdf (P.map Y) y) := by
  let _ : NullSingletonClass (P.map fun ω ↦ (X ω, Y ω)).fst :=
    nullSingletonClass_fst_map_prodMk hX.aemeasurable hY.aemeasurable
  let _ : NullSingletonClass (P.map fun ω ↦ (X ω, Y ω)).snd :=
    nullSingletonClass_snd_map_prodMk hX.aemeasurable hY.aemeasurable
  have hcop : sklarCopula (P.map fun ω ↦ (X ω, Y ω)) = Copula.indep := by
    refine (eq_sklarCopula_of_jointCdf_eq (P.map fun ω ↦ (X ω, Y ω)) fun a b ↦ ?_).symm
    rw [Copula.indep_apply, coe_cdfUnit, coe_cdfUnit,
      Measure.fst_map_prodMk₀ hX.aemeasurable hY.aemeasurable,
      Measure.snd_map_prodMk₀ hX.aemeasurable hY.aemeasurable,
      hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, jointCdf_prod]
  rw [hcop]
  let L : Ω → ℝ := fun ω ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (Y ω)
  have hL_meas : Measurable[MeasurableSpace.comap Y inferInstance] L :=
    (measurable_const.indicator measurableSet_Iic).comp (comap_measurable Y)
  have hEL : P[L] = cdf (P.map Y) y := by
    have hm : Measurable ((Set.Iic y).indicator (1 : ℝ → ℝ)) :=
      measurable_const.indicator measurableSet_Iic
    rw [← integral_map hY.aemeasurable hm.aestronglyMeasurable,
      integral_indicator_one measurableSet_Iic, cdf_eq_real]
  have hce : P[L | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun _ ↦ cdf (P.map Y) y := by
    simpa only [hEL] using
      condExp_indep_eq hY.comap_le hX.comap_le hL_meas.stronglyMeasurable hXY.symm
  refine hce.trans ?_
  filter_upwards [ae_cdf_comp_mem_Ioo hX.aemeasurable] with ω hω
  exact (Copula.firstPartial_indep_of_mem_Ioo hω
    ⟨cdf_nonneg (P.map Y) y, cdf_le_one (P.map Y) y⟩).symm

/-- Instantiation of `chatterjeeXi_eq_detteSiburgStoimenov` on independent atomless random
variables `(X, Y)`: both `chatterjeeXi P X Y` and `C.detteSiburgStoimenov` equal `0`. -/
theorem chatterjeeXi_eq_detteSiburgStoimenov_of_indepFun (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map X)] [NullSingletonClass (P.map Y)] :
    chatterjeeXi P X Y =
      (@sklarCopula (P.map fun ω ↦ (X ω, Y ω)) inferInstance
        (nullSingletonClass_fst_map_prodMk hX.aemeasurable hY.aemeasurable)
        (nullSingletonClass_snd_map_prodMk hX.aemeasurable hY.aemeasurable)).detteSiburgStoimenov ∧
      chatterjeeXi P X Y = 0 := by
  refine ⟨chatterjeeXi_eq_detteSiburgStoimenov P hX hY
    (.of_forall (condExp_indicator_Iic_ae_eq_firstPartial_of_indepFun P hXY hX hY)),
    hXY.chatterjeeXi_eq_zero hX hY⟩

/-- Sklar copula of the comonotonic diagonal pushforward `P.map (fun ω ↦ (X ω, X ω))` for atomless
`P.map X` is `Copula.frechetUpper`. -/
theorem sklarCopula_map_prodMk_self (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) [NullSingletonClass (P.map X)] :
    @sklarCopula (P.map fun ω ↦ (X ω, X ω)) inferInstance
      (nullSingletonClass_fst_map_prodMk hX hX)
      (nullSingletonClass_snd_map_prodMk hX hX) = Copula.frechetUpper := by
  let π := P.map fun ω ↦ (X ω, X ω)
  let _ : NullSingletonClass π.fst := nullSingletonClass_fst_map_prodMk hX hX
  let _ : NullSingletonClass π.snd := nullSingletonClass_snd_map_prodMk hX hX
  refine (eq_sklarCopula_of_jointCdf_eq π fun a b ↦ ?_).symm
  rw [jointCdf_def, map_measureReal_apply_of_aemeasurable (hX.prodMk hX)
      (measurableSet_Iic.prod measurableSet_Iic),
    Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit,
    Measure.fst_map_prodMk₀ hX hX, Measure.snd_map_prodMk₀ hX hX]
  have hpre : (fun ω ↦ (X ω, X ω)) ⁻¹' (Set.Iic a ×ˢ Set.Iic b) = X ⁻¹' Set.Iic (min a b) := by
    ext ω; simp [le_min_iff]
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hX measurableSet_Iic, ← cdf_eq_real]
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (monotone_cdf (P.map X) hab)]
  · rw [min_eq_right hba, min_eq_right (monotone_cdf (P.map X) hba)]

/-- Conditional CDF verification for the comonotonic pair `(X, X)` with atomless `P.map X`:
for `(P.map X)`-a.e. `y : ℝ`, `P[1_{X ≤ y} | σ(X)] =ᵐ[P] ∂₁ M(F_X(X), F_X(y))`. -/
theorem condExp_indicator_Iic_ae_eq_firstPartial_self (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) [NullSingletonClass (P.map X)] :
    ∀ᵐ y ∂(P.map X),
      P[fun ω ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (X ω) |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω ↦ (@sklarCopula (P.map fun ω ↦ (X ω, X ω)) inferInstance
          (nullSingletonClass_fst_map_prodMk hX.aemeasurable hX.aemeasurable)
          (nullSingletonClass_snd_map_prodMk hX.aemeasurable hX.aemeasurable)).firstPartial
          (cdf (P.map X) (X ω)) (cdf (P.map X) y) := by
  rw [sklarCopula_map_prodMk_self P hX.aemeasurable]
  have hae_y : ∀ᵐ y ∂(P.map X), cdf (P.map X) y ∈ Set.Ioo (0 : ℝ) 1 := by
    have hae_vol : ∀ᵐ v ∂volume.restrict (Set.Icc (0 : ℝ) 1), v ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    rw [← (P.map X).cdf_map_eq_volume_restrict] at hae_vol
    exact ae_of_ae_map (monotone_cdf (P.map X)).measurable.aemeasurable hae_vol
  filter_upwards [hae_y] with y hy
  let L : Ω → ℝ := fun ω ↦ (Set.Iic y).indicator (1 : ℝ → ℝ) (X ω)
  have hL_m : Measurable[MeasurableSpace.comap X inferInstance] L :=
    (measurable_const.indicator measurableSet_Iic).comp (comap_measurable X)
  have hL_int : Integrable L P := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((measurable_const.indicator measurableSet_Iic).comp hX).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    by_cases h : X ω ∈ Set.Iic y
    · simp [L, Set.indicator_of_mem h]
    · simp [L, Set.indicator_of_notMem h]
  rw [condExp_of_stronglyMeasurable hX.comap_le hL_m.stronglyMeasurable hL_int]
  have hae_ne : ∀ᵐ ω ∂P, cdf (P.map X) (X ω) ≠ cdf (P.map X) y := by
    have hU : AEMeasurable (cdf (P.map X) ∘ X) P :=
      (monotone_cdf (P.map X)).measurable.comp_aemeasurable hX.aemeasurable
    have hae_vol : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) 1), u ≠ cdf (P.map X) y := by
      rw [ae_iff]; simp only [not_not, Set.ofPred_eq_eq_singleton]
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton _)
    rw [← map_cdf_comp_eq_volume_Icc (P := P) hX.aemeasurable] at hae_vol
    exact ae_of_ae_map hU hae_vol
  filter_upwards [ae_cdf_comp_mem_Ioo hX.aemeasurable, hae_ne] with ω hω hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hxy : X ω < y := by
      by_contra hge
      exact hlt.not_ge (monotone_cdf (P.map X) (not_lt.mp hge))
    rw [Copula.firstPartial_frechetUpper_of_lt hω.1 hlt hy.2]
    simp [L, Set.mem_Iic, hxy.le]
  · have hyx : y < X ω := by
      by_contra hle
      exact hgt.not_ge (monotone_cdf (P.map X) (not_lt.mp hle))
    rw [Copula.firstPartial_frechetUpper_of_gt hy.1 hgt hω.2]
    simp [L, Set.mem_Iic, not_le.mpr hyx]

/-- Instantiation of `chatterjeeXi_eq_detteSiburgStoimenov` on the comonotonic pair `(X, X)` with
atomless `P.map X`: both `chatterjeeXi P X X` and `Copula.frechetUpper.detteSiburgStoimenov`
equal `1`. -/
theorem chatterjeeXi_self_eq_detteSiburgStoimenov_frechetUpper (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) [NullSingletonClass (P.map X)] :
    chatterjeeXi P X X = Copula.frechetUpper.detteSiburgStoimenov ∧
      chatterjeeXi P X X = 1 := by
  have hcoinc := chatterjeeXi_eq_detteSiburgStoimenov P hX hX
    (condExp_indicator_Iic_ae_eq_firstPartial_self P hX)
  rw [sklarCopula_map_prodMk_self P hX.aemeasurable] at hcoinc
  exact ⟨hcoinc, hcoinc.trans Copula.detteSiburgStoimenov_frechetUpper⟩

end CopulaCoincidence

end ProbabilityTheory

end

end

