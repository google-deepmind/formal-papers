module

public import PaperLib.Analysis.Sobolev.IntervalComplexH2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Complex Higher-Order Sobolev and Dual Spaces

This module develops reusable one-dimensional complex higher-order Sobolev spaces on `(-1, 1)`
(`H²`, `H₀²`, `H³`, `H³ ∩ H₀²`) along with Poincaré and supremum bounds, the complete complex
Hilbert spaces `H₀¹(-1, 1; ℂ)` and `H₀²(-1, 1; ℂ)`, and the dual Sobolev space `H⁻¹(-1, 1; ℂ)`
with canonical embeddings of `L²(-1, 1; ℂ)` and its distributional derivatives.

## Main declarations

* Higher-order Sobolev predicates & bounds: `IsInH2Interval`, `IsInH2ZeroInterval`,
  `IsInH3Interval`, `IsInH3ZeroInterval`, `integral_deriv2_mul_star_of_h1Zero`,
  `integral_deriv3_mul_star_of_h1Zero`, `norm_sq_le_half_integral_deriv_sq_of_h1Zero`,
  `norm_sq_le_two_mul_integral_deriv_sq_of_h1Zero`,
  `integral_norm_sq_le_integral_deriv_sq_of_h1Zero`,
  `integral_norm_sq_le_four_mul_integral_deriv_sq_of_h1Zero`,
  `norm_sq_derivWithin_le_two_mul_integral_deriv2_sq_of_h2Zero`,
  `integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero`,
  `integral_norm_sq_le_integral_deriv2_sq_of_h2Zero`.
* Hilbert spaces & dual: `H1ZeroComplex`, `h1ZeroToL2`, `h1ZeroToL2_injective`,
  `h1ZeroComplex_norm_sq_apply`, `H2ZeroComplex`, `h2ZeroToL2`, `h2ZeroToL2_injective`,
  `h2ZeroComplex_norm_sq_apply`, `HMinusOneComplex`, `h2ZeroToH1ZeroL`, `l2ToHMinusOne`,
  `norm_l2ToHMinusOne_le`, `derivL2ToHMinusOne`, `norm_derivL2ToHMinusOne_le`.

## References

* Jie Shen, Tao Tang, and Li-Lian Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer, 2011 (`DOI: 10.1007/978-3-540-71041-7`).
* Jacques-Louis Lions and Enrico Magenes, *Non-Homogeneous Boundary Value Problems and
  Applications*, Springer, 1973 (`DOI: 10.1007/978-3-642-65393-3`).
* Jie Shen, *Efficient Spectral-Galerkin Method I. Direct Solvers of Second- and Fourth-Order
  Equations Using Legendre Polynomials*, SIAM Journal on Scientific Computing, 1994
  (`DOI: 10.1137/0915089`).
* Roger Peyret, *Spectral Methods for Incompressible Viscous Flow*, Springer, 2002
  (`DOI: 10.1007/978-1-4757-6557-1`).
-/

public section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology InnerProductSpace

namespace TauCeti.PDE.ChannelStokes

/-! ### Private analytic helpers on `(-1, 1)` -/

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev O1 : Set ℝ := Set.Ioo (-1 : ℝ) 1

private abbrev L2O1 : Type := MeasureTheory.Lp ℂ 2 (volume.restrict O1)

private lemma neg_one_lt_one : (-1 : ℝ) < 1 := by norm_num

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma uniqueDiffOn_I1 : UniqueDiffOn ℝ I1 := uniqueDiffOn_Icc neg_one_lt_one

private lemma derivWithin_I1_eq_deriv_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    derivWithin u I1 y = deriv u y :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_I1_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    deriv (derivWithin u I1) y = deriv (deriv u) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦ derivWithin_I1_eq_deriv_of_mem ht

private lemma deriv2Within_I1_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    derivWithin (derivWithin u I1) I1 y = deriv (deriv u) y := by
  rw [derivWithin_I1_eq_deriv_of_mem hy, deriv_derivWithin_I1_eq_deriv2_of_mem hy]

private lemma deriv3Within_I1_eq_deriv3_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    deriv (derivWithin (derivWithin u I1) I1) y = deriv (deriv (deriv u)) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦
      deriv2Within_I1_eq_deriv2_of_mem ht

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ y ∈ O1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : f =ᵐ[volume.restrict O1] g) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma integrable_norm_sq_of_isInL2 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf).2

private lemma intervalIntegrable_mul_of_isInL2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    IntervalIntegrable (fun y ↦ f y * g y) volume (-1) 1 := by
  simpa only [star_star] using
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval neg_one_le_one hf hg.star

private lemma intervalIntegral_star_eq (f : ℝ → ℂ) :
    ∫ y in (-1 : ℝ)..1, star (f y) = star (∫ y in (-1 : ℝ)..1, f y) := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, Complex.star_def, integral_conj]

private noncomputable def toL2O1 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) : L2O1 :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

private lemma toL2O1_coeFn {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    (toL2O1 hf : ℝ → ℂ) =ᵐ[volume.restrict O1] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

private lemma l2O1_inner_eq_intervalIntegral {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict O1)) (hg : MemLp g 2 (volume.restrict O1)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (f y) * g y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y hfy hgy
  rw [hfy, hgy, RCLike.inner_apply', Complex.star_def]

private lemma toL2O1_inner {f g : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ⟪toL2O1 hf, toL2O1 hg⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (f y) * g y :=
  l2O1_inner_eq_intervalIntegral (TauCeti.isInL2Interval_iff.1 hf) (TauCeti.isInL2Interval_iff.1 hg)

private lemma toL2O1_norm_sq {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖toL2O1 hf‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (toL2O1 hf), toL2O1_inner]
  have heq : (fun y ↦ star (f y) * f y) = fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ) := funext fun y ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [heq, intervalIntegral.integral_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

private lemma norm_integral_mul_le_l2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ‖∫ y in (-1 : ℝ)..1, f y * g y‖ ≤
      Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (toL2O1 hf.star) (toL2O1 hg)
  rw [toL2O1_inner] at h1; simp only [star_star] at h1
  have hn1 : ‖toL2O1 hf.star‖ = Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), toL2O1_norm_sq]; simp only [norm_star]
  have hn2 : ‖toL2O1 hg‖ = Real.sqrt (∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), toL2O1_norm_sq]
  rwa [hn1, hn2] at h1

private lemma hasDerivWithinAt_star {u : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (hu : HasDerivWithinAt u d I1 t) :
    HasDerivWithinAt (fun y ↦ Star.star (u y)) (Star.star d) I1 t := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t hu

private lemma deriv_ofReal_id (y : ℝ) : deriv (fun t : ℝ ↦ (t : ℂ)) y = 1 := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, id_eq, Complex.ofReal_one] using
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv

/-! ### Higher-order 1D complex Sobolev spaces `H²`, `H²₀`, `H³`, `H³₀` on `(-1, 1)` -/

section HigherSobolev

variable {u v : ℝ → ℂ}

/-- Membership predicate for `H²(-1, 1; ℂ)`, specialized from `MeasureTheory.IsInH2Interval`. -/
abbrev IsInH2Interval (u : ℝ → ℂ) : Prop :=
  MeasureTheory.IsInH2Interval (-1) 1 u

theorem isInH2Interval_def (u : ℝ → ℂ) :
    IsInH2Interval u = (TauCeti.IsInH1Interval (-1) 1 u ∧
      TauCeti.IsInH1Interval (-1) 1 (derivWithin u (Set.Icc (-1) 1))) :=
  propext (MeasureTheory.isInH2Interval_iff_isInH1Interval_derivWithin neg_one_lt_one)

theorem isInH2Interval_iff :
    IsInH2Interval u ↔ TauCeti.IsInH1Interval (-1) 1 u ∧
      TauCeti.IsInH1Interval (-1) 1 (derivWithin u (Set.Icc (-1) 1)) :=
  MeasureTheory.isInH2Interval_iff_isInH1Interval_derivWithin neg_one_lt_one

theorem IsInH2Interval.isInH1Interval (hu : IsInH2Interval u) :
    TauCeti.IsInH1Interval (-1) 1 u :=
  MeasureTheory.IsInH2Interval.isInH1Interval hu

theorem IsInH2Interval.isInH1Interval_derivWithin (hu : IsInH2Interval u) :
    TauCeti.IsInH1Interval (-1) 1 (derivWithin u (Set.Icc (-1) 1)) :=
  MeasureTheory.IsInH2Interval.isInH1Interval_derivWithin neg_one_lt_one hu

/-- Every `u ∈ H²(-1, 1; ℂ)` has a continuous within-interval derivative on `Icc (-1) 1`. -/
theorem IsInH2Interval.hasDerivWithinAt (hu : IsInH2Interval u) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivWithinAt u (derivWithin u (Set.Icc (-1) 1) t) (Set.Icc (-1) 1) t :=
  MeasureTheory.IsInH2Interval.hasDerivWithinAt_derivWithin neg_one_lt_one hu ht

/-- For `u ∈ H²(-1, 1; ℂ)`, `deriv (deriv u)` belongs to `L²(-1, 1; ℂ)`. -/
theorem IsInH2Interval.isInL2Interval_deriv2 (hu : IsInH2Interval u) :
    TauCeti.IsInL2Interval (-1) 1 (deriv (deriv u)) :=
  MeasureTheory.IsInH2Interval.isInL2Interval_deriv2 hu

/-- Constructor for `H²(-1, 1; ℂ)` from `u ∈ H¹` and `g ∈ H¹` agreeing with `deriv u` a.e. -/
theorem isInH2Interval_of_deriv_ae_eq {g : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hg : TauCeti.IsInH1Interval (-1) 1 g)
    (hae : g =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv u) :
    IsInH2Interval u ∧ EqOn (derivWithin u (Set.Icc (-1) 1)) g (Set.Icc (-1) 1) :=
  MeasureTheory.isInH2Interval_of_deriv_ae_eq neg_one_lt_one hu hg hae

theorem IsInH2Interval.congr_on_Icc (hu : IsInH2Interval u)
    (huv : EqOn u v (Set.Icc (-1 : ℝ) 1)) : IsInH2Interval v :=
  MeasureTheory.IsInH2Interval.congr_on_Icc hu huv

theorem isInH2Interval_zero : IsInH2Interval 0 :=
  MeasureTheory.isInH2Interval_zero (-1) 1

theorem isInH2Interval_const (c : ℂ) : IsInH2Interval (fun _ ↦ c) :=
  MeasureTheory.isInH2Interval_const (-1) 1 c

theorem IsInH2Interval.add (hu : IsInH2Interval u) (hv : IsInH2Interval v) :
    IsInH2Interval (u + v) :=
  MeasureTheory.IsInH2Interval.add hu hv

theorem IsInH2Interval.neg (hu : IsInH2Interval u) : IsInH2Interval (-u) :=
  MeasureTheory.IsInH2Interval.neg hu

theorem IsInH2Interval.sub (hu : IsInH2Interval u) (hv : IsInH2Interval v) :
    IsInH2Interval (u - v) :=
  MeasureTheory.IsInH2Interval.sub hu hv

theorem IsInH2Interval.const_smul (hu : IsInH2Interval u) (c : ℂ) : IsInH2Interval (c • u) :=
  MeasureTheory.IsInH2Interval.const_smul hu c

theorem IsInH2Interval.star (hu : IsInH2Interval u) :
    IsInH2Interval (fun y ↦ Star.star (u y)) :=
  MeasureTheory.IsInH2Interval.star hu

theorem isInH2Interval_of_contDiffOn (hu : ContDiffOn ℝ 2 u (Set.Icc (-1 : ℝ) 1)) :
    IsInH2Interval u :=
  MeasureTheory.isInH2Interval_of_contDiffOn hu

theorem isInH2Interval_of_contDiff (hu : ContDiff ℝ 2 u) : IsInH2Interval u :=
  MeasureTheory.isInH2Interval_of_contDiff hu

/-- Membership predicate for the clamped Sobolev space `H₀²(-1, 1; ℂ)`. -/
@[expose] def IsInH2ZeroInterval (u : ℝ → ℂ) : Prop :=
  IsInH2Interval u ∧ u (-1) = 0 ∧ u 1 = 0 ∧
    derivWithin u (Set.Icc (-1) 1) (-1) = 0 ∧ derivWithin u (Set.Icc (-1) 1) 1 = 0

theorem isInH2ZeroInterval_def (u : ℝ → ℂ) :
    IsInH2ZeroInterval u = (IsInH2Interval u ∧ u (-1) = 0 ∧ u 1 = 0 ∧
      derivWithin u (Set.Icc (-1) 1) (-1) = 0 ∧ derivWithin u (Set.Icc (-1) 1) 1 = 0) := by rfl

@[simp, grind =] theorem isInH2ZeroInterval_iff :
    IsInH2ZeroInterval u ↔ IsInH2Interval u ∧ u (-1) = 0 ∧ u 1 = 0 ∧
      derivWithin u (Set.Icc (-1) 1) (-1) = 0 ∧ derivWithin u (Set.Icc (-1) 1) 1 = 0 := by rfl

theorem IsInH2ZeroInterval.isInH2Interval (hu : IsInH2ZeroInterval u) : IsInH2Interval u := hu.1

theorem IsInH2ZeroInterval.isInH1ZeroInterval (hu : IsInH2ZeroInterval u) :
    TauCeti.IsInH1ZeroInterval (-1) 1 u :=
  TauCeti.isInH1ZeroInterval_iff.2 ⟨hu.1.isInH1Interval, hu.2.1, hu.2.2.1⟩

theorem IsInH2ZeroInterval.isInH1ZeroInterval_derivWithin (hu : IsInH2ZeroInterval u) :
    TauCeti.IsInH1ZeroInterval (-1) 1 (derivWithin u (Set.Icc (-1) 1)) :=
  TauCeti.isInH1ZeroInterval_iff.2 ⟨hu.1.isInH1Interval_derivWithin, hu.2.2.2.1, hu.2.2.2.2⟩

theorem isInH2ZeroInterval_zero : IsInH2ZeroInterval 0 :=
  ⟨isInH2Interval_zero, rfl, rfl,
    congr_fun (derivWithin_const I1 (0 : ℂ)) (-1), congr_fun (derivWithin_const I1 (0 : ℂ)) 1⟩

theorem IsInH2ZeroInterval.add (hu : IsInH2ZeroInterval u) (hv : IsInH2ZeroInterval v) :
    IsInH2ZeroInterval (u + v) := by
  have hd : ∀ t ∈ I1, derivWithin (u + v) I1 t = derivWithin u I1 t + derivWithin v I1 t :=
    fun t ht ↦ ((hu.1.hasDerivWithinAt ht).add (hv.1.hasDerivWithinAt ht)).derivWithin
      (uniqueDiffOn_I1 t ht)
  exact ⟨hu.1.add hv.1, by simp [hu.2.1, hv.2.1], by simp [hu.2.2.1, hv.2.2.1],
    by rw [hd (-1) ⟨le_rfl, neg_one_le_one⟩, hu.2.2.2.1, hv.2.2.2.1, add_zero],
    by rw [hd 1 ⟨neg_one_le_one, le_rfl⟩, hu.2.2.2.2, hv.2.2.2.2, add_zero]⟩

theorem IsInH2ZeroInterval.neg (hu : IsInH2ZeroInterval u) : IsInH2ZeroInterval (-u) := by
  have hd : ∀ t ∈ I1, derivWithin (-u) I1 t = -derivWithin u I1 t := fun t ht ↦
    (hu.1.hasDerivWithinAt ht).neg.derivWithin (uniqueDiffOn_I1 t ht)
  exact ⟨hu.1.neg, by simp [hu.2.1], by simp [hu.2.2.1],
    by rw [hd (-1) ⟨le_rfl, neg_one_le_one⟩, hu.2.2.2.1, neg_zero],
    by rw [hd 1 ⟨neg_one_le_one, le_rfl⟩, hu.2.2.2.2, neg_zero]⟩

theorem IsInH2ZeroInterval.sub (hu : IsInH2ZeroInterval u) (hv : IsInH2ZeroInterval v) :
    IsInH2ZeroInterval (u - v) := by simpa only [sub_eq_add_neg] using hu.add hv.neg

theorem IsInH2ZeroInterval.const_smul (hu : IsInH2ZeroInterval u) (c : ℂ) :
    IsInH2ZeroInterval (c • u) := by
  have hd : ∀ t ∈ I1, derivWithin (c • u) I1 t = c • derivWithin u I1 t := fun t ht ↦
    ((hu.1.hasDerivWithinAt ht).const_smul c).derivWithin (uniqueDiffOn_I1 t ht)
  exact ⟨hu.1.const_smul c, by simp [hu.2.1], by simp [hu.2.2.1],
    by rw [hd (-1) ⟨le_rfl, neg_one_le_one⟩, hu.2.2.2.1, smul_zero],
    by rw [hd 1 ⟨neg_one_le_one, le_rfl⟩, hu.2.2.2.2, smul_zero]⟩

theorem IsInH2ZeroInterval.star (hu : IsInH2ZeroInterval u) :
    IsInH2ZeroInterval (fun y ↦ Star.star (u y)) := by
  have hd : ∀ t ∈ I1, derivWithin (fun y ↦ Star.star (u y)) I1 t = Star.star (derivWithin u I1 t) :=
    fun t ht ↦ (hasDerivWithinAt_star (hu.1.hasDerivWithinAt ht)).derivWithin (uniqueDiffOn_I1 t ht)
  exact ⟨hu.1.star, by simp [hu.2.1], by simp [hu.2.2.1],
    by rw [hd (-1) ⟨le_rfl, neg_one_le_one⟩, hu.2.2.2.1, star_zero],
    by rw [hd 1 ⟨neg_one_le_one, le_rfl⟩, hu.2.2.2.2, star_zero]⟩

/-- Membership predicate for `H³(-1, 1; ℂ)`, specialized from `MeasureTheory.IsInH3Interval`. -/
abbrev IsInH3Interval (u : ℝ → ℂ) : Prop :=
  MeasureTheory.IsInH3Interval (-1) 1 u

theorem isInH3Interval_def (u : ℝ → ℂ) :
    IsInH3Interval u = (IsInH2Interval u ∧
      TauCeti.IsInH1Interval (-1) 1
        (derivWithin (derivWithin u (Set.Icc (-1) 1)) (Set.Icc (-1) 1))) :=
  propext (MeasureTheory.isInH3Interval_iff_isInH2Interval_derivWithin neg_one_lt_one)

theorem isInH3Interval_iff :
    IsInH3Interval u ↔ IsInH2Interval u ∧
      TauCeti.IsInH1Interval (-1) 1
        (derivWithin (derivWithin u (Set.Icc (-1) 1)) (Set.Icc (-1) 1)) :=
  MeasureTheory.isInH3Interval_iff_isInH2Interval_derivWithin neg_one_lt_one

theorem IsInH3Interval.isInH2Interval (hu : IsInH3Interval u) : IsInH2Interval u :=
  MeasureTheory.IsInH3Interval.isInH2Interval hu

theorem IsInH3Interval.isInH2Interval_derivWithin (hu : IsInH3Interval u) :
    IsInH2Interval (derivWithin u (Set.Icc (-1) 1)) :=
  MeasureTheory.IsInH3Interval.isInH2Interval_derivWithin neg_one_lt_one hu

theorem isInH3Interval_zero : IsInH3Interval 0 :=
  MeasureTheory.isInH3Interval_zero (-1) 1

theorem IsInH3Interval.add (hu : IsInH3Interval u) (hv : IsInH3Interval v) :
    IsInH3Interval (u + v) :=
  MeasureTheory.IsInH3Interval.add hu hv

theorem IsInH3Interval.neg (hu : IsInH3Interval u) : IsInH3Interval (-u) :=
  MeasureTheory.IsInH3Interval.neg hu

theorem IsInH3Interval.sub (hu : IsInH3Interval u) (hv : IsInH3Interval v) :
    IsInH3Interval (u - v) :=
  MeasureTheory.IsInH3Interval.sub hu hv

theorem IsInH3Interval.const_smul (hu : IsInH3Interval u) (c : ℂ) : IsInH3Interval (c • u) :=
  MeasureTheory.IsInH3Interval.const_smul hu c

theorem IsInH3Interval.star (hu : IsInH3Interval u) :
    IsInH3Interval (fun y ↦ Star.star (u y)) :=
  MeasureTheory.IsInH3Interval.star hu

theorem isInH3Interval_of_contDiffOn (hu : ContDiffOn ℝ 3 u (Set.Icc (-1 : ℝ) 1)) :
    IsInH3Interval u :=
  MeasureTheory.isInH3Interval_of_contDiffOn hu

theorem isInH3Interval_of_contDiff (hu : ContDiff ℝ 3 u) : IsInH3Interval u :=
  MeasureTheory.isInH3Interval_of_contDiff hu

/-- Constructor for `H³(-1, 1; ℂ)` from `u ∈ H²` and `g ∈ H¹` agreeing with `u''` a.e. -/
theorem isInH3Interval_of_deriv2_ae_eq {g : ℝ → ℂ}
    (hu : IsInH2Interval u) (hg : TauCeti.IsInH1Interval (-1) 1 g)
    (hae : g =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv (deriv u)) : IsInH3Interval u :=
  MeasureTheory.isInH3Interval_of_deriv2_ae_eq neg_one_lt_one hu hg hae

/-- Membership predicate for `H³(-1, 1; ℂ) ∩ H₀²(-1, 1; ℂ)`. -/
@[expose] def IsInH3ZeroInterval (u : ℝ → ℂ) : Prop := IsInH3Interval u ∧ IsInH2ZeroInterval u

theorem isInH3ZeroInterval_def (u : ℝ → ℂ) :
    IsInH3ZeroInterval u = (IsInH3Interval u ∧ IsInH2ZeroInterval u) := by rfl

@[simp, grind =] theorem isInH3ZeroInterval_iff :
    IsInH3ZeroInterval u ↔ IsInH3Interval u ∧ IsInH2ZeroInterval u := by rfl

theorem isInH3ZeroInterval_zero : IsInH3ZeroInterval 0 :=
  ⟨isInH3Interval_zero, isInH2ZeroInterval_zero⟩

theorem IsInH3ZeroInterval.add (hu : IsInH3ZeroInterval u) (hv : IsInH3ZeroInterval v) :
    IsInH3ZeroInterval (u + v) := ⟨hu.1.add hv.1, hu.2.add hv.2⟩

theorem IsInH3ZeroInterval.neg (hu : IsInH3ZeroInterval u) : IsInH3ZeroInterval (-u) :=
  ⟨hu.1.neg, hu.2.neg⟩

theorem IsInH3ZeroInterval.sub (hu : IsInH3ZeroInterval u) (hv : IsInH3ZeroInterval v) :
    IsInH3ZeroInterval (u - v) := ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

theorem IsInH3ZeroInterval.const_smul (hu : IsInH3ZeroInterval u) (c : ℂ) :
    IsInH3ZeroInterval (c • u) := ⟨hu.1.const_smul c, hu.2.const_smul c⟩

theorem IsInH3ZeroInterval.star (hu : IsInH3ZeroInterval u) :
    IsInH3ZeroInterval (fun y ↦ Star.star (u y)) := ⟨hu.1.star, hu.2.star⟩

/-- Second-order sesquilinear IBP for `u ∈ H²(-1, 1; ℂ)` and `v ∈ H₀¹(-1, 1; ℂ)`. -/
theorem integral_deriv2_mul_star_of_h1Zero (hu : IsInH2Interval u)
    (hv : TauCeti.IsInH1ZeroInterval (-1) 1 v) :
    ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * star (v y) =
      -∫ y in (-1 : ℝ)..1, deriv u y * star (deriv v y) := by
  have h1 := TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one
    hu.isInH1Interval_derivWithin hv
  rw [intervalIntegral_congr_Ioo fun y hy ↦ by rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hy], h1]
  congr 1; exact intervalIntegral_congr_Ioo fun y hy ↦ by rw [derivWithin_I1_eq_deriv_of_mem hy]

/-- Third-order sesquilinear IBP for `u ∈ H³(-1, 1; ℂ)` and `v ∈ H₀¹(-1, 1; ℂ)`. -/
theorem integral_deriv3_mul_star_of_h1Zero (hu : IsInH3Interval u)
    (hv : TauCeti.IsInH1ZeroInterval (-1) 1 v) :
    ∫ y in (-1 : ℝ)..1, deriv (deriv (deriv u)) y * star (v y) =
      -∫ y in (-1 : ℝ)..1, deriv (deriv u) y * star (deriv v y) := by
  have h1 := TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one
    hu.isInH2Interval_derivWithin.isInH1Interval_derivWithin hv
  rw [intervalIntegral_congr_Ioo fun y hy ↦ by rw [← deriv3Within_I1_eq_deriv3_of_mem hy], h1]
  congr 1; exact intervalIntegral_congr_Ioo fun y hy ↦ by rw [deriv2Within_I1_eq_deriv2_of_mem hy]

/-- Sharp 1D supremum bound for `H₀¹(-1, 1; ℂ)`: `‖u y‖ ^ 2 ≤ (1 / 2) * ∫_{-1}^1 ‖deriv u‖ ^ 2`. -/
theorem norm_sq_le_half_integral_deriv_sq_of_h1Zero (hu : TauCeti.IsInH1ZeroInterval (-1) 1 u)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖u y‖ ^ 2 ≤ (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, ‖deriv u t‖ ^ 2 := by
  have hint := (hu.isInH1Interval.intervalIntegrable_deriv neg_one_le_one).norm
  have hL : ‖u y‖ ≤ ∫ t in (-1 : ℝ)..y, ‖deriv u t‖ := by
    have hftc := hu.isInH1Interval.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩ hy
    rw [hu.left_eq_zero, sub_zero] at hftc
    rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hy.1
  have hR : ‖u y‖ ≤ ∫ t in y..1, ‖deriv u t‖ := by
    have hftc := hu.isInH1Interval.integral_deriv_eq_sub hy ⟨neg_one_le_one, le_rfl⟩
    rw [hu.right_eq_zero, zero_sub] at hftc
    rw [← norm_neg, ← hftc]; exact intervalIntegral.norm_integral_le_integral_norm hy.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (by
      rw [uIcc_of_le hy.1, uIcc_of_le neg_one_le_one]; exact Icc_subset_Icc_right hy.2))
    (hint.mono_set (by
      rw [uIcc_of_le hy.2, uIcc_of_le neg_one_le_one]; exact Icc_subset_Icc_left hy.1))
  have h1l2 : TauCeti.IsInL2Interval (-1) 1 (fun _ : ℝ ↦ (1 : ℂ)) :=
    TauCeti.isInL2Interval_of_continuousOn continuousOn_const
  have hgl2 : TauCeti.IsInL2Interval (-1) 1 (fun t : ℝ ↦ (‖deriv u t‖ : ℂ)) := by
    refine TauCeti.isInL2Interval_iff_integrableOn_norm_sq.2 ⟨?_, ?_⟩
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        hu.isInH1Interval.memLp_deriv.aestronglyMeasurable.norm
    · simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
        (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1
          (TauCeti.isInL2Interval_iff.2 hu.isInH1Interval.memLp_deriv)).2
  have hcs := norm_integral_mul_le_l2 h1l2 hgl2
  simp only [one_mul, norm_one, one_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const, smul_eq_mul,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, mul_one] at hcs
  rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ norm_nonneg _)]
    at hcs
  have hle : 2 * ‖u y‖ ≤ Real.sqrt 2 * Real.sqrt (∫ t in (-1 : ℝ)..1, ‖deriv u t‖ ^ 2) := by
    linarith
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * ‖u y‖) hle 2
  have hnn : 0 ≤ ∫ t in (-1 : ℝ)..1, ‖deriv u t‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hnn] at hsq
  linarith

/-- 1D supremum bound for `H₀¹(-1, 1; ℂ)`: `‖u y‖ ^ 2 ≤ 2 * ∫_{-1}^1 ‖deriv u‖ ^ 2`. -/
theorem norm_sq_le_two_mul_integral_deriv_sq_of_h1Zero (hu : TauCeti.IsInH1ZeroInterval (-1) 1 u)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖u y‖ ^ 2 ≤ 2 * ∫ t in (-1 : ℝ)..1, ‖deriv u t‖ ^ 2 := by
  have hnn : 0 ≤ ∫ t in (-1 : ℝ)..1, ‖deriv u t‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  linarith [norm_sq_le_half_integral_deriv_sq_of_h1Zero hu hy]

/-- Sharp 1D Poincaré inequality on `(-1, 1)` for `H₀¹(-1, 1; ℂ)`. -/
theorem integral_norm_sq_le_integral_deriv_sq_of_h1Zero (hu : TauCeti.IsInH1ZeroInterval (-1) 1 u) :
    ∫ y in (-1 : ℝ)..1, ‖u y‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv u y‖ ^ 2 := by
  have hle := intervalIntegral.integral_mono_on neg_one_le_one
    (integrable_norm_sq_of_isInL2 hu.isInH1Interval.isInL2Interval) intervalIntegrable_const
    fun y hy ↦ norm_sq_le_half_integral_deriv_sq_of_h1Zero hu hy
  simpa only [intervalIntegral.integral_const, smul_eq_mul,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, ← mul_assoc,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using hle

/-- 1D Poincaré inequality on `(-1, 1)` for `H₀¹(-1, 1; ℂ)`. -/
theorem integral_norm_sq_le_four_mul_integral_deriv_sq_of_h1Zero
    (hu : TauCeti.IsInH1ZeroInterval (-1) 1 u) :
    ∫ y in (-1 : ℝ)..1, ‖u y‖ ^ 2 ≤ 4 * ∫ y in (-1 : ℝ)..1, ‖deriv u y‖ ^ 2 := by
  have hnn : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv u y‖ ^ 2 :=
    intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
  linarith [integral_norm_sq_le_integral_deriv_sq_of_h1Zero hu]

/-- 1D first-derivative supremum bound for `H₀²(-1, 1; ℂ)`. -/
theorem norm_sq_derivWithin_le_two_mul_integral_deriv2_sq_of_h2Zero
    (hu : IsInH2ZeroInterval u) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    ‖derivWithin u (Set.Icc (-1) 1) y‖ ^ 2 ≤ 2 * ∫ t in (-1 : ℝ)..1, ‖deriv (deriv u) t‖ ^ 2 := by
  have h := norm_sq_le_two_mul_integral_deriv_sq_of_h1Zero hu.isInH1ZeroInterval_derivWithin hy
  have heq : ∫ t in (-1 : ℝ)..1, ‖deriv (derivWithin u I1) t‖ ^ 2 =
      ∫ t in (-1 : ℝ)..1, ‖deriv (deriv u) t‖ ^ 2 :=
    intervalIntegral_congr_Ioo fun t ht ↦ by rw [deriv_derivWithin_I1_eq_deriv2_of_mem ht]
  simpa only [heq] using h

/-- 1D Poincaré inequality for the first derivative of `u ∈ H₀²(-1, 1; ℂ)`. -/
theorem integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero (hu : IsInH2ZeroInterval u) :
    ∫ y in (-1 : ℝ)..1, ‖deriv u y‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv u) y‖ ^ 2 := by
  have h := integral_norm_sq_le_integral_deriv_sq_of_h1Zero hu.isInH1ZeroInterval_derivWithin
  have h1 : ∫ y in (-1 : ℝ)..1, ‖derivWithin u I1 y‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv u y‖ ^ 2 :=
    intervalIntegral_congr_Ioo fun y hy ↦ by rw [derivWithin_I1_eq_deriv_of_mem hy]
  have h2 : ∫ y in (-1 : ℝ)..1, ‖deriv (derivWithin u I1) y‖ ^ 2 =
      ∫ y in (-1 : ℝ)..1, ‖deriv (deriv u) y‖ ^ 2 :=
    intervalIntegral_congr_Ioo fun y hy ↦ by rw [deriv_derivWithin_I1_eq_deriv2_of_mem hy]
  simpa only [h1, h2] using h

/-- 1D second-order Poincaré inequality for `u ∈ H₀²(-1, 1; ℂ)`. -/
theorem integral_norm_sq_le_integral_deriv2_sq_of_h2Zero (hu : IsInH2ZeroInterval u) :
    ∫ y in (-1 : ℝ)..1, ‖u y‖ ^ 2 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv u) y‖ ^ 2 :=
  (integral_norm_sq_le_integral_deriv_sq_of_h1Zero hu.isInH1ZeroInterval).trans
    (integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero hu)

end HigherSobolev

/-! ### Hilbert spaces `H1ZeroComplex`, `H2ZeroComplex`, and dual `HMinusOneComplex` -/

section HilbertSpaces

private lemma deriv_add_ae_of_isInH1 {u v : ℝ → ℂ}
    (hu : TauCeti.IsInH1Interval (-1) 1 u) (hv : TauCeti.IsInH1Interval (-1) 1 v) :
    deriv (u + v) =ᵐ[volume.restrict O1] deriv u + deriv v := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one, hv.ae_hasDerivAt neg_one_le_one] with y hu' hv'
  intro hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).add (hv' hI)).deriv

private lemma deriv_smul_ae_of_isInH1 {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) (c : ℂ) :
    deriv (c • u) =ᵐ[volume.restrict O1] c • deriv u := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).const_smul c).deriv

private lemma deriv2_add_ae_of_isInH2 {u v : ℝ → ℂ}
    (hu : IsInH2Interval u) (hv : IsInH2Interval v) :
    deriv (deriv (u + v)) =ᵐ[volume.restrict O1] deriv (deriv u) + deriv (deriv v) := by
  have h3 : EqOn (derivWithin (u + v) I1) (derivWithin u I1 + derivWithin v I1) I1 := fun t ht ↦
    ((hu.hasDerivWithinAt ht).add (hv.hasDerivWithinAt ht)).derivWithin (uniqueDiffOn_I1 t ht)
  have h4 : deriv (derivWithin (u + v) I1) =ᵐ[volume.restrict O1]
      deriv (derivWithin u I1) + deriv (derivWithin v I1) :=
    (by rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ h3 (Ioo_subset_Icc_self ht)
      : deriv (derivWithin (u + v) I1) =ᵐ[volume.restrict O1]
          deriv (derivWithin u I1 + derivWithin v I1)).trans
        (deriv_add_ae_of_isInH1 hu.isInH1Interval_derivWithin hv.isInH1Interval_derivWithin)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h4 ⊢
  filter_upwards [h4] with y hy hyO
  simpa only [Pi.add_apply, deriv_derivWithin_I1_eq_deriv2_of_mem hyO] using hy hyO

private lemma deriv2_smul_ae_of_isInH2 {u : ℝ → ℂ} (hu : IsInH2Interval u) (c : ℂ) :
    deriv (deriv (c • u)) =ᵐ[volume.restrict O1] c • deriv (deriv u) := by
  have h3 : EqOn (derivWithin (c • u) I1) (c • derivWithin u I1) I1 := fun t ht ↦
    ((hu.hasDerivWithinAt ht).const_smul c).derivWithin (uniqueDiffOn_I1 t ht)
  have h4 : deriv (derivWithin (c • u) I1) =ᵐ[volume.restrict O1]
      c • deriv (derivWithin u I1) :=
    (by rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
          Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ h3 (Ioo_subset_Icc_self ht)
      : deriv (derivWithin (c • u) I1) =ᵐ[volume.restrict O1]
          deriv (c • derivWithin u I1)).trans
        (deriv_smul_ae_of_isInH1 hu.isInH1Interval_derivWithin c)
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h4 ⊢
  filter_upwards [h4] with y hy hyO
  simpa only [Pi.smul_apply, deriv_derivWithin_I1_eq_deriv2_of_mem hyO] using hy hyO

private lemma toL2O1_add_of_ae {f g h : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g)
    (hh : TauCeti.IsInL2Interval (-1) 1 h) (hae : h =ᵐ[volume.restrict O1] f + g) :
    toL2O1 hh = toL2O1 hf + toL2O1 hg := by
  apply MeasureTheory.Lp.ext
  filter_upwards [toL2O1_coeFn hh, MeasureTheory.Lp.coeFn_add (toL2O1 hf) (toL2O1 hg),
    toL2O1_coeFn hf, toL2O1_coeFn hg, hae] with y h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]; exact h5

private lemma toL2O1_smul_of_ae {f h : ℝ → ℂ} (c : ℂ)
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hh : TauCeti.IsInL2Interval (-1) 1 h)
    (hae : h =ᵐ[volume.restrict O1] c • f) : toL2O1 hh = c • toL2O1 hf := by
  apply MeasureTheory.Lp.ext
  filter_upwards [toL2O1_coeFn hh, MeasureTheory.Lp.coeFn_smul c (toL2O1 hf),
    toL2O1_coeFn hf, hae] with y h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]; exact h4

/-- Complex Hilbert space `H₀¹(-1, 1; ℂ)` of zero-extended functions on `(-1, 1)`. -/
@[ext] structure H1ZeroComplex : Type where
  /-- Underlying zero-extended function `ℝ → ℂ`. -/
  val : ℝ → ℂ
  /-- `H₀¹(-1, 1; ℂ)` membership. -/
  isInH1Zero : TauCeti.IsInH1ZeroInterval (-1) 1 val
  /-- Vanishing outside `[-1, 1]`. -/
  eq_zero_of_notMem : ∀ y, y ∉ Set.Icc (-1 : ℝ) 1 → val y = 0

instance instZeroH1ZeroComplex : Zero H1ZeroComplex :=
  ⟨⟨0, TauCeti.isInH1ZeroInterval_zero (-1) 1, fun _ _ ↦ rfl⟩⟩

instance instAddH1ZeroComplex : Add H1ZeroComplex :=
  ⟨fun u v ↦ ⟨u.val +
      v.val, u.isInH1Zero.add v.isInH1Zero, fun y hy ↦ by simp [u.eq_zero_of_notMem y hy,
          v.eq_zero_of_notMem y hy]⟩⟩

instance instNegH1ZeroComplex : Neg H1ZeroComplex :=
  ⟨fun u ↦ ⟨-u.val, u.isInH1Zero.neg, fun y hy ↦ by simp [u.eq_zero_of_notMem y hy]⟩⟩

instance instSubH1ZeroComplex : Sub H1ZeroComplex :=
  ⟨fun u v ↦ ⟨u.val -
      v.val, u.isInH1Zero.sub v.isInH1Zero, fun y hy ↦ by simp [u.eq_zero_of_notMem y hy,
          v.eq_zero_of_notMem y hy]⟩⟩

instance instAddCommGroupH1ZeroComplex : AddCommGroup H1ZeroComplex where
  add_assoc _ _ _ := H1ZeroComplex.ext (add_assoc _ _ _)
  zero_add _ := H1ZeroComplex.ext (zero_add _)
  add_zero _ := H1ZeroComplex.ext (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := H1ZeroComplex.ext (neg_add_cancel _)
  add_comm _ _ := H1ZeroComplex.ext (add_comm _ _)
  sub_eq_add_neg _ _ := H1ZeroComplex.ext (sub_eq_add_neg _ _)

instance instModuleH1ZeroComplex : Module ℂ H1ZeroComplex where
  smul c u := ⟨c • u.val, u.isInH1Zero.const_smul c, fun y hy ↦ by simp [u.eq_zero_of_notMem y hy]⟩
  one_smul _ := H1ZeroComplex.ext (one_smul _ _)
  mul_smul _ _ _ := H1ZeroComplex.ext (mul_smul _ _ _)
  smul_zero _ := H1ZeroComplex.ext (smul_zero _)
  smul_add _ _ _ := H1ZeroComplex.ext (smul_add _ _ _)
  add_smul _ _ _ := H1ZeroComplex.ext (add_smul _ _ _)
  zero_smul _ := H1ZeroComplex.ext (zero_smul _ _)

/-- Canonical isometric embedding `H1ZeroComplex →ₗ[ℂ] L²(-1, 1; ℂ)` taking `u ↦ deriv u`. -/
@[expose] noncomputable def h1ZeroToL2 :
    H1ZeroComplex →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) where
  toFun u := u.isInH1Zero.isInH1Interval.memLp_deriv.toLp (deriv u.val)
  map_add' u v := by
    exact toL2O1_add_of_ae (TauCeti.isInL2Interval_iff.2 u.isInH1Zero.isInH1Interval.memLp_deriv)
      (TauCeti.isInL2Interval_iff.2 v.isInH1Zero.isInH1Interval.memLp_deriv)
      (TauCeti.isInL2Interval_iff.2 (u + v).isInH1Zero.isInH1Interval.memLp_deriv)
      (deriv_add_ae_of_isInH1 u.isInH1Zero.isInH1Interval v.isInH1Zero.isInH1Interval)
  map_smul' c u := by
    exact toL2O1_smul_of_ae c (TauCeti.isInL2Interval_iff.2 u.isInH1Zero.isInH1Interval.memLp_deriv)
      (TauCeti.isInL2Interval_iff.2 (c • u).isInH1Zero.isInH1Interval.memLp_deriv)
      (deriv_smul_ae_of_isInH1 u.isInH1Zero.isInH1Interval c)

/-- Injectivity of `h1ZeroToL2`. -/
theorem h1ZeroToL2_injective : Function.Injective h1ZeroToL2 := by
  intro u v huv
  have hsub : h1ZeroToL2 (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h0 : ∫ t in (-1 : ℝ)..1, ‖deriv (u - v).val t‖ ^ 2 = 0 := by
    rw [← toL2O1_norm_sq (TauCeti.isInL2Interval_iff.2 (u -
        v).isInH1Zero.isInH1Interval.memLp_deriv)]
    change ‖h1ZeroToL2 (u - v)‖ ^ 2 = 0; rw [hsub, norm_zero, zero_pow two_ne_zero]
  ext y; by_cases hy : y ∈ I1
  · have hle := norm_sq_le_half_integral_deriv_sq_of_h1Zero (u - v).isInH1Zero hy
    rw [h0, mul_zero] at hle
    have hnorm : ‖u.val y - v.val y‖ = 0 := by
      change ‖u.val y - v.val y‖ ^ 2 ≤ 0 at hle; nlinarith [norm_nonneg (u.val y - v.val y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  · rw [u.eq_zero_of_notMem y hy, v.eq_zero_of_notMem y hy]

noncomputable instance instNormedAddCommGroupH1ZeroComplex :
    NormedAddCommGroup H1ZeroComplex :=
  NormedAddCommGroup.induced H1ZeroComplex
    (MeasureTheory.Lp ℂ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    h1ZeroToL2.toAddMonoidHom h1ZeroToL2_injective

noncomputable instance instInnerProductSpaceH1ZeroComplex :
    InnerProductSpace ℂ H1ZeroComplex :=
  { (inferInstance : Module ℂ H1ZeroComplex) with
    norm_smul_le := fun c u ↦ by
      change ‖h1ZeroToL2 (c • u)‖ ≤ ‖c‖ * ‖h1ZeroToL2 u‖; rw [map_smul, norm_smul]
    inner := fun u v ↦ ∫ y in (-1 : ℝ)..1, star (deriv u.val y) * deriv v.val y
    norm_sq_eq_re_inner := fun u ↦ by
      change ‖h1ZeroToL2 u‖ ^ 2 = _
      rw [← toL2O1_inner (TauCeti.isInL2Interval_iff.2 u.isInH1Zero.isInH1Interval.memLp_deriv)
        (TauCeti.isInL2Interval_iff.2 u.isInH1Zero.isInH1Interval.memLp_deriv)]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (h1ZeroToL2 u)
    conj_inner_symm := fun u v ↦ by
      rw [← toL2O1_inner (TauCeti.isInL2Interval_iff.2 u.isInH1Zero.isInH1Interval.memLp_deriv)
        (TauCeti.isInL2Interval_iff.2 v.isInH1Zero.isInH1Interval.memLp_deriv),
        ← toL2O1_inner (TauCeti.isInL2Interval_iff.2 v.isInH1Zero.isInH1Interval.memLp_deriv)
        (TauCeti.isInL2Interval_iff.2 u.isInH1Zero.isInH1Interval.memLp_deriv)]
      exact inner_conj_symm (𝕜 := ℂ) _ _
    add_left := fun u v w ↦ by
      have h := inner_add_left (𝕜 := ℂ) (h1ZeroToL2 u) (h1ZeroToL2 v) (h1ZeroToL2 w)
      rw [← map_add] at h
      simpa only [h1ZeroToL2, LinearMap.coe_mk, AddHom.coe_mk,
        l2O1_inner_eq_intervalIntegral] using h
    smul_left := fun u v c ↦ by
      have h := inner_smul_left (𝕜 := ℂ) (h1ZeroToL2 u) (h1ZeroToL2 v) c
      rw [← map_smul] at h
      simpa only [h1ZeroToL2, LinearMap.coe_mk, AddHom.coe_mk,
        l2O1_inner_eq_intervalIntegral] using h }

@[simp] theorem h1ZeroComplex_inner_apply (u v : H1ZeroComplex) :
    ⟪u, v⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (deriv u.val y) * deriv v.val y := rfl

/-- The squared norm on `H1ZeroComplex` equals `∫_{-1}^1 ‖deriv u‖ ^ 2`. -/
theorem h1ZeroComplex_norm_sq_apply (u : H1ZeroComplex) :
    ‖u‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv u.val y‖ ^ 2 := by
  change ‖h1ZeroToL2 u‖ ^ 2 = _
  exact toL2O1_norm_sq (TauCeti.isInL2Interval_iff.2 u.isInH1Zero.isInH1Interval.memLp_deriv)

private lemma constOne_isInL2 : TauCeti.IsInL2Interval (-1) 1 (fun _ : ℝ ↦ (1 : ℂ)) :=
  TauCeti.isInL2Interval_of_continuousOn continuousOn_const

private lemma coord_isInL2 : TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
  TauCeti.isInL2Interval_of_continuousOn Complex.continuous_ofReal.continuousOn

private noncomputable def constOneL2 : L2O1 := toL2O1 constOne_isInL2

private noncomputable def coordL2 : L2O1 := toL2O1 coord_isInL2

private lemma inner_constOneL2_eq (g : L2O1) : ⟪constOneL2, g⟫_ℂ = ∫ y in (-1 : ℝ)..1, g y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [toL2O1_coeFn constOne_isInL2] with y hy
  rw [constOneL2, hy, RCLike.inner_apply', map_one, one_mul]

private lemma inner_coordL2_eq (g : L2O1) :
    ⟪coordL2, g⟫_ℂ = ∫ y in (-1 : ℝ)..1, (y : ℂ) * g y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [toL2O1_coeFn coord_isInL2] with y hy
  rw [coordL2, hy, RCLike.inner_apply', Complex.conj_ofReal]

private lemma exists_h1Zero_of_integral_eq_zero {g : ℝ → ℂ}
    (hg : TauCeti.IsInL2Interval (-1) 1 g) (hint : ∫ y in (-1 : ℝ)..1, g y = 0) :
    ∃ u : H1ZeroComplex, deriv u.val =ᵐ[volume.restrict O1] g := by
  classical
  let u : ℝ → ℂ := fun y ↦ if y ∈ I1 then ∫ t in (-1 : ℝ)..y, g t else 0
  have hu_cont : ContinuousOn u I1 := by
    have hgIcc : IntegrableOn g (uIcc (-1 : ℝ) 1) volume := by
      rw [uIcc_of_le neg_one_le_one, integrableOn_Icc_iff_integrableOn_Ioo]; exact hg.integrableOn
    have hc := intervalIntegral.continuousOn_primitive_interval hgIcc
    rw [uIcc_of_le neg_one_le_one] at hc
    exact hc.congr fun y hy ↦ by simp only [u, hy, ↓reduceIte]
  have hu_neg1 : u (-1) = 0 := by
    simp only [u, show (-1 : ℝ) ∈ I1 from ⟨le_rfl, neg_one_le_one⟩, ↓reduceIte, integral_same]
  have hu_pos1 : u 1 = 0 := by
    simp only [u, show (1 : ℝ) ∈ I1 from ⟨neg_one_le_one, le_rfl⟩, ↓reduceIte, hint]
  have hu_h1 : TauCeti.IsInH1Interval (-1) 1 u :=
    TauCeti.isInH1Interval_of_integral_eq_sub hu_cont (TauCeti.isInL2Interval_iff.1 hg)
      fun t ht ↦ by simp only [u, Ioo_subset_Icc_self ht, ↓reduceIte, hu_neg1, sub_zero]
  refine ⟨⟨u, TauCeti.isInH1ZeroInterval_iff.2 ⟨hu_h1, hu_neg1, hu_pos1⟩,
    fun y hy ↦ by simp only [u, hy, ↓reduceIte]⟩, ?_⟩
  have hwdg : TauCeti.HasWeakLineDerivOn volume ⟨O1, isOpen_Ioo⟩ u g 1 := by
    refine (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg.integrableOn).congr_ae ?_
    change (fun t ↦ ∫ s in (-1 : ℝ)..t, g s) =ᵐ[volume.restrict O1] u
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun t ht ↦ by simp only [u, Ioo_subset_Icc_self ht, ↓reduceIte]
  exact (hu_h1.ae_eq_deriv hwdg).symm

private lemma range_h1ZeroToL2_eq :
    Set.range h1ZeroToL2 = {g : L2O1 | ⟪constOneL2, g⟫_ℂ = 0} := by
  ext g; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨u, rfl⟩
    rw [inner_constOneL2_eq]
    have hae : (h1ZeroToL2 u : ℝ → ℂ) =ᵐ[volume.restrict O1] deriv u.val :=
      u.isInH1Zero.isInH1Interval.memLp_deriv.coeFn_toLp
    rw [intervalIntegral_congr_ae_Ioo hae,
      u.isInH1Zero.isInH1Interval.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩ ⟨neg_one_le_one,
          le_rfl⟩,
      u.isInH1Zero.right_eq_zero, u.isInH1Zero.left_eq_zero, sub_self]
  · intro hg
    rw [inner_constOneL2_eq] at hg
    obtain ⟨u, hu⟩ := exists_h1Zero_of_integral_eq_zero
      (TauCeti.isInL2Interval_iff.2 (MeasureTheory.Lp.memLp g)) hg
    exact ⟨u, MeasureTheory.Lp.ext (u.isInH1Zero.isInH1Interval.memLp_deriv.coeFn_toLp.trans hu)⟩

/-- `H1ZeroComplex` is a complete Hilbert space. -/
instance instCompleteSpaceH1ZeroComplex : CompleteSpace H1ZeroComplex := by
  refine (completeSpace_iff_isComplete_range
    (Isometry.of_dist_eq (f := h1ZeroToL2) fun _ _ ↦ rfl).isUniformInducing).2 ?_
  rw [range_h1ZeroToL2_eq]
  exact (isClosed_singleton.preimage (innerSL ℂ constOneL2).continuous).isComplete

private lemma ae_eq_const_of_orthogonal_h1Zero {W : ℝ → ℂ} (hW : TauCeti.IsInL2Interval (-1) 1 W)
    (horth : ∀ v : H1ZeroComplex, ∫ y in (-1 : ℝ)..1, W y * deriv v.val y = 0) :
    ∃ c : ℂ, W =ᵐ[volume.restrict O1] fun _ ↦ c := by
  let S : Submodule ℂ L2O1 := ℂ ∙ constOneL2
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have hS_orth : ∀ g, g ∈ Sᗮ ↔ g ∈ Set.range h1ZeroToL2 := fun g ↦ by
    rw [range_h1ZeroToL2_eq, Submodule.mem_orthogonal]; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hg ↦ hg constOneL2 (Submodule.subset_span rfl), fun h1 x hx ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx; rw [inner_smul_left, h1, mul_zero]
  have hw_mem : toL2O1 hW.star ∈ Sᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro g hg
    obtain ⟨v, rfl⟩ := (hS_orth g).1 hg
    rw [← inner_conj_symm (𝕜 := ℂ) (h1ZeroToL2 v) (toL2O1 hW.star)]
    have h1 := toL2O1_inner hW.star
        (TauCeti.isInL2Interval_iff.2 v.isInH1Zero.isInH1Interval.memLp_deriv)
    change ⟪toL2O1 hW.star, h1ZeroToL2 v⟫_ℂ = _ at h1
    simp only [star_star] at h1; rw [h1, horth v, map_zero]
  rw [Submodule.orthogonal_orthogonal] at hw_mem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hw_mem
  refine ⟨star a, ?_⟩
  have hae : (toL2O1 hW.star : ℝ → ℂ) =ᵐ[volume.restrict O1] fun _ ↦ a := by
    have h1 : (toL2O1 hW.star : ℝ → ℂ) =ᵐ[volume.restrict O1] (a • constOneL2 : L2O1) := by rw [ha]
    filter_upwards [h1, MeasureTheory.Lp.coeFn_smul a constOneL2,
      toL2O1_coeFn constOne_isInL2] with y hy1 hy2 hy3
    rw [hy1, hy2, Pi.smul_apply, smul_eq_mul, show (constOneL2 : ℝ → ℂ) y = 1 from hy3, mul_one]
  filter_upwards [toL2O1_coeFn hW.star, hae] with y h1 h2
  have h4 := congrArg star (h1.symm.trans h2); simpa only [star_star] using h4

/-- Complex Hilbert space `H₀²(-1, 1; ℂ)` of clamped zero-extended functions on `(-1, 1)`. -/
@[ext] structure H2ZeroComplex : Type where
  /-- Underlying zero-extended function `ℝ → ℂ`. -/
  val : ℝ → ℂ
  /-- `H₀²(-1, 1; ℂ)` membership. -/
  isInH2Zero : IsInH2ZeroInterval val
  /-- Vanishing outside `[-1, 1]`. -/
  eq_zero_of_notMem : ∀ y, y ∉ Set.Icc (-1 : ℝ) 1 → val y = 0

instance instZeroH2ZeroComplex : Zero H2ZeroComplex :=
  ⟨⟨0, isInH2ZeroInterval_zero, fun _ _ ↦ rfl⟩⟩

instance instAddH2ZeroComplex : Add H2ZeroComplex :=
  ⟨fun u v ↦ ⟨u.val +
      v.val, u.isInH2Zero.add v.isInH2Zero, fun y hy ↦ by simp [u.eq_zero_of_notMem y hy,
          v.eq_zero_of_notMem y hy]⟩⟩

instance instNegH2ZeroComplex : Neg H2ZeroComplex :=
  ⟨fun u ↦ ⟨-u.val, u.isInH2Zero.neg, fun y hy ↦ by simp [u.eq_zero_of_notMem y hy]⟩⟩

instance instSubH2ZeroComplex : Sub H2ZeroComplex :=
  ⟨fun u v ↦ ⟨u.val -
      v.val, u.isInH2Zero.sub v.isInH2Zero, fun y hy ↦ by simp [u.eq_zero_of_notMem y hy,
          v.eq_zero_of_notMem y hy]⟩⟩

instance instAddCommGroupH2ZeroComplex : AddCommGroup H2ZeroComplex where
  add_assoc _ _ _ := H2ZeroComplex.ext (add_assoc _ _ _)
  zero_add _ := H2ZeroComplex.ext (zero_add _)
  add_zero _ := H2ZeroComplex.ext (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := H2ZeroComplex.ext (neg_add_cancel _)
  add_comm _ _ := H2ZeroComplex.ext (add_comm _ _)
  sub_eq_add_neg _ _ := H2ZeroComplex.ext (sub_eq_add_neg _ _)

instance instModuleH2ZeroComplex : Module ℂ H2ZeroComplex where
  smul c u := ⟨c • u.val, u.isInH2Zero.const_smul c, fun y hy ↦ by simp [u.eq_zero_of_notMem y hy]⟩
  one_smul _ := H2ZeroComplex.ext (one_smul _ _)
  mul_smul _ _ _ := H2ZeroComplex.ext (mul_smul _ _ _)
  smul_zero _ := H2ZeroComplex.ext (smul_zero _)
  smul_add _ _ _ := H2ZeroComplex.ext (smul_add _ _ _)
  add_smul _ _ _ := H2ZeroComplex.ext (add_smul _ _ _)
  zero_smul _ := H2ZeroComplex.ext (zero_smul _ _)

/-- Canonical isometric embedding `H2ZeroComplex →ₗ[ℂ] L²(-1, 1; ℂ)` taking `u ↦ u''`. -/
@[expose] noncomputable def h2ZeroToL2 :
    H2ZeroComplex →ₗ[ℂ] MeasureTheory.Lp ℂ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) where
  toFun u := (TauCeti.isInL2Interval_iff.1 u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2).toLp
    (deriv (deriv u.val))
  map_add' u v := by
    exact toL2O1_add_of_ae u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2
      v.isInH2Zero.isInH2Interval.isInL2Interval_deriv2 (u +
          v).isInH2Zero.isInH2Interval.isInL2Interval_deriv2
      (deriv2_add_ae_of_isInH2 u.isInH2Zero.isInH2Interval v.isInH2Zero.isInH2Interval)
  map_smul' c u := by
    exact toL2O1_smul_of_ae c u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2
      (c • u).isInH2Zero.isInH2Interval.isInL2Interval_deriv2
      (deriv2_smul_ae_of_isInH2 u.isInH2Zero.isInH2Interval c)

/-- Injectivity of `h2ZeroToL2`. -/
theorem h2ZeroToL2_injective : Function.Injective h2ZeroToL2 := by
  intro u v huv
  have hsub : h2ZeroToL2 (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h0 : ∫ t in (-1 : ℝ)..1, ‖deriv (deriv (u - v).val) t‖ ^ 2 = 0 := by
    rw [← toL2O1_norm_sq (u - v).isInH2Zero.isInH2Interval.isInL2Interval_deriv2]
    change ‖h2ZeroToL2 (u - v)‖ ^ 2 = 0; rw [hsub, norm_zero, zero_pow two_ne_zero]
  have hd0 : ∫ t in (-1 : ℝ)..1, ‖deriv (u - v).val t‖ ^ 2 = 0 :=
    le_antisymm ((integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero (u - v).isInH2Zero).trans h0.le)
      (intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _)
  ext y; by_cases hy : y ∈ I1
  · have hle := norm_sq_le_half_integral_deriv_sq_of_h1Zero (u - v).isInH2Zero.isInH1ZeroInterval hy
    rw [hd0, mul_zero] at hle
    have hnorm : ‖u.val y - v.val y‖ = 0 := by
      change ‖u.val y - v.val y‖ ^ 2 ≤ 0 at hle; nlinarith [norm_nonneg (u.val y - v.val y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  · rw [u.eq_zero_of_notMem y hy, v.eq_zero_of_notMem y hy]

noncomputable instance instNormedAddCommGroupH2ZeroComplex :
    NormedAddCommGroup H2ZeroComplex :=
  NormedAddCommGroup.induced H2ZeroComplex
    (MeasureTheory.Lp ℂ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    h2ZeroToL2.toAddMonoidHom h2ZeroToL2_injective

noncomputable instance instInnerProductSpaceH2ZeroComplex :
    InnerProductSpace ℂ H2ZeroComplex :=
  { (inferInstance : Module ℂ H2ZeroComplex) with
    norm_smul_le := fun c u ↦ by
      change ‖h2ZeroToL2 (c • u)‖ ≤ ‖c‖ * ‖h2ZeroToL2 u‖; rw [map_smul, norm_smul]
    inner := fun u v ↦ ∫ y in (-1 : ℝ)..1, star (deriv (deriv u.val) y) * deriv (deriv v.val) y
    norm_sq_eq_re_inner := fun u ↦ by
      change ‖h2ZeroToL2 u‖ ^ 2 = _
      rw [← toL2O1_inner u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2
        u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (h2ZeroToL2 u)
    conj_inner_symm := fun u v ↦ by
      rw [← toL2O1_inner u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2
        v.isInH2Zero.isInH2Interval.isInL2Interval_deriv2,
        ← toL2O1_inner v.isInH2Zero.isInH2Interval.isInL2Interval_deriv2
        u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2]
      exact inner_conj_symm (𝕜 := ℂ) _ _
    add_left := fun u v w ↦ by
      have h := inner_add_left (𝕜 := ℂ) (h2ZeroToL2 u) (h2ZeroToL2 v) (h2ZeroToL2 w)
      rw [← map_add] at h
      simpa only [h2ZeroToL2, LinearMap.coe_mk, AddHom.coe_mk,
        l2O1_inner_eq_intervalIntegral] using h
    smul_left := fun u v c ↦ by
      have h := inner_smul_left (𝕜 := ℂ) (h2ZeroToL2 u) (h2ZeroToL2 v) c
      rw [← map_smul] at h
      simpa only [h2ZeroToL2, LinearMap.coe_mk, AddHom.coe_mk,
        l2O1_inner_eq_intervalIntegral] using h }

@[simp] theorem h2ZeroComplex_inner_apply (u v : H2ZeroComplex) :
    ⟪u, v⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (deriv (deriv u.val) y) * deriv (deriv v.val) y := rfl

/-- The squared norm on `H2ZeroComplex` equals `∫_{-1}^1 ‖deriv (deriv u)‖ ^ 2`. -/
theorem h2ZeroComplex_norm_sq_apply (u : H2ZeroComplex) :
    ‖u‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖deriv (deriv u.val) y‖ ^ 2 := by
  change ‖h2ZeroToL2 u‖ ^ 2 = _
  exact toL2O1_norm_sq u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2

private lemma exists_h2Zero_of_orth_affine {g : ℝ → ℂ} (hg : TauCeti.IsInL2Interval (-1) 1 g)
    (h0 : ∫ y in (-1 : ℝ)..1, g y = 0) (h1 : ∫ y in (-1 : ℝ)..1, (y : ℂ) * g y = 0) :
    ∃ u : H2ZeroComplex, deriv (deriv u.val) =ᵐ[volume.restrict O1] g := by
  obtain ⟨w, hw⟩ := exists_h1Zero_of_integral_eq_zero hg h0
  have hw_int : ∫ y in (-1 : ℝ)..1, w.val y = 0 := by
    have hcoord : TauCeti.IsInH1Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
      TauCeti.isInH1Interval_of_contDiff Complex.ofRealCLM.contDiff
    have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one hcoord w.isInH1Zero
    have hstar : ∫ y in (-1 : ℝ)..1, star (w.val y) =
        -∫ y in (-1 : ℝ)..1, (y : ℂ) * star (deriv w.val y) := by
      simpa only [deriv_ofReal_id, one_mul] using hibp
    have hconj : ∫ y in (-1 : ℝ)..1, (y : ℂ) * star (deriv w.val y) = 0 := by
      have hae : (fun y : ℝ ↦ (y : ℂ) * star (deriv w.val y)) =ᵐ[volume.restrict O1]
          fun y : ℝ ↦ star ((y : ℂ) * g y) := by
        filter_upwards [hw] with y hy
        rw [hy, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral_star_eq, h1, star_zero]
    rw [hconj, neg_zero, intervalIntegral_star_eq] at hstar
    exact star_eq_zero.1 hstar
  obtain ⟨u, hu⟩ :=
      exists_h1Zero_of_integral_eq_zero w.isInH1Zero.isInH1Interval.isInL2Interval hw_int
  have ⟨hu2, heq⟩ :=
      isInH2Interval_of_deriv_ae_eq u.isInH1Zero.isInH1Interval w.isInH1Zero.isInH1Interval hu.symm
  refine ⟨⟨u.val, ⟨hu2, u.isInH1Zero.left_eq_zero, u.isInH1Zero.right_eq_zero,
    (heq ⟨le_rfl, neg_one_le_one⟩).trans w.isInH1Zero.left_eq_zero,
    (heq ⟨neg_one_le_one, le_rfl⟩).trans w.isInH1Zero.right_eq_zero⟩, u.eq_zero_of_notMem⟩, ?_⟩
  refine (by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ by
      rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hy]
      exact Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ heq (Ioo_subset_Icc_self ht)
    : deriv (deriv u.val) =ᵐ[volume.restrict O1] deriv w.val).trans hw

private lemma range_h2ZeroToL2_eq :
    Set.range h2ZeroToL2 = {g : L2O1 | ⟪constOneL2, g⟫_ℂ = 0 ∧ ⟪coordL2, g⟫_ℂ = 0} := by
  ext g; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨u, rfl⟩
    have hae : (h2ZeroToL2 u : ℝ → ℂ) =ᵐ[volume.restrict O1] deriv (deriv u.val) :=
      toL2O1_coeFn u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2
    have h0 : ∫ y in (-1 : ℝ)..1, deriv (deriv u.val) y = 0 := by
      rw [intervalIntegral_congr_Ioo fun y hy ↦ by rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hy],
        u.isInH2Zero.isInH2Interval.isInH1Interval_derivWithin.integral_deriv_eq_sub
          ⟨le_rfl, neg_one_le_one⟩ ⟨neg_one_le_one, le_rfl⟩,
        u.isInH2Zero.isInH1ZeroInterval_derivWithin.right_eq_zero,
        u.isInH2Zero.isInH1ZeroInterval_derivWithin.left_eq_zero, sub_self]
    have h1 : ∫ y in (-1 : ℝ)..1, (y : ℂ) * deriv (deriv u.val) y = 0 := by
      have hcoord : TauCeti.IsInH1Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
        TauCeti.isInH1Interval_of_contDiff Complex.ofRealCLM.contDiff
      have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star neg_one_le_one
        u.isInH2Zero.isInH2Interval.isInH1Interval_derivWithin hcoord
      rw [u.isInH2Zero.isInH1ZeroInterval_derivWithin.right_eq_zero,
        u.isInH2Zero.isInH1ZeroInterval_derivWithin.left_eq_zero, zero_mul, zero_mul,
        sub_self] at hibp
      have h2 : ∫ y in (-1 : ℝ)..1, derivWithin u.val I1 y * star (deriv (fun t : ℝ ↦ (t : ℂ)) y) =
          0 := by
        simp only [deriv_ofReal_id, star_one, mul_one]
        rw [intervalIntegral_congr_Ioo fun y hy ↦ by rw [derivWithin_I1_eq_deriv_of_mem hy],
          u.isInH2Zero.isInH2Interval.isInH1Interval.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩
            ⟨neg_one_le_one, le_rfl⟩,
          u.isInH2Zero.isInH1ZeroInterval.right_eq_zero,
              u.isInH2Zero.isInH1ZeroInterval.left_eq_zero, sub_self]
      rw [h2, add_zero] at hibp
      have hEq : ∫ y in (-1 : ℝ)..1, (y : ℂ) * deriv (deriv u.val) y =
          ∫ y in (-1 : ℝ)..1, deriv (derivWithin u.val I1) y * star (y : ℂ) :=
        intervalIntegral_congr_Ioo fun y hy ↦ by
          rw [deriv_derivWithin_I1_eq_deriv2_of_mem hy, mul_comm, Complex.star_def,
            Complex.conj_ofReal]
      rw [hEq]; exact hibp
    exact ⟨by rw [inner_constOneL2_eq, intervalIntegral_congr_ae_Ioo hae, h0],
      by rw [inner_coordL2_eq,
        intervalIntegral_congr_ae_Ioo (by filter_upwards [hae] with y hy; rw [hy]), h1]⟩
  · rintro ⟨hg0, hg1⟩
    rw [inner_constOneL2_eq] at hg0; rw [inner_coordL2_eq] at hg1
    obtain ⟨u, hu⟩ := exists_h2Zero_of_orth_affine
      (TauCeti.isInL2Interval_iff.2 (MeasureTheory.Lp.memLp g)) hg0 hg1
    exact ⟨u, MeasureTheory.Lp.ext
      ((toL2O1_coeFn u.isInH2Zero.isInH2Interval.isInL2Interval_deriv2).trans hu)⟩

/-- `H2ZeroComplex` is a complete Hilbert space. -/
instance instCompleteSpaceH2ZeroComplex : CompleteSpace H2ZeroComplex := by
  refine (completeSpace_iff_isComplete_range
    (Isometry.of_dist_eq (f := h2ZeroToL2) fun _ _ ↦ rfl).isUniformInducing).2 ?_
  rw [range_h2ZeroToL2_eq]
  exact ((isClosed_singleton.preimage (innerSL ℂ constOneL2).continuous).inter
    (isClosed_singleton.preimage (innerSL ℂ coordL2).continuous)).isComplete

private lemma ae_eq_affine_of_orthogonal_h2Zero {W : ℝ → ℂ}
    (hW : TauCeti.IsInL2Interval (-1) 1 W)
    (horth : ∀ v : H2ZeroComplex, ∫ y in (-1 : ℝ)..1, W y * deriv (deriv v.val) y = 0) :
    ∃ c₀ c₁ : ℂ, W =ᵐ[volume.restrict O1] fun y ↦ c₀ + c₁ * (y : ℂ) := by
  let S : Submodule ℂ L2O1 := Submodule.span ℂ ({constOneL2, coordL2} : Set _)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have hS_orth : ∀ g, g ∈ Sᗮ ↔ g ∈ Set.range h2ZeroToL2 := fun g ↦ by
    rw [range_h2ZeroToL2_eq, Submodule.mem_orthogonal]; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hg ↦ ⟨hg constOneL2 (Submodule.subset_span (by simp)),
      hg coordL2 (Submodule.subset_span (by simp))⟩, fun ⟨h1, h2⟩ x hx ↦ ?_⟩
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hx
    rcases hy with rfl | rfl <;> assumption
  have hw_mem : toL2O1 hW.star ∈ Sᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro g hg
    obtain ⟨v, rfl⟩ := (hS_orth g).1 hg
    rw [← inner_conj_symm (𝕜 := ℂ) (h2ZeroToL2 v) (toL2O1 hW.star)]
    have h1 := toL2O1_inner hW.star v.isInH2Zero.isInH2Interval.isInL2Interval_deriv2
    change ⟪toL2O1 hW.star, h2ZeroToL2 v⟫_ℂ = _ at h1
    simp only [star_star] at h1; rw [h1, horth v, map_zero]
  rw [Submodule.orthogonal_orthogonal] at hw_mem
  have hS_eq : S = (ℂ ∙ constOneL2) ⊔ (ℂ ∙ coordL2) := by
    simp only [S, ← Submodule.span_union, Set.singleton_union]
  rw [hS_eq] at hw_mem
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.1 hw_mem
  obtain ⟨a₀, rfl⟩ := Submodule.mem_span_singleton.1 hu₁
  obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.1 hu₂
  refine ⟨star a₀, star a₁, ?_⟩
  have hae : (toL2O1 hW.star : ℝ → ℂ) =ᵐ[volume.restrict O1] fun y ↦ a₀ + a₁ * (y : ℂ) := by
    have h1 : (toL2O1 hW.star : ℝ → ℂ) =ᵐ[volume.restrict O1]
        (a₀ • constOneL2 + a₁ • coordL2 : L2O1) := by rw [hsum]
    filter_upwards [h1, MeasureTheory.Lp.coeFn_add (a₀ • constOneL2) (a₁ • coordL2),
      MeasureTheory.Lp.coeFn_smul a₀ constOneL2, MeasureTheory.Lp.coeFn_smul a₁ coordL2,
      toL2O1_coeFn constOne_isInL2, toL2O1_coeFn coord_isInL2] with y hy1 hy2 hy3 hy4 hy5 hy6
    rw [hy1, hy2, Pi.add_apply, hy3, hy4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      show (constOneL2 : ℝ → ℂ) y = 1 from hy5, show (coordL2 : ℝ → ℂ) y = (y : ℂ) from hy6,
      mul_one]
  filter_upwards [toL2O1_coeFn hW.star, hae] with y h1 h2
  have h4 := congrArg star (h1.symm.trans h2)
  rw [star_star, star_add, star_mul', Complex.star_def, Complex.conj_ofReal] at h4
  exact h4

/-- Continuous linear inclusion `H₀²(-1, 1; ℂ) →L[ℂ] H₀¹(-1, 1; ℂ)` with operator norm `≤ 1`. -/
@[expose] noncomputable def h2ZeroToH1ZeroL : H2ZeroComplex →L[ℂ] H1ZeroComplex :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ ⟨u.val, u.isInH2Zero.isInH1ZeroInterval, u.eq_zero_of_notMem⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : H2ZeroComplex →ₗ[ℂ] H1ZeroComplex)
    1 fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
      have hsq : ‖(⟨u.val, u.isInH2Zero.isInH1ZeroInterval, u.eq_zero_of_notMem⟩ : H1ZeroComplex)‖
          ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [h1ZeroComplex_norm_sq_apply, h2ZeroComplex_norm_sq_apply]
        exact integral_deriv_sq_le_integral_deriv2_sq_of_h2Zero u.isInH2Zero
      nlinarith [norm_nonneg
          (⟨u.val, u.isInH2Zero.isInH1ZeroInterval, u.eq_zero_of_notMem⟩ : H1ZeroComplex),
              norm_nonneg u]

theorem h2ZeroToH1ZeroL_def (u : H2ZeroComplex) : (h2ZeroToH1ZeroL u).val = u.val := rfl

@[simp, grind =] theorem h2ZeroToH1ZeroL_apply_val (u : H2ZeroComplex) :
    (h2ZeroToH1ZeroL u).val = u.val := rfl

/-- The dual Sobolev space `H⁻¹(-1, 1; ℂ) := StrongDual ℂ H1ZeroComplex`. -/
abbrev HMinusOneComplex : Type := StrongDual ℂ H1ZeroComplex

/-- Canonical continuous embedding of `f ∈ L²(-1, 1; ℂ)` into `H⁻¹(-1, 1; ℂ)`. -/
@[expose] noncomputable def l2ToHMinusOne (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    HMinusOneComplex :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ ∫ y in (-1 : ℝ)..1, f y * v.val y
       map_add' := fun u v ↦ by
         simp only [show (u + v).val = u.val + v.val from rfl, Pi.add_apply, mul_add]
         exact intervalIntegral.integral_add
           (intervalIntegrable_mul_of_isInL2 hf u.isInH1Zero.isInH1Interval.isInL2Interval)
           (intervalIntegrable_mul_of_isInL2 hf v.isInH1Zero.isInH1Interval.isInL2Interval)
       map_smul' := fun c v ↦ by
         simp only [show (c • v).val =
             c • v.val from rfl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
         rw [show (fun y ↦ f y * (c * v.val y)) = fun y ↦ c * (f y * v.val y) from
           funext fun _ ↦ by ring, intervalIntegral.integral_const_mul] } : H1ZeroComplex →ₗ[ℂ] ℂ)
    (2 * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2)) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hcs := norm_integral_mul_le_l2 hf v.isInH1Zero.isInH1Interval.isInL2Interval
      have hp : Real.sqrt (∫ y in (-1 : ℝ)..1, ‖v.val y‖ ^ 2) ≤ ‖v‖ := by
        rw [← Real.sqrt_sq (norm_nonneg v), h1ZeroComplex_norm_sq_apply]
        exact Real.sqrt_le_sqrt (integral_norm_sq_le_integral_deriv_sq_of_h1Zero v.isInH1Zero)
      have h1 := mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2))
      nlinarith [Real.sqrt_nonneg (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2), norm_nonneg v]

theorem l2ToHMinusOne_def (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (v : H1ZeroComplex) : l2ToHMinusOne f hf v = ∫ y in (-1 : ℝ)..1, f y * v.val y := rfl

@[simp, grind =] theorem l2ToHMinusOne_apply (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (v : H1ZeroComplex) : l2ToHMinusOne f hf v = ∫ y in (-1 : ℝ)..1, f y * v.val y := rfl

/-- Operator-norm bound `‖l2ToHMinusOne f hf‖ ≤ 2 * √(∫_{-1}^1 ‖f‖ ^ 2)`. -/
theorem norm_l2ToHMinusOne_le (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖l2ToHMinusOne f hf‖ ≤ 2 * Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Canonical distributional-derivative map of `f ∈ L²(-1, 1; ℂ)` into `H⁻¹(-1, 1; ℂ)`. -/
@[expose] noncomputable def derivL2ToHMinusOne (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    HMinusOneComplex :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ -∫ y in (-1 : ℝ)..1, f y * deriv v.val y
       map_add' := fun u v ↦ by
         have hae : (fun y ↦ f y * deriv (u + v).val y) =ᵐ[volume.restrict O1]
             fun y ↦ f y * deriv u.val y + f y * deriv v.val y := by
           filter_upwards [deriv_add_ae_of_isInH1 u.isInH1Zero.isInH1Interval
               v.isInH1Zero.isInH1Interval] with y hy
           rw [show (u + v).val = u.val + v.val from rfl, hy, Pi.add_apply, mul_add]
         rw [intervalIntegral_congr_ae_Ioo hae,
           intervalIntegral.integral_add
             (intervalIntegrable_mul_of_isInL2 hf
               (TauCeti.isInL2Interval_iff.2 u.isInH1Zero.isInH1Interval.memLp_deriv))
             (intervalIntegrable_mul_of_isInL2 hf
               (TauCeti.isInL2Interval_iff.2 v.isInH1Zero.isInH1Interval.memLp_deriv)), neg_add]
       map_smul' := fun c v ↦ by
         have hae : (fun y ↦ f y * deriv (c • v).val y) =ᵐ[volume.restrict O1]
             fun y ↦ c * (f y * deriv v.val y) := by
           filter_upwards [deriv_smul_ae_of_isInH1 v.isInH1Zero.isInH1Interval c] with y hy
           rw [show (c • v).val = c • v.val from rfl, hy, Pi.smul_apply, smul_eq_mul]; ring
         rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_const_mul,
           RingHom.id_apply, smul_eq_mul, mul_neg] } : H1ZeroComplex →ₗ[ℂ] ℂ)
    (Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2)) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_neg]
      have hcs := norm_integral_mul_le_l2 hf
        (TauCeti.isInL2Interval_iff.2 v.isInH1Zero.isInH1Interval.memLp_deriv)
      rwa [← h1ZeroComplex_norm_sq_apply, Real.sqrt_sq (norm_nonneg v)] at hcs

theorem derivL2ToHMinusOne_def (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (v : H1ZeroComplex) : derivL2ToHMinusOne f hf v =
        -∫ y in (-1 : ℝ)..1, f y * deriv v.val y := rfl

@[simp, grind =] theorem derivL2ToHMinusOne_apply (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (v : H1ZeroComplex) : derivL2ToHMinusOne f hf v =
        -∫ y in (-1 : ℝ)..1, f y * deriv v.val y := rfl

/-- Operator-norm bound `‖derivL2ToHMinusOne f hf‖ ≤ √(∫_{-1}^1 ‖f‖ ^ 2)`. -/
theorem norm_derivL2ToHMinusOne_le (f : ℝ → ℂ) (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖derivL2ToHMinusOne f hf‖ ≤ Real.sqrt (∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end HilbertSpaces

end TauCeti.PDE.ChannelStokes
