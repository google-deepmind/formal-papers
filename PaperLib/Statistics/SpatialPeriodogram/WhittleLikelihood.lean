module

public import PaperLib.Statistics.SpatialPeriodogram.Basic

import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Monomial

/-!
# Spatial Whittle Pseudo-Likelihood and Itakura–Saito Coercivity

This module formalizes Whittle's (1954) continuous and discrete Fourier-grid spatial spectral
pseudo-likelihood functionals on the `d`-dimensional additive torus `UnitAddTorus d = (ℝ / ℤ)^d`,
establishes global quadratic Itakura–Saito coercivity and unique population/Fourier-grid spectral
identification, and proves the expected Whittle risk Fubini identity, finite-sample bias transfer,
deterministic oracle inequality, and `L²(UnitAddTorus d)` consistency of approximate Whittle
spectral estimators:

1. **Itakura–Saito divergence and continuous and discrete spatial Whittle functionals**:
   guarded scalar Itakura–Saito divergence `UnitAddTorus.itakuraSaitoDiv`, guarded pointwise
   Whittle integrand `UnitAddTorus.whittleIntegrand`, continuous torus Whittle functional
   `UnitAddTorus.whittleLoss`, and discrete Fourier-grid Whittle functional
   `UnitAddTorus.discreteWhittleLoss` over `∀ i, ZMod (N i)`.
2. **Quadratic Itakura–Saito coercivity and unique Whittle identification**:
   pointwise quadratic lower bound `(a - b) ^ 2 / (2 * max a b ^ 2) ≤ itakuraSaitoDiv a b`,
   strict positivity off the diagonal, continuous excess-risk representation
   `whittleLoss f g - whittleLoss f f = ∫ x, itakuraSaitoDiv (f x) (g x)`, unique population
   identification `whittleLoss f g = whittleLoss f f ↔ g = f` on `C(UnitAddTorus d, ℝ)`, global
   `L²(UnitAddTorus d)` coercivity `∫ x, (f x - g x) ^ 2 ≤ 2 * M ^ 2 * (whittleLoss f g -
   whittleLoss f f)`, and discrete Fourier-grid identification over `fourierGridFreq N`.
3. **Expected Whittle risk Fubini identity, bias transfer, oracle inequality, and consistency**:
   product-measure integrability and Fubini expectation exchange for `whittleLoss` applied to
   `spatialTaperedPeriodogram D h`, uniform bias transfer `≤ B / c_min`, exact deterministic
   Whittle excess-risk decomposition and `L²(UnitAddTorus d)` oracle inequality, and mean-square
   `L²(UnitAddTorus d)` consistency of approximate Whittle estimators over finite candidate
   families.

## Main declarations

* `UnitAddTorus.itakuraSaitoDiv`, `UnitAddTorus.whittleIntegrand`, `UnitAddTorus.whittleLoss`,
  `UnitAddTorus.discreteWhittleLoss`: guarded Itakura–Saito divergence and continuous/discrete
  spatial Whittle pseudo-likelihood functionals.
* `UnitAddTorus.sq_sub_div_two_mul_max_sq_le_itakuraSaitoDiv`,
  `UnitAddTorus.itakuraSaitoDiv_eq_zero_iff`,
  `UnitAddTorus.whittleLoss_sub_self_eq_integral_itakuraSaitoDiv`,
  `UnitAddTorus.whittleLoss_eq_self_iff`,
  `UnitAddTorus.integral_sq_sub_le_two_mul_sq_mul_whittleLoss_sub`,
  `UnitAddTorus.discreteWhittleLoss_sub_self_eq_sum_itakuraSaitoDiv`,
  `UnitAddTorus.discreteWhittleLoss_eq_self_iff`: pointwise and functional quadratic coercivity
  and population/grid spectral identification.
* `UnitAddTorus.integrable_whittleLoss_spatialTaperedPeriodogram`,
  `UnitAddTorus.integral_whittleLoss_spatialTaperedPeriodogram`,
  `UnitAddTorus.abs_integral_whittleLoss_sub_le`,
  `UnitAddTorus.whittle_excess_risk_decomposition`,
  `UnitAddTorus.integral_sq_sub_le_of_whittleLoss_sub_le`,
  `UnitAddTorus.tendsto_integral_sq_sub_of_approx_whittle`: Fubini identity, finite-sample bias
  transfer, deterministic Whittle oracle inequality, and `L²(UnitAddTorus d)` estimator
  consistency.
* `UnitAddTorus.planarCosineSpectralDensity`,
  `UnitAddTorus.whittleLoss_planarCosineSpectralDensity_lt_const_two`,
  `UnitAddTorus.exists_nontrivial_planar_whittle_identification`: domain-authentic `[Nontrivial]`
  positive and negative witnesses on `UnitAddTorus (Fin 2)`.

## References

* Rob Brekelmans, Frank Nielsen, *Variational Representations of Annealing Paths: Bregman
  Information under Monotonic Embedding*, arXiv:2209.07481 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory
open scoped ENNReal Finset Topology

namespace UnitAddTorus

/-! ### Internal analytic, logarithmic, and product-integrability helpers -/

private lemma unit_itakuraSaito_coercivity {u : ℝ} (hu : 0 < u) :
    (u - 1) ^ 2 / (2 * max u 1 ^ 2) ≤ u - Real.log u - 1 := by
  rcases le_total u 1 with hu1 | h1u
  · rw [max_eq_right hu1]
    have hlog : 2 * (1 - u) / (1 + u) ≤ -Real.log u := by
      have hx : 0 ≤ u⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hu).mpr hu1)
      simpa [show 1 + (u⁻¹ - 1) = u⁻¹ by ring,
        show 2 * (u⁻¹ - 1) / (u⁻¹ - 1 + 2) = 2 * (1 - u) / (1 + u) by field_simp; ring] using
        Real.le_log_one_add_of_nonneg hx
    calc (u - 1) ^ 2 / (2 * 1 ^ 2)
        ≤ (1 - u) ^ 2 / (1 + u) := by
          rw [show (u - 1) ^ 2 = (1 - u) ^ 2 by ring, one_pow, mul_one]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      _ = u - 1 + 2 * (1 - u) / (1 + u) := by field_simp; ring
      _ ≤ u - Real.log u - 1 := by linarith
  · rw [max_eq_left h1u]
    have hlog : Real.log u ≤ (u - u⁻¹) / 2 := by
      rw [← Real.sinh_log hu]
      exact Real.self_le_sinh_iff.mpr (Real.log_nonneg h1u)
    calc (u - 1) ^ 2 / (2 * u ^ 2)
        ≤ (u - 1) ^ 2 / (2 * u) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      _ = u - (u - u⁻¹) / 2 - 1 := by field_simp; ring
      _ ≤ u - Real.log u - 1 := by linarith

private lemma integrable_div_pos_continuous {d : Type*} [Fintype d] {I : UnitAddTorus d → ℝ}
    (hI : Integrable I volume) (g : C(UnitAddTorus d, ℝ)) (hg : ∀ x, 0 < g x) :
    Integrable (fun x : UnitAddTorus d ↦ I x / g x) volume := by
  let invMap : C(UnitAddTorus d, ℝ) := ⟨fun x ↦ (g x)⁻¹, g.continuous.inv₀ fun x ↦ (hg x).ne'⟩
  simpa only [div_eq_mul_inv, invMap, ContinuousMap.coe_mk] using
    hI.mul_bdd invMap.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm invMap x)

private lemma integrable_log_pos_continuous {d : Type*} [Fintype d] (g : C(UnitAddTorus d, ℝ))
    (hg : ∀ x, 0 < g x) :
    Integrable (fun x : UnitAddTorus d ↦ Real.log (g x)) volume :=
  (g.continuous.log fun x ↦ (hg x).ne').integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integrable_prod_spatialTaperedPeriodogram {d Ω : Type*} [Fintype d]
    [MeasurableSpace Ω] (P : Measure Ω)
    (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P) :
    Integrable (fun q : Ω × UnitAddTorus d ↦
      spatialTaperedPeriodogram D h (fun s ↦ X s q.1) q.2) (P.prod volume) := by
  rw [Integrable.iff_ofReal (𝕜 := ℂ)]
  simp_rw [Complex.coe_algebraMap, ofReal_spatialTaperedPeriodogram_eq_sum]
  exact integrable_finsetSum (spatialLagSet D) fun l _ ↦
    (integrable_spatialTaperedAutocov P D h hint l).mul_prod
      ((mFourier (-l)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

/-! ### 1. Itakura–Saito divergence and continuous and discrete spatial Whittle functionals -/

section Definitions

/-- **Guarded Itakura–Saito divergence** `d_IS(a, b)` on `ℝ × ℝ`: equals `a / b - log(a / b) - 1`
when `0 < a` and `0 < b`, and `0` otherwise. -/
def itakuraSaitoDiv (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then a / b - Real.log (a / b) - 1 else 0

/-- Definitional unfolding of `itakuraSaitoDiv`. -/
theorem itakuraSaitoDiv_def (a b : ℝ) :
    itakuraSaitoDiv a b = if 0 < a ∧ 0 < b then a / b - Real.log (a / b) - 1 else 0 := by rfl

/-- Evaluation of `itakuraSaitoDiv a b` on the positive orthant `0 < a` and `0 < b`. -/
theorem itakuraSaitoDiv_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    itakuraSaitoDiv a b = a / b - Real.log (a / b) - 1 := by
  rw [itakuraSaitoDiv_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hb⟩ h]

/-- Outside the positive orthant `0 < a ∧ 0 < b`, `itakuraSaitoDiv a b` vanishes. -/
theorem itakuraSaitoDiv_of_not_pos {a b : ℝ} (h : ¬ (0 < a ∧ 0 < b)) :
    itakuraSaitoDiv a b = 0 := by
  rw [itakuraSaitoDiv_def, ite_eq_right_iff.mpr fun hab ↦ absurd hab h]

/-- The guarded Itakura–Saito divergence vanishes when its first argument is `0`. -/
@[simp, grind =]
theorem itakuraSaitoDiv_zero_left (b : ℝ) : itakuraSaitoDiv 0 b = 0 := by
  simp [itakuraSaitoDiv_def]

/-- The guarded Itakura–Saito divergence vanishes when its second argument is `0`. -/
@[simp, grind =]
theorem itakuraSaitoDiv_zero_right (a : ℝ) : itakuraSaitoDiv a 0 = 0 := by
  simp [itakuraSaitoDiv_def]

/-- The guarded Itakura–Saito divergence vanishes along the diagonal `a = a`. -/
@[simp, grind =]
theorem itakuraSaitoDiv_self (a : ℝ) : itakuraSaitoDiv a a = 0 := by
  by_cases ha : 0 < a
  · rw [itakuraSaitoDiv_of_pos ha ha, div_self ha.ne', Real.log_one]; ring
  · exact itakuraSaitoDiv_of_not_pos fun h ↦ ha h.1

/-- Positive scale invariance `itakuraSaitoDiv (c * a) (c * b) = itakuraSaitoDiv a b` (`0 < c`). -/
theorem itakuraSaitoDiv_mul_left {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    itakuraSaitoDiv (c * a) (c * b) = itakuraSaitoDiv a b := by
  have hiff : (0 < c * a ∧ 0 < c * b) ↔ (0 < a ∧ 0 < b) :=
    ⟨fun ⟨ha, hb⟩ ↦ ⟨pos_of_mul_pos_right ha hc.le, pos_of_mul_pos_right hb hc.le⟩,
      fun ⟨ha, hb⟩ ↦ ⟨mul_pos hc ha, mul_pos hc hb⟩⟩
  by_cases hab : 0 < a ∧ 0 < b
  · rw [itakuraSaitoDiv_of_pos (hiff.mpr hab).1 (hiff.mpr hab).2,
      itakuraSaitoDiv_of_pos hab.1 hab.2, mul_div_mul_left a b hc.ne']
  · rw [itakuraSaitoDiv_of_not_pos (hab ∘ hiff.mp), itakuraSaitoDiv_of_not_pos hab]

/-- Positive right-scale invariance `itakuraSaitoDiv (a * c) (b * c) = itakuraSaitoDiv a b`. -/
theorem itakuraSaitoDiv_mul_right {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    itakuraSaitoDiv (a * c) (b * c) = itakuraSaitoDiv a b := by
  rw [mul_comm a c, mul_comm b c, itakuraSaitoDiv_mul_left hc]

/-- `itakuraSaitoDiv` is continuous on the open quadrant `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}`. -/
theorem continuousOn_itakuraSaitoDiv :
    ContinuousOn (fun p : ℝ × ℝ ↦ itakuraSaitoDiv p.1 p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / p.2 - Real.log (p.1 / p.2) - 1)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / p.2) {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      continuousOn_fst.div continuousOn_snd fun p hp ↦ hp.2.ne'
    exact (hdiv.sub (hdiv.log fun p hp ↦ (div_pos hp.1 hp.2).ne')).sub continuousOn_const
  exact hcont.congr fun p hp ↦ itakuraSaitoDiv_of_pos hp.1 hp.2

/-- Composition continuity of `x ↦ itakuraSaitoDiv (f x) (g x)` for positive continuous `f, g`. -/
@[fun_prop]
theorem continuous_itakuraSaitoDiv_comp {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfpos : ∀ x, 0 < f x) (hgpos : ∀ x, 0 < g x) :
    Continuous (fun x ↦ itakuraSaitoDiv (f x) (g x)) :=
  continuousOn_itakuraSaitoDiv.comp_continuous (hf.prodMk hg) fun x ↦ ⟨hfpos x, hgpos x⟩

/-- **Guarded pointwise Whittle spectral integrand** `log y + t / y` for `0 < y` (`0` otherwise). -/
def whittleIntegrand (t y : ℝ) : ℝ :=
  if 0 < y then Real.log y + t / y else 0

/-- Definitional unfolding of `whittleIntegrand`. -/
theorem whittleIntegrand_def (t y : ℝ) :
    whittleIntegrand t y = if 0 < y then Real.log y + t / y else 0 := by rfl

/-- Evaluation of `whittleIntegrand t y` for `0 < y`. -/
theorem whittleIntegrand_of_pos (t : ℝ) {y : ℝ} (hy : 0 < y) :
    whittleIntegrand t y = Real.log y + t / y := by
  rw [whittleIntegrand_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Outside `0 < y`, `whittleIntegrand t y` vanishes. -/
theorem whittleIntegrand_of_not_pos (t : ℝ) {y : ℝ} (hy : ¬ 0 < y) :
    whittleIntegrand t y = 0 := by
  rw [whittleIntegrand_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy]

/-- The guarded pointwise Whittle integrand vanishes when its density argument is `0`. -/
@[simp, grind =]
theorem whittleIntegrand_zero_right (t : ℝ) : whittleIntegrand t 0 = 0 := by
  simp [whittleIntegrand_def]

/-- Pointwise excess Whittle integrand equals `itakuraSaitoDiv a b` for `0 < a` and `0 < b`. -/
theorem whittleIntegrand_sub_self_eq_itakuraSaitoDiv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    whittleIntegrand a b - whittleIntegrand a a = itakuraSaitoDiv a b := by
  rw [whittleIntegrand_of_pos a hb, whittleIntegrand_of_pos a ha, div_self ha.ne',
    itakuraSaitoDiv_of_pos ha hb, Real.log_div ha.ne' hb.ne']
  ring

/-- **Continuous torus Whittle pseudo-likelihood functional** `L_Whittle(I, g)` on
`UnitAddTorus d`: integrates `log(g x) + I x / g x` against normalized Haar measure when `0 < g x`
for all `x`, and returns `0` otherwise. -/
def whittleLoss {d : Type*} [Fintype d] (I g : UnitAddTorus d → ℝ) : ℝ := by
  classical
  exact if ∀ x : UnitAddTorus d, 0 < g x then
    ∫ x : UnitAddTorus d, whittleIntegrand (I x) (g x)
  else 0

/-- Definitional unfolding of `whittleLoss`. -/
theorem whittleLoss_def {d : Type*} [Fintype d] (I g : UnitAddTorus d → ℝ) :
    whittleLoss I g =
      have _ := Classical.propDecidable (∀ x : UnitAddTorus d, 0 < g x)
      if ∀ x : UnitAddTorus d, 0 < g x then
        ∫ x : UnitAddTorus d, whittleIntegrand (I x) (g x)
      else 0 := by rfl

/-- Evaluation of `whittleLoss I g` in terms of `whittleIntegrand` when `∀ x, 0 < g x`. -/
theorem whittleLoss_of_pos {d : Type*} [Fintype d] (I : UnitAddTorus d → ℝ)
    {g : UnitAddTorus d → ℝ} (hg : ∀ x, 0 < g x) :
    whittleLoss I g = ∫ x : UnitAddTorus d, whittleIntegrand (I x) (g x) := by
  rw [whittleLoss_def, ite_eq_left hg]

/-- Outside `∀ x, 0 < g x`, `whittleLoss I g` vanishes. -/
theorem whittleLoss_of_not_forall_pos {d : Type*} [Fintype d] (I : UnitAddTorus d → ℝ)
    {g : UnitAddTorus d → ℝ} (hg : ¬ ∀ x, 0 < g x) :
    whittleLoss I g = 0 := by
  rw [whittleLoss_def, ite_eq_right hg]

/-- The guarded continuous Whittle loss vanishes for the zero candidate spectral density. -/
@[simp, grind =]
theorem whittleLoss_zero_right {d : Type*} [Fintype d] (I : UnitAddTorus d → ℝ) :
    whittleLoss I 0 = 0 :=
  whittleLoss_of_not_forall_pos I fun h ↦ (lt_irrefl (0 : ℝ)) (h 0)

/-- **Discrete Fourier-grid Whittle pseudo-likelihood functional** `L_{N, Whittle}(I, g)` over
`m : ∀ i, ZMod (N i)`: averages `log(g(ω_m)) + I(ω_m) / g(ω_m)` over the spatial Fourier grid when
`∀ i, 0 < N i` and `∀ x, 0 < g x`, and returns `0` otherwise. -/
def discreteWhittleLoss {d : Type*} [Fintype d] (N : d → ℕ)
    (I g : UnitAddTorus d → ℝ) : ℝ := by
  classical
  exact if hN : ∀ i : d, 0 < N i then
    if ∀ x : UnitAddTorus d, 0 < g x then
      let _ : ∀ i : d, NeZero (N i) := fun i ↦ ⟨(hN i).ne'⟩
      (∏ i : d, (N i : ℝ))⁻¹ *
        ∑ m : (∀ i, ZMod (N i)),
          whittleIntegrand (I (fourierGridFreq N m)) (g (fourierGridFreq N m))
    else 0
  else 0

/-- Evaluation of `discreteWhittleLoss N I g` when `[∀ i, NeZero (N i)]` and `∀ x, 0 < g x`. -/
theorem discreteWhittleLoss_of_pos {d : Type*} [Fintype d] [DecidableEq d] {N : d → ℕ}
    [∀ i, NeZero (N i)] (I : UnitAddTorus d → ℝ) {g : UnitAddTorus d → ℝ}
    (hg : ∀ x, 0 < g x) :
    discreteWhittleLoss N I g =
      (∏ i : d, (N i : ℝ))⁻¹ *
        ∑ m : (∀ i, ZMod (N i)),
          whittleIntegrand (I (fourierGridFreq N m)) (g (fourierGridFreq N m)) := by
  have hN : ∀ i : d, 0 < N i := fun i ↦ Nat.pos_of_ne_zero (NeZero.ne (N i))
  dsimp only [discreteWhittleLoss]
  split_ifs
  congr 2
  ext m
  simp

/-- `discreteWhittleLoss N I g` vanishes whenever some coordinate bandwidth `N i = 0`. -/
theorem discreteWhittleLoss_of_exists_zero {d : Type*} [Fintype d] {N : d → ℕ}
    (hN : ∃ i, N i = 0) (I g : UnitAddTorus d → ℝ) :
    discreteWhittleLoss N I g = 0 := by
  obtain ⟨i₀, hi₀⟩ := hN
  dsimp only [discreteWhittleLoss]
  split_ifs with hpos
  · exact absurd hi₀ (hpos i₀).ne'
  · rfl
  · rfl

/-- `discreteWhittleLoss N I g` vanishes whenever `¬ ∀ x, 0 < g x`. -/
theorem discreteWhittleLoss_of_not_forall_pos {d : Type*} [Fintype d] (N : d → ℕ)
    (I : UnitAddTorus d → ℝ) {g : UnitAddTorus d → ℝ} (hg : ¬ ∀ x, 0 < g x) :
    discreteWhittleLoss N I g = 0 := by
  dsimp only [discreteWhittleLoss]
  split_ifs
  all_goals rfl

/-- The guarded discrete Whittle loss vanishes for the zero candidate spectral density. -/
@[simp, grind =]
theorem discreteWhittleLoss_zero_right {d : Type*} [Fintype d] (N : d → ℕ)
    (I : UnitAddTorus d → ℝ) :
    discreteWhittleLoss N I 0 = 0 :=
  discreteWhittleLoss_of_not_forall_pos N I fun h ↦ (lt_irrefl (0 : ℝ)) (h 0)

end Definitions

/-! ### 2. Quadratic Itakura–Saito coercivity and unique Whittle population identification -/

section CoercivityAndIdentification

/-- **Pointwise quadratic Itakura–Saito coercivity**: for all `0 < a` and `0 < b`,
`(a - b) ^ 2 / (2 * max a b ^ 2) ≤ itakuraSaitoDiv a b`. -/
theorem sq_sub_div_two_mul_max_sq_le_itakuraSaitoDiv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) ^ 2 / (2 * max a b ^ 2) ≤ itakuraSaitoDiv a b := by
  rw [itakuraSaitoDiv_of_pos ha hb]
  have hu : 0 < a / b := div_pos ha hb
  have hmax : max (a / b) 1 * b = max a b := by
    rw [max_mul_of_nonneg _ _ hb.le, div_mul_cancel₀ a hb.ne', one_mul]
  have hquot : (a / b - 1) ^ 2 / (2 * max (a / b) 1 ^ 2) = (a - b) ^ 2 / (2 * max a b ^ 2) := by
    have hsub : (a / b - 1) * b = a - b := by rw [sub_mul, div_mul_cancel₀ a hb.ne', one_mul]
    rw [← hmax, ← hsub]
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
    calc
      (a / b - 1) ^ 2 / (2 * (max (a / b) 1) ^ 2)
          = ((a / b - 1) ^ 2 * b ^ 2) / ((2 * (max (a / b) 1) ^ 2) * b ^ 2) :=
            (mul_div_mul_right _ _ hb2).symm
      _ = ((a / b - 1) * b) ^ 2 / (2 * (max (a / b) 1 * b) ^ 2) := by ring
  exact hquot ▸ unit_itakuraSaito_coercivity hu

/-- `itakuraSaitoDiv a b` is unconditionally nonnegative for all `a, b : ℝ`. -/
theorem itakuraSaitoDiv_nonneg (a b : ℝ) : 0 ≤ itakuraSaitoDiv a b := by
  by_cases hab : 0 < a ∧ 0 < b
  · refine le_trans ?_ (sq_sub_div_two_mul_max_sq_le_itakuraSaitoDiv hab.1 hab.2)
    have hmax : 0 < max a b := lt_max_of_lt_left hab.1
    positivity
  · rw [itakuraSaitoDiv_of_not_pos hab]

/-- On the positive orthant `0 < a` and `0 < b`, `itakuraSaitoDiv a b = 0 ↔ a = b`. -/
theorem itakuraSaitoDiv_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    itakuraSaitoDiv a b = 0 ↔ a = b := by
  refine ⟨fun h0 ↦ ?_, fun hab ↦ hab ▸ itakuraSaitoDiv_self a⟩
  have hle := sq_sub_div_two_mul_max_sq_le_itakuraSaitoDiv ha hb
  rw [h0] at hle
  have hmax : 0 < 2 * max a b ^ 2 := by
    have : 0 < max a b := lt_max_of_lt_left ha
    positivity
  have hsq_nonpos : (a - b) ^ 2 ≤ 0 := by
    have := (div_le_iff₀ hmax).mp hle
    linarith
  have hsq_zero : (a - b) ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- On the positive orthant `0 < a` and `0 < b`, `0 < itakuraSaitoDiv a b ↔ a ≠ b`. -/
theorem itakuraSaitoDiv_pos_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < itakuraSaitoDiv a b ↔ a ≠ b := by
  rw [lt_iff_le_and_ne, and_iff_right (itakuraSaitoDiv_nonneg a b), ne_comm, Ne,
    itakuraSaitoDiv_eq_zero_iff ha hb]

variable {d : Type*} [Fintype d]

private lemma integrable_whittleIntegrand_of_pos {I : UnitAddTorus d → ℝ}
    (hI : Integrable I volume) (g : C(UnitAddTorus d, ℝ)) (hg : ∀ x, 0 < g x) :
    Integrable (fun x : UnitAddTorus d ↦ whittleIntegrand (I x) (g x)) volume :=
  ((integrable_log_pos_continuous g hg).add (integrable_div_pos_continuous hI g hg)).congr
    (.of_forall fun x ↦ (whittleIntegrand_of_pos _ (hg x)).symm)

/-- **Population Whittle excess-risk identity**: for positive `f, g : C(UnitAddTorus d, ℝ)`,
`whittleLoss f g - whittleLoss f f = ∫ x, itakuraSaitoDiv (f x) (g x)`. -/
theorem whittleLoss_sub_self_eq_integral_itakuraSaitoDiv {f g : C(UnitAddTorus d, ℝ)}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    whittleLoss f g - whittleLoss f f = ∫ x : UnitAddTorus d, itakuraSaitoDiv (f x) (g x) := by
  rw [whittleLoss_of_pos f hg, whittleLoss_of_pos f hf]
  have hf_int : Integrable f volume :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub (integrable_whittleIntegrand_of_pos hf_int g hg)
    (integrable_whittleIntegrand_of_pos hf_int f hf)]
  exact integral_congr_ae (.of_forall fun x ↦
    whittleIntegrand_sub_self_eq_itakuraSaitoDiv (hf x) (hg x))

/-- **Population Whittle optimality**: for strictly positive `f, g : C(UnitAddTorus d, ℝ)`,
`whittleLoss f f ≤ whittleLoss f g`. -/
theorem whittleLoss_self_le {f g : C(UnitAddTorus d, ℝ)}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    whittleLoss f f ≤ whittleLoss f g := by
  have hsub := whittleLoss_sub_self_eq_integral_itakuraSaitoDiv hf hg
  have hnonneg : 0 ≤ ∫ x : UnitAddTorus d, itakuraSaitoDiv (f x) (g x) :=
    integral_nonneg fun x ↦ itakuraSaitoDiv_nonneg (f x) (g x)
  linarith

/-- **Unique Whittle population identification**: for strictly positive continuous spectral
densities `f, g : C(UnitAddTorus d, ℝ)`, `whittleLoss f g = whittleLoss f f ↔ g = f`. -/
theorem whittleLoss_eq_self_iff {f g : C(UnitAddTorus d, ℝ)}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    whittleLoss f g = whittleLoss f f ↔ g = f := by
  refine ⟨fun heq ↦ ?_, fun hgf ↦ by rw [hgf]⟩
  have hcont : Continuous (fun x : UnitAddTorus d ↦ itakuraSaitoDiv (f x) (g x)) :=
    continuous_itakuraSaitoDiv_comp f.continuous g.continuous hf hg
  have hint : Integrable (fun x : UnitAddTorus d ↦ itakuraSaitoDiv (f x) (g x)) volume :=
    hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_zero : ∫ x : UnitAddTorus d, itakuraSaitoDiv (f x) (g x) = 0 := by
    linarith [whittleLoss_sub_self_eq_integral_itakuraSaitoDiv hf hg]
  have hae : (fun x : UnitAddTorus d ↦ itakuraSaitoDiv (f x) (g x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ itakuraSaitoDiv_nonneg (f x) (g x))
      hint).mp hint_zero
  have hfun : (fun x : UnitAddTorus d ↦ itakuraSaitoDiv (f x) (g x)) = 0 :=
    (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  ext x
  exact ((itakuraSaitoDiv_eq_zero_iff (hf x) (hg x)).mp (congr_fun hfun x)).symm

/-- **Population `L²(UnitAddTorus d)` Whittle coercivity**: if `0 < f x ≤ M` and `0 < g x ≤ M` on
`UnitAddTorus d` (`0 < M`), then
`∫ x, (f x - g x) ^ 2 ≤ 2 * M ^ 2 * (whittleLoss f g - whittleLoss f f)`. -/
theorem integral_sq_sub_le_two_mul_sq_mul_whittleLoss_sub {f g : C(UnitAddTorus d, ℝ)}
    {M : ℝ} (hM : 0 < M) (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x)
    (hfM : ∀ x, f x ≤ M) (hgM : ∀ x, g x ≤ M) :
    ∫ x : UnitAddTorus d, (f x - g x) ^ 2 ≤ 2 * M ^ 2 * (whittleLoss f g - whittleLoss f f) := by
  rw [whittleLoss_sub_self_eq_integral_itakuraSaitoDiv hf hg, ← integral_const_mul]
  have hsq_int : Integrable (fun x : UnitAddTorus d ↦ (f x - g x) ^ 2) volume :=
    ((f.continuous.sub g.continuous).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcont_is := continuous_itakuraSaitoDiv_comp f.continuous g.continuous hf hg
  have his_int : Integrable (fun x : UnitAddTorus d ↦
      2 * M ^ 2 * itakuraSaitoDiv (f x) (g x)) volume :=
    (hcont_is.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul (2 * M ^ 2)
  refine integral_mono hsq_int his_int fun x ↦ ?_
  have hmax_pos : 0 < max (f x) (g x) := lt_max_of_lt_left (hf x)
  have hmax_le : max (f x) (g x) ≤ M := max_le (hfM x) (hgM x)
  have hmax_sq : 2 * max (f x) (g x) ^ 2 ≤ 2 * M ^ 2 := by
    have : max (f x) (g x) ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith) hmax_le
    linarith
  have hpt := sq_sub_div_two_mul_max_sq_le_itakuraSaitoDiv (hf x) (hg x)
  have hmul := (div_le_iff₀ (by positivity : 0 < 2 * max (f x) (g x) ^ 2)).mp hpt
  calc
    (f x - g x) ^ 2 ≤ itakuraSaitoDiv (f x) (g x) * (2 * max (f x) (g x) ^ 2) := hmul
    _ ≤ itakuraSaitoDiv (f x) (g x) * (2 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hmax_sq (itakuraSaitoDiv_nonneg (f x) (g x))
    _ = 2 * M ^ 2 * itakuraSaitoDiv (f x) (g x) := mul_comm _ _

/-- **Discrete Fourier-grid Whittle excess-risk identity** over `∀ i, ZMod (N i)`. -/
theorem discreteWhittleLoss_sub_self_eq_sum_itakuraSaitoDiv [DecidableEq d] {N : d → ℕ}
    [∀ i, NeZero (N i)] {f g : UnitAddTorus d → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    discreteWhittleLoss N f g - discreteWhittleLoss N f f =
      (∏ i : d, (N i : ℝ))⁻¹ *
        ∑ m : (∀ i, ZMod (N i)),
          itakuraSaitoDiv (f (fourierGridFreq N m)) (g (fourierGridFreq N m)) := by
  rw [discreteWhittleLoss_of_pos f hg, discreteWhittleLoss_of_pos f hf, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦
    whittleIntegrand_sub_self_eq_itakuraSaitoDiv (hf (fourierGridFreq N m))
      (hg (fourierGridFreq N m))

/-- **Discrete Fourier-grid Whittle optimality**: `discreteWhittleLoss N f f ≤
discreteWhittleLoss N f g` whenever `∀ x, 0 < f x` and `∀ x, 0 < g x`. -/
theorem discreteWhittleLoss_self_le {N : d → ℕ} {f g : UnitAddTorus d → ℝ}
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    discreteWhittleLoss N f f ≤ discreteWhittleLoss N f g := by
  classical
  by_cases hzero : ∃ i : d, N i = 0
  · rw [discreteWhittleLoss_of_exists_zero hzero, discreteWhittleLoss_of_exists_zero hzero]
  · push Not at hzero
    let _ : ∀ i : d, NeZero (N i) := fun i ↦ ⟨hzero i⟩
    have hsub := discreteWhittleLoss_sub_self_eq_sum_itakuraSaitoDiv (N := N) hf hg
    have hnonneg : 0 ≤ (∏ i : d, (N i : ℝ))⁻¹ *
        ∑ m : (∀ i, ZMod (N i)),
          itakuraSaitoDiv (f (fourierGridFreq N m)) (g (fourierGridFreq N m)) :=
      mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg (N i)))
        (Finset.sum_nonneg fun m _ ↦ itakuraSaitoDiv_nonneg _ _)
    linarith

/-- **Discrete Fourier-grid Whittle identification**: for `[∀ i, NeZero (N i)]` and strictly
positive `f, g : UnitAddTorus d → ℝ`, `discreteWhittleLoss N f g = discreteWhittleLoss N f f` holds
if and only if `g (fourierGridFreq N m) = f (fourierGridFreq N m)` for every `m`. -/
theorem discreteWhittleLoss_eq_self_iff {N : d → ℕ} [∀ i, NeZero (N i)]
    {f g : UnitAddTorus d → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    discreteWhittleLoss N f g = discreteWhittleLoss N f f ↔
      ∀ m : (∀ i, ZMod (N i)), g (fourierGridFreq N m) = f (fourierGridFreq N m) := by
  classical
  have hprod_pos : 0 < ∏ i : d, (N i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (N i)))
  have hsub := discreteWhittleLoss_sub_self_eq_sum_itakuraSaitoDiv (N := N) hf hg
  have hiff_zero : discreteWhittleLoss N f g = discreteWhittleLoss N f f ↔
      discreteWhittleLoss N f g - discreteWhittleLoss N f f = 0 := sub_eq_zero.symm
  rw [hiff_zero, hsub, mul_eq_zero, or_iff_right (inv_ne_zero hprod_pos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ itakuraSaitoDiv_nonneg _ _]
  exact ⟨fun hall m ↦ ((itakuraSaitoDiv_eq_zero_iff (hf _) (hg _)).mp
      (hall m (Finset.mem_univ m))).symm,
    fun hall m _ ↦ (itakuraSaitoDiv_eq_zero_iff (hf _) (hg _)).mpr (hall m).symm⟩

end CoercivityAndIdentification

/-! ### 3. Expected Whittle risk Fubini identity, finite-sample bias transfer, and consistency -/

section FubiniBiasAndConsistency

variable {d : Type*} [Fintype d]

private lemma integrable_prod_whittle_spatialTaperedPeriodogram {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ)
    {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (g : C(UnitAddTorus d, ℝ)) (hg : ∀ x, 0 < g x) :
    Integrable (fun q : Ω × UnitAddTorus d ↦
      whittleIntegrand (spatialTaperedPeriodogram D h (fun s ↦ X s q.1) q.2) (g q.2))
      (P.prod volume) := by
  let invMap : C(UnitAddTorus d, ℝ) := ⟨fun x ↦ (g x)⁻¹, g.continuous.inv₀ fun x ↦ (hg x).ne'⟩
  have hprod_div : Integrable (fun q : Ω × UnitAddTorus d ↦
      spatialTaperedPeriodogram D h (fun s ↦ X s q.1) q.2 / g q.2) (P.prod volume) := by
    simpa only [div_eq_mul_inv, invMap, ContinuousMap.coe_mk] using
      (integrable_prod_spatialTaperedPeriodogram P D h hint).mul_bdd
        (invMap.continuous.aestronglyMeasurable (μ := volume)).comp_snd
        (.of_forall fun q ↦ ContinuousMap.norm_coe_le_norm invMap q.2)
  exact (((integrable_log_pos_continuous g hg).comp_snd P).add hprod_div).congr
    (.of_forall fun q ↦ (whittleIntegrand_of_pos _ (hg q.2)).symm)

/-- **Integrability of the empirical spatial Whittle loss**: on a probability space `(Ω, P)`,
pairwise second-order integrability of `X` on `D` implies `P`-integrability of
`ω ↦ whittleLoss (spatialTaperedPeriodogram D h (fun s ↦ X s ω)) g` for any positive continuous
spectral density `g : C(UnitAddTorus d, ℝ)`. -/
theorem integrable_whittleLoss_spatialTaperedPeriodogram {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ)
    {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (g : C(UnitAddTorus d, ℝ)) (hg : ∀ x, 0 < g x) :
    Integrable (fun ω ↦ whittleLoss (spatialTaperedPeriodogram D h (fun s ↦ X s ω)) g) P :=
  (integrable_prod_whittle_spatialTaperedPeriodogram P D h hint g hg).integral_prod_left.congr
    (.of_forall fun _ ↦ (whittleLoss_of_pos _ hg).symm)

/-- **Expected Whittle risk Fubini identity**: on a probability space `(Ω, P)`,
`∫ ω, whittleLoss (spatialTaperedPeriodogram D h (X · ω)) g ∂P =
whittleLoss (fun x ↦ ∫ ω, spatialTaperedPeriodogram D h (X · ω) x ∂P) g`. -/
theorem integral_whittleLoss_spatialTaperedPeriodogram {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ)
    {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (g : C(UnitAddTorus d, ℝ)) (hg : ∀ x, 0 < g x) :
    ∫ ω, whittleLoss (spatialTaperedPeriodogram D h (fun s ↦ X s ω)) g ∂P =
      whittleLoss (fun x ↦ ∫ ω, spatialTaperedPeriodogram D h (fun s ↦ X s ω) x ∂P) g := by
  have hprod_tot := integrable_prod_whittle_spatialTaperedPeriodogram P D h hint g hg
  simp_rw [whittleLoss_of_pos _ hg]
  rw [integral_integral_swap hprod_tot]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp_rw [whittleIntegrand_of_pos _ (hg x)]
  have hI_x := integrable_spatialTaperedPeriodogram P D h hint x
  rw [integral_add (integrable_const _) (hI_x.div_const (g x)), integral_const, probReal_univ,
    one_smul, integral_div]

/-- **Finite-sample Whittle bias transfer**: if `0 < c_min ≤ g x` on `UnitAddTorus d`, `f` is
Haar-integrable, and `|(∫ ω, spatialTaperedPeriodogram D h (X · ω) x ∂P) - f x| ≤ B` uniformly in
`x`, then the expected empirical Whittle loss differs from `whittleLoss f g` by at most
`B / c_min`. -/
theorem abs_integral_whittleLoss_sub_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ)
    {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (g : C(UnitAddTorus d, ℝ)) {cmin B : ℝ} (hcpos : 0 < cmin)
    (hgge : ∀ x, cmin ≤ g x) {f : UnitAddTorus d → ℝ} (hf : Integrable f volume)
    (hbias : ∀ x, |(∫ ω, spatialTaperedPeriodogram D h (fun s ↦ X s ω) x ∂P) - f x| ≤ B) :
    |(∫ ω, whittleLoss (spatialTaperedPeriodogram D h (fun s ↦ X s ω)) g ∂P) -
        whittleLoss f g| ≤ B / cmin := by
  have hg : ∀ x, 0 < g x := fun x ↦ hcpos.trans_le (hgge x)
  rw [integral_whittleLoss_spatialTaperedPeriodogram P D h hint g hg,
    whittleLoss_of_pos _ hg, whittleLoss_of_pos f hg]
  set E_I : UnitAddTorus d → ℝ :=
    fun x ↦ ∫ ω, spatialTaperedPeriodogram D h (fun s ↦ X s ω) x ∂P
  have hEI_int : Integrable E_I volume :=
    (integrable_prod_spatialTaperedPeriodogram P D h hint).integral_prod_right
  rw [← integral_sub (integrable_whittleIntegrand_of_pos hEI_int g hg)
    (integrable_whittleIntegrand_of_pos hf g hg)]
  have hsub_eq : (fun x : UnitAddTorus d ↦ whittleIntegrand (E_I x) (g x) -
      whittleIntegrand (f x) (g x)) = fun x ↦ (E_I x - f x) / g x := by
    ext x
    rw [whittleIntegrand_of_pos _ (hg x), whittleIntegrand_of_pos _ (hg x)]
    ring
  rw [hsub_eq, ← Real.norm_eq_abs]
  have hB_nonneg : 0 ≤ B := (abs_nonneg (E_I 0 - f 0)).trans (hbias 0)
  calc
    ‖∫ x : UnitAddTorus d, (E_I x - f x) / g x‖
        ≤ ∫ x : UnitAddTorus d, ‖(E_I x - f x) / g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x : UnitAddTorus d, B / cmin := by
          refine integral_mono (integrable_div_pos_continuous (hEI_int.sub hf) g hg).norm
            (integrable_const (B / cmin)) fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (hg x)]
          exact div_le_div₀ hB_nonneg (hbias x) hcpos (hgge x)
    _ = B / cmin := by rw [integral_const, probReal_univ, one_smul]

/-- **Exact algebraic Whittle excess-risk decomposition**: for Haar-integrable `I` and strictly
positive continuous spectral densities `f, g : C(UnitAddTorus d, ℝ)`,
`whittleLoss f g - whittleLoss f f = (whittleLoss I g - whittleLoss I f) +
∫ x, (I x - f x) * ((f x)⁻¹ - (g x)⁻¹)`. -/
theorem whittle_excess_risk_decomposition {I : UnitAddTorus d → ℝ} (hI : Integrable I volume)
    {f g : C(UnitAddTorus d, ℝ)} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    whittleLoss f g - whittleLoss f f =
      (whittleLoss I g - whittleLoss I f) +
        ∫ x : UnitAddTorus d, (I x - f x) * ((f x)⁻¹ - (g x)⁻¹) := by
  have hf_int : Integrable f volume :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_Ig := integrable_whittleIntegrand_of_pos hI g hg
  have hint_If := integrable_whittleIntegrand_of_pos hI f hf
  let diffInv : C(UnitAddTorus d, ℝ) :=
    ⟨fun x ↦ (f x)⁻¹ - (g x)⁻¹,
      (f.continuous.inv₀ fun x ↦ (hf x).ne').sub (g.continuous.inv₀ fun x ↦ (hg x).ne')⟩
  have hint_lin : Integrable (fun x : UnitAddTorus d ↦ (I x - f x) * ((f x)⁻¹ - (g x)⁻¹)) volume :=
    (hI.sub hf_int).mul_bdd diffInv.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm diffInv x)
  have hsub₁ : whittleLoss f g - whittleLoss f f =
      ∫ x : UnitAddTorus d, (whittleIntegrand (f x) (g x) - whittleIntegrand (f x) (f x)) := by
    rw [whittleLoss_of_pos f hg, whittleLoss_of_pos f hf,
      ← integral_sub (integrable_whittleIntegrand_of_pos hf_int g hg)
        (integrable_whittleIntegrand_of_pos hf_int f hf)]
  have hsub₂ : whittleLoss I g - whittleLoss I f =
      ∫ x : UnitAddTorus d, (whittleIntegrand (I x) (g x) - whittleIntegrand (I x) (f x)) := by
    rw [whittleLoss_of_pos I hg, whittleLoss_of_pos I hf, ← integral_sub hint_Ig hint_If]
  have hdiff_int : Integrable (fun x : UnitAddTorus d ↦
      whittleIntegrand (I x) (g x) - whittleIntegrand (I x) (f x)) volume := hint_Ig.sub hint_If
  rw [hsub₁, hsub₂, ← integral_add hdiff_int hint_lin]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change whittleIntegrand (f x) (g x) - whittleIntegrand (f x) (f x) =
    (whittleIntegrand (I x) (g x) - whittleIntegrand (I x) (f x)) +
      (I x - f x) * ((f x)⁻¹ - (g x)⁻¹)
  rw [whittleIntegrand_of_pos _ (hg x), whittleIntegrand_of_pos _ (hf x),
    whittleIntegrand_of_pos _ (hg x), whittleIntegrand_of_pos _ (hf x)]
  simp only [div_eq_mul_inv]
  ring

/-- **Deterministic Whittle oracle inequality**: if `I` is Haar-integrable, `0 < f x ≤ M` and
`0 < g x ≤ M` on `UnitAddTorus d` (`0 < M`), and `whittleLoss I g - whittleLoss I f ≤ η`, then
`∫ x, (f x - g x) ^ 2 ≤ 2 * M ^ 2 * (η + ∫ x, (I x - f x) * ((f x)⁻¹ - (g x)⁻¹))`. -/
theorem integral_sq_sub_le_of_whittleLoss_sub_le {I : UnitAddTorus d → ℝ}
    (hI : Integrable I volume) {f g : C(UnitAddTorus d, ℝ)} {M η : ℝ} (hM : 0 < M)
    (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) (hfM : ∀ x, f x ≤ M) (hgM : ∀ x, g x ≤ M)
    (hη : whittleLoss I g - whittleLoss I f ≤ η) :
    ∫ x : UnitAddTorus d, (f x - g x) ^ 2 ≤
      2 * M ^ 2 * (η + ∫ x : UnitAddTorus d, (I x - f x) * ((f x)⁻¹ - (g x)⁻¹)) := by
  have hcoerc := integral_sq_sub_le_two_mul_sq_mul_whittleLoss_sub hM hf hg hfM hgM
  rw [whittle_excess_risk_decomposition hI hf hg] at hcoerc
  refine hcoerc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

/-- **`L²(UnitAddTorus d)` consistency of approximate Whittle spectral estimators**: let `Θ` be a
finite measurable candidate set (`[MeasurableSingletonClass Θ]`), let `gFam : Θ →
C(UnitAddTorus d, ℝ)` satisfy `0 < gFam θ x ≤ M` (`0 < M`), let `θ₀ ∈ Θ` with `f = gFam θ₀`, let
`Iemp : A → Ω → UnitAddTorus d → ℝ` be Haar-integrable for every `(α, ω)`, let `η : A → ℝ` satisfy
`η α → 0` along `Fidx`, and let `θhat : A → Ω → Θ` be measurable maps satisfying
`whittleLoss (Iemp α ω) (gFam (θhat α ω)) ≤ whittleLoss (Iemp α ω) (gFam θ₀) + η α`. If for
every `θ : Θ`, the linear spectral functional error `ω ↦ |∫ x, (Iemp α ω x - gFam θ₀ x) *
((gFam θ₀ x)⁻¹ - (gFam θ x)⁻¹)|` is eventually `P`-integrable along `Fidx` with expectation
tending to `0`, then the expected `L²(UnitAddTorus d)` squared error of `gFam (θhat α ·)`
converges to `0` along `Fidx`. -/
theorem tendsto_integral_sq_sub_of_approx_whittle {Θ Ω A : Type*} [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fidx : Filter A) (gFam : Θ → C(UnitAddTorus d, ℝ)) (θ₀ : Θ)
    {M : ℝ} (hM : 0 < M) (hgPos : ∀ θ x, 0 < gFam θ x) (hgLe : ∀ θ x, gFam θ x ≤ M)
    {Iemp : A → Ω → UnitAddTorus d → ℝ}
    (hIint : ∀ α ω, Integrable (Iemp α ω) volume)
    {η : A → ℝ} (hηlim : Tendsto η Fidx (nhds 0))
    {θhat : A → Ω → Θ} (hθmeas : ∀ α, Measurable (θhat α))
    (hopt : ∀ α ω,
      whittleLoss (Iemp α ω) (gFam (θhat α ω)) ≤
        whittleLoss (Iemp α ω) (gFam θ₀) + η α)
    (herrInt : ∀ θ : Θ, ∀ᶠ α in Fidx,
      Integrable (fun ω ↦
        |∫ x : UnitAddTorus d,
          (Iemp α ω x - gFam θ₀ x) * ((gFam θ₀ x)⁻¹ - (gFam θ x)⁻¹)|) P)
    (herrLim : ∀ θ : Θ,
      Tendsto (fun α ↦ ∫ ω,
        |∫ x : UnitAddTorus d,
          (Iemp α ω x - gFam θ₀ x) * ((gFam θ₀ x)⁻¹ - (gFam θ x)⁻¹)| ∂P)
        Fidx (nhds 0)) :
    Tendsto (fun α ↦ ∫ ω,
      (∫ x : UnitAddTorus d, (gFam (θhat α ω) x - gFam θ₀ x) ^ 2) ∂P)
      Fidx (nhds 0) := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  let L_sq : Θ → ℝ := fun θ ↦ ∫ x : UnitAddTorus d, (gFam θ x - gFam θ₀ x) ^ 2
  let err_pt : A → Θ → Ω → ℝ := fun α θ ω ↦
    |∫ x : UnitAddTorus d, (Iemp α ω x - gFam θ₀ x) * ((gFam θ₀ x)⁻¹ - (gFam θ x)⁻¹)|
  have hL_int (α : A) : Integrable (fun ω ↦ L_sq (θhat α ω)) P := by
    have hmeas : Measurable (L_sq ∘ θhat α) := (measurable_of_finite L_sq).comp (hθmeas α)
    exact Integrable.of_bound hmeas.aestronglyMeasurable (∑ θ : Θ, ‖L_sq θ‖)
      (.of_forall fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ (θhat α ω)))
  have hev_int : ∀ᶠ α in Fidx, ∀ θ : Θ, Integrable (err_pt α θ) P :=
    eventually_all.mpr herrInt
  have hpt_bound (α : A) (ω : Ω) :
      L_sq (θhat α ω) ≤ 2 * M ^ 2 * (η α + ∑ θ : Θ, err_pt α θ ω) := by
    have hslack : whittleLoss (Iemp α ω) (gFam (θhat α ω)) -
        whittleLoss (Iemp α ω) (gFam θ₀) ≤ η α := by linarith [hopt α ω]
    have horacle := integral_sq_sub_le_of_whittleLoss_sub_le (hIint α ω) hM (hgPos θ₀)
      (hgPos (θhat α ω)) (hgLe θ₀) (hgLe (θhat α ω)) hslack
    have hsymm : L_sq (θhat α ω) =
        ∫ x : UnitAddTorus d, (gFam θ₀ x - gFam (θhat α ω) x) ^ 2 :=
      integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [hsymm]
    refine horacle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hle_abs : ∫ x : UnitAddTorus d,
          (Iemp α ω x - gFam θ₀ x) * ((gFam θ₀ x)⁻¹ - (gFam (θhat α ω) x)⁻¹) ≤
        err_pt α (θhat α ω) ω := le_abs_self _
    have hle_sum : err_pt α (θhat α ω) ω ≤ ∑ θ : Θ, err_pt α θ ω :=
      Finset.single_le_sum (f := fun θ : Θ ↦ err_pt α θ ω) (fun θ _ ↦ abs_nonneg _)
        (Finset.mem_univ (θhat α ω))
    linarith
  have hupper_lim : Tendsto (fun α ↦
      2 * M ^ 2 * (η α + ∑ θ : Θ, ∫ ω, err_pt α θ ω ∂P)) Fidx (nhds 0) := by
    have hsum_lim : Tendsto (fun α ↦ ∑ θ : Θ, ∫ ω, err_pt α θ ω ∂P) Fidx (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun θ _ ↦ herrLim θ
    have hadd := hηlim.add hsum_lim
    rw [add_zero] at hadd
    simpa using hadd.const_mul (2 * M ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (.of_forall fun α ↦ integral_nonneg fun ω ↦ integral_nonneg fun x ↦ sq_nonneg _) ?_
  filter_upwards [hev_int] with α hα_int
  have hrhs_int : Integrable (fun ω ↦ 2 * M ^ 2 * (η α + ∑ θ : Θ, err_pt α θ ω)) P :=
    ((integrable_const (η α)).add
      (integrable_finsetSum Finset.univ fun θ _ ↦ hα_int θ)).const_mul (2 * M ^ 2)
  have hmono := integral_mono (hL_int α) hrhs_int (hpt_bound α)
  refine hmono.trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_const (η α))
      (integrable_finsetSum Finset.univ fun θ _ ↦ hα_int θ),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum Finset.univ fun θ _ ↦ hα_int θ]

end FubiniBiasAndConsistency

/-! ### 4. Domain-authentic `[Nontrivial]` planar Whittle identification witnesses -/

section NonVacuityWitness

/-- **Planar cosine spatial spectral density** `f(x) = 2 + Re(e_{![1, 0]}(x)) = 2 + cos(2π x_0)`
on the two-dimensional torus `UnitAddTorus (Fin 2)`. -/
def planarCosineSpectralDensity : C(UnitAddTorus (Fin 2), ℝ) :=
  ⟨fun x ↦ 2 + (mFourier ![1, 0] x).re, by fun_prop⟩

/-- Definitional unfolding of `planarCosineSpectralDensity`. -/
theorem planarCosineSpectralDensity_def :
    planarCosineSpectralDensity =
      (⟨fun x ↦ 2 + (mFourier ![1, 0] x).re, by fun_prop⟩ : C(UnitAddTorus (Fin 2), ℝ)) := by
  rfl

/-- Pointwise evaluation of `planarCosineSpectralDensity`. -/
@[simp, grind =]
theorem planarCosineSpectralDensity_apply (x : UnitAddTorus (Fin 2)) :
    planarCosineSpectralDensity x = 2 + (mFourier ![1, 0] x).re := by rfl

/-- `planarCosineSpectralDensity` is strictly positive (`≥ 1 > 0`) on `UnitAddTorus (Fin 2)`. -/
theorem planarCosineSpectralDensity_pos (x : UnitAddTorus (Fin 2)) :
    0 < planarCosineSpectralDensity x := by
  rw [planarCosineSpectralDensity_apply]
  have hle : |(mFourier ![1, 0] x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply ![1, 0] x)
  linarith [(abs_le.mp hle).1]

/-- `planarCosineSpectralDensity` is bounded above by `3` on `UnitAddTorus (Fin 2)`. -/
theorem planarCosineSpectralDensity_le_three (x : UnitAddTorus (Fin 2)) :
    planarCosineSpectralDensity x ≤ 3 := by
  rw [planarCosineSpectralDensity_apply]
  have hle : |(mFourier ![1, 0] x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply ![1, 0] x)
  linarith [(abs_le.mp hle).2]

/-- At frequency `0`, `planarCosineSpectralDensity` takes the value `3`. -/
theorem planarCosineSpectralDensity_zero : planarCosineSpectralDensity 0 = 3 := by
  rw [planarCosineSpectralDensity_apply]
  simp [mFourier]
  norm_num

/-- `planarCosineSpectralDensity` is strictly smaller under population Whittle risk at itself than
the distinct white-noise spectral density `g ≡ 2` on `UnitAddTorus (Fin 2)`. -/
theorem whittleLoss_planarCosineSpectralDensity_lt_const_two :
    whittleLoss planarCosineSpectralDensity planarCosineSpectralDensity <
      whittleLoss planarCosineSpectralDensity (ContinuousMap.const (UnitAddTorus (Fin 2)) 2) := by
  let g₂ : C(UnitAddTorus (Fin 2), ℝ) := ContinuousMap.const (UnitAddTorus (Fin 2)) 2
  have hg₂_pos : ∀ x : UnitAddTorus (Fin 2), 0 < g₂ x := fun _ ↦ two_pos
  have hle := whittleLoss_self_le planarCosineSpectralDensity_pos hg₂_pos
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hgf := (whittleLoss_eq_self_iff planarCosineSpectralDensity_pos hg₂_pos).mp heq.symm
  have h0 := DFunLike.congr_fun hgf 0
  rw [ContinuousMap.const_apply, planarCosineSpectralDensity_zero] at h0
  norm_num at h0

/-- **Domain-authentic `[Nontrivial]` positive and negative Whittle identification witness** on
`UnitAddTorus (Fin 2)`: exhibits `Nontrivial (UnitAddTorus (Fin 2))` together with two strictly
positive smooth spectral densities `f ≠ g` with strictly positive excess Whittle risk
`0 < whittleLoss f g - whittleLoss f f` and global `L²` coercivity constant `2 * 3 ^ 2 = 18`. -/
theorem exists_nontrivial_planar_whittle_identification :
    Nontrivial (UnitAddTorus (Fin 2)) ∧
      ∃ f g : C(UnitAddTorus (Fin 2), ℝ),
        (∀ x, 0 < f x) ∧ (∀ x, 0 < g x) ∧ f ≠ g ∧
          0 < whittleLoss f g - whittleLoss f f ∧
          ∫ x : UnitAddTorus (Fin 2), (f x - g x) ^ 2 ≤
            18 * (whittleLoss f g - whittleLoss f f) := by
  let g₂ : C(UnitAddTorus (Fin 2), ℝ) := ContinuousMap.const (UnitAddTorus (Fin 2)) 2
  have hg₂pos : ∀ x : UnitAddTorus (Fin 2), 0 < g₂ x := fun _ ↦ two_pos
  have hg₂le : ∀ x : UnitAddTorus (Fin 2), g₂ x ≤ 3 := fun _ ↦ by
    change (2 : ℝ) ≤ 3; norm_num
  have hcoerc :=
    integral_sq_sub_le_two_mul_sq_mul_whittleLoss_sub (f := planarCosineSpectralDensity)
      (g := g₂) (M := 3) (by norm_num) planarCosineSpectralDensity_pos hg₂pos
      planarCosineSpectralDensity_le_three hg₂le
  rw [show (2 : ℝ) * 3 ^ 2 = 18 by norm_num] at hcoerc
  refine ⟨PaperLib.UnitAddTorus.nontrivial_unitAddTorus_fin_two, planarCosineSpectralDensity, g₂,
    planarCosineSpectralDensity_pos, fun _ ↦ two_pos, fun hfg ↦ ?_,
    sub_pos.mpr whittleLoss_planarCosineSpectralDensity_lt_const_two, hcoerc⟩
  have h0 := DFunLike.congr_fun hfg 0
  rw [planarCosineSpectralDensity_zero, ContinuousMap.const_apply] at h0
  norm_num at h0

end NonVacuityWitness

end UnitAddTorus
