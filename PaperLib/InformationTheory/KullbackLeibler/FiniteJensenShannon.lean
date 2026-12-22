module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonMetric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Finite Jensen–Shannon Divergence, Laplace Representation, and Hilbert Embedding

This module develops the finite Jensen–Shannon divergence and distance (in nats and in bits) on
standard probability simplices `Convexity.StdSimplex ℝ ι`, together with Fuglede and Topsøe's
isometric Hilbert space embedding into $L^2((0, \infty); \mathbb{R}^\iota)$, metric axioms,
conditional negative definiteness, and Schoenberg fractional-power kernels:

1. **Scalar Jensen–Shannon kernel and finite divergence**: `InformationTheory.finiteJSKernel`,
   `InformationTheory.finiteJSD`, `InformationTheory.finiteJSDist`,
   `InformationTheory.finiteJSDBase2`, `InformationTheory.finiteJSDistBase2`, Shannon entropy
   characterization, measure-theoretic bridge to `InformationTheory.jensenShannonDiv`, sharp
   $\log 2$ and $1$-bit upper bounds with disjoint-support attainment, joint convexity, and
   Markov data-processing contractivity.
2. **Fuglede–Topsøe Laplace integral and Hilbert embedding**: `InformationTheory.frullani_integral`,
   `InformationTheory.finiteJSKernel_eq_integral`, `InformationTheory.jsdHilbertEmbed` into the
   sphere of radius $\sqrt{(\log 2)/2}$ in $L^2((0, \infty); \mathbb{R}^\iota)$, isometric distance
   identity `InformationTheory.dist_jsdHilbertEmbed`, metric triangle inequalities, conditional
   negative definiteness, Schoenberg fractional powers, and `Bool` vertex attainment witnesses.

## Main declarations

- `InformationTheory.finiteJSKernel`, `InformationTheory.finiteJSD`,
  `InformationTheory.finiteJSDist`, `InformationTheory.finiteJSDBase2`,
  `InformationTheory.finiteJSDistBase2`, `InformationTheory.finiteJSD_eq_shannonEntropy`,
  `InformationTheory.ofReal_finiteJSD_eq_jensenShannonDiv`,
  `InformationTheory.finiteJSD_le_log_two`, `InformationTheory.finiteJSDBase2_le_one`,
  `InformationTheory.finiteJSD_eq_log_two_iff`,
  `InformationTheory.finiteJSDBase2_eq_one_iff`, `InformationTheory.finiteJSD_convex_comb`,
  `InformationTheory.markovPushforward`, `InformationTheory.finiteJSD_markovPushforward_le`.
- `InformationTheory.frullani_integral`, `InformationTheory.finiteJSKernel_eq_integral`,
  `InformationTheory.jsdHilbertEmbed`, `InformationTheory.norm_sq_jsdHilbertEmbed`,
  `InformationTheory.norm_sq_jsdHilbertEmbed_sub`, `InformationTheory.dist_jsdHilbertEmbed`,
  `InformationTheory.finiteJSDist_triangle`, `InformationTheory.finiteJSDistBase2_triangle`,
  `InformationTheory.isConditionallyNegDef_finiteJSD`, `InformationTheory.finiteJSD_condNegDef`,
  `InformationTheory.isConditionallyNegDef_finiteJSDist_rpow`,
  `InformationTheory.posSemidef_exp_neg_mul_finiteJSDist_rpow`,
  `InformationTheory.finiteJSD_single_bool_false_true`,
  `InformationTheory.finiteJSDist_single_bool_false_true`.

## References

* Brian Keith-Norambuena, *An Information-Geometric Justification for Composite Coherence in
  Event-Based Narrative Extraction*, arXiv:2606.29118 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Convexity Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace InformationTheory

/-! ### 1. Scalar Jensen–Shannon kernel and finite Jensen–Shannon divergence -/

section FiniteJSD

/-- Elementary scalar Jensen–Shannon kernel
$\delta_{\mathrm{JS}}(x, y) = \frac{1}{2} K_{\mathrm{JS}}(x, y)
= \frac{1}{2}\bigl(x \log \frac{2x}{x+y} + y \log \frac{2y}{x+y}\bigr)$
for $x + y \ne 0$, and $0$ when $x + y = 0$. -/
def finiteJSKernel (x y : ℝ) : ℝ := (1 / 2) * jsKernel x y

/-- Definitional unfolding of `InformationTheory.finiteJSKernel`. -/
lemma finiteJSKernel_def (x y : ℝ) : finiteJSKernel x y = if x + y = 0 then 0
    else (1 / 2) * (x * Real.log (2 * x / (x + y)) + y * Real.log (2 * y / (x + y))) := by
  rw [finiteJSKernel, jsKernel_def]
  split_ifs with h
  · simp [h]
  · rfl

/-- Explicit logarithmic formula for `InformationTheory.finiteJSKernel` when $x + y > 0$. -/
theorem finiteJSKernel_of_add_pos {x y : ℝ} (hxy : 0 < x + y) :
    finiteJSKernel x y =
      (1 / 2) * (x * Real.log (2 * x / (x + y)) + y * Real.log (2 * y / (x + y))) := by
  let _ := hxy
  rw [finiteJSKernel, jsKernel_def]

/-- The scalar Jensen–Shannon kernel vanishes on the diagonal. -/
@[simp, grind =] theorem finiteJSKernel_self (x : ℝ) : finiteJSKernel x x = 0 := by
  simp [finiteJSKernel]

/-- Left-zero evaluation of `InformationTheory.finiteJSKernel`. -/
@[simp, grind =]
theorem finiteJSKernel_zero_left (y : ℝ) : finiteJSKernel 0 y = Real.log 2 / 2 * y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [finiteJSKernel]
  · rw [finiteJSKernel, jsKernel_def,
      show 2 * y / (0 + y) = 2 by rw [zero_add, mul_div_cancel_right₀ _ hy]]
    simp; ring

/-- Right-zero evaluation of `InformationTheory.finiteJSKernel`. -/
@[simp, grind =]
theorem finiteJSKernel_zero_right (x : ℝ) : finiteJSKernel x 0 = Real.log 2 / 2 * x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [finiteJSKernel]
  · rw [finiteJSKernel, jsKernel_def,
      show 2 * x / (x + 0) = 2 by rw [add_zero, mul_div_cancel_right₀ _ hx]]
    simp; ring

/-- Symmetry of `InformationTheory.finiteJSKernel`. -/
theorem finiteJSKernel_comm (x y : ℝ) : finiteJSKernel x y = finiteJSKernel y x := by
  rw [finiteJSKernel, finiteJSKernel, jsKernel_comm]

/-- Perspective representation of `finiteJSKernel x y` in terms of `klFun` when $x + y \ne 0$. -/
theorem finiteJSKernel_eq_klFun {x y : ℝ} (hxy : x + y ≠ 0) :
    finiteJSKernel x y = (x + y) / 4 * (klFun (2 * x / (x + y)) + klFun (2 * y / (x + y))) := by
  rw [finiteJSKernel, jsKernel_eq_mul_klFun_add hxy]; ring

/-- Nonnegativity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
@[simp]
theorem finiteJSKernel_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ finiteJSKernel x y :=
  mul_nonneg (by norm_num) (jsKernel_nonneg hx hy)

/-- Definiteness of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$:
`finiteJSKernel x y = 0 ↔ x = y`. -/
theorem finiteJSKernel_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    finiteJSKernel x y = 0 ↔ x = y := by
  rw [finiteJSKernel, mul_eq_zero, or_iff_right (by norm_num), jsKernel_eq_zero_iff hx hy]

/-- Sharp linear upper bound `finiteJSKernel x y ≤ (Real.log 2 / 2) * (x + y)` on
$[0, \infty)^2$. -/
theorem finiteJSKernel_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    finiteJSKernel x y ≤ Real.log 2 / 2 * (x + y) := by
  rw [finiteJSKernel]; linarith [jsKernel_le_log_two_mul_add hx hy]

/-- Equality in `InformationTheory.finiteJSKernel_le` holds if and only if $x y = 0$. -/
theorem finiteJSKernel_eq_right_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    finiteJSKernel x y = Real.log 2 / 2 * (x + y) ↔ x * y = 0 := by
  rcases (add_nonneg hx hy).eq_or_lt with _ | hs
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · set s := x + y
    have ha : 0 ≤ x / s := div_nonneg hx hs.le
    have hb : 0 ≤ y / s := div_nonneg hy hs.le
    have hab : x / s + y / s = 1 := by rw [← add_div, div_self hs.ne']
    have hscale : jsKernel x y = s * jsKernel (x / s) (y / s) := by
      rw [← jsKernel_mul, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
    have heq : (1 / 2 : ℝ) * (s * jsKernel (x / s) (y / s)) = Real.log 2 / 2 * s ↔
        jsKernel (x / s) (y / s) = Real.log 2 := by
      constructor <;> intro h
      · exact mul_left_cancel₀ hs.ne' (by linarith)
      · rw [h]; ring
    rw [finiteJSKernel, hscale, heq, jsKernel_eq_log_two_iff_of_add_eq_one ha hb hab,
      div_eq_zero_iff, div_eq_zero_iff, or_iff_left hs.ne', or_iff_left hs.ne', mul_eq_zero]

/-- Positive homogeneity of degree $1$ for `InformationTheory.finiteJSKernel`. -/
theorem finiteJSKernel_mul_nonneg {c x y : ℝ} (_hc : 0 ≤ c) :
    finiteJSKernel (c * x) (c * y) = c * finiteJSKernel x y := by
  rw [finiteJSKernel, finiteJSKernel, jsKernel_mul]; ring

/-- Subadditivity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
theorem finiteJSKernel_add_le {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    finiteJSKernel (x₁ + x₂) (y₁ + y₂) ≤ finiteJSKernel x₁ y₁ + finiteJSKernel x₂ y₂ := by
  by_cases hs₁ : x₁ + y₁ = 0
  · simp [show x₁ = 0 by linarith, show y₁ = 0 by linarith]
  · by_cases hs₂ : x₂ + y₂ = 0
    · simp [show x₂ = 0 by linarith, show y₂ = 0 by linarith]
    · have hp₁ : 0 < x₁ + y₁ := lt_of_le_of_ne (add_nonneg hx₁ hy₁) (Ne.symm hs₁)
      have hp₂ : 0 < x₂ + y₂ := lt_of_le_of_ne (add_nonneg hx₂ hy₂) (Ne.symm hs₂)
      have hp : (x₁ + x₂) + (y₁ + y₂) ≠ 0 := by linarith
      have hkl_x := mul_klFun_div_add_le (by positivity : 0 ≤ 2 * x₁)
        (by positivity : 0 ≤ 2 * x₂) hp₁ hp₂
      have hkl_y := mul_klFun_div_add_le (by positivity : 0 ≤ 2 * y₁)
        (by positivity : 0 ≤ 2 * y₂) hp₁ hp₂
      rw [finiteJSKernel_eq_klFun hp, finiteJSKernel_eq_klFun hs₁, finiteJSKernel_eq_klFun hs₂]
      rw [show (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂) by ring,
        show (2 * x₁ + 2 * x₂) / ((x₁ + x₂) + (y₁ + y₂)) =
          2 * (x₁ + x₂) / ((x₁ + x₂) + (y₁ + y₂)) by ring] at hkl_x
      rw [show (x₁ + y₁) + (x₂ + y₂) = (x₁ + x₂) + (y₁ + y₂) by ring,
        show (2 * y₁ + 2 * y₂) / ((x₁ + x₂) + (y₁ + y₂)) =
          2 * (y₁ + y₂) / ((x₁ + x₂) + (y₁ + y₂)) by ring] at hkl_y
      linarith

/-- Finite-sum subadditivity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
theorem finiteJSKernel_sum_le {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    finiteJSKernel (∑ i ∈ s, x i) (∑ i ∈ s, y i) ≤ ∑ i ∈ s, finiteJSKernel (x i) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    have hx_rest : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hy_rest : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    exact (finiteJSKernel_add_le (hx a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hx_rest)
      (hy a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hy_rest)).trans
      (add_le_add le_rfl (ih hx_rest hy_rest))

/-- Joint convexity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
theorem finiteJSKernel_convex_comb {a b x₁ x₂ y₁ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    finiteJSKernel (a * x₁ + b * x₂) (a * y₁ + b * y₂) ≤
      a * finiteJSKernel x₁ y₁ + b * finiteJSKernel x₂ y₂ :=
  (finiteJSKernel_add_le (mul_nonneg ha hx₁) (mul_nonneg hb hx₂)
    (mul_nonneg ha hy₁) (mul_nonneg hb hy₂)).trans_eq
    (by rw [finiteJSKernel_mul_nonneg ha, finiteJSKernel_mul_nonneg hb])

private lemma mul_log_two_mul_div_add {x y : ℝ} (hx : 0 ≤ x) (hxy : 0 < x + y) :
    x * Real.log (2 * x / (x + y)) = x * Real.log x - x * Real.log ((x + y) / 2) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [show 2 * x / (x + y) = x / ((x + y) / 2) by field_simp [hxy.ne'],
      Real.log_div hpos.ne' (by positivity), mul_sub]

/-- Continuity of `InformationTheory.finiteJSKernel` on $[0, \infty)^2$. -/
theorem continuousOn_finiteJSKernel :
    ContinuousOn (fun p : ℝ × ℝ ↦ finiteJSKernel p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  change 0 ≤ x₀ at hx₀; change 0 ≤ y₀ at hy₀
  by_cases hxy : x₀ + y₀ = 0
  · have hx0 : x₀ = 0 := by linarith
    have hy0 : y₀ = 0 := by linarith
    subst hx0; subst hy0
    rw [ContinuousWithinAt, finiteJSKernel_self 0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ finiteJSKernel_nonneg hp.1 hp.2)
      (eventually_of_mem self_mem_nhdsWithin fun p hp ↦ finiteJSKernel_le hp.1 hp.2)
    have hlin : Continuous (fun p : ℝ × ℝ ↦ Real.log 2 / 2 * (p.1 + p.2)) := by fun_prop
    simpa using (hlin.continuousAt (x := (0, 0))).tendsto.mono_left nhdsWithin_le_nhds
  · have hs₀ : 0 < x₀ + y₀ := lt_of_le_of_ne (add_nonneg hx₀ hy₀) (Ne.symm hxy)
    let g : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) *
      (p.1 * Real.log p.1 + p.2 * Real.log p.2 - (p.1 + p.2) * Real.log ((p.1 + p.2) / 2))
    have hg_cont : ContinuousAt g (x₀, y₀) :=
      (((Real.continuous_mul_log.comp continuous_fst).continuousAt.add
        (Real.continuous_mul_log.comp continuous_snd).continuousAt).sub
        ((continuous_fst.add continuous_snd).continuousAt.mul
          (((continuous_fst.add continuous_snd).div_const 2).continuousAt.log
            (div_pos hs₀ zero_lt_two).ne'))).const_mul (1 / 2)
    have hformula : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a + b → finiteJSKernel a b = g (a, b) := by
      intro a b ha hb hab
      rw [finiteJSKernel_def, ite_eq_right hab.ne', mul_log_two_mul_div_add ha hab,
        show 2 * b / (a + b) = 2 * b / (b + a) by ring,
        mul_log_two_mul_div_add hb (add_comm a b ▸ hab), add_comm b a]; dsimp [g]; ring
    refine hg_cont.continuousWithinAt.congr_of_eventuallyEq ?_ (hformula hx₀ hy₀ hs₀)
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).mem_nhds hs₀),
      self_mem_nhdsWithin] with p hp_pos ⟨hp1, hp2⟩
    exact hformula hp1 hp2 hp_pos

private def stdSimplexToPMF {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i),
      p.total_of_fintype, ENNReal.ofReal_one])

private lemma stdSimplexToPMF_apply_toReal {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) (i : ι) :
    (stdSimplexToPMF p i).toReal = p.weights i := by
  simp [stdSimplexToPMF, ENNReal.toReal_ofReal (p.weights_nonneg i)]

private lemma measure_eq_stdSimplexToPMF_toMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {r : Convexity.StdSimplex ℝ ι} {ξ : Measure ι}
    [IsFiniteMeasure ξ] (hξ : ∀ i, ξ.real {i} = r.weights i) :
    ξ = (stdSimplexToPMF r).toMeasure := by
  classical
  ext s _
  have hdisj : PairwiseDisjoint (↑s.toFinset : Set ι) fun i ↦ ({i} : Set ι) :=
    fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij
  have hs_eq : (⋃ i ∈ s.toFinset, ({i} : Set ι)) = s := by ext x; simp
  conv_lhs => rw [← hs_eq]
  conv_rhs => rw [← hs_eq]
  rw [measure_biUnion_finset hdisj (fun i _ ↦ measurableSet_singleton i),
    measure_biUnion_finset hdisj (fun i _ ↦ measurableSet_singleton i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hξi : ξ {i} = ENNReal.ofReal (ξ.real {i}) :=
    (ENNReal.ofReal_toReal (measure_ne_top ξ {i})).symm
  rw [hξi, hξ i,
    (stdSimplexToPMF r).toMeasure_apply_singleton i (measurableSet_singleton i),
    stdSimplexToPMF, PMF.ofFintype_apply]

/-- Finite Jensen–Shannon divergence $D_{\mathrm{JS}}(p, q)$ (in nats) on $\Delta_\iota$,
factored onto `InformationTheory.jensenShannonDiv`. -/
def finiteJSD {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  (jensenShannonDiv (@PMF.toMeasure ι ⊤ (stdSimplexToPMF p))
    (@PMF.toMeasure ι ⊤ (stdSimplexToPMF q))).toReal

/-- Definitional unfolding of `InformationTheory.finiteJSD`. -/
lemma finiteJSD_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = ∑ i : ι, finiteJSKernel (p.weights i) (q.weights i) := by
  have h := two_mul_toReal_jensenShannonDiv_pmf_eq_tsum (stdSimplexToPMF p) (stdSimplexToPMF q)
  rw [tsum_fintype] at h
  have hsum : ∑ x : ι, jsKernel ((stdSimplexToPMF p) x).toReal ((stdSimplexToPMF q) x).toReal =
      ∑ i : ι, jsKernel (p.weights i) (q.weights i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [stdSimplexToPMF_apply_toReal, stdSimplexToPMF_apply_toReal]
  rw [hsum] at h
  calc finiteJSD p q
      = (1 / 2 : ℝ) * (2 * (jensenShannonDiv (@PMF.toMeasure ι ⊤ (stdSimplexToPMF p))
          (@PMF.toMeasure ι ⊤ (stdSimplexToPMF q))).toReal) := by rw [finiteJSD]; ring
    _ = (1 / 2 : ℝ) * ∑ i : ι, jsKernel (p.weights i) (q.weights i) := by rw [h]
    _ = ∑ i : ι, finiteJSKernel (p.weights i) (q.weights i) := by
        rw [Finset.mul_sum]; rfl

/-- Finite Jensen–Shannon distance $d_{\mathrm{JS}}(p, q) = \sqrt{D_{\mathrm{JS}}(p, q)}$,
factored onto `InformationTheory.pmfJensenShannonDist`. -/
def finiteJSDist {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  pmfJensenShannonDist (stdSimplexToPMF p) (stdSimplexToPMF q)

/-- Definitional unfolding of `InformationTheory.finiteJSDist`. -/
lemma finiteJSDist_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p q = √(finiteJSD p q) := by
  rw [finiteJSDist, pmfJensenShannonDist_def, jensenShannonDist_def, finiteJSD]

/-- Base-2 finite Jensen–Shannon divergence $D_{\mathrm{JS}}(p, q) / \log 2$ (in bits). -/
def finiteJSDBase2 {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  finiteJSD p q / Real.log 2

/-- Definitional unfolding of `InformationTheory.finiteJSDBase2`. -/
lemma finiteJSDBase2_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDBase2 p q = finiteJSD p q / Real.log 2 := by rfl

/-- Base-2 finite Jensen–Shannon distance $\sqrt{D_{\mathrm{JS}}(p, q) / \log 2}$. -/
def finiteJSDistBase2 {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) : ℝ :=
  √(finiteJSDBase2 p q)

/-- Definitional unfolding of `InformationTheory.finiteJSDistBase2`. -/
lemma finiteJSDistBase2_def {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q = √(finiteJSDBase2 p q) := by rfl

/-- **Shannon entropy characterization of finite Jensen–Shannon divergence**:
$D_{\mathrm{JS}}(p, q) = H\bigl(\frac{p + q}{2}\bigr) - \frac{1}{2}\bigl(H(p) + H(q)\bigr)$. -/
theorem finiteJSD_eq_shannonEntropy {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = finiteShannonEntropy (fun i ↦ (p.weights i + q.weights i) / 2) -
      (finiteShannonEntropy p.weights + finiteShannonEntropy q.weights) / 2 := by
  rw [finiteJSD_def, finiteShannonEntropy_def, finiteShannonEntropy_def, finiteShannonEntropy_def,
    ← neg_add, neg_div, sub_neg_eq_add, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set x := p.weights i; set y := q.weights i
  have hx : 0 ≤ x := p.weights_nonneg i; have hy : 0 ≤ y := q.weights_nonneg i
  by_cases hxy : x + y = 0
  · simp [show x = 0 by linarith, show y = 0 by linarith]
  · have hs : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    rw [finiteJSKernel_def, ite_eq_right hxy, mul_log_two_mul_div_add hx hs,
      show 2 * y / (x + y) = 2 * y / (y + x) by ring,
      mul_log_two_mul_div_add hy (add_comm x y ▸ hs), add_comm y x]; ring

/-- **Measure-theoretic bridge**: for any finite measures $\mu, \nu$ on a finite measurable
singleton space $\iota$ realizing the singleton masses of $p, q \in \Delta_\iota$,
`ENNReal.ofReal (finiteJSD p q) = jensenShannonDiv μ ν`. -/
theorem ofReal_finiteJSD_eq_jensenShannonDiv {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {p q : Convexity.StdSimplex ℝ ι}
    {μ ν : Measure ι} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ i, μ.real {i} = p.weights i) (hν : ∀ i, ν.real {i} = q.weights i) :
    ENNReal.ofReal (finiteJSD p q) = jensenShannonDiv μ ν := by
  rw [measure_eq_stdSimplexToPMF_toMeasure hμ, measure_eq_stdSimplexToPMF_toMeasure hν,
    jensenShannonDiv_toMeasure_pmf]
  have hne : jensenShannonDiv (@PMF.toMeasure ι ⊤ (stdSimplexToPMF p))
      (@PMF.toMeasure ι ⊤ (stdSimplexToPMF q)) ≠ ∞ :=
    let _ : MeasurableSpace ι := ⊤; jensenShannonDiv_ne_top
  rw [finiteJSD]
  exact ENNReal.ofReal_toReal hne

/-- Symmetry of `InformationTheory.finiteJSD`. -/
theorem finiteJSD_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = finiteJSD q p := by
  rw [finiteJSD, finiteJSD, jensenShannonDiv_comm]

/-- Nonnegativity of `InformationTheory.finiteJSD`. -/
@[simp] theorem finiteJSD_nonneg {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    0 ≤ finiteJSD p q := by
  rw [finiteJSD]; exact ENNReal.toReal_nonneg

/-- Self-divergence vanishes for `InformationTheory.finiteJSD`. -/
@[simp, grind =] theorem finiteJSD_self {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    finiteJSD p p = 0 := by simp [finiteJSD_def]

/-- Definiteness of `InformationTheory.finiteJSD`: `finiteJSD p q = 0 ↔ p = q`. -/
@[simp, grind =] theorem finiteJSD_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSD p q = 0 ↔ p = q := by
  rw [finiteJSD_def, Finset.sum_eq_zero_iff_of_nonneg
    fun i _ ↦ finiteJSKernel_nonneg (p.weights_nonneg i) (q.weights_nonneg i)]
  simp_rw [finiteJSKernel_eq_zero_iff (p.weights_nonneg _) (q.weights_nonneg _)]
  exact ⟨fun h ↦ Convexity.StdSimplex.ext (Finsupp.ext fun i ↦ h i (Finset.mem_univ i)),
    fun h i _ ↦ by rw [h]⟩

/-- Universal $\log 2$ upper bound for `InformationTheory.finiteJSD`. -/
theorem finiteJSD_le_log_two {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q ≤ Real.log 2 := by
  calc finiteJSD p q ≤ ∑ i : ι, Real.log 2 / 2 * (p.weights i + q.weights i) := by
        rw [finiteJSD_def]
        exact Finset.sum_le_sum fun i _ ↦
          finiteJSKernel_le (p.weights_nonneg i) (q.weights_nonneg i)
    _ = Real.log 2 / 2 * (∑ i : ι, p.weights i + ∑ i : ι, q.weights i) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = Real.log 2 := by rw [p.total_of_fintype, q.total_of_fintype]; ring

/-- Nonnegativity of `InformationTheory.finiteJSDBase2`. -/
@[simp] theorem finiteJSDBase2_nonneg {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    0 ≤ finiteJSDBase2 p q := div_nonneg (finiteJSD_nonneg p q) (Real.log_nonneg (by norm_num))

/-- Self-divergence vanishes for `InformationTheory.finiteJSDBase2`. -/
@[simp, grind =] theorem finiteJSDBase2_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : finiteJSDBase2 p p = 0 := by simp [finiteJSDBase2_def]

/-- Symmetry of `InformationTheory.finiteJSDBase2`. -/
theorem finiteJSDBase2_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDBase2 p q = finiteJSDBase2 q p := by
  rw [finiteJSDBase2_def, finiteJSD_comm, ← finiteJSDBase2_def]

/-- Definiteness of `InformationTheory.finiteJSDBase2`. -/
@[simp, grind =] theorem finiteJSDBase2_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSDBase2 p q = 0 ↔ p = q := by
  rw [finiteJSDBase2_def, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne',
    finiteJSD_eq_zero_iff]

/-- Universal unit upper bound `finiteJSDBase2 p q ≤ 1` (in bits). -/
theorem finiteJSDBase2_le_one {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDBase2 p q ≤ 1 := (div_le_one (Real.log_pos one_lt_two)).2 (finiteJSD_le_log_two p q)

/-- **Disjoint-support attainment of $\log 2$**: `finiteJSD p q = Real.log 2` if and only if
$p_i q_i = 0$ for every $i \in \iota$. -/
theorem finiteJSD_eq_log_two_iff {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD p q = Real.log 2 ↔ ∀ i : ι, p.weights i * q.weights i = 0 := by
  have hlog_eq : Real.log 2 = ∑ i : ι, Real.log 2 / 2 * (p.weights i + q.weights i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, p.total_of_fintype, q.total_of_fintype]; ring
  rw [finiteJSD_def, hlog_eq, Finset.sum_eq_sum_iff_of_le
    fun i _ ↦ finiteJSKernel_le (p.weights_nonneg i) (q.weights_nonneg i)]
  simp_rw [Finset.mem_univ, true_implies,
    finiteJSKernel_eq_right_iff (p.weights_nonneg _) (q.weights_nonneg _)]

/-- **Disjoint-support attainment of $1$ bit**: `finiteJSDBase2 p q = 1` if and only if
$p_i q_i = 0$ for every $i \in \iota$. -/
theorem finiteJSDBase2_eq_one_iff {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDBase2 p q = 1 ↔ ∀ i : ι, p.weights i * q.weights i = 0 := by
  rw [finiteJSDBase2_def, div_eq_one_iff_eq (Real.log_pos one_lt_two).ne', finiteJSD_eq_log_two_iff]

/-- **Joint convexity of finite Jensen–Shannon divergence** on
$\Delta_\iota \times \Delta_\iota$. -/
theorem finiteJSD_convex_comb {ι : Type*} [Fintype ι] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (p₁ p₂ q₁ q₂ : Convexity.StdSimplex ℝ ι) :
    finiteJSD (Convexity.convexCombPair a b ha hb hab p₁ p₂)
        (Convexity.convexCombPair a b ha hb hab q₁ q₂) ≤
      a * finiteJSD p₁ q₁ + b * finiteJSD p₂ q₂ := by
  simp only [finiteJSD_def, Convexity.StdSimplex.weights_convexCombPair, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ finiteJSKernel_convex_comb ha hb (p₁.weights_nonneg i)
    (p₂.weights_nonneg i) (q₁.weights_nonneg i) (q₂.weights_nonneg i)

/-- Pushforward of $p \in \Delta_\iota$ along a row-stochastic Markov kernel
$K : \iota \times \kappa \to \mathbb{R}$. -/
def markovPushforward {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, ∑ j, K i j = 1)
    (p : Convexity.StdSimplex ℝ ι) : Convexity.StdSimplex ℝ κ where
  weights := Finsupp.equivFunOnFinite.symm (fun j ↦ ∑ i : ι, p.weights i * K i j)
  nonneg j := by
    simpa using Finset.sum_nonneg fun i _ ↦ mul_nonneg (p.weights_nonneg i) (hK_nonneg i j)
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]; simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hK_row, mul_one, p.total_of_fintype]

/-- Definitional unfolding of `InformationTheory.markovPushforward`. -/
lemma markovPushforward_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, ∑ j, K i j = 1)
    (p : Convexity.StdSimplex ℝ ι) :
    (markovPushforward K hK_nonneg hK_row p).weights =
      Finsupp.equivFunOnFinite.symm (fun j ↦ ∑ i : ι, p.weights i * K i j) := by rfl

/-- Coordinate evaluation of `InformationTheory.markovPushforward`. -/
@[simp, grind =] theorem markovPushforward_weights {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, ∑ j, K i j = 1)
    (p : Convexity.StdSimplex ℝ ι) (j : κ) :
    (markovPushforward K hK_nonneg hK_row p).weights j = ∑ i : ι, p.weights i * K i j := by rfl

/-- **Markov data-processing inequality for finite Jensen–Shannon divergence**:
$D_{\mathrm{JS}}(K_* p, K_* q) \le D_{\mathrm{JS}}(p, q)$ for any row-stochastic matrix $K$. -/
theorem finiteJSD_markovPushforward_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℝ) (hK_nonneg : ∀ i j, 0 ≤ K i j) (hK_row : ∀ i, ∑ j, K i j = 1)
    (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSD (markovPushforward K hK_nonneg hK_row p)
      (markovPushforward K hK_nonneg hK_row q) ≤ finiteJSD p q := by
  simp only [finiteJSD_def, markovPushforward_weights]
  calc ∑ j : κ, finiteJSKernel (∑ i : ι, p.weights i * K i j) (∑ i : ι, q.weights i * K i j)
      ≤ ∑ j : κ, ∑ i : ι, finiteJSKernel (p.weights i * K i j) (q.weights i * K i j) :=
        Finset.sum_le_sum fun j _ ↦ finiteJSKernel_sum_le Finset.univ
          (fun i _ ↦ mul_nonneg (p.weights_nonneg i) (hK_nonneg i j))
          (fun i _ ↦ mul_nonneg (q.weights_nonneg i) (hK_nonneg i j))
    _ = ∑ i : ι, (∑ j : κ, K i j) * finiteJSKernel (p.weights i) (q.weights i) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm (p.weights i), mul_comm (q.weights i),
          finiteJSKernel_mul_nonneg (hK_nonneg i j)]
    _ = ∑ i : ι, finiteJSKernel (p.weights i) (q.weights i) := by simp [hK_row]

end FiniteJSD

/-! ### 2. Fuglede–Topsøe Laplace integral and isometric Hilbert embedding -/

section HilbertEmbedding

private lemma integrableOn_and_frullani_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-a * u) - Real.exp (-b * u)) / u) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-a * u) - Real.exp (-b * u)) / u = Real.log (b / a) := by
  let g : ℝ → ℝ := fun u ↦ (Real.exp (-a * u) - Real.exp (-b * u)) / u
  have hinner_u : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
      (∫⁻ s, ENNReal.ofReal (Real.exp (-s * u)) ∂(volume.restrict (Set.Ioo a b))) =
        ENNReal.ofReal (g u) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
    have hu_pos : 0 < u := hu
    have hint_s : IntegrableOn (fun s : ℝ ↦ Real.exp (-s * u)) (Set.Ioo a b) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun s ↦ (Real.exp_pos _).le)]
    congr 1; rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hab.le]
    have hderiv : ∀ s ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s * u) / u) (Real.exp (-s * u)) s := fun s _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * u)) (-u * Real.exp (-s * u)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-u)).exp
      exact (hd.neg.div_const u).congr_deriv (by field_simp [hu_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a b)]; dsimp [g]; ring
  have hinner_s : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      (∫⁻ u, ENNReal.ofReal (Real.exp (-s * u)) ∂(volume.restrict (Set.Ioi 0))) =
        ENNReal.ofReal (1 / s) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo a b))] with s hs
    have hs_pos : 0 < s := ha.trans hs.1
    have hint_u : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 0) := by
      simpa only [pow_zero, one_mul, neg_mul] using
        TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hs_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall fun u ↦ (Real.exp_pos _).le)]
    congr 1
    simpa only [pow_zero, one_mul, neg_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
      using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hs_pos
  have hint_inv : IntegrableOn (fun s : ℝ ↦ 1 / s) (Set.Ioo a b) :=
    ((continuousOn_const (c := (1 : ℝ))).div (continuousOn_id' (Set.Icc a b))
      fun s (hs : s ∈ Set.Icc a b) ↦
        (ha.trans_le (Set.mem_Icc.1 hs).1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnn_inv : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), 0 ≤ 1 / s :=
    ae_restrict_of_forall_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo a b))
      fun s (hs : s ∈ Set.Ioo a b) ↦ one_div_nonneg.2 (ha.trans (Set.mem_Ioo.1 hs).1).le
  have hrhs_eval : (∫⁻ s, ENNReal.ofReal (1 / s) ∂(volume.restrict (Set.Ioo a b))) =
      ENNReal.ofReal (Real.log (b / a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_inv hnn_inv]; congr 1
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
    simp_rw [one_div]; rw [integral_inv_of_pos ha (ha.trans hab)]
  have hswap : (∫⁻ u, ENNReal.ofReal (g u) ∂(volume.restrict (Set.Ioi 0))) =
      ENNReal.ofReal (Real.log (b / a)) := by
    calc (∫⁻ u, ENNReal.ofReal (g u) ∂(volume.restrict (Set.Ioi 0)))
        = ∫⁻ u, (∫⁻ s, ENNReal.ofReal (Real.exp (-s * u)) ∂(volume.restrict (Set.Ioo a b)))
            ∂(volume.restrict (Set.Ioi 0)) := (lintegral_congr_ae hinner_u).symm
      _ = ∫⁻ s, (∫⁻ u, ENNReal.ofReal (Real.exp (-s * u)) ∂(volume.restrict (Set.Ioi 0)))
            ∂(volume.restrict (Set.Ioo a b)) :=
          lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
      _ = ∫⁻ s, ENNReal.ofReal (1 / s) ∂(volume.restrict (Set.Ioo a b)) :=
          lintegral_congr_ae hinner_s
      _ = ENNReal.ofReal (Real.log (b / a)) := hrhs_eval
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] g := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with u hu
    have hu_pos : 0 < u := hu
    exact div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))) hu_pos.le
  have hg_int : Integrable g (volume.restrict (Set.Ioi 0)) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Measurable.aemeasurable (by fun_prop)).aestronglyMeasurable hg_nn).1
      (hswap ▸ ENNReal.ofReal_ne_top)
  exact ⟨hg_int, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hg_nn)
    (Real.log_nonneg ((one_le_div ha).2 hab.le))).1
    (by rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hswap])⟩

private lemma integrableOn_frullani {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-a * u) - Real.exp (-b * u)) / u) (Set.Ioi 0) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (integrableOn_and_frullani_of_lt ha hab).1
  · simp only [sub_self, zero_div]; exact integrableOn_zero
  · exact (integrableOn_and_frullani_of_lt hb hba).1.neg.congr_fun
      (fun u _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioi

/-- **Frullani's integral identity**: for all $a, b > 0$,
$\int_0^\infty \frac{e^{-a u} - e^{-b u}}{u}\,\mathrm{d}u = \log(b / a)$. -/
theorem frullani_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-a * u) - Real.exp (-b * u)) / u = Real.log (b / a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (integrableOn_and_frullani_of_lt ha hab).2
  · simp [div_self ha.ne']
  · have h := (integrableOn_and_frullani_of_lt hb hba).2
    have hneg : (fun u : ℝ ↦ (Real.exp (-a * u) - Real.exp (-b * u)) / u) =
        fun u : ℝ ↦ -((Real.exp (-b * u) - Real.exp (-a * u)) / u) := by ext u; ring
    rw [hneg, integral_neg (f := fun u : ℝ ↦ (Real.exp (-b * u) - Real.exp (-a * u)) / u),
      h, ← Real.log_inv, inv_div]

/-- **Fuglede–Topsøe Laplace square-integral representation**: for all $x, y \ge 0$,
$\delta_{\mathrm{JS}}(x, y) = \frac{1}{4}\int_0^\infty
\bigl(\frac{e^{-ux} - e^{-uy}}{u}\bigr)^2\,\mathrm{d}u$. -/
theorem finiteJSKernel_eq_integral {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    finiteJSKernel x y =
      (1 / 4) * ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-u * x) - Real.exp (-u * y)) / u) ^ 2 := by
  have hfun : (fun u : ℝ ↦ ((Real.exp (-u * x) - Real.exp (-u * y)) / u) ^ 2) =
      fun u : ℝ ↦ (jsProfile (2 * y) u - jsProfile (2 * x) u) ^ 2 := by
    ext u
    simp only [jsProfile_def, show (2 * y / 2) = y by ring, show (2 * x / 2) = x by ring,
      show -y * u = -u * y by ring, show -x * u = -u * x by ring]
    ring
  rw [hfun, integral_sq_sub_jsProfile (mul_nonneg zero_le_two hy) (mul_nonneg zero_le_two hx),
    jsKernel_mul, jsKernel_comm, finiteJSKernel]
  ring

private def jsdEmbedRaw {ι : Type*} (p : Convexity.StdSimplex ℝ ι) :
    ℝ → EuclideanSpace ℝ ι :=
  fun u ↦ WithLp.toLp 2 (fun i ↦ (1 / 2 : ℝ) * jsProfile (2 * p.weights i) u)

private lemma memLp_jsdHilbertEmbed {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    MemLp (jsdEmbedRaw p) 2 (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hcont : ContinuousOn (jsdEmbedRaw p) (Set.Ioi (0 : ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp_continuousOn <| continuousOn_pi.2 fun i ↦ by
      change ContinuousOn (fun u : ℝ ↦ (1 / 2 : ℝ) * jsProfile (2 * p.weights i) u)
        (Set.Ioi (0 : ℝ))
      simp only [jsProfile_def]
      fun_prop (disch := intro u hu; exact (Set.mem_Ioi.1 hu).ne')
  rw [memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable measurableSet_Ioi)]
  have hnorm_sq : (fun u : ℝ ↦ ‖jsdEmbedRaw p u‖ ^ 2) = fun u : ℝ ↦ ∑ i : ι, (1 / 4 : ℝ) *
      jsProfile (2 * p.weights i) u ^ 2 := by
    ext u; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [jsdEmbedRaw, Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm_sq]; exact integrable_finsetSum Finset.univ fun i _ ↦
    ((memLp_jsProfile (mul_nonneg zero_le_two (p.weights_nonneg i))).integrable_sq).const_mul
      (1 / 4)

/-- **Fuglede–Topsøe Hilbert space embedding**: maps $p \in \Delta_\iota$ to the
$L^2((0, \infty); \mathbb{R}^\iota)$ class of
$u \mapsto \bigl(\frac{1 - e^{-u p_i}}{2 u}\bigr)_{i \in \iota}$. -/
def jsdHilbertEmbed {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    MeasureTheory.Lp (EuclideanSpace ℝ ι) 2 (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
  (memLp_jsdHilbertEmbed p).toLp (jsdEmbedRaw p)

/-- Almost-everywhere representative of `InformationTheory.jsdHilbertEmbed`. -/
theorem jsdHilbertEmbed_coeFn {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    (jsdHilbertEmbed p : ℝ → EuclideanSpace ℝ ι) =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)]
      fun u ↦ WithLp.toLp 2 (fun i ↦ (1 - Real.exp (-u * p.weights i)) / (2 * u)) := by
  refine (memLp_jsdHilbertEmbed p).coeFn_toLp.trans (.of_forall fun u ↦ ?_)
  ext i
  simp only [jsdEmbedRaw, jsProfile_def, show (2 * p.weights i / 2) = p.weights i by ring,
    show -p.weights i * u = -u * p.weights i by ring]
  ring

/-- **Spherical Hilbert image**: every embedded distribution lies on the sphere of radius
$\sqrt{(\log 2) / 2}$ in $L^2((0, \infty); \mathbb{R}^\iota)$. -/
theorem norm_sq_jsdHilbertEmbed {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ ι) :
    ‖jsdHilbertEmbed p‖ ^ 2 = Real.log 2 / 2 := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hnorm : ‖jsdHilbertEmbed p‖ ^ 2 = ∫ u, ‖jsdEmbedRaw p u‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae
      ((show (jsdHilbertEmbed p : ℝ → EuclideanSpace ℝ ι) =ᵐ[μ] jsdEmbedRaw p from
        (memLp_jsdHilbertEmbed p).coeFn_toLp).mono fun u hu ↦ ?_)
    dsimp only; rw [real_inner_self_eq_norm_sq, hu]
  have hpw : (fun u : ℝ ↦ ‖jsdEmbedRaw p u‖ ^ 2) = fun u : ℝ ↦ ∑ i : ι, (1 / 4 : ℝ) *
      (jsProfile (2 * p.weights i) - jsProfile 0) u ^ 2 := by
    ext u; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [jsdEmbedRaw, Pi.sub_apply, jsProfile_def, zero_div, neg_zero, zero_mul,
      Real.exp_zero, sub_self, sub_zero, Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm, hpw]; dsimp only [μ]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((memLp_jsProfile (mul_nonneg zero_le_two (p.weights_nonneg i))).sub
      (memLp_jsProfile le_rfl)).integrable_sq.const_mul (1 / 4)]
  simp_rw [Pi.sub_apply, integral_const_mul,
    integral_sq_sub_jsProfile (mul_nonneg zero_le_two (p.weights_nonneg _)) le_rfl,
    show ∀ x : ℝ, (1 / 4 : ℝ) * jsKernel (2 * x) 0 = finiteJSKernel x 0 by
      intro x; rw [← mul_zero (2 : ℝ), jsKernel_mul, mul_zero, finiteJSKernel]; ring,
    finiteJSKernel_zero_right, ← Finset.mul_sum, p.total_of_fintype, mul_one]

/-- **Squared-norm isometric embedding identity**:
$\|\Phi_{\mathrm{JS}}(p) - \Phi_{\mathrm{JS}}(q)\|^2 = D_{\mathrm{JS}}(p, q)$. -/
theorem norm_sq_jsdHilbertEmbed_sub {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    ‖jsdHilbertEmbed p - jsdHilbertEmbed q‖ ^ 2 = finiteJSD p q := by
  let μ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hnorm : ‖jsdHilbertEmbed p - jsdHilbertEmbed q‖ ^ 2 =
      ∫ u, ‖jsdEmbedRaw p u - jsdEmbedRaw q u‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hsub := (Lp.coeFn_sub (jsdHilbertEmbed p) (jsdHilbertEmbed q)).trans
      ((show (jsdHilbertEmbed p : ℝ → EuclideanSpace ℝ ι) =ᵐ[μ] jsdEmbedRaw p from
        (memLp_jsdHilbertEmbed p).coeFn_toLp).sub
        (show (jsdHilbertEmbed q : ℝ → EuclideanSpace ℝ ι) =ᵐ[μ] jsdEmbedRaw q from
          (memLp_jsdHilbertEmbed q).coeFn_toLp))
    refine integral_congr_ae (hsub.mono fun u hu ↦ ?_)
    dsimp only; rw [real_inner_self_eq_norm_sq, hu]; rfl
  have hpw : (fun u : ℝ ↦ ‖jsdEmbedRaw p u - jsdEmbedRaw q u‖ ^ 2) = fun u : ℝ ↦
      ∑ i : ι, (1 / 4 : ℝ) *
        (jsProfile (2 * p.weights i) - jsProfile (2 * q.weights i)) u ^ 2 := by
    ext u; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [jsdEmbedRaw, PiLp.sub_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs]; ring
  rw [hnorm, hpw]; dsimp only [μ]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    ((memLp_jsProfile (mul_nonneg zero_le_two (p.weights_nonneg i))).sub
      (memLp_jsProfile (mul_nonneg zero_le_two (q.weights_nonneg i)))).integrable_sq.const_mul
      (1 / 4)]
  simp_rw [Pi.sub_apply, integral_const_mul,
    integral_sq_sub_jsProfile (mul_nonneg zero_le_two (p.weights_nonneg _))
      (mul_nonneg zero_le_two (q.weights_nonneg _)),
    jsKernel_mul, show (1 / 4 : ℝ) * (2 * jsKernel (p.weights _) (q.weights _)) =
      finiteJSKernel (p.weights _) (q.weights _) by rw [finiteJSKernel]; ring,
    finiteJSD_def]

/-- **Isometric Hilbert space embedding**:
$\mathrm{dist}(\Phi_{\mathrm{JS}}(p), \Phi_{\mathrm{JS}}(q)) = d_{\mathrm{JS}}(p, q)$. -/
theorem dist_jsdHilbertEmbed {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    dist (jsdHilbertEmbed p) (jsdHilbertEmbed q) = finiteJSDist p q := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sq_jsdHilbertEmbed_sub, finiteJSDist_def]

/-- Nonnegativity of `InformationTheory.finiteJSDist`. -/
@[simp] theorem finiteJSDist_nonneg {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    0 ≤ finiteJSDist p q := by
  rw [finiteJSDist_def]; exact Real.sqrt_nonneg _

/-- Squared Jensen–Shannon distance recovers `InformationTheory.finiteJSD`. -/
theorem sq_finiteJSDist {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p q ^ 2 = finiteJSD p q := by
  rw [finiteJSDist_def, Real.sq_sqrt (finiteJSD_nonneg p q)]

/-- Zero self-distance for `InformationTheory.finiteJSDist`. -/
@[simp, grind =] theorem finiteJSDist_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : finiteJSDist p p = 0 := by simp [finiteJSDist_def]

/-- Symmetry of `InformationTheory.finiteJSDist`. -/
theorem finiteJSDist_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p q = finiteJSDist q p := by
  rw [finiteJSDist_def, finiteJSD_comm, ← finiteJSDist_def]

/-- **Triangle inequality for the Jensen–Shannon distance** $d_{\mathrm{JS}}$. -/
theorem finiteJSDist_triangle {ι : Type*} [Fintype ι] (p q r : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p r ≤ finiteJSDist p q + finiteJSDist q r :=
  pmfJensenShannonDist_triangle (stdSimplexToPMF p) (stdSimplexToPMF q) (stdSimplexToPMF r)

/-- Definiteness of `InformationTheory.finiteJSDist`: `finiteJSDist p q = 0 ↔ p = q`. -/
@[simp, grind =] theorem finiteJSDist_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSDist p q = 0 ↔ p = q := by
  rw [finiteJSDist_def, Real.sqrt_eq_zero (finiteJSD_nonneg p q), finiteJSD_eq_zero_iff]

/-- Universal $\sqrt{\log 2}$ upper bound for `InformationTheory.finiteJSDist`. -/
theorem finiteJSDist_le_sqrt_log_two {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDist p q ≤ √(Real.log 2) := by
  rw [finiteJSDist_def]; exact Real.sqrt_le_sqrt (finiteJSD_le_log_two p q)

/-- Rescaling identity `finiteJSDistBase2 p q = finiteJSDist p q / √(Real.log 2)`. -/
theorem finiteJSDistBase2_eq_div {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q = finiteJSDist p q / √(Real.log 2) := by
  rw [finiteJSDistBase2_def, finiteJSDBase2_def, finiteJSDist_def,
    Real.sqrt_div (finiteJSD_nonneg p q)]

/-- Nonnegativity of `InformationTheory.finiteJSDistBase2`. -/
@[simp] theorem finiteJSDistBase2_nonneg {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    0 ≤ finiteJSDistBase2 p q := Real.sqrt_nonneg _

/-- Squared base-2 Jensen–Shannon distance recovers `InformationTheory.finiteJSDBase2`. -/
theorem sq_finiteJSDistBase2 {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q ^ 2 = finiteJSDBase2 p q := by
  rw [finiteJSDistBase2_def, Real.sq_sqrt (finiteJSDBase2_nonneg p q)]

/-- Zero self-distance for `InformationTheory.finiteJSDistBase2`. -/
@[simp, grind =] theorem finiteJSDistBase2_self {ι : Type*} [Fintype ι]
    (p : Convexity.StdSimplex ℝ ι) : finiteJSDistBase2 p p = 0 := by simp [finiteJSDistBase2_def]

/-- Symmetry of `InformationTheory.finiteJSDistBase2`. -/
theorem finiteJSDistBase2_comm {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q = finiteJSDistBase2 q p := by
  rw [finiteJSDistBase2_def, finiteJSDBase2_comm, ← finiteJSDistBase2_def]

/-- **Triangle inequality for the base-2 Jensen–Shannon distance**. -/
theorem finiteJSDistBase2_triangle {ι : Type*} [Fintype ι] (p q r : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p r ≤ finiteJSDistBase2 p q + finiteJSDistBase2 q r := by
  rw [finiteJSDistBase2_eq_div, finiteJSDistBase2_eq_div, finiteJSDistBase2_eq_div, ← add_div]
  exact div_le_div_of_nonneg_right (finiteJSDist_triangle p q r) (Real.sqrt_nonneg _)

/-- Definiteness of `InformationTheory.finiteJSDistBase2`. -/
@[simp, grind =] theorem finiteJSDistBase2_eq_zero_iff {ι : Type*} [Fintype ι]
    (p q : Convexity.StdSimplex ℝ ι) : finiteJSDistBase2 p q = 0 ↔ p = q := by
  rw [finiteJSDistBase2_def, Real.sqrt_eq_zero (finiteJSDBase2_nonneg p q),
    finiteJSDBase2_eq_zero_iff]

/-- Universal unit upper bound `finiteJSDistBase2 p q ≤ 1`. -/
theorem finiteJSDistBase2_le_one {ι : Type*} [Fintype ι] (p q : Convexity.StdSimplex ℝ ι) :
    finiteJSDistBase2 p q ≤ 1 :=
  (Real.sqrt_le_sqrt (finiteJSDBase2_le_one p q)).trans_eq Real.sqrt_one

/-- `InformationTheory.finiteJSD` is conditionally negative definite on
`Convexity.StdSimplex ℝ ι`. -/
theorem isConditionallyNegDef_finiteJSD (ι : Type*) [Fintype ι] :
    TauCeti.IsConditionallyNegDef (fun p q : Convexity.StdSimplex ℝ ι ↦ finiteJSD p q) :=
  (TauCeti.isConditionallyNegDef_norm_sub_sq.comp jsdHilbertEmbed).congr
    fun p q ↦ norm_sq_jsdHilbertEmbed_sub p q

/-- **Conditional negative definiteness of finite Jensen–Shannon divergence**:
$\sum_{r, s} a_r a_s D_{\mathrm{JS}}(p_r, p_s) \le 0$ whenever $\sum_r a_r = 0$. -/
theorem finiteJSD_condNegDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → Convexity.StdSimplex ℝ ι) (a : κ → ℝ) (ha : ∑ r : κ, a r = 0) :
    ∑ r : κ, ∑ s : κ, a r * a s * finiteJSD (p r) (p s) ≤ 0 :=
  (isConditionallyNegDef_finiteJSD ι).sum_nonpos p ha

/-- **Schoenberg fractional-power conditional negative definiteness**: for every exponent
$\beta \in (0, 2]$, $(p, q) \mapsto d_{\mathrm{JS}}(p, q)^\beta$ is conditionally negative
definite on $\Delta_\iota$. -/
theorem isConditionallyNegDef_finiteJSDist_rpow (ι : Type*) [Fintype ι] {β : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    TauCeti.IsConditionallyNegDef (fun p q : Convexity.StdSimplex ℝ ι ↦ finiteJSDist p q ^ β) :=
  ((TauCeti.isConditionallyNegDef_norm_sub_rpow hβ₀ hβ₂).comp jsdHilbertEmbed).congr
    fun p q ↦ by rw [← dist_eq_norm, dist_jsdHilbertEmbed]

/-- **Schoenberg positive-semidefinite fractional exponential kernel**: for $\beta \in (0, 2]$ and
$t \ge 0$, $(p, q) \mapsto \exp(-t\, d_{\mathrm{JS}}(p, q)^\beta)$ is positive semidefinite. -/
theorem posSemidef_exp_neg_mul_finiteJSDist_rpow (ι : Type*) [Fintype ι] {β t : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (ht : 0 ≤ t) :
    Matrix.PosSemidef
      (fun p q : Convexity.StdSimplex ℝ ι ↦ Real.exp (-(t * finiteJSDist p q ^ β))) :=
  (isConditionallyNegDef_finiteJSDist_rpow ι hβ₀ hβ₂).posSemidef_real_exp_of_nonneg ht

/-- Disjoint-support vertices on `Bool` attain
$D_{\mathrm{JS}}(\delta_{\mathrm{false}}, \delta_{\mathrm{true}}) = \log 2$. -/
theorem finiteJSD_single_bool_false_true :
    finiteJSD (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) =
      Real.log 2 := by simp [finiteJSD_def]

/-- Disjoint-support vertices on `Bool` attain
$d_{\mathrm{JS}}(\delta_{\mathrm{false}}, \delta_{\mathrm{true}}) = \sqrt{\log 2}$. -/
theorem finiteJSDist_single_bool_false_true :
    finiteJSDist (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) =
      √(Real.log 2) := by rw [finiteJSDist_def, finiteJSD_single_bool_false_true]

/-- Disjoint-support vertices on `Bool` attain $1$ bit of base-2 Jensen–Shannon divergence. -/
theorem finiteJSDBase2_single_bool_false_true :
    finiteJSDBase2 (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) = 1 :=
  (finiteJSDBase2_eq_one_iff _ _).2 fun b ↦ by cases b <;> simp

/-- Disjoint-support vertices on `Bool` attain unit base-2 Jensen–Shannon distance. -/
theorem finiteJSDistBase2_single_bool_false_true :
    finiteJSDistBase2 (Convexity.StdSimplex.single false) (Convexity.StdSimplex.single true) = 1 :=
  by rw [finiteJSDistBase2_def, finiteJSDBase2_single_bool_false_true, Real.sqrt_one]

end HilbertEmbedding

end InformationTheory
