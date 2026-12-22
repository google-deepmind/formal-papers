module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Kozachenko–Ostrovsky $B(\phi)$ Spaces, Pythagoras Inequality, and Grand Lebesgue Spaces

Formalizes Kozachenko–Ostrovsky $B(\phi)$ spaces of centered exponential-moment random variables
(Buldygin–Kozachenko 1998, Ostrovsky 1999), the Pythagoras inequality for independent sums under
$\mathrm{Conv}_2$ generators, Legendre–Fenchel Chernoff tail bounds, and $B(\phi) \hookrightarrow
G\psi$ embeddings into Grand Lebesgue spaces.

## Main declarations

* `ProbabilityTheory.subPhiDom`, `ProbabilityTheory.subPhiPosDom`,
  `ProbabilityTheory.IsSubPhiConvex`, `ProbabilityTheory.IsSubPhiGen`,
  `ProbabilityTheory.IsConvOrder`, `ProbabilityTheory.isConvOrder_iff_abs`,
  `ProbabilityTheory.IsConvOrder.sum_le_of_two`.
* `ProbabilityTheory.HasSubPhiMGF`, `ProbabilityTheory.subgaussianGen`,
  `ProbabilityTheory.hasSubPhiMGF_subgaussianGen_iff`, `ProbabilityTheory.subPhiENorm`,
  `ProbabilityTheory.subPhiENorm_const_mul`, `ProbabilityTheory.subPhiENorm_add_le`,
  `ProbabilityTheory.hasSubPhiMGF_of_subPhiENorm_lt_top`,
  `ProbabilityTheory.subPhiENorm_eq_zero_iff`,
  `ProbabilityTheory.integral_eq_zero_of_subPhiENorm_lt_top`,
  `ProbabilityTheory.subPhiENorm_subgaussianGen_le_iff`, `ProbabilityTheory.subPhiENorm_mono_gen`.
* `ProbabilityTheory.subPhiENorm_sum_sq_le`, `ProbabilityTheory.subPhiENorm_sum_le_sqrt`.
* `ProbabilityTheory.subPhiLegendre`, `ProbabilityTheory.measure_ge_le_exp_neg_subPhiLegendre`,
  `ProbabilityTheory.measure_abs_ge_le_two_mul_exp_neg_subPhiLegendre`.
* `ProbabilityTheory.grandLebesgueENorm`, `ProbabilityTheory.eLpNorm_le_of_hasSubPhiMGF`,
  `ProbabilityTheory.eLpNorm_le_of_subPhiENorm_eq`,
  `ProbabilityTheory.eLpNorm_le_sqrt_mul_subPhiENorm`,
  `ProbabilityTheory.grandLebesgueENorm_sqrt_le_subPhiENorm`.
* `ProbabilityTheory.powerSubPhiGen`, `ProbabilityTheory.isSubPhiGen_powerSubPhiGen`,
  `ProbabilityTheory.isConvOrder_powerSubPhiGen_two`,
  `ProbabilityTheory.eLpNorm_le_rpow_mul_subPhiENorm_powerSubPhiGen`,
  `ProbabilityTheory.subexpGen`, `ProbabilityTheory.isSubPhiConvex_subexpGen`,
  `ProbabilityTheory.isConvOrder_subexpGen_two`,
  `ProbabilityTheory.eLpNorm_le_mul_subPhiENorm_subexpGen`,
  `ProbabilityTheory.subPhiENorm_id_rademacherMeasure`,
  `ProbabilityTheory.exists_nontrivial_subPhi_witness`.

## References

* M. R. Formica, E. Ostrovsky, L. Sirota, *Exponential confidence region based on the projection
  density estimate. Recursivity of these estimations*, arXiv:2110.01983 (2021) (source licensed
  under CC0 1.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Generating function domains, `IsSubPhiConvex`, `IsSubPhiGen`, and `IsConvOrder` -/

section GeneratingFunctions

/-- Symmetric open domain `{x : ℝ | ENNReal.ofReal |x| < lam₀}` of a $B(\phi)$ generator. -/
def subPhiDom (lam₀ : ℝ≥0∞) : Set ℝ := {x : ℝ | ENNReal.ofReal |x| < lam₀}

lemma subPhiDom_def (lam₀ : ℝ≥0∞) : subPhiDom lam₀ = {x : ℝ | ENNReal.ofReal |x| < lam₀} := rfl

@[simp, grind =] lemma mem_subPhiDom_iff {lam₀ : ℝ≥0∞} {x : ℝ} :
    x ∈ subPhiDom lam₀ ↔ ENNReal.ofReal |x| < lam₀ := Iff.rfl

@[simp] lemma subPhiDom_top : subPhiDom ⊤ = Set.univ := by ext; simp [subPhiDom]

/-- Nonnegative domain `{x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < lam₀}` of a $B(\phi)$ generator. -/
def subPhiPosDom (lam₀ : ℝ≥0∞) : Set ℝ := {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < lam₀}

lemma subPhiPosDom_def (lam₀ : ℝ≥0∞) :
    subPhiPosDom lam₀ = {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < lam₀} := rfl

@[simp, grind =] lemma mem_subPhiPosDom_iff {lam₀ : ℝ≥0∞} {x : ℝ} :
    x ∈ subPhiPosDom lam₀ ↔ 0 ≤ x ∧ ENNReal.ofReal x < lam₀ := Iff.rfl

@[simp] lemma subPhiPosDom_top : subPhiPosDom ⊤ = Set.Ici 0 := by ext; simp [subPhiPosDom]

private lemma isOpen_subPhiDom (lam₀ : ℝ≥0∞) : IsOpen (subPhiDom lam₀) :=
  isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp continuous_abs)

private lemma abs_convex_combo_le {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * x + b * y| ≤ a * |x| + b * |y| :=
  (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- A real function `φ` is a **convex $B(\phi)$ generating function** on radius `lam₀ : ℝ≥0∞` if
`0 < lam₀`, `φ` is even, continuous, and convex on `subPhiDom lam₀`, vanishes at `0`, is strictly
increasing on `subPhiPosDom lam₀`, and is quadratically equivalent to $x^2$ near `0`. -/
def IsSubPhiConvex (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) : Prop :=
  0 < lam₀ ∧ (∀ x ∈ subPhiDom lam₀, φ (-x) = φ x) ∧ φ 0 = 0 ∧ ContinuousOn φ (subPhiDom lam₀) ∧
    ConvexOn ℝ (subPhiDom lam₀) φ ∧ StrictMonoOn φ (subPhiPosDom lam₀) ∧
    ∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧
      ∀ x : ℝ, |x| < δ → ENNReal.ofReal |x| < lam₀ → c₁ * x ^ 2 ≤ φ x ∧ φ x ≤ c₂ * x ^ 2

lemma isSubPhiConvex_def (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) :
    IsSubPhiConvex φ lam₀ = (0 < lam₀ ∧ (∀ x ∈ subPhiDom lam₀, φ (-x) = φ x) ∧ φ 0 = 0 ∧
      ContinuousOn φ (subPhiDom lam₀) ∧ ConvexOn ℝ (subPhiDom lam₀) φ ∧
      StrictMonoOn φ (subPhiPosDom lam₀) ∧ ∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧
        ∀ x : ℝ, |x| < δ → ENNReal.ofReal |x| < lam₀ → c₁ * x ^ 2 ≤ φ x ∧ φ x ≤ c₂ * x ^ 2) := rfl

@[simp, grind =] lemma isSubPhiConvex_iff (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) :
    IsSubPhiConvex φ lam₀ ↔ 0 < lam₀ ∧ (∀ x ∈ subPhiDom lam₀, φ (-x) = φ x) ∧ φ 0 = 0 ∧
      ContinuousOn φ (subPhiDom lam₀) ∧ ConvexOn ℝ (subPhiDom lam₀) φ ∧
      StrictMonoOn φ (subPhiPosDom lam₀) ∧ ∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < δ ∧
        ∀ x : ℝ, |x| < δ → ENNReal.ofReal |x| < lam₀ → c₁ * x ^ 2 ≤ φ x ∧ φ x ≤ c₂ * x ^ 2 :=
  Iff.rfl

namespace IsSubPhiConvex
variable {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞}

lemma lam₀_pos (h : IsSubPhiConvex φ lam₀) : 0 < lam₀ := h.1

lemma even (h : IsSubPhiConvex φ lam₀) {x : ℝ} (hx : x ∈ subPhiDom lam₀) : φ (-x) = φ x :=
  h.2.1 x hx

lemma map_zero (h : IsSubPhiConvex φ lam₀) : φ 0 = 0 := h.2.2.1

lemma continuousOn (h : IsSubPhiConvex φ lam₀) : ContinuousOn φ (subPhiDom lam₀) := h.2.2.2.1

lemma convexOn (h : IsSubPhiConvex φ lam₀) : ConvexOn ℝ (subPhiDom lam₀) φ := h.2.2.2.2.1

lemma strictMonoOn (h : IsSubPhiConvex φ lam₀) : StrictMonoOn φ (subPhiPosDom lam₀) := h.2.2.2.2.2.1

lemma eq_abs (h : IsSubPhiConvex φ lam₀) {x : ℝ} (hx : x ∈ subPhiDom lam₀) : φ |x| = φ x := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, h.even hx]

lemma nonneg (h : IsSubPhiConvex φ lam₀) {x : ℝ} (hx : x ∈ subPhiDom lam₀) : 0 ≤ φ x := by
  rw [← h.eq_abs hx, ← h.map_zero]
  exact h.strictMonoOn.monotoneOn ⟨le_rfl, by simpa using h.lam₀_pos⟩ ⟨abs_nonneg x, hx⟩
    (abs_nonneg x)

lemma mono_abs (h : IsSubPhiConvex φ lam₀) {x y : ℝ} (hy : y ∈ subPhiDom lam₀) (hxy : |x| ≤ |y|) :
    φ x ≤ φ y := by
  have hx : x ∈ subPhiDom lam₀ := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hxy) hy
  rw [← h.eq_abs hx, ← h.eq_abs hy]
  exact h.strictMonoOn.monotoneOn ⟨abs_nonneg x, hx⟩ ⟨abs_nonneg y, hy⟩ hxy

lemma hasDerivAt_zero (h : IsSubPhiConvex φ lam₀) : HasDerivAt φ 0 0 := by
  obtain ⟨_, c₂, δ, _, _, hδ, hq⟩ := h.2.2.2.2.2.2
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hmem : subPhiDom lam₀ ∩ Metric.ball (0 : ℝ) δ ∈ 𝓝[≠] (0 : ℝ) := nhdsWithin_le_nhds
    (Filter.inter_mem ((isOpen_subPhiDom lam₀).mem_nhds (by simpa using h.lam₀_pos))
      (Metric.ball_mem_nhds 0 hδ))
  have hc : Continuous (fun t : ℝ ↦ c₂ * |t|) := continuous_const.mul continuous_abs
  refine squeeze_zero_norm' ?_ (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  filter_upwards [hmem, self_mem_nhdsWithin] with t ⟨htdom, htball⟩ ht0
  simp only [Metric.mem_ball, dist_zero_right] at htball
  simp only [zero_add, h.map_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_nonneg (h.nonneg htdom)]
  exact (mul_le_mul_of_nonneg_left (hq t htball htdom).2 (by positivity)).trans_eq
    (by rw [← sq_abs]; field_simp [abs_ne_zero.mpr ht0])

end IsSubPhiConvex

/-- A **smooth $B(\phi)$ generating function** on radius `lam₀ : ℝ≥0∞`: a convex generating
function that is $C^2$ on `subPhiDom lam₀` and satisfies $\phi(x)/x \to \infty$ when `lam₀ = ⊤`. -/
def IsSubPhiGen (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) : Prop :=
  IsSubPhiConvex φ lam₀ ∧ ContDiffOn ℝ 2 φ (subPhiDom lam₀) ∧
    (lam₀ = ⊤ → Tendsto (fun x : ℝ ↦ φ x / x) atTop atTop)

lemma isSubPhiGen_def (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) :
    IsSubPhiGen φ lam₀ = (IsSubPhiConvex φ lam₀ ∧ ContDiffOn ℝ 2 φ (subPhiDom lam₀) ∧
      (lam₀ = ⊤ → Tendsto (fun x : ℝ ↦ φ x / x) atTop atTop)) := rfl

@[simp, grind =] lemma isSubPhiGen_iff (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) :
    IsSubPhiGen φ lam₀ ↔ IsSubPhiConvex φ lam₀ ∧ ContDiffOn ℝ 2 φ (subPhiDom lam₀) ∧
      (lam₀ = ⊤ → Tendsto (fun x : ℝ ↦ φ x / x) atTop atTop) := Iff.rfl

/-- The Kozachenko–Ostrovsky convexity class $\mathrm{Conv}_r$: convexity of
$x \mapsto \phi(x^{1/r})$ on $\{x \ge 0 : \mathrm{ofReal}(x^{1/r}) < \lambda_0\}$. -/
def IsConvOrder (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (r : ℝ) : Prop :=
  ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / r)) < lam₀} (fun x : ℝ ↦ φ (x ^ (1 / r)))

lemma isConvOrder_def (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (r : ℝ) :
    IsConvOrder φ lam₀ r = ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / r)) < lam₀}
      (fun x : ℝ ↦ φ (x ^ (1 / r))) := rfl

@[simp, grind =] lemma isConvOrder_iff (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (r : ℝ) :
    IsConvOrder φ lam₀ r ↔ ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / r)) < lam₀}
      (fun x : ℝ ↦ φ (x ^ (1 / r))) := Iff.rfl

/-- For `0 < r` and `IsSubPhiConvex φ lam₀`, `IsConvOrder φ lam₀ r` is equivalent to convexity of
`x ↦ φ (|x| ^ (1 / r))` on `{x : ℝ | ENNReal.ofReal (|x| ^ (1 / r)) < lam₀}`. -/
theorem isConvOrder_iff_abs {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hφ : IsSubPhiConvex φ lam₀) :
    IsConvOrder φ lam₀ r ↔
      ConvexOn ℝ {x : ℝ | ENNReal.ofReal (|x| ^ (1 / r)) < lam₀} (fun x ↦ φ (|x| ^ (1 / r))) := by
  have hr' : 0 ≤ 1 / r := (one_div_pos.mpr hr).le
  refine ⟨fun hconv ↦ ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun hconv ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (abs_nonneg _) (abs_convex_combo_le ha hb) hr'))
      (hconv.1 ⟨abs_nonneg x, hx⟩ ⟨abs_nonneg y, hy⟩ ha hb hab).2
  · simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
    have hle := Real.rpow_le_rpow (abs_nonneg _) (abs_convex_combo_le (x := x) (y := y) ha hb) hr'
    have hmem := hconv.1 ⟨abs_nonneg x, hx⟩ ⟨abs_nonneg y, hy⟩ ha hb hab
    exact (hφ.strictMonoOn.monotoneOn ⟨Real.rpow_nonneg (abs_nonneg _) _,
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hmem.2⟩
      ⟨Real.rpow_nonneg hmem.1 _, hmem.2⟩ hle).trans
      (by simpa [smul_eq_mul] using hconv.2 ⟨abs_nonneg x, hx⟩ ⟨abs_nonneg y, hy⟩ ha hb hab)
  · have hsub : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / r)) < lam₀} =
        Set.Ici 0 ∩ {x : ℝ | ENNReal.ofReal (|x| ^ (1 / r)) < lam₀} := by
      ext x; exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [abs_of_nonneg hx] using h⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, by simpa [abs_of_nonneg hx] using h⟩⟩
    rw [isConvOrder_iff, hsub]
    exact (hconv.subset Set.inter_subset_right ((convex_Ici 0).inter hconv.1)).congr
      fun x hx ↦ by dsimp only; rw [abs_of_nonneg hx.1]

/-- **Superadditivity of $\mathrm{Conv}_2$ functions on $\ell^2$ sums**: if `IsConvOrder φ lam₀ 2`,
`φ 0 = 0`, and `φ` is even on `subPhiDom lam₀`, then
`∑ i ∈ s, φ (a i) ≤ φ (√(∑ i ∈ s, a i ^ 2))` whenever the Euclidean norm lies in `subPhiDom lam₀`.
-/
theorem IsConvOrder.sum_le_of_two {ι : Type*} {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞}
    (hconv : IsConvOrder φ lam₀ 2) (hzero : φ 0 = 0)
    (heven : ∀ x ∈ subPhiDom lam₀, φ (-x) = φ x) (s : Finset ι) (a : ι → ℝ)
    (hdom : ENNReal.ofReal (√(∑ i ∈ s, a i ^ 2)) < lam₀) :
    ∑ i ∈ s, φ (a i) ≤ φ (√(∑ i ∈ s, a i ^ 2)) := by
  set S : ℝ := ∑ i ∈ s, a i ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  rcases hS_nn.eq_or_lt with hS0 | hSpos
  · have h0 : ∀ i ∈ s, a i = 0 := fun i hi ↦ sq_eq_zero_iff.mp <|
      le_antisymm (hS0 ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) hi) (sq_nonneg _)
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [h0 i hi], ← hS0, Real.sqrt_zero]; simp [hzero]
  · have h0_dom : (0 : ℝ) ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / (2 : ℝ))) < lam₀} :=
      ⟨le_rfl, by rw [← Real.sqrt_eq_rpow, Real.sqrt_zero]; exact
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Real.sqrt_nonneg S)) hdom⟩
    have hS_dom : S ∈ {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / (2 : ℝ))) < lam₀} :=
      ⟨hS_nn, by rwa [← Real.sqrt_eq_rpow]⟩
    have hterm : ∀ i ∈ s, φ (a i) ≤ (a i ^ 2 / S) * φ (√S) := fun i hi ↦ by
      have hleS : a i ^ 2 ≤ S := Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) hi
      have hcx := hconv.2 h0_dom hS_dom (sub_nonneg.mpr ((div_le_one hSpos).mpr hleS))
        (div_nonneg (sq_nonneg _) hSpos.le) (sub_add_cancel 1 _)
      simp only [smul_eq_mul, mul_zero, zero_add, ← Real.sqrt_eq_rpow, Real.sqrt_zero,
        hzero] at hcx
      rw [div_mul_cancel₀ _ hSpos.ne', Real.sqrt_sq_eq_abs] at hcx
      have hai : a i ∈ subPhiDom lam₀ := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
        (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hleS)) hdom
      rcases le_total 0 (a i) with h0 | h0
      · rwa [abs_of_nonneg h0] at hcx
      · rwa [abs_of_nonpos h0, heven (a i) hai] at hcx
    calc ∑ i ∈ s, φ (a i) ≤ ∑ i ∈ s, (a i ^ 2 / S) * φ (√S) := Finset.sum_le_sum hterm
      _ = φ (√S) := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hSpos.ne', one_mul]

end GeneratingFunctions

/-! ### `HasSubPhiMGF`, Mathlib bridge, and extended seminorm `subPhiENorm` -/

section SubPhiMGF
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real random variable `X` satisfies the **$B(\phi)$ MGF bound** with parameter `τ : ℝ≥0`
under measure `μ`. -/
def HasSubPhiMGF (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (X : Ω → ℝ) (τ : ℝ≥0) (μ : Measure Ω) : Prop :=
  (τ = 0 → ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧ mgf X μ lam ≤ 1) ∧
    (0 < τ → ∀ lam : ℝ, ENNReal.ofReal (|lam| * (τ : ℝ)) < lam₀ →
      Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧ mgf X μ lam ≤ Real.exp (φ (lam * (τ : ℝ))))

lemma hasSubPhiMGF_def (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (X : Ω → ℝ) (τ : ℝ≥0) (μ : Measure Ω) :
    HasSubPhiMGF φ lam₀ X τ μ =
      ((τ = 0 → ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧ mgf X μ lam ≤ 1) ∧
        (0 < τ → ∀ lam : ℝ, ENNReal.ofReal (|lam| * (τ : ℝ)) < lam₀ →
          Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧
            mgf X μ lam ≤ Real.exp (φ (lam * (τ : ℝ))))) := rfl

@[simp, grind =]
lemma hasSubPhiMGF_iff (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (X : Ω → ℝ) (τ : ℝ≥0) (μ : Measure Ω) :
    HasSubPhiMGF φ lam₀ X τ μ ↔
      (τ = 0 → ∀ lam : ℝ, Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧ mgf X μ lam ≤ 1) ∧
        (0 < τ → ∀ lam : ℝ, ENNReal.ofReal (|lam| * (τ : ℝ)) < lam₀ →
          Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧
            mgf X μ lam ≤ Real.exp (φ (lam * (τ : ℝ)))) := Iff.rfl

lemma HasSubPhiMGF.integrable_and_mgf_le {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ : ℝ≥0}
    {μ : Measure Ω} (h : HasSubPhiMGF φ lam₀ X τ μ) (h0 : φ 0 = 0) {lam : ℝ}
    (hlam : ENNReal.ofReal (|lam| * (τ : ℝ)) < lam₀) :
    Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧ mgf X μ lam ≤ Real.exp (φ (lam * (τ : ℝ))) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ τ from zero_le) with hτ | hτ
  · obtain ⟨hint, hmgf⟩ := h.1 hτ.symm lam; exact ⟨hint, by simpa [← hτ, h0] using hmgf⟩
  · exact h.2 hτ lam hlam

namespace HasSubPhiMGF

lemma zero (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    HasSubPhiMGF φ lam₀ (0 : Ω → ℝ) 0 μ := by
  refine ⟨fun _ lam ↦ ⟨by simp, ?_⟩, fun hpos ↦ (lt_irrefl 0 hpos).elim⟩
  rw [mgf_zero_fun]; rcases eq_zero_or_isProbabilityMeasure μ with rfl | _ <;> simp

lemma congr {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X Y : Ω → ℝ} {τ : ℝ≥0} {μ : Measure Ω}
    (hX : HasSubPhiMGF φ lam₀ X τ μ) (hXY : X =ᵐ[μ] Y) : HasSubPhiMGF φ lam₀ Y τ μ :=
  ⟨fun hτ lam ↦ ⟨(hX.1 hτ lam).1.congr (by filter_upwards [hXY] with ω hω using by rw [hω]),
      (mgf_congr hXY) ▸ (hX.1 hτ lam).2⟩,
   fun hτ lam hlam ↦
    ⟨(hX.2 hτ lam hlam).1.congr (by filter_upwards [hXY] with ω hω using by rw [hω]),
      (mgf_congr hXY) ▸ (hX.2 hτ lam hlam).2⟩⟩

lemma neg {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ : ℝ≥0} {μ : Measure Ω}
    (hX : HasSubPhiMGF φ lam₀ X τ μ) (heven : ∀ x ∈ subPhiDom lam₀, φ (-x) = φ x) :
    HasSubPhiMGF φ lam₀ (-X) τ μ := by
  refine ⟨fun hτ lam ↦ ?_, fun hτ lam hlam ↦ ?_⟩
  · obtain ⟨hint, hmgf⟩ := hX.1 hτ (-lam)
    exact ⟨by simpa [mul_neg, neg_mul] using hint, by simpa [mgf_neg] using hmgf⟩
  · obtain ⟨hint, hmgf⟩ := hX.2 hτ (-lam) (by simpa using hlam)
    exact ⟨by simpa [mul_neg, neg_mul] using hint, by
      rw [mgf_neg, ← heven _ (by
        rw [mem_subPhiDom_iff, abs_mul, abs_of_nonneg τ.coe_nonneg]; exact hlam), ← neg_mul]
      exact hmgf⟩

lemma const_mul {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ : ℝ≥0} {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ]
    (hX : HasSubPhiMGF φ lam₀ X τ μ) (heven : ∀ x ∈ subPhiDom lam₀, φ (-x) = φ x) (c : ℝ) :
    HasSubPhiMGF φ lam₀ (fun ω ↦ c * X ω) (‖c‖₊ * τ) μ := by
  by_cases hc : c = 0
  · subst hc; simpa only [zero_mul, nnNorm_zero, Pi.zero_def] using zero φ lam₀ μ
  · refine ⟨fun hτ lam ↦ ?_, fun hτ lam hlam ↦ ?_⟩
    · have hτ0 : τ = 0 := (mul_eq_zero.mp hτ).resolve_left fun h1 ↦
        (abs_pos.mpr hc).ne' (congrArg NNReal.toReal h1)
      obtain ⟨hint, hmgf⟩ := hX.1 hτ0 (lam * c)
      exact ⟨by simpa [mul_assoc] using hint, by simpa [mgf_const_mul, mul_comm c lam] using hmgf⟩
    · have hτpos : 0 < τ := pos_of_mul_pos_right hτ (show (0 : ℝ≥0) ≤ ‖c‖₊ from zero_le)
      obtain ⟨hint, hmgf⟩ := hX.2 hτpos (lam * c)
        (by simpa [abs_mul, mul_assoc, NNReal.coe_mul, coe_nnNorm] using hlam)
      refine ⟨by simpa [mul_assoc] using hint, ?_⟩
      rw [mgf_const_mul, mul_comm c lam]; refine hmgf.trans_eq (congrArg Real.exp ?_)
      simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hc with hcneg | hcpos
      · rw [abs_of_neg hcneg, show lam * c * (τ : ℝ) = -(lam * (-c * (τ : ℝ))) by ring]
        exact heven _ (by
          rw [mem_subPhiDom_iff, abs_mul, abs_mul, abs_neg, abs_of_neg hcneg,
            abs_of_nonneg τ.coe_nonneg]
          simpa [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, abs_of_neg hcneg, mul_assoc]
            using hlam)
      · rw [abs_of_pos hcpos, mul_assoc]

lemma mono {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ₁ τ₂ : ℝ≥0} {μ : Measure Ω}
    (hX : HasSubPhiMGF φ lam₀ X τ₁ μ) (hφ : IsSubPhiConvex φ lam₀) (hτ : τ₁ ≤ τ₂) :
    HasSubPhiMGF φ lam₀ X τ₂ μ := by
  refine ⟨fun hτ₂ lam ↦ hX.1 (le_antisymm (hτ.trans_eq hτ₂) zero_le) lam, fun _ lam hlam ↦ ?_⟩
  have hdom₂ : lam * (τ₂ : ℝ) ∈ subPhiDom lam₀ := by
    rw [mem_subPhiDom_iff, abs_mul, abs_of_nonneg τ₂.coe_nonneg]; exact hlam
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ τ₁ from zero_le) with hτ₁ | hτ₁
  · obtain ⟨hint, hmgf⟩ := hX.1 hτ₁.symm lam
    exact ⟨hint, hmgf.trans (Real.one_le_exp (hφ.nonneg hdom₂))⟩
  · obtain ⟨hint, hmgf⟩ := hX.2 hτ₁ lam
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hτ (abs_nonneg _))) hlam)
    refine ⟨hint, hmgf.trans (Real.exp_le_exp.mpr (hφ.mono_abs hdom₂ ?_))⟩
    rw [abs_mul, abs_mul, abs_of_nonneg τ₁.coe_nonneg, abs_of_nonneg τ₂.coe_nonneg]
    exact mul_le_mul_of_nonneg_left hτ (abs_nonneg _)

lemma congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {Y : Ω' → ℝ} {τ : ℝ≥0}
    (hX : HasSubPhiMGF φ lam₀ X τ μ) (hXY : IdentDistrib X Y μ μ') :
    HasSubPhiMGF φ lam₀ Y τ μ' :=
  have hint (lam : ℝ) := (hXY.comp ((measurable_const_mul lam).exp)).integrable_iff
  ⟨fun hτ lam ↦ ⟨(hint lam).mp (hX.1 hτ lam).1,
      (mgf_congr_of_identDistrib X Y hXY lam) ▸ (hX.1 hτ lam).2⟩,
   fun hτ lam hlam ↦ ⟨(hint lam).mp (hX.2 hτ lam hlam).1,
      (mgf_congr_of_identDistrib X Y hXY lam) ▸ (hX.2 hτ lam hlam).2⟩⟩

private lemma aemeasurable {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ : ℝ≥0} {μ : Measure Ω}
    (hX : HasSubPhiMGF φ lam₀ X τ μ) (hlam₀ : 0 < lam₀) : AEMeasurable X μ := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ τ from zero_le) with hτ | hτ
  · simpa using aemeasurable_of_aemeasurable_exp (hX.1 hτ.symm 1).1.1.aemeasurable
  · obtain ⟨c, hcpos, hclt⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < lam₀ := by
      rcases eq_or_ne lam₀ ⊤ with rfl | htop
      · exact ⟨1, zero_lt_one, by simp⟩
      · refine ⟨lam₀.toReal / 2, half_pos (ENNReal.toReal_pos hlam₀.ne' htop), ?_⟩
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal htop, ENNReal.ofReal_ofNat]
        exact ENNReal.half_lt_self hlam₀.ne' htop
    have hτr : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
    have hlam : ENNReal.ofReal (|c / (τ : ℝ)| * (τ : ℝ)) < lam₀ := by
      rw [abs_of_pos (div_pos hcpos hτr), div_mul_cancel₀ _ hτr.ne']; exact hclt
    exact aemeasurable_of_aemeasurable_exp_mul (div_pos hcpos hτr).ne'
      (hX.2 hτ (c / (τ : ℝ)) hlam).1.1.aemeasurable

/-- A random variable with `HasSubPhiMGF φ lam₀ X 0 μ` vanishes `μ`-almost everywhere. -/
lemma ae_eq_zero_of_zero {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {μ : Measure Ω}
    (hX : HasSubPhiMGF φ lam₀ X 0 μ) : X =ᵐ[μ] 0 :=
  (HasSubgaussianMGF.mk (fun t ↦ (hX.1 rfl t).1)
    (fun t ↦ by simpa using (hX.1 rfl t).2)).ae_eq_zero_of_hasSubgaussianMGF_zero

/-- Every random variable in $B(\phi)$ on a probability space has expectation zero. -/
lemma integral_eq_zero {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ : ℝ≥0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : HasSubPhiMGF φ lam₀ X τ μ) (hφ : IsSubPhiConvex φ lam₀) :
    μ[X] = 0 := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ τ from zero_le) with hτ | hτ
  · subst hτ; rw [integral_congr_ae hX.ae_eq_zero_of_zero]; simp
  · have hopen : IsOpen {lam : ℝ | ENNReal.ofReal (|lam| * (τ : ℝ)) < lam₀} :=
      isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp (continuous_abs.mul continuous_const))
    have h0_mem : (0 : ℝ) ∈ {lam : ℝ | ENNReal.ofReal (|lam| * (τ : ℝ)) < lam₀} := by
      simpa using hφ.lam₀_pos
    have h0_int : (0 : ℝ) ∈ interior (integrableExpSet X μ) :=
      interior_maximal (fun lam hlam ↦ (hX.2 hτ lam hlam).1) hopen h0_mem
    let g : ℝ → ℝ := (fun lam ↦ Real.exp (φ (lam * (τ : ℝ)))) - mgf X μ
    have hmin : IsLocalMin g 0 := by
      filter_upwards [hopen.mem_nhds h0_mem] with lam hlam
      simpa [g, hφ.map_zero] using (hX.2 hτ lam hlam).2
    have hlin : HasDerivAt (fun lam : ℝ ↦ lam * (τ : ℝ)) (τ : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (τ : ℝ)
    have hphi0 : HasDerivAt φ 0 (0 * (τ : ℝ)) := by simpa using hφ.hasDerivAt_zero
    have hder_phi : HasDerivAt (fun lam : ℝ ↦ Real.exp (φ (lam * (τ : ℝ)))) 0 0 := by
      simpa [hφ.map_zero] using (hphi0.comp 0 hlin).exp
    exact neg_eq_zero.mp (hmin.hasDerivAt_eq_zero
      (by simpa [g] using hder_phi.sub (by simpa using hasDerivAt_mgf h0_int)))

end HasSubPhiMGF

/-- The standard sub-Gaussian generating function $\phi_2(\lambda) = \lambda^2 / 2$. -/
def subgaussianGen (lam : ℝ) : ℝ := lam ^ 2 / 2

lemma subgaussianGen_def (lam : ℝ) : subgaussianGen lam = lam ^ 2 / 2 := rfl

@[simp, grind =] lemma subgaussianGen_apply (lam : ℝ) : subgaussianGen lam = lam ^ 2 / 2 := rfl

/-- `subgaussianGen` is a smooth generating function on `lam₀ = ⊤`. -/
theorem isSubPhiGen_subgaussianGen : IsSubPhiGen subgaussianGen ⊤ := by
  refine ⟨⟨by simp, fun x _ ↦ by simp [subgaussianGen], by simp [subgaussianGen],
    (continuous_pow 2 |>.div_const 2).continuousOn, ?_, fun x hx y hy hxy ↦ by
      simp only [subPhiPosDom_top, Set.mem_Ici] at hx hy; simp only [subgaussianGen]; nlinarith,
    ⟨1 / 2, 1 / 2, 1, by norm_num, by norm_num, zero_lt_one,
      fun x _ _ ↦ ⟨by simp [subgaussianGen]; linarith, by simp [subgaussianGen]; linarith⟩⟩⟩,
    ((contDiff_id.pow 2).div_const 2).contDiffOn, fun _ ↦ ?_⟩
  · rw [subPhiDom_top]; exact ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [subgaussianGen, smul_eq_mul]; nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  · refine (Filter.tendsto_id.atTop_div_const zero_lt_two).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [subgaussianGen, id_eq]; field_simp

/-- `subgaussianGen` belongs to $\mathrm{Conv}_2$. -/
theorem isConvOrder_subgaussianGen_two : IsConvOrder subgaussianGen ⊤ 2 := by
  rw [isConvOrder_iff, show {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / (2 : ℝ))) < ⊤} = Set.Ici 0
    by ext; simp]
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici, smul_eq_mul, subgaussianGen, ← Real.sqrt_eq_rpow] at hx hy ⊢
  rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt hx, Real.sq_sqrt hy]; linarith

/-- Exact equivalence between `HasSubPhiMGF subgaussianGen ⊤ X τ μ` and Mathlib's
`HasSubgaussianMGF X (τ ^ 2) μ`. -/
theorem hasSubPhiMGF_subgaussianGen_iff {X : Ω → ℝ} {τ : ℝ≥0} {μ : Measure Ω} :
    HasSubPhiMGF subgaussianGen ⊤ X τ μ ↔ HasSubgaussianMGF X (τ ^ 2) μ := by
  refine ⟨fun h ↦ ⟨fun t ↦ (h.integrable_and_mgf_le (by simp) ENNReal.ofReal_lt_top).1, fun t ↦ ?_⟩,
    fun h ↦ ⟨fun hτ lam ↦ ⟨h.integrable_exp_mul lam, by simpa [hτ] using h.mgf_le lam⟩,
      fun _ lam _ ↦ ⟨h.integrable_exp_mul lam, (h.mgf_le lam).trans_eq ?_⟩⟩⟩
  · refine ((h.integrable_and_mgf_le (by simp) (lam := t) ENNReal.ofReal_lt_top).2).trans_eq ?_
    simp only [subgaussianGen, NNReal.coe_pow]; congr 1; ring
  · simp only [subgaussianGen, NNReal.coe_pow]; congr 1; ring

/-- The **Kozachenko–Ostrovsky $B(\phi)$ extended seminorm**:
$\|X\|_{B(\phi)} = \inf \{\tau \ge 0 : \mathrm{HasSubPhiMGF}\ \phi\ \lambda_0\ X\ \tau\ \mu\}
\in [0, \infty]$. -/
def subPhiENorm (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (τ : ℝ≥0) (_ : HasSubPhiMGF φ lam₀ X τ μ), (τ : ℝ≥0∞)

lemma subPhiENorm_def (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (X : Ω → ℝ) (μ : Measure Ω) :
    subPhiENorm φ lam₀ X μ = ⨅ (τ : ℝ≥0) (_ : HasSubPhiMGF φ lam₀ X τ μ), (τ : ℝ≥0∞) := rfl

lemma subPhiENorm_le_of_hasSubPhiMGF {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ : ℝ≥0}
    {μ : Measure Ω} (h : HasSubPhiMGF φ lam₀ X τ μ) :
    subPhiENorm φ lam₀ X μ ≤ (τ : ℝ≥0∞) := iInf₂_le τ h

@[simp]
lemma subPhiENorm_zero (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] :
    subPhiENorm φ lam₀ (0 : Ω → ℝ) μ = 0 :=
  le_antisymm (subPhiENorm_le_of_hasSubPhiMGF (HasSubPhiMGF.zero φ lam₀ μ)) zero_le

lemma subPhiENorm_congr {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXY : X =ᵐ[μ] Y) : subPhiENorm φ lam₀ X μ = subPhiENorm φ lam₀ Y μ :=
  le_antisymm (le_iInf₂ fun _ hτ ↦ subPhiENorm_le_of_hasSubPhiMGF (hτ.congr hXY.symm))
    (le_iInf₂ fun _ hτ ↦ subPhiENorm_le_of_hasSubPhiMGF (hτ.congr hXY))

lemma subPhiENorm_neg {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {μ : Measure Ω}
    (heven : ∀ x ∈ subPhiDom lam₀, φ (-x) = φ x) :
    subPhiENorm φ lam₀ (-X) μ = subPhiENorm φ lam₀ X μ :=
  le_antisymm (le_iInf₂ fun _ hτ ↦ subPhiENorm_le_of_hasSubPhiMGF (hτ.neg heven))
    (le_iInf₂ fun _ hτ ↦ subPhiENorm_le_of_hasSubPhiMGF (by simpa using hτ.neg heven))

/-- Invariance of `subPhiENorm` under identical distribution. -/
theorem subPhiENorm_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω}
    {μ' : Measure Ω'} {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : IdentDistrib X Y μ μ') : subPhiENorm φ lam₀ X μ = subPhiENorm φ lam₀ Y μ' :=
  le_antisymm (le_iInf₂ fun _ hτ ↦ subPhiENorm_le_of_hasSubPhiMGF (hτ.congr_identDistrib hXY.symm))
    (le_iInf₂ fun _ hτ ↦ subPhiENorm_le_of_hasSubPhiMGF (hτ.congr_identDistrib hXY))

/-- Positive homogeneity of the $B(\phi)$ extended seminorm. -/
theorem subPhiENorm_const_mul {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] (heven : ∀ x ∈ subPhiDom lam₀, φ (-x) = φ x) (c : ℝ) :
    subPhiENorm φ lam₀ (fun ω ↦ c * X ω) μ = ENNReal.ofReal |c| * subPhiENorm φ lam₀ X μ := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_mul, abs_zero, ENNReal.ofReal_zero]; exact subPhiENorm_zero φ lam₀ μ
  · have hcle : ∀ (d : ℝ) (Y : Ω → ℝ), d ≠ 0 →
        subPhiENorm φ lam₀ (fun ω ↦ d * Y ω) μ ≤ ENNReal.ofReal |d| * subPhiENorm φ lam₀ Y μ := by
      intro d Y hd; rw [subPhiENorm_def (X := Y), ENNReal.mul_iInf (by simp)]
      refine le_iInf fun τ ↦ ?_
      by_cases hτ : HasSubPhiMGF φ lam₀ Y τ μ
      · rw [iInf_pos hτ]; exact (subPhiENorm_le_of_hasSubPhiMGF (hτ.const_mul heven d)).trans_eq
          (by rw [ENNReal.coe_mul, ENNReal.ofReal_eq_coe_nnreal (abs_nonneg d)]; rfl)
      · rw [iInf_neg hτ, ENNReal.mul_top (by simp [hd])]; exact le_top
    refine le_antisymm (hcle c X hc) ?_
    have hinv := hcle c⁻¹ (fun ω ↦ c * X ω) (inv_ne_zero hc)
    rw [show (fun ω ↦ c⁻¹ * (c * X ω)) = X from funext fun ω ↦ inv_mul_cancel_left₀ hc (X ω)]
      at hinv
    have hmul := mul_le_mul_right hinv (ENNReal.ofReal |c|)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c), abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.mpr hc), ENNReal.ofReal_one, one_mul] at hmul

private lemma HasSubPhiMGF.add {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X Y : Ω → ℝ} {τ₁ τ₂ : ℝ≥0}
    {μ : Measure Ω} (hX : HasSubPhiMGF φ lam₀ X τ₁ μ) (hY : HasSubPhiMGF φ lam₀ Y τ₂ μ)
    (hφ : IsSubPhiConvex φ lam₀) : HasSubPhiMGF φ lam₀ (fun ω ↦ X ω + Y ω) (τ₁ + τ₂) μ := by
  by_cases hτ₁ : τ₁ = 0
  · subst hτ₁; rw [zero_add]
    exact hY.congr (by filter_upwards [hX.ae_eq_zero_of_zero] with ω hω using by simp [hω])
  by_cases hτ₂ : τ₂ = 0
  · subst hτ₂; rw [add_zero]
    exact hX.congr (by filter_upwards [hY.ae_eq_zero_of_zero] with ω hω using by simp [hω])
  have h1pos : 0 < τ₁ := pos_iff_ne_zero.mpr hτ₁
  have h2pos : 0 < τ₂ := pos_iff_ne_zero.mpr hτ₂
  refine ⟨fun h0 ↦ absurd h0 (add_pos h1pos h2pos).ne', fun _ lam hlam ↦ ?_⟩
  set p : ℝ := ((τ₁ : ℝ) + (τ₂ : ℝ)) / (τ₁ : ℝ)
  set q : ℝ := ((τ₁ : ℝ) + (τ₂ : ℝ)) / (τ₂ : ℝ)
  have h1ne : (τ₁ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h1pos).ne'
  have h2ne : (τ₂ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr h2pos).ne'
  have hp1 : 1 < p :=
    (one_lt_div (NNReal.coe_pos.mpr h1pos)).mpr (by linarith [NNReal.coe_pos.mpr h2pos])
  have hpq : p.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨hp1, by simp only [p, q]; field_simp⟩
  obtain ⟨hintX, hmgfX⟩ := hX.2 h1pos (p * lam) (by
    rwa [abs_mul, abs_of_pos (zero_lt_one.trans hp1), mul_comm p |lam|, mul_assoc,
      show p * (τ₁ : ℝ) = ((τ₁ + τ₂ : ℝ≥0) : ℝ) by simp [p, div_mul_cancel₀ _ h1ne]])
  obtain ⟨hintY, hmgfY⟩ := hY.2 h2pos (q * lam) (by
    rwa [abs_mul, abs_of_pos hpq.symm.pos, mul_comm q |lam|, mul_assoc,
      show q * (τ₂ : ℝ) = ((τ₁ + τ₂ : ℝ≥0) : ℝ) by simp [q, div_mul_cancel₀ _ h2ne]])
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun ω ↦ ENNReal.ofReal (Real.exp (lam * X ω)))
    (g := fun ω ↦ ENNReal.ofReal (Real.exp (lam * Y ω)))
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (((hX.aemeasurable hφ.lam₀_pos).const_mul lam).exp))
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (((hY.aemeasurable hφ.lam₀_pos).const_mul lam).exp))
  have hpow : ∀ (r : ℝ) (Z : Ω → ℝ) (ω : Ω),
      (ENNReal.ofReal (Real.exp (lam * Z ω))) ^ r = ENNReal.ofReal (Real.exp (r * lam * Z ω)) :=
    fun r Z ω ↦ by rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 2; ring
  have hprod : ∀ ω, ENNReal.ofReal (Real.exp (lam * X ω)) * ENNReal.ofReal (Real.exp (lam * Y ω)) =
      ENNReal.ofReal (Real.exp (lam * (X ω + Y ω))) := fun ω ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
  simp_rw [Pi.mul_apply, hprod, hpow p X, hpow q Y] at hHolder
  rw [← ofReal_integral_eq_lintegral_ofReal hintX (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hintY (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    at hHolder
  rw [show p * lam * (τ₁ : ℝ) = lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ) by
    simp only [p, NNReal.coe_add]; field_simp] at hmgfX
  rw [show q * lam * (τ₂ : ℝ) = lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ) by
    simp only [q, NNReal.coe_add]; field_simp] at hmgfY
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * (X ω + Y ω))) ∂μ ≤
      ENNReal.ofReal (Real.exp (φ (lam * ((τ₁ + τ₂ : ℝ≥0) : ℝ)))) :=
    hHolder.trans <| (mul_le_mul
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmgfX) (by positivity))
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hmgfY) (by positivity))
      zero_le zero_le).trans_eq
      ((ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity) (by positivity)).symm.trans
        (by rw [show 1 / p + 1 / q = 1 by simp only [p, q]; field_simp, ENNReal.rpow_one]))
  have hint_sum : Integrable (fun ω ↦ Real.exp (lam * (X ω + Y ω))) μ :=
    ⟨(((hX.aemeasurable hφ.lam₀_pos).add
      (hY.aemeasurable hφ.lam₀_pos)).const_mul lam).exp.aestronglyMeasurable,
     by rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top⟩
  exact ⟨hint_sum, by rwa [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, mgf,
    ofReal_integral_eq_lintegral_ofReal hint_sum (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]⟩

/-- **Triangle inequality** for the $B(\phi)$ extended seminorm for every radius `lam₀ ∈ (0, ⊤]`. -/
theorem subPhiENorm_add_le {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X Y : Ω → ℝ} {μ : Measure Ω}
    (hφ : IsSubPhiConvex φ lam₀) :
    subPhiENorm φ lam₀ (fun ω ↦ X ω + Y ω) μ ≤
      subPhiENorm φ lam₀ X μ + subPhiENorm φ lam₀ Y μ := by
  rw [subPhiENorm_def (X := X), subPhiENorm_def (X := Y), ENNReal.iInf_add]
  refine le_iInf fun τ₁ ↦ ?_; rw [ENNReal.iInf_add]; refine le_iInf fun hτ₁ ↦ ?_
  rw [ENNReal.add_iInf]; refine le_iInf fun τ₂ ↦ ?_; rw [ENNReal.add_iInf]
  exact le_iInf fun hτ₂ ↦
    (subPhiENorm_le_of_hasSubPhiMGF (hτ₁.add hτ₂ hφ)).trans_eq (ENNReal.coe_add τ₁ τ₂)

/-- **Infimum attainment**: if `0 < lam₀`, `φ 0 = 0`, `ContinuousOn φ (subPhiDom lam₀)`, and
`subPhiENorm φ lam₀ X μ < ⊤`, then `X` satisfies `HasSubPhiMGF` at the infimum. -/
theorem hasSubPhiMGF_of_subPhiENorm_lt_top {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {μ : Measure Ω}
    (hlam₀ : 0 < lam₀) (hzero : φ 0 = 0) (hcont : ContinuousOn φ (subPhiDom lam₀))
    (hfin : subPhiENorm φ lam₀ X μ < ⊤) :
    HasSubPhiMGF φ lam₀ X (subPhiENorm φ lam₀ X μ).toNNReal μ := by
  set τ₀ : ℝ≥0 := (subPhiENorm φ lam₀ X μ).toNNReal
  have hτ₀_coe : (τ₀ : ℝ≥0∞) = subPhiENorm φ lam₀ X μ := ENNReal.coe_toNNReal hfin.ne
  have hex : ∀ n : ℕ, ∃ τ : ℝ≥0, HasSubPhiMGF φ lam₀ X τ μ ∧
      (τ : ℝ≥0∞) < (τ₀ : ℝ≥0∞) + ((n : ℝ≥0) + 1)⁻¹ := fun n ↦ by
    have hlt : subPhiENorm φ lam₀ X μ < (τ₀ : ℝ≥0∞) + ((n : ℝ≥0) + 1)⁻¹ :=
      hτ₀_coe ▸ ENNReal.lt_add_right ENNReal.coe_ne_top (by positivity)
    rw [subPhiENorm_def] at hlt
    obtain ⟨τ, hτlt⟩ := iInf_lt_iff.mp hlt; obtain ⟨hτ, hlt'⟩ := iInf_lt_iff.mp hτlt
    exact ⟨τ, hτ, hlt'⟩
  choose τ hτ_mgf hτ_lt using hex
  have hτ_tendsto : Tendsto (fun n ↦ (τ n : ℝ)) atTop (𝓝 (τ₀ : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (τ₀ : ℝ))).add hinv)
      (fun n ↦ NNReal.coe_le_coe.mpr (by
        rw [← ENNReal.coe_le_coe, hτ₀_coe]; exact subPhiENorm_le_of_hasSubPhiMGF (hτ_mgf n)))
      fun n ↦ by
        have h1 : (τ n : ℝ≥0∞) ≤ ((τ₀ + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
          simpa [ENNReal.coe_add, ENNReal.coe_inv (show (n : ℝ≥0) + 1 ≠ 0 by positivity)] using
            (hτ_lt n).le
        exact_mod_cast ENNReal.coe_le_coe.mp h1
  have hstep : ∀ lam : ℝ, ENNReal.ofReal (|lam| * (τ₀ : ℝ)) < lam₀ →
      Integrable (fun ω ↦ Real.exp (lam * X ω)) μ ∧
        mgf X μ lam ≤ Real.exp (φ (lam * (τ₀ : ℝ))) := fun lam hlam ↦ by
    have hev_dom : ∀ᶠ n in atTop, ENNReal.ofReal (|lam| * (τ n : ℝ)) < lam₀ :=
      (((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).comp
        hτ_tendsto).eventually (isOpen_Iio.mem_nhds hlam)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_dom
    have hdom0 : lam * (τ₀ : ℝ) ∈ subPhiDom lam₀ := by
      rw [mem_subPhiDom_iff, abs_mul, abs_of_nonneg τ₀.coe_nonneg]; exact hlam
    refine ⟨((hτ_mgf N).integrable_and_mgf_le hzero (hN N le_rfl)).1, ge_of_tendsto
      ((Real.continuous_exp.tendsto _).comp ((hcont.continuousAt
        ((isOpen_subPhiDom lam₀).mem_nhds hdom0)).tendsto.comp
        (tendsto_const_nhds.mul hτ_tendsto))) ?_⟩
    filter_upwards [hev_dom] with n hn using ((hτ_mgf n).integrable_and_mgf_le hzero hn).2
  refine ⟨fun hτ₀_zero lam ↦ ?_, fun _ lam hlam ↦ hstep lam hlam⟩
  obtain ⟨hint, hmgf⟩ := hstep lam (by simpa [hτ₀_zero] using hlam₀)
  exact ⟨hint, by simpa [hτ₀_zero, hzero] using hmgf⟩

/-- Definiteness of `subPhiENorm`: `subPhiENorm φ lam₀ X μ = 0 ↔ X =ᵐ[μ] 0`. -/
theorem subPhiENorm_eq_zero_iff {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ]
    (hlam₀ : 0 < lam₀) (hzero : φ 0 = 0) (hcont : ContinuousOn φ (subPhiDom lam₀)) :
    subPhiENorm φ lam₀ X μ = 0 ↔ X =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ by rw [subPhiENorm_congr hae, subPhiENorm_zero]⟩
  have hmgf := hasSubPhiMGF_of_subPhiENorm_lt_top hlam₀ hzero hcont
    (by rw [h0]; exact ENNReal.zero_lt_top)
  rw [h0, ENNReal.toNNReal_zero] at hmgf; exact hmgf.ae_eq_zero_of_zero

/-- Any random variable with finite `subPhiENorm` on a probability space has expectation zero. -/
theorem integral_eq_zero_of_subPhiENorm_lt_top {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hφ : IsSubPhiConvex φ lam₀)
    (hfin : subPhiENorm φ lam₀ X μ < ⊤) : μ[X] = 0 :=
  (hasSubPhiMGF_of_subPhiENorm_lt_top hφ.lam₀_pos hφ.map_zero hφ.continuousOn hfin).integral_eq_zero
    hφ

/-- Exact bridge between `subPhiENorm subgaussianGen ⊤ X μ` and Mathlib's `HasSubgaussianMGF`. -/
theorem subPhiENorm_subgaussianGen_le_iff {X : Ω → ℝ} {τ : ℝ≥0} {μ : Measure Ω} :
    subPhiENorm subgaussianGen ⊤ X μ ≤ (τ : ℝ≥0∞) ↔ HasSubgaussianMGF X (τ ^ 2) μ := by
  refine ⟨fun hle ↦ ?_,
    fun h ↦ subPhiENorm_le_of_hasSubPhiMGF (hasSubPhiMGF_subgaussianGen_iff.mpr h)⟩
  have hfin : subPhiENorm subgaussianGen ⊤ X μ < ⊤ := lt_of_le_of_lt hle ENNReal.coe_lt_top
  have hphi := isSubPhiGen_subgaussianGen.1
  have h0 := hasSubPhiMGF_of_subPhiENorm_lt_top hphi.lam₀_pos hphi.map_zero hphi.continuousOn hfin
  exact hasSubPhiMGF_subgaussianGen_iff.mp (h0.mono hphi (by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]; exact hle))

/-- Monotonicity of `subPhiENorm` in the generating function and domain radius. -/
theorem subPhiENorm_mono_gen {φ₁ φ₂ : ℝ → ℝ} {lam₁ lam₂ : ℝ≥0∞} {X : Ω → ℝ} {μ : Measure Ω}
    (hlam : lam₂ ≤ lam₁) (hφ : ∀ x ∈ subPhiDom lam₂, φ₁ x ≤ φ₂ x) :
    subPhiENorm φ₂ lam₂ X μ ≤ subPhiENorm φ₁ lam₁ X μ := by
  refine le_iInf₂ fun τ hτ ↦ subPhiENorm_le_of_hasSubPhiMGF ⟨hτ.1, fun hτpos lam hlam2 ↦ ?_⟩
  obtain ⟨hint, hmgf⟩ := hτ.2 hτpos lam (lt_of_lt_of_le hlam2 hlam)
  refine ⟨hint, hmgf.trans (Real.exp_le_exp.mpr (hφ _ ?_))⟩
  rw [mem_subPhiDom_iff, abs_mul, abs_of_nonneg τ.coe_nonneg]; exact hlam2

end SubPhiMGF

/-! ### Pythagoras inequality for independent sums under `IsConvOrder φ lam₀ 2` -/

section Pythagoras
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_exp_mul_finset_sum_of_iIndepFun {ι : Type*} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_meas : ∀ i, AEMeasurable (X i) μ) {s : Finset ι} {lam : ℝ}
    (h_int : ∀ i ∈ s, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ) :
    Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ s, X i ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi, Pi.add_apply, Finset.sum_apply] using
      (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi).symm.integrable_exp_mul_add
        (h_int i (Finset.mem_insert_self _ _))
        (by simpa [Finset.sum_apply] using ih fun j hj ↦ h_int j (Finset.mem_insert_of_mem hj))

private lemma hasSubPhiMGF_sum_of_iIndepFun {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} (hφ : IsSubPhiConvex φ lam₀) (hconv : IsConvOrder φ lam₀ 2)
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {s : Finset ι} {τ : ι → ℝ≥0}
    (hX : ∀ i ∈ s, HasSubPhiMGF φ lam₀ (X i) (τ i) μ) :
    HasSubPhiMGF φ lam₀ (fun ω ↦ ∑ i ∈ s, X i ω) (NNReal.sqrt (∑ i ∈ s, τ i ^ 2)) μ := by
  set τs : ℝ≥0 := NNReal.sqrt (∑ i ∈ s, τ i ^ 2)
  have hτs_coe : (τs : ℝ) = √(∑ i ∈ s, (τ i : ℝ) ^ 2) := by
    rw [← Real.sqrt_sq τs.coe_nonneg]; congr 1
    exact (NNReal.coe_pow τs 2).symm.trans (by rw [NNReal.sq_sqrt]; simp)
  have hsub_meas : ∀ i : s, AEMeasurable (X i) μ :=
    fun i ↦ (hX i i.property).aemeasurable hφ.lam₀_pos
  have hsub_indep : iIndepFun (fun i : s ↦ X i) μ := h_indep.precomp Subtype.val_injective
  have hstep : ∀ lam : ℝ, ENNReal.ofReal (|lam| * (τs : ℝ)) < lam₀ →
      Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ s, X i ω)) μ ∧
        mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ lam ≤ Real.exp (φ (lam * (τs : ℝ))) := fun lam hlam ↦ by
    have hlam_i : ∀ i ∈ s, ENNReal.ofReal (|lam| * (τ i : ℝ)) < lam₀ := fun i hi ↦ by
      have hle : (τ i : ℝ) ≤ (τs : ℝ) := by
        rw [hτs_coe, ← Real.sqrt_sq (τ i).coe_nonneg]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (τ j : ℝ)) hi)
      exact lt_of_le_of_lt
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle (abs_nonneg _))) hlam
    have hsum_att : ∀ ω, (∑ i : s, X i ω) = ∑ i ∈ s, X i ω := fun ω ↦
      Finset.sum_coe_sort s (fun i ↦ X i ω)
    have hint_i : ∀ i : s, Integrable (fun ω ↦ Real.exp (lam * X i ω)) μ := fun i ↦
      ((hX i i.property).integrable_and_mgf_le hφ.map_zero (hlam_i i i.property)).1
    refine ⟨(integrable_exp_mul_finset_sum_of_iIndepFun hsub_indep hsub_meas (s := Finset.univ)
        (lam := lam) fun i _ ↦ hint_i i).congr (ae_of_all _ fun ω ↦ by simp only [hsum_att ω]), ?_⟩
    have hmgf_prod : mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ lam = ∏ i ∈ s, mgf (X i) μ lam := by
      have h1 := hsub_indep.mgf_sum₀ hsub_meas (Finset.univ : Finset s) (t := lam)
      rwa [Finset.prod_coe_sort (s := s) (f := fun i ↦ mgf (X i) μ lam),
        show (∑ i : s, X i) = fun ω ↦ ∑ i ∈ s, X i ω from
          funext fun ω ↦ (Finset.sum_apply ω _ _).trans (hsum_att ω)] at h1
    have hsq_eq : √(∑ i ∈ s, (lam * (τ i : ℝ)) ^ 2) = |lam| * (τs : ℝ) := by
      rw [show ∑ i ∈ s, (lam * (τ i : ℝ)) ^ 2 = lam ^ 2 * ∑ i ∈ s, (τ i : ℝ) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq_eq_abs, hτs_coe]
    have hsum_phi : ∑ i ∈ s, φ (lam * (τ i : ℝ)) ≤ φ (lam * (τs : ℝ)) := by
      have h1 := hconv.sum_le_of_two hφ.map_zero (fun x hx ↦ hφ.even hx) s
        (fun i ↦ lam * (τ i : ℝ)) (by rwa [hsq_eq])
      have hdom_τs : lam * (τs : ℝ) ∈ subPhiDom lam₀ := by
        rw [mem_subPhiDom_iff, abs_mul, abs_of_nonneg τs.coe_nonneg]; exact hlam
      rwa [hsq_eq, show |lam| * (τs : ℝ) = |lam * (τs : ℝ)| by
        rw [abs_mul, abs_of_nonneg τs.coe_nonneg], hφ.eq_abs hdom_τs] at h1
    rw [hmgf_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦
      ((hX i hi).integrable_and_mgf_le hφ.map_zero (hlam_i i hi)).2).trans
      ((Real.exp_sum s _).symm ▸ Real.exp_le_exp.mpr hsum_phi)
  refine ⟨fun hτs0 lam ↦ ?_, fun _ lam hlam ↦ hstep lam hlam⟩
  obtain ⟨hint, hmgf⟩ := hstep lam (by simpa [hτs0] using hφ.lam₀_pos)
  exact ⟨hint, by simpa [hτs0, hφ.map_zero] using hmgf⟩

/-- **Pythagoras inequality in $B(\phi)$**: for independent random variables `(X i)` and an
`IsConvOrder φ lam₀ 2` generating function,
`(subPhiENorm φ lam₀ (fun ω ↦ ∑ i ∈ s, X i ω) μ) ^ 2 ≤ ∑ i ∈ s, (subPhiENorm φ lam₀ (X i) μ) ^ 2`.
-/
theorem subPhiENorm_sum_sq_le {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} (hφ : IsSubPhiConvex φ lam₀) (hconv : IsConvOrder φ lam₀ 2)
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) (s : Finset ι) :
    (subPhiENorm φ lam₀ (fun ω ↦ ∑ i ∈ s, X i ω) μ) ^ 2 ≤
      ∑ i ∈ s, (subPhiENorm φ lam₀ (X i) μ) ^ 2 := by
  by_cases hfin : ∀ i ∈ s, subPhiENorm φ lam₀ (X i) μ < ⊤
  · let τ : ι → ℝ≥0 := fun i ↦ (subPhiENorm φ lam₀ (X i) μ).toNNReal
    have hX : ∀ i ∈ s, HasSubPhiMGF φ lam₀ (X i) (τ i) μ := fun i hi ↦
      hasSubPhiMGF_of_subPhiENorm_lt_top hφ.lam₀_pos hφ.map_zero hφ.continuousOn (hfin i hi)
    have hle := subPhiENorm_le_of_hasSubPhiMGF (hasSubPhiMGF_sum_of_iIndepFun hφ hconv h_indep hX)
    calc (subPhiENorm φ lam₀ (fun ω ↦ ∑ i ∈ s, X i ω) μ) ^ 2
        ≤ ((NNReal.sqrt (∑ i ∈ s, τ i ^ 2) : ℝ≥0) : ℝ≥0∞) ^ 2 := by gcongr
      _ = ((∑ i ∈ s, τ i ^ 2 : ℝ≥0) : ℝ≥0∞) := by norm_cast; rw [NNReal.sq_sqrt]
      _ = ∑ i ∈ s, ((τ i : ℝ≥0∞) ^ 2) := by push_cast; rfl
      _ = ∑ i ∈ s, (subPhiENorm φ lam₀ (X i) μ) ^ 2 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [ENNReal.coe_toNNReal (hfin i hi).ne]
  · push Not at hfin; obtain ⟨i, hi, htop⟩ := hfin
    exact top_unique ((show (⊤ : ℝ≥0∞) = (subPhiENorm φ lam₀ (X i) μ) ^ 2 by
      simp [top_unique htop]).trans_le
      (Finset.single_le_sum (f := fun j ↦ (subPhiENorm φ lam₀ (X j) μ) ^ 2)
        (fun _ _ ↦ zero_le) hi)) ▸ le_top

/-- Square-root form of the Pythagoras inequality in $B(\phi)$. -/
theorem subPhiENorm_sum_le_sqrt {ι : Type*} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} (hφ : IsSubPhiConvex φ lam₀) (hconv : IsConvOrder φ lam₀ 2)
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) (s : Finset ι) :
    subPhiENorm φ lam₀ (fun ω ↦ ∑ i ∈ s, X i ω) μ ≤
      (∑ i ∈ s, (subPhiENorm φ lam₀ (X i) μ) ^ 2) ^ (1 / 2 : ℝ) := by
  have hr := ENNReal.rpow_le_rpow (subPhiENorm_sum_sq_le hφ hconv h_indep s)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero,
    ENNReal.rpow_one] at hr

end Pythagoras

/-! ### Legendre–Fenchel conjugate and exponential Chernoff tail bounds -/

section LegendreChernoff
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **Legendre–Fenchel conjugate** of `φ` on `subPhiDom lam₀`:
$\phi^*(u) = \sup_{|\lambda| < \lambda_0} (\lambda u - \phi(\lambda))_+ \in [0, \infty]$. -/
def subPhiLegendre (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  ⨆ (lam : ℝ) (_ : ENNReal.ofReal |lam| < lam₀), ENNReal.ofReal (lam * u - φ lam)

lemma subPhiLegendre_def (φ : ℝ → ℝ) (lam₀ : ℝ≥0∞) (u : ℝ) :
    subPhiLegendre φ lam₀ u =
      ⨆ (lam : ℝ) (_ : ENNReal.ofReal |lam| < lam₀), ENNReal.ofReal (lam * u - φ lam) := rfl

lemma le_subPhiLegendre {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {u lam : ℝ}
    (hlam : ENNReal.ofReal |lam| < lam₀) :
    ENNReal.ofReal (lam * u - φ lam) ≤ subPhiLegendre φ lam₀ u :=
  le_iSup₂ (f := fun l (_ : ENNReal.ofReal |l| < lam₀) ↦ ENNReal.ofReal (l * u - φ l)) lam hlam

/-- **One-sided Chernoff tail bound** in $B(\phi)$ via the Legendre–Fenchel conjugate. -/
theorem measure_ge_le_exp_neg_subPhiLegendre {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ : ℝ≥0}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : HasSubPhiMGF φ lam₀ X τ μ)
    (hφ : IsSubPhiConvex φ lam₀) (hτ : 0 < τ) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ X ω} ≤ Real.exp (-(subPhiLegendre φ lam₀ (u / (τ : ℝ))).toReal) := by
  have hτr : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hle_lam : ∀ lam : ℝ, ENNReal.ofReal |lam| < lam₀ →
      μ.real {ω | u ≤ X ω} ≤ Real.exp (-(lam * (u / (τ : ℝ)) - φ lam)) := fun lam hlam ↦ by
    rcases le_total 0 lam with hlam_nn | hlam_np
    · obtain ⟨hint, hmgf⟩ := hX.2 hτ (lam / (τ : ℝ)) (by
        rw [abs_div, abs_of_pos hτr, div_mul_cancel₀ _ hτr.ne']; exact hlam)
      rw [div_mul_cancel₀ _ hτr.ne'] at hmgf
      exact (measure_ge_le_exp_mul_mgf u (div_nonneg hlam_nn hτr.le) hint).trans
        ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; congr 1; ring))
    · exact (show μ.real {ω | u ≤ X ω} ≤ 1 by simp).trans (Real.one_le_exp (by
        linarith [mul_nonpos_of_nonpos_of_nonneg hlam_np (div_nonneg hu hτr.le), hφ.nonneg hlam]))
  by_cases hmeas0 : μ.real {ω | u ≤ X ω} = 0
  · rw [hmeas0]; exact (Real.exp_pos _).le
  · have hmeas_pos : 0 < μ.real {ω | u ≤ X ω} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hmeas0)
    have hlog_le : (subPhiLegendre φ lam₀ (u / (τ : ℝ))).toReal ≤
        -Real.log (μ.real {ω | u ≤ X ω}) :=
      ENNReal.toReal_le_of_le_ofReal
        (by linarith [Real.log_nonpos hmeas_pos.le (show μ.real {ω | u ≤ X ω} ≤ 1 by simp)])
        (iSup₂_le fun lam hlam ↦ ENNReal.ofReal_le_ofReal (by
          have h2 := Real.log_le_log hmeas_pos (hle_lam lam hlam); rw [Real.log_exp] at h2
          linarith))
    simpa [Real.exp_log hmeas_pos] using Real.exp_le_exp.mpr (neg_le_neg hlog_le)

/-- **Two-sided Chernoff tail bound** in $B(\phi)$ via the Legendre–Fenchel conjugate. -/
theorem measure_abs_ge_le_two_mul_exp_neg_subPhiLegendre {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ}
    {τ : ℝ≥0} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : HasSubPhiMGF φ lam₀ X τ μ)
    (hφ : IsSubPhiConvex φ lam₀) (hτ : 0 < τ) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ |X ω|} ≤ 2 * Real.exp (-(subPhiLegendre φ lam₀ (u / (τ : ℝ))).toReal) := by
  rw [show {ω | u ≤ |X ω|} = {ω | u ≤ X ω} ∪ {ω | u ≤ (-X) ω} by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply]; exact le_abs]
  linarith [measureReal_union_le (μ := μ) {ω | u ≤ X ω} {ω | u ≤ (-X) ω},
    measure_ge_le_exp_neg_subPhiLegendre hX hφ hτ hu,
    measure_ge_le_exp_neg_subPhiLegendre (hX.neg fun x hx ↦ hφ.even hx) hφ hτ hu]

end LegendreChernoff

/-! ### Grand Lebesgue spaces $G\psi$ and $B(\phi) \hookrightarrow G\psi$ embeddings -/

section GrandLebesgue
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **Grand Lebesgue extended seminorm** $\|X\|_{G\psi} = \sup_{p \ge 2} \|X\|_p / \psi(p)
\in [0, \infty]$. -/
def grandLebesgueENorm (ψ : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (p : ℝ) (_ : 2 ≤ p), eLpNorm X (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p)

lemma grandLebesgueENorm_def (ψ : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    grandLebesgueENorm ψ X μ =
      ⨆ (p : ℝ) (_ : 2 ≤ p), eLpNorm X (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p) := rfl

@[simp] lemma grandLebesgueENorm_zero (ψ : ℝ → ℝ) (μ : Measure Ω) :
    grandLebesgueENorm ψ (0 : Ω → ℝ) μ = 0 := by simp [grandLebesgueENorm_def]

@[simp] lemma grandLebesgueENorm_neg (ψ : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    grandLebesgueENorm ψ (-X) μ = grandLebesgueENorm ψ X μ := by simp [grandLebesgueENorm_def]

/-- Positive homogeneity of the Grand Lebesgue extended seminorm. -/
theorem grandLebesgueENorm_const_mul (ψ : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) (c : ℝ) :
    grandLebesgueENorm ψ (fun ω ↦ c * X ω) μ = ENNReal.ofReal |c| * grandLebesgueENorm ψ X μ := by
  rw [grandLebesgueENorm_def, grandLebesgueENorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun p ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [show (fun ω ↦ c * X ω) = c • X from rfl, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm]

/-- Triangle inequality for the Grand Lebesgue extended seminorm. -/
theorem grandLebesgueENorm_add_le (ψ : ℝ → ℝ) (X Y : Ω → ℝ) (μ : Measure Ω) :
    grandLebesgueENorm ψ (fun ω ↦ X ω + Y ω) μ ≤
      grandLebesgueENorm ψ X μ + grandLebesgueENorm ψ Y μ := by
  rw [grandLebesgueENorm_def]; refine iSup₂_le fun p hp ↦ ?_
  have hadd : eLpNorm (X + Y) (ENNReal.ofReal p) μ ≤
      eLpNorm X (ENNReal.ofReal p) μ + eLpNorm Y (ENNReal.ofReal p) μ :=
    eLpNorm_add_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
  refine ((ENNReal.div_le_div_right hadd _).trans_eq ENNReal.add_div).trans ?_
  exact add_le_add
    (le_iSup₂ (f := fun q (_ : 2 ≤ q) ↦ eLpNorm X (ENNReal.ofReal q) μ / ENNReal.ofReal (ψ q)) p hp)
    (le_iSup₂ (f := fun q (_ : 2 ≤ q) ↦ eLpNorm Y (ENNReal.ofReal q) μ / ENNReal.ofReal (ψ q)) p hp)

/-- Invariance of `grandLebesgueENorm` under identical distribution. -/
theorem grandLebesgueENorm_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {ψ : ℝ → ℝ} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : IdentDistrib X Y μ μ') : grandLebesgueENorm ψ X μ = grandLebesgueENorm ψ Y μ' := by
  rw [grandLebesgueENorm_def, grandLebesgueENorm_def]
  refine iSup_congr fun p ↦ iSup_congr fun _ ↦ ?_
  have hX : eLpNorm id (ENNReal.ofReal p) (μ.map X) = eLpNorm X (ENNReal.ofReal p) μ := by
    simpa using eLpNorm_map_measure (p := ENNReal.ofReal p) aestronglyMeasurable_id
      hXY.aemeasurable_fst
  have hY : eLpNorm id (ENNReal.ofReal p) (μ'.map Y) = eLpNorm Y (ENNReal.ofReal p) μ' := by
    simpa using eLpNorm_map_measure (p := ENNReal.ofReal p) aestronglyMeasurable_id
      hXY.aemeasurable_snd
  rw [← hX, ← hY, hXY.map_eq]

/-- Pointwise $L^p$ moment bound controlled by `grandLebesgueENorm`. -/
theorem eLpNorm_le_mul_grandLebesgueENorm {ψ : ℝ → ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    {p : ℝ} (hp : 2 ≤ p) (hψ : 0 < ψ p) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ψ p) * grandLebesgueENorm ψ X μ := by
  have hle : eLpNorm X (ENNReal.ofReal p) μ / ENNReal.ofReal (ψ p) ≤ grandLebesgueENorm ψ X μ :=
    le_iSup₂ (f := fun q (_ : 2 ≤ q) ↦ eLpNorm X (ENNReal.ofReal q) μ / ENNReal.ofReal (ψ q)) p hp
  rwa [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hψ).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm] at hle

/-- Universal characterization of `grandLebesgueENorm ψ X μ ≤ C` when `0 < ψ p` for `2 ≤ p`. -/
theorem grandLebesgueENorm_le_iff {ψ : ℝ → ℝ} {X : Ω → ℝ} {μ : Measure Ω} {C : ℝ≥0∞}
    (hψ : ∀ p : ℝ, 2 ≤ p → 0 < ψ p) :
    grandLebesgueENorm ψ X μ ≤ C ↔
      ∀ p : ℝ, 2 ≤ p → eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (ψ p) * C := by
  rw [grandLebesgueENorm_def]; simp only [iSup_le_iff]
  exact forall_congr' fun p ↦ imp_congr_right fun hp ↦ by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (hψ p hp)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]

private lemma abs_rpow_le_div_exp_mul_exp_add_exp_neg {p : ℝ} (hp : 0 < p) (x : ℝ) :
    |x| ^ p ≤ (p / Real.exp 1) ^ p * (Real.exp x + Real.exp (-x)) := by
  have h2 := Real.rpow_le_rpow (by positivity)
    (show |x| / p ≤ Real.exp (|x| / p - 1) by linarith [Real.add_one_le_exp (|x| / p - 1)]) hp.le
  rw [Real.div_rpow (abs_nonneg x) hp.le, ← Real.exp_mul, mul_comm (|x| / p - 1) p,
    mul_sub, mul_div_cancel₀ _ hp.ne', mul_one, Real.exp_sub, div_le_div_iff₀ (by positivity)
    (Real.exp_pos p)] at h2
  have h3 : |x| ^ p ≤ (p / Real.exp 1) ^ p * Real.exp |x| := by
    rw [Real.div_rpow hp.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos p)]; linarith
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]

/-- Fundamental $L^p$ moment bound from `HasSubPhiMGF`. -/
theorem eLpNorm_le_of_hasSubPhiMGF {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {τ : ℝ≥0}
    {μ : Measure Ω} (hX : HasSubPhiMGF φ lam₀ X τ μ) (hφ : IsSubPhiConvex φ lam₀)
    {p u : ℝ} (hp : 0 < p) (hu : 0 < u) (hu_dom : ENNReal.ofReal u < lam₀) :
    eLpNorm X (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (1 / p) * (p / (Real.exp 1 * u)) * Real.exp (φ u / p)) * (τ : ℝ≥0∞) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ τ from zero_le) with hτ | hτ
  · subst hτ; rw [eLpNorm_congr_ae hX.ae_eq_zero_of_zero, eLpNorm_zero]; exact zero_le
  · have hτr : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
    have hlam_pos : ENNReal.ofReal (|u / (τ : ℝ)| * (τ : ℝ)) < lam₀ := by
      rw [abs_of_pos (div_pos hu hτr), div_mul_cancel₀ _ hτr.ne']; exact hu_dom
    obtain ⟨hint_pos, hmgf_pos⟩ := hX.2 hτ (u / (τ : ℝ)) hlam_pos
    obtain ⟨hint_neg, hmgf_neg⟩ := hX.2 hτ (-(u / (τ : ℝ))) (by simpa using hlam_pos)
    rw [div_mul_cancel₀ _ hτr.ne'] at hmgf_pos
    rw [neg_mul, div_mul_cancel₀ _ hτr.ne',
      hφ.even (by rwa [mem_subPhiDom_iff, abs_of_pos hu])] at hmgf_neg
    have hpt : ∀ ω, (‖X ω‖ₑ) ^ p ≤
        ENNReal.ofReal ((p * (τ : ℝ) / (Real.exp 1 * u)) ^ p) *
          (ENNReal.ofReal (Real.exp (u / (τ : ℝ) * X ω)) +
            ENNReal.ofReal (Real.exp (-(u / (τ : ℝ)) * X ω))) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
        ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      have hineq := abs_rpow_le_div_exp_mul_exp_add_exp_neg hp (u / (τ : ℝ) * X ω)
      rw [abs_mul, abs_of_pos (div_pos hu hτr), Real.mul_rpow (div_pos hu hτr).le (abs_nonneg _),
        show -(u / (τ : ℝ) * X ω) = -(u / (τ : ℝ)) * X ω by ring] at hineq
      have hdiv := (le_div_iff₀' (Real.rpow_pos_of_pos (div_pos hu hτr) p)).mpr hineq
      rw [mul_div_right_comm, ← Real.div_rpow (by positivity) (by positivity),
        show p / Real.exp 1 / (u / (τ : ℝ)) = p * (τ : ℝ) / (Real.exp 1 * u) by field_simp] at hdiv
      exact ENNReal.ofReal_le_ofReal hdiv
    have hae_pos : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (u / (τ : ℝ) * X ω))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable (((hX.aemeasurable hφ.lam₀_pos).const_mul _).exp)
    have hlint : ∫⁻ ω, (‖X ω‖ₑ) ^ p ∂μ ≤
        ENNReal.ofReal ((p * (τ : ℝ) / (Real.exp 1 * u)) ^ p * (2 * Real.exp (φ u))) :=
      (lintegral_mono hpt).trans <| by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hae_pos,
          ← ofReal_integral_eq_lintegral_ofReal hint_pos (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
          ← ofReal_integral_eq_lintegral_ofReal hint_neg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        refine (mul_le_mul_right (add_le_add (ENNReal.ofReal_le_ofReal hmgf_pos)
          (ENNReal.ofReal_le_ofReal hmgf_neg)) _).trans_eq ?_
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
        (hX.aemeasurable hφ.lam₀_pos).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp.ne', Real.rpow_one, ← Real.exp_mul, mul_one_div]; ring

/-- Optimal level-set $L^p$ moment bound from `subPhiENorm` at `φ u = p`. -/
theorem eLpNorm_le_of_subPhiENorm_eq {φ : ℝ → ℝ} {lam₀ : ℝ≥0∞} {X : Ω → ℝ} {μ : Measure Ω}
    (hφ : IsSubPhiConvex φ lam₀) {p u : ℝ} (hp : 0 < p) (hu : 0 < u)
    (hu_dom : ENNReal.ofReal u < lam₀) (hφu : φ u = p) :
    eLpNorm X (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (1 / p) * (p / u)) * subPhiENorm φ lam₀ X μ := by
  by_cases hfin : subPhiENorm φ lam₀ X μ < ⊤
  · have hX := hasSubPhiMGF_of_subPhiENorm_lt_top hφ.lam₀_pos hφ.map_zero hφ.continuousOn hfin
    have hbound := eLpNorm_le_of_hasSubPhiMGF hX hφ hp hu hu_dom
    rw [ENNReal.coe_toNNReal hfin.ne, hφu, div_self hp.ne'] at hbound
    refine hbound.trans_eq ?_; congr 2; have := (Real.exp_pos 1).ne'; field_simp
  · rw [top_unique (not_lt.mp hfin),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top

/-- Sub-Gaussian $L^p$ moment bound for all `p ≥ 1`. -/
theorem eLpNorm_le_sqrt_mul_subPhiENorm {X : Ω → ℝ} {μ : Measure Ω} {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm X (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (√2 * √p) * subPhiENorm subgaussianGen ⊤ X μ := by
  have hp0 : 0 < p := by linarith
  have h1 := eLpNorm_le_of_subPhiENorm_eq (X := X) (μ := μ) isSubPhiGen_subgaussianGen.1 hp0
    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * p)) ENNReal.ofReal_lt_top
    (by rw [subgaussianGen_apply, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * p)]; ring)
  refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have h2pow : (2 : ℝ) ^ (1 / p) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hp hp0.le)).trans_eq
      (Real.rpow_one 2)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_mul_eq_div_div_swap, Real.div_sqrt]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  calc (2 : ℝ) ^ (1 / p) * (√p / √2) ≤ 2 * (√p / √2) := by gcongr
    _ = (√2 * √2) * (√p / √2) := by rw [Real.mul_self_sqrt (by norm_num)]
    _ = √2 * √p := by field_simp

/-- Continuous embedding of $B(\phi_2)$ into the Grand Lebesgue space $G(\sqrt{\cdot})$. -/
theorem grandLebesgueENorm_sqrt_le_subPhiENorm (X : Ω → ℝ) (μ : Measure Ω) :
    grandLebesgueENorm Real.sqrt X μ ≤
      ENNReal.ofReal √2 * subPhiENorm subgaussianGen ⊤ X μ := by
  rw [grandLebesgueENorm_le_iff fun p hp ↦ Real.sqrt_pos.mpr (by linarith)]; intro p hp
  refine (eLpNorm_le_sqrt_mul_subPhiENorm (X := X) (μ := μ) (by linarith : 1 ≤ p)).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2), mul_comm (ENNReal.ofReal √2), mul_assoc]

end GrandLebesgue

/-! ### Standard generating functions (`powerSubPhiGen`, `subexpGen`) and witnesses -/

section StandardGenerators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **power generating function** $\phi_m(\lambda) = \lambda^2 / 2 + |\lambda|^m / m$
for $m \ge 2$ on `lam₀ = ⊤`. -/
def powerSubPhiGen (m : ℝ) (lam : ℝ) : ℝ := lam ^ 2 / 2 + |lam| ^ m / m

lemma powerSubPhiGen_def (m : ℝ) (lam : ℝ) :
    powerSubPhiGen m lam = lam ^ 2 / 2 + |lam| ^ m / m := rfl

@[simp, grind =] lemma powerSubPhiGen_apply (m : ℝ) (lam : ℝ) :
    powerSubPhiGen m lam = lam ^ 2 / 2 + |lam| ^ m / m := rfl

private lemma contDiff_abs_rpow {m : ℝ} (hm : 2 ≤ m) : ContDiff ℝ 2 (fun x : ℝ ↦ |x| ^ m) := by
  rcases hm.eq_or_lt with rfl | hmlt
  · simpa [Real.rpow_two, sq_abs] using contDiff_id.pow 2
  · have h1_ne : ∀ y ≠ 0, HasDerivAt (fun t : ℝ ↦ |t| ^ m) (m * y * |y| ^ (m - 2)) y :=
      fun y hy ↦ by
        rcases lt_or_gt_of_ne hy with h | h
        · exact ((hasDerivAt_abs_neg h).rpow_const (Or.inl (abs_ne_zero.mpr hy))).congr_deriv (by
            rw [abs_of_neg h, show (-y) ^ (m - 1) = (-y) * (-y) ^ (m - 2) by
              rw [← Real.rpow_one_add' (by linarith) (by linarith)]; congr 1; ring]; ring)
        · exact ((hasDerivAt_abs_pos h).rpow_const (Or.inl (abs_ne_zero.mpr hy))).congr_deriv (by
            rw [abs_of_pos h, show y ^ (m - 1) = y * y ^ (m - 2) by
              rw [← Real.rpow_one_add' h.le (by linarith)]; congr 1; ring]; ring)
    have hc1 : Continuous (fun y : ℝ ↦ m * y * |y| ^ (m - 2)) :=
      (continuous_const.mul continuous_id).mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have hderiv1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ |t| ^ m) (m * x * |x| ^ (m - 2)) x :=
      hasDerivAt_of_hasDerivAt_of_ne' h1_ne
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt hc1.continuousAt
    have h2_ne : ∀ y ≠ 0,
        HasDerivAt (fun t : ℝ ↦ m * t * |t| ^ (m - 2)) (m * (m - 1) * |y| ^ (m - 2)) y :=
      fun y hy ↦ by
        rcases lt_or_gt_of_ne hy with h | h
        · exact (((hasDerivAt_id y).const_mul m).mul ((hasDerivAt_abs_neg h).rpow_const
            (Or.inl (abs_ne_zero.mpr hy)))).congr_deriv (by
              rw [id_eq, abs_of_neg h, show m * y * (-1 * (m - 2) * (-y) ^ (m - 2 - 1)) =
                  m * (m - 2) * ((-y) * (-y) ^ (m - 2 - 1)) by ring,
                ← Real.rpow_one_add' (by linarith) (by linarith),
                show 1 + (m - 2 - 1) = m - 2 by ring]; ring)
        · exact (((hasDerivAt_id y).const_mul m).mul ((hasDerivAt_abs_pos h).rpow_const
            (Or.inl (abs_ne_zero.mpr hy)))).congr_deriv (by
              rw [id_eq, abs_of_pos h, show m * y * (1 * (m - 2) * y ^ (m - 2 - 1)) =
                  m * (m - 2) * (y * y ^ (m - 2 - 1)) by ring,
                ← Real.rpow_one_add' h.le (by linarith),
                show 1 + (m - 2 - 1) = m - 2 by ring]; ring)
    have hc2 : Continuous (fun y : ℝ ↦ m * (m - 1) * |y| ^ (m - 2)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have hderiv2 : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ m * t * |t| ^ (m - 2)) (m * (m - 1) * |x| ^ (m - 2)) x :=
      hasDerivAt_of_hasDerivAt_of_ne' h2_ne hc1.continuousAt hc2.continuousAt
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv,
      show deriv (fun t : ℝ ↦ |t| ^ m) = fun t ↦ m * t * |t| ^ (m - 2) from
        funext fun x ↦ (hderiv1 x).deriv]
    refine ⟨fun x ↦ (hderiv1 x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rw [contDiff_one_iff_deriv, show deriv (fun t : ℝ ↦ m * t * |t| ^ (m - 2)) =
      fun t ↦ m * (m - 1) * |t| ^ (m - 2) from funext fun x ↦ (hderiv2 x).deriv]
    exact ⟨fun x ↦ (hderiv2 x).differentiableAt, hc2⟩

/-- For `2 ≤ m`, `powerSubPhiGen m` is a smooth generating function on `lam₀ = ⊤`. -/
theorem isSubPhiGen_powerSubPhiGen {m : ℝ} (hm : 2 ≤ m) :
    IsSubPhiGen (powerSubPhiGen m) ⊤ := by
  have hm0 : 0 < m := by linarith
  refine ⟨⟨by simp, fun x _ ↦ by simp [powerSubPhiGen],
    by simp [powerSubPhiGen, Real.zero_rpow hm0.ne'],
    ((continuous_pow 2 |>.div_const 2).add
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hm0.le).div_const m)).continuousOn,
    ?_, fun x hx y hy hxy ↦ ?_, ⟨1 / 2, 1 / 2 + 1 / m, 1, by norm_num, by positivity,
      zero_lt_one, fun x hx _ ↦ ?_⟩⟩, (((contDiff_id.pow 2).div_const 2).add
      ((contDiff_abs_rpow hm).div_const m)).contDiffOn, fun _ ↦ ?_⟩
  · rw [subPhiDom_top]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [powerSubPhiGen, smul_eq_mul]
    have hpow2 := (convexOn_rpow (by linarith : (1 : ℝ) ≤ m)).2
      (abs_nonneg x) (abs_nonneg y) ha hb hab
    simp only [smul_eq_mul] at hpow2
    have h1 := div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow (abs_nonneg _) (abs_convex_combo_le ha hb) hm0.le).trans hpow2) hm0.le
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb,
      show (a * |x| ^ m + b * |y| ^ m) / m = a * (|x| ^ m / m) + b * (|y| ^ m / m) by ring]
  · simp only [subPhiPosDom_top, Set.mem_Ici] at hx hy
    simp only [powerSubPhiGen, abs_of_nonneg hx, abs_of_nonneg hy]
    nlinarith [div_le_div_of_nonneg_right (Real.rpow_le_rpow hx hxy.le hm0.le) hm0.le]
  · simp only [powerSubPhiGen]
    have hnn : 0 ≤ |x| ^ m / m := by positivity
    have hdiv := div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx.le (by norm_num) hm).trans_eq
        (by rw [Real.rpow_two, sq_abs])) hm0.le
    exact ⟨by linarith, by linarith [show (1 / 2 + 1 / m) * x ^ 2 = x ^ 2 / 2 + x ^ 2 / m by ring]⟩
  · refine Filter.tendsto_atTop_mono' atTop ?_ (Filter.tendsto_id.atTop_div_const zero_lt_two)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [powerSubPhiGen, id_eq]
    have hnn : 0 ≤ |x| ^ m / m / x := by positivity
    rw [add_div, show x ^ 2 / 2 / x = x / 2 by field_simp]; linarith

/-- For `2 ≤ m`, `powerSubPhiGen m` belongs to $\mathrm{Conv}_2$. -/
theorem isConvOrder_powerSubPhiGen_two {m : ℝ} (hm : 2 ≤ m) :
    IsConvOrder (powerSubPhiGen m) ⊤ 2 := by
  rw [isConvOrder_iff, show {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / (2 : ℝ))) < ⊤} = Set.Ici 0
    by ext; simp]
  have hm0 : 0 < m := by linarith
  have hlin : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x / 2) :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hrp : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (m / 2) / m) := by
    simpa [div_eq_inv_mul, smul_eq_mul] using
      (convexOn_rpow (by linarith : (1 : ℝ) ≤ m / 2)).smul (inv_nonneg.mpr hm0.le)
  refine (hlin.add hrp).congr fun x hx ↦ ?_
  simp only [Set.mem_Ici] at hx
  simp only [powerSubPhiGen, Pi.add_apply, ← Real.sqrt_eq_rpow, Real.sq_sqrt hx,
    abs_of_nonneg (Real.sqrt_nonneg x)]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx, show (1 : ℝ) / 2 * m = m / 2 by ring]

/-- Polynomial $O(p^{1 - 1/m})$ moment bound for `powerSubPhiGen m` (`2 ≤ m`, `1 ≤ p`). -/
theorem eLpNorm_le_rpow_mul_subPhiENorm_powerSubPhiGen {m p : ℝ} (hm : 2 ≤ m) (hp : 1 ≤ p)
    (X : Ω → ℝ) (μ : Measure Ω) :
    eLpNorm X (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 ^ (1 / p) * m ^ (1 / m) * p ^ (1 - 1 / m)) *
        subPhiENorm (powerSubPhiGen m) ⊤ X μ := by
  have hm0 : 0 < m := by linarith
  have hp0 : 0 < p := by linarith
  by_cases hfin : subPhiENorm (powerSubPhiGen m) ⊤ X μ < ⊤
  · set u : ℝ := (p / m) ^ (1 / m)
    have hu0 : 0 < u := Real.rpow_pos_of_pos (by positivity) _
    have hphi_le : powerSubPhiGen m u ≤ p := by
      simp only [powerSubPhiGen, abs_of_pos hu0]
      have hpowm : u ^ m = p / m := by
        simp only [u, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p / m),
          one_div_mul_cancel hm0.ne', Real.rpow_one]
      have hpm : p / m / m ≤ p / 2 := by
        have : 2 ≤ m * m := by nlinarith
        rw [div_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
      have hu2 : u ^ 2 ≤ p :=
        (show u ^ 2 = (p / m) ^ (2 / m) by
          simp only [u, ← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p / m)]
          congr 1; ring).trans_le
          ((Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hm0).mpr (by nlinarith))
            (by positivity)).trans
            ((Real.rpow_le_rpow_of_exponent_le hp ((div_le_one hm0).mpr hm)).trans_eq
              (Real.rpow_one p)))
      rw [hpowm]; linarith
    have hphi := (isSubPhiGen_powerSubPhiGen hm).1
    have hX := hasSubPhiMGF_of_subPhiENorm_lt_top hphi.lam₀_pos hphi.map_zero hphi.continuousOn hfin
    have hbound := eLpNorm_le_of_hasSubPhiMGF hX hphi hp0 hu0 ENNReal.ofReal_lt_top
    rw [ENNReal.coe_toNNReal hfin.ne] at hbound
    refine hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hexp_le : Real.exp (powerSubPhiGen m u / p) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((div_le_one hp0).mpr hphi_le)
    have hratio : p / u = m ^ (1 / m) * p ^ (1 - 1 / m) := by
      simp only [u, Real.div_rpow hp0.le hm0.le, div_div_eq_mul_div,
        mul_div_assoc, Real.rpow_sub hp0, Real.rpow_one]; ring
    calc 2 ^ (1 / p) * (p / (Real.exp 1 * u)) * Real.exp (powerSubPhiGen m u / p)
        ≤ 2 ^ (1 / p) * (p / (Real.exp 1 * u)) * Real.exp 1 := by gcongr
      _ = 2 ^ (1 / p) * (p / u) := by have := (Real.exp_pos 1).ne'; field_simp
      _ = 2 ^ (1 / p) * m ^ (1 / m) * p ^ (1 - 1 / m) := by rw [hratio]; ring
  · rw [top_unique (not_lt.mp hfin),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top

/-- The **sub-exponential generating function**
$\phi_{\mathrm{exp}}(\lambda) = \lambda^2 / (2 (1 - |\lambda|))$ on `lam₀ = 1`. -/
def subexpGen (lam : ℝ) : ℝ := lam ^ 2 / (2 * (1 - |lam|))

lemma subexpGen_def (lam : ℝ) : subexpGen lam = lam ^ 2 / (2 * (1 - |lam|)) := rfl

@[simp, grind =]
lemma subexpGen_apply (lam : ℝ) : subexpGen lam = lam ^ 2 / (2 * (1 - |lam|)) := rfl

/-- `subexpGen` is a convex $B(\phi)$ generating function on `lam₀ = 1`. -/
theorem isSubPhiConvex_subexpGen : IsSubPhiConvex subexpGen 1 := by
  have hdom : subPhiDom 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext x; rw [mem_subPhiDom_iff, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one,
      abs_lt]; rfl
  refine ⟨zero_lt_one, fun x _ ↦ by simp [subexpGen], by simp [subexpGen],
    ContinuousOn.div (continuous_pow 2).continuousOn
      (continuous_const.mul (continuous_const.sub continuous_abs)).continuousOn
      (fun x hx ↦ by rw [hdom] at hx; linarith [abs_lt.mpr hx]), ?_, ?_,
    ⟨1 / 2, 1, 1 / 2, by norm_num, by norm_num, by norm_num, fun x hx _ ↦ ⟨(le_div_iff₀
      (by linarith)).mpr (by nlinarith [sq_nonneg x, abs_nonneg x]), (div_le_iff₀ (by linarith)).mpr
      (by nlinarith [sq_nonneg x])⟩⟩⟩
  · rw [hdom]; refine ⟨convex_Ioo (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, subexpGen]
    have hxy := abs_convex_combo_le (x := x) (y := y) ha hb
    have h1x : 0 < 1 - |x| := by linarith [abs_lt.mpr hx]
    have h1y : 0 < 1 - |y| := by linarith [abs_lt.mpr hy]
    have hden : 1 - (a * |x| + b * |y|) = a * (1 - |x|) + b * (1 - |y|) := by nlinarith
    have h1ab : 0 < 1 - (a * |x| + b * |y|) := by
      rw [hden]; rcases eq_or_lt_of_le ha with rfl | _
      · nlinarith
      · rcases eq_or_lt_of_le hb with rfl | _ <;> nlinarith
    refine (by
      rw [← sq_abs (a * x + b * y)]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hxy 2)
        (by linarith) (by linarith) :
      (a * x + b * y) ^ 2 / (2 * (1 - |a * x + b * y|)) ≤
        (a * |x| + b * |y|) ^ 2 / (2 * (1 - (a * |x| + b * |y|)))).trans ?_
    rw [← sq_abs x, ← sq_abs y, hden, div_le_iff₀ (by linarith)]
    have hid : (a * (|x| ^ 2 / (2 * (1 - |x|))) + b * (|y| ^ 2 / (2 * (1 - |y|)))) *
        (2 * (a * (1 - |x|) + b * (1 - |y|))) - (a * |x| + b * |y|) ^ 2 =
        a * b * (|x| * (1 - |y|) - |y| * (1 - |x|)) ^ 2 / ((1 - |x|) * (1 - |y|)) := by
      field_simp; ring
    linarith [show 0 ≤ a * b * (|x| * (1 - |y|) - |y| * (1 - |x|)) ^ 2 /
        ((1 - |x|) * (1 - |y|)) by positivity]
  · intro x hx y hy hxy
    simp only [mem_subPhiPosDom_iff, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hx hy
    simp only [subexpGen, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have : 0 < y - x := by linarith
    have : 0 < x + y - x * y := by nlinarith
    nlinarith [show y ^ 2 * (2 * (1 - x)) - x ^ 2 * (2 * (1 - y)) =
      2 * (y - x) * (x + y - x * y) by ring]

/-- `subexpGen` belongs to $\mathrm{Conv}_2$: $x \mapsto x / (2 (1 - \sqrt{x}))$ is convex on
$[0, 1)$. -/
theorem isConvOrder_subexpGen_two : IsConvOrder subexpGen 1 2 := by
  rw [isConvOrder_iff]
  have hdom : {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal (x ^ (1 / (2 : ℝ))) < 1} = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ico, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact ⟨fun ⟨hx, hs⟩ ↦ ⟨hx, by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]⟩,
      fun ⟨hx, hx1⟩ ↦ ⟨hx, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx hx1⟩⟩
  rw [hdom]
  have hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ y / (2 * (1 - √y))) ((2 - √x) / (4 * (1 - √x) ^ 2)) x := fun x hx ↦ by
    have hsx : √x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
    have h1s : 1 - √x ≠ 0 := by linarith
    have hd : HasDerivAt (fun y ↦ y / (2 * (1 - √y)))
        ((1 * (2 * (1 - √x)) - x * (2 * (0 - 1 / (2 * √x)))) / (2 * (1 - √x)) ^ 2) x :=
      (hasDerivAt_id x).div (((hasDerivAt_const x (1 : ℝ)).sub
        (Real.hasDerivAt_sqrt hx.1.ne')).const_mul 2) (mul_ne_zero two_ne_zero h1s)
    refine hd.congr_deriv ?_
    have hsq : √x ^ 2 = x := Real.sq_sqrt hx.1.le
    have hsne : √x ≠ 0 := (Real.sqrt_pos.mpr hx.1).ne'
    field_simp; linarith
  have hmono : MonotoneOn (deriv (fun y ↦ y / (2 * (1 - √y)))) (interior (Set.Ico (0 : ℝ) 1)) := by
    rw [interior_Ico]; intro x hx y hy hxy
    rw [(hd1 x hx).deriv, (hd1 y hy).deriv]
    have hsx : √x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
    have hsy : √y < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hy.1.le hy.2
    have hsle : √x ≤ √y := Real.sqrt_le_sqrt hxy
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (√y - √x)]
  have hcont : ContinuousOn (fun y : ℝ ↦ y / (2 * (1 - √y))) (Set.Ico (0 : ℝ) 1) :=
    continuousOn_id.div
      (continuous_const.mul (continuous_const.sub Real.continuous_sqrt)).continuousOn fun x hx ↦ by
        have : √x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1 hx.2
        linarith
  have hdiff : DifferentiableOn ℝ (fun y : ℝ ↦ y / (2 * (1 - √y))) (interior (Set.Ico (0 : ℝ) 1)) :=
    fun x hx ↦ (hd1 x (by rwa [interior_Ico] at hx)).differentiableAt.differentiableWithinAt
  refine (hmono.convexOn_of_deriv (convex_Ico 0 1) hcont hdiff).congr fun x hx ↦ ?_
  dsimp only
  simp only [subexpGen, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg x), Real.sq_sqrt hx.1]

/-- Linear $O(p)$ moment bound for `subexpGen` (`1 ≤ p`). -/
theorem eLpNorm_le_mul_subPhiENorm_subexpGen {p : ℝ} (hp : 1 ≤ p) (X : Ω → ℝ) (μ : Measure Ω) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (4 * p) * subPhiENorm subexpGen 1 X μ := by
  have hp0 : 0 < p := by linarith
  by_cases hfin : subPhiENorm subexpGen 1 X μ < ⊤
  · have hu_dom : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; norm_num
    have hX := hasSubPhiMGF_of_subPhiENorm_lt_top isSubPhiConvex_subexpGen.lam₀_pos
      isSubPhiConvex_subexpGen.map_zero isSubPhiConvex_subexpGen.continuousOn hfin
    have hbound := eLpNorm_le_of_hasSubPhiMGF hX isSubPhiConvex_subexpGen hp0 (by norm_num) hu_dom
    rw [ENNReal.coe_toNNReal hfin.ne, show subexpGen (1 / 2) = 1 / 4 by norm_num [subexpGen]]
      at hbound
    refine hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h2pow : (2 : ℝ) ^ (1 / p) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hp hp0.le)).trans_eq
        (Real.rpow_one 2)
    have hexp_le : Real.exp (1 / 4 / p) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (by rw [div_div]; exact (div_le_one (by linarith)).mpr (by linarith))
    calc 2 ^ (1 / p) * (p / (Real.exp 1 * (1 / 2))) * Real.exp (1 / 4 / p)
        ≤ 2 * (p / (Real.exp 1 * (1 / 2))) * Real.exp 1 := by gcongr
      _ = 4 * p := by have := (Real.exp_pos 1).ne'; field_simp; ring
  · rw [top_unique (not_lt.mp hfin),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top

/-! ### Non-vacuity and separation witnesses -/

/-- Exact $B(\phi_2)$ norm of a Rademacher random variable:
`subPhiENorm subgaussianGen ⊤ id TauCeti.Probability.rademacherMeasure = 1`. -/
theorem subPhiENorm_id_rademacherMeasure :
    subPhiENorm subgaussianGen ⊤ id TauCeti.Probability.rademacherMeasure = 1 := by
  refine le_antisymm (subPhiENorm_le_of_hasSubPhiMGF (hasSubPhiMGF_subgaussianGen_iff.mpr
    ⟨TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure, fun t ↦ by
      rw [TauCeti.Probability.mgf_id_rademacherMeasure]
      simpa using Real.cosh_le_exp_half_sq t⟩)) (le_iInf₂ fun τ hτ ↦ ?_)
  rw [hasSubPhiMGF_subgaussianGen_iff] at hτ
  by_contra hlt; push Not at hlt
  have hτ_lt : (τ : ℝ) < 1 := by
    have h1 : (τ : ℝ≥0∞) < ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hlt
    exact_mod_cast ENNReal.coe_lt_coe.mp h1
  set c : ℝ := (τ : ℝ) ^ 2
  have hc_nn : 0 ≤ c := sq_nonneg (τ : ℝ)
  have hc_lt1 : c < 1 := by nlinarith [τ.coe_nonneg]
  set t : ℝ := √(1 - c)
  have ht_sq : t ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
  have hcosh_lb : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
    have hsub := (Real.hasSum_cosh t).summable.sum_le_tsum (Finset.range 2) fun n _ ↦ by positivity
    rw [← Real.cosh_eq_tsum] at hsub; simpa [Finset.sum_range_succ, Nat.factorial] using hsub
  have hle_t : Real.cosh t ≤ Real.exp (c * t ^ 2 / 2) := by
    have h := hτ.mgf_le t; rwa [TauCeti.Probability.mgf_id_rademacherMeasure, NNReal.coe_pow] at h
  have hcmp := hcosh_lb.trans (hle_t.trans
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by nlinarith)))
  rw [le_div_iff₀ (by nlinarith), ht_sq] at hcmp
  nlinarith [sq_nonneg (1 - c)]

/-- Nontrivial positive and negative separation witnesses for $B(\phi)$ spaces on the canonical
Rademacher probability space: `id` has finite unit norm `1`, whereas `fun _ ↦ 1` has norm `⊤`. -/
theorem exists_nontrivial_subPhi_witness :
    ∃ (X Y : ℝ → ℝ),
      subPhiENorm subgaussianGen ⊤ X TauCeti.Probability.rademacherMeasure = 1 ∧
      subPhiENorm subgaussianGen ⊤ Y TauCeti.Probability.rademacherMeasure = ⊤ := by
  refine ⟨id, fun _ ↦ (1 : ℝ), subPhiENorm_id_rademacherMeasure, ?_⟩
  by_contra hne
  have hmean := integral_eq_zero_of_subPhiENorm_lt_top isSubPhiGen_subgaussianGen.1
    (lt_top_iff_ne_top.mpr hne)
  simp at hmean

end StandardGenerators

end ProbabilityTheory
