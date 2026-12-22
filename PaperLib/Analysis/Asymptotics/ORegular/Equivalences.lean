module

public import PaperLib.Analysis.Asymptotics.ORegular.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Characterizations and Equivalences of O-Regular Variation

This module develops the scaling-index, Steinhaus-criterion, polynomial-bounds, and two-sided
ratio characterizations of O-regularly varying functions $f : \mathbb{R} \to \mathbb{R}$ at
$+\infty$ (Bingham--Goldie--Teugels, *Regular Variation*, Chapter 2, Cambridge University Press,
1987).

## Main declarations

- `Asymptotics.oRegularUpperIndex`, `Asymptotics.oRegularLowerIndex`:
  extended nonnegative real scaling indices $f^*(\lambda)$ and $f_*(\lambda)$ with unit,
  finiteness, positivity, submultiplicativity, and reciprocal duality APIs.
- `Asymptotics.HasORegularPositiveMeasureUpperBound`, `Asymptotics.HasORegularBgtCriterion`,
  `Asymptotics.HasFiniteORegularIndices`, `Asymptotics.HasORegularPolyBounds`,
  `Asymptotics.IsORegularAllRatios`, `Asymptotics.IsORegularSomeRatios`:
  positive-measure, Bingham--Goldie--Teugels, finite-index, polynomial-bounds, and ratio
  characterizations of O-regular variation.
- `Asymptotics.HasORegularPositiveMeasureUpperBound.exists_tail_oRegularUpperIndex_lt_top`,
  `Asymptotics.forall_pos_oRegularIndex_bounds`:
  Steinhaus tail finiteness of $f^*$ and measurable-free propagation to all $\lambda > 0$.
- `Asymptotics.HasFiniteORegularIndices.isORegular`, `Asymptotics.isORegular_tfae`,
  `Asymptotics.isORegular_measurable_tfae`:
  the Uniform Boundedness Theorem, measurable-free four-way equivalence `isORegular_tfae`, and
  Borel measurable six-way equivalence `isORegular_measurable_tfae` with pairwise equivalences.
- `Asymptotics.hasORegularPolyBounds_rpow`, `Asymptotics.hasFiniteORegularIndices_rpow`,
  `Asymptotics.not_hasFiniteORegularIndices_exp`, `Asymptotics.not_hasORegularPolyBounds_exp`,
  `Asymptotics.exists_not_isORegular_ratio_one_one`,
  `Asymptotics.exists_positiveMeasureUpperBound_not_isORegular`:
  power-function benchmarks and sharpness witnesses.

## References

* Carl D. Offner, *A Best Possible General Form of the "Master Theorem" for Divide-and-Conquer
  Recurrences*, arXiv:2507.16064 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics ENNReal Pointwise

namespace Asymptotics

/-! ### 1. Upper and Lower Scaling Indices -/

/-- Upper scaling index $f^*(\lambda) = \limsup_{x \to +\infty} f(\lambda x) / f(x)$ in
$\mathbb{R}_{\ge 0}^\infty$ using `ENNReal.ofReal` to guard against nonpositive values. -/
noncomputable def oRegularUpperIndex (f : ℝ → ℝ) (lam : ℝ) : ℝ≥0∞ :=
  atTop.limsup fun x ↦ ENNReal.ofReal (f (lam * x) / f x)

/-- Definitional unfolding of `oRegularUpperIndex f lam`. -/
lemma oRegularUpperIndex_def (f : ℝ → ℝ) (lam : ℝ) :
    oRegularUpperIndex f lam = atTop.limsup fun x ↦ ENNReal.ofReal (f (lam * x) / f x) := by rfl

/-- Lower scaling index $f_*(\lambda) = \liminf_{x \to +\infty} f(\lambda x) / f(x)$ in
$\mathbb{R}_{\ge 0}^\infty$ using `ENNReal.ofReal` to guard against nonpositive values. -/
noncomputable def oRegularLowerIndex (f : ℝ → ℝ) (lam : ℝ) : ℝ≥0∞ :=
  atTop.liminf fun x ↦ ENNReal.ofReal (f (lam * x) / f x)

/-- Definitional unfolding of `oRegularLowerIndex f lam`. -/
lemma oRegularLowerIndex_def (f : ℝ → ℝ) (lam : ℝ) :
    oRegularLowerIndex f lam = atTop.liminf fun x ↦ ENNReal.ofReal (f (lam * x) / f x) := by rfl

private lemma atTop_map_const_mul {c : ℝ} (hc : 0 < c) :
    Filter.map (fun x : ℝ ↦ c * x) atTop = atTop := by
  refine le_antisymm (tendsto_id.const_mul_atTop hc) fun s hs ↦ ?_
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp (mem_map.mp hs)
  refine mem_atTop_sets.mpr ⟨c * a, fun x hx ↦ ?_⟩
  simpa [mul_div_cancel₀ x hc.ne'] using ha (x / c) ((le_div_iff₀ hc).mpr (by linarith))

private lemma limsup_comp_const_mul (u : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    (atTop.limsup fun x ↦ u (c * x)) = atTop.limsup u := by
  change (Filter.map (fun x : ℝ ↦ c * x) atTop).limsup u = atTop.limsup u
  rw [atTop_map_const_mul hc]

private lemma liminf_comp_const_mul (u : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    (atTop.liminf fun x ↦ u (c * x)) = atTop.liminf u := by
  change (Filter.map (fun x : ℝ ↦ c * x) atTop).liminf u = atTop.liminf u
  rw [atTop_map_const_mul hc]

/-- Unit value $f^*(1) = 1$ when $f$ is eventually nonzero at $+\infty$. -/
lemma oRegularUpperIndex_one {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, f x ≠ 0) :
    oRegularUpperIndex f 1 = 1 := by
  rw [oRegularUpperIndex_def]
  have hcongr : (fun x ↦ ENNReal.ofReal (f (1 * x) / f x)) =ᶠ[atTop] fun _ ↦ (1 : ℝ≥0∞) :=
    hf.mono fun x hx ↦ by simp [one_mul, div_self hx]
  rw [limsup_congr hcongr, limsup_const]

/-- Unit value $f_*(1) = 1$ when $f$ is eventually nonzero at $+\infty$. -/
lemma oRegularLowerIndex_one {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, f x ≠ 0) :
    oRegularLowerIndex f 1 = 1 := by
  rw [oRegularLowerIndex_def]
  have hcongr : (fun x ↦ ENNReal.ofReal (f (1 * x) / f x)) =ᶠ[atTop] fun _ ↦ (1 : ℝ≥0∞) :=
    hf.mono fun x hx ↦ by simp [one_mul, div_self hx]
  rw [liminf_congr hcongr, liminf_const]

/-- Ordering $f_*(\lambda) \le f^*(\lambda)$ for every $f : \mathbb{R} \to \mathbb{R}$ and
$\lambda \in \mathbb{R}$. -/
lemma oRegularLowerIndex_le_upper (f : ℝ → ℝ) (lam : ℝ) :
    oRegularLowerIndex f lam ≤ oRegularUpperIndex f lam :=
  Filter.liminf_le_limsup

/-- Finiteness characterization for `oRegularUpperIndex`: $f^*(\lambda) < \infty$ if and only
if $f(\lambda x) / f(x)$ is eventually bounded above by a positive real constant. -/
theorem oRegularUpperIndex_lt_top_iff {f : ℝ → ℝ} {lam : ℝ} :
    oRegularUpperIndex f lam < ⊤ ↔ ∃ C > 0, ∀ᶠ x in atTop, f (lam * x) / f x ≤ C := by
  rw [oRegularUpperIndex_def]
  constructor
  · intro hlt
    let b : ℝ≥0∞ := (atTop.limsup fun x ↦ ENNReal.ofReal (f (lam * x) / f x)) + 1
    have hb_lt : b < ⊤ := ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.one_lt_top⟩
    let C : ℝ := b.toReal
    have hC_pos : 0 < C :=
      zero_lt_one.trans_le (by simpa [C] using ENNReal.toReal_mono hb_lt.ne (le_add_self : 1 ≤ b))
    have h_lt_b : (atTop.limsup fun x ↦ ENNReal.ofReal (f (lam * x) / f x)) < b :=
      ENNReal.lt_add_right hlt.ne one_ne_zero
    refine ⟨C, hC_pos, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt h_lt_b] with x hx
    exact not_lt.mp fun hnot ↦ hx.not_ge
      (ENNReal.ofReal_toReal hb_lt.ne ▸ ENNReal.ofReal_le_ofReal hnot.le)
  · rintro ⟨C, _, hC⟩
    have hle : (atTop.limsup fun x ↦ ENNReal.ofReal (f (lam * x) / f x)) ≤ ENNReal.ofReal C :=
      limsup_le_of_le (by isBoundedDefault) (hC.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- Positivity characterization for `oRegularLowerIndex`: $0 < f_*(\lambda)$ if and only if
$f(\lambda x) / f(x)$ is eventually bounded below by a positive real constant. -/
theorem pos_oRegularLowerIndex_iff {f : ℝ → ℝ} {lam : ℝ} :
    0 < oRegularLowerIndex f lam ↔ ∃ c > 0, ∀ᶠ x in atTop, c ≤ f (lam * x) / f x := by
  rw [oRegularLowerIndex_def]
  constructor
  · intro hpos
    let a : ℝ≥0∞ := min 1 (atTop.liminf fun x ↦ ENNReal.ofReal (f (lam * x) / f x))
    have ha_pos : 0 < a := lt_min zero_lt_one hpos
    have ha_ne_top : a ≠ ⊤ := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
    let c : ℝ := a.toReal / 2
    have hto : 0 < a.toReal := ENNReal.toReal_pos ha_pos.ne' ha_ne_top
    have hca : ENNReal.ofReal c < a := by
      rw [← ENNReal.ofReal_toReal ha_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hto).mpr (half_lt_self hto)
    refine ⟨c, half_pos hto, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf (hca.trans_le (min_le_right _ _))] with x hx
    exact not_lt.mp fun hnot ↦ hx.not_ge (ENNReal.ofReal_le_ofReal hnot.le)
  · rintro ⟨c, hc_pos, hc⟩
    have hle : ENNReal.ofReal c ≤ atTop.liminf fun x ↦ ENNReal.ofReal (f (lam * x) / f x) :=
      le_liminf_of_le (by isBoundedDefault) (hc.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
    exact (ENNReal.ofReal_pos.mpr hc_pos).trans_le hle

/-- Submultiplicativity $f^*(\lambda_1 \lambda_2) \le f^*(\lambda_1) f^*(\lambda_2)$ for
positive $\lambda_1, \lambda_2$ when $f$ is eventually strictly positive and the product is not an
indeterminate `0 * ⊤` form. -/
theorem oRegularUpperIndex_mul_le {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, 0 < f x)
    {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hne₁ : oRegularUpperIndex f lam₁ ≠ 0 ∨ oRegularUpperIndex f lam₂ ≠ ⊤)
    (hne₂ : oRegularUpperIndex f lam₁ ≠ ⊤ ∨ oRegularUpperIndex f lam₂ ≠ 0) :
    oRegularUpperIndex f (lam₁ * lam₂) ≤
      oRegularUpperIndex f lam₁ * oRegularUpperIndex f lam₂ := by
  simp_rw [oRegularUpperIndex_def] at hne₁ hne₂ ⊢
  have hpos₂ : ∀ᶠ x in atTop, 0 < f (lam₂ * x) :=
    (tendsto_id.const_mul_atTop h₂).eventually hf
  have hpos₁₂ : ∀ᶠ x in atTop, 0 < f (lam₁ * (lam₂ * x)) :=
    (tendsto_id.const_mul_atTop h₂).eventually ((tendsto_id.const_mul_atTop h₁).eventually hf)
  have hcongr :
      (fun x ↦ ENNReal.ofReal (f (lam₁ * lam₂ * x) / f x)) =ᶠ[atTop]
        fun x ↦ ENNReal.ofReal (f (lam₁ * (lam₂ * x)) / f (lam₂ * x)) *
          ENNReal.ofReal (f (lam₂ * x) / f x) := by
    filter_upwards [hf, hpos₂, hpos₁₂] with x _ hfx₂ hfx₁₂
    rw [mul_assoc lam₁ lam₂ x, ← div_mul_div_cancel₀ hfx₂.ne',
      ENNReal.ofReal_mul (div_nonneg hfx₁₂.le hfx₂.le)]
  have hmul :
      (atTop.limsup fun x ↦ ENNReal.ofReal (f (lam₁ * (lam₂ * x)) / f (lam₂ * x))) =
        atTop.limsup fun x ↦ ENNReal.ofReal (f (lam₁ * x) / f x) :=
    limsup_comp_const_mul (fun x ↦ ENNReal.ofReal (f (lam₁ * x) / f x)) h₂
  rw [limsup_congr hcongr]
  refine (ENNReal.limsup_mul_le' (by simpa only [hmul] using hne₁)
    (by simpa only [hmul] using hne₂)).trans_eq ?_
  rw [hmul]

private lemma oRegularUpperIndex_pow_le {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, 0 < f x)
    {lam : ℝ} (hlam : 0 < lam) (htop : oRegularUpperIndex f lam < ⊤) (n : ℕ) :
    oRegularUpperIndex f (lam ^ n) ≤ oRegularUpperIndex f lam ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, oRegularUpperIndex_one (hf.mono fun _ hx ↦ hx.ne')]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have hpow_top : oRegularUpperIndex f (lam ^ n) < ⊤ :=
      ih.trans_lt (ENNReal.pow_lt_top htop)
    exact (oRegularUpperIndex_mul_le hf (pow_pos hlam n) hlam
      (Or.inr htop.ne) (Or.inl hpow_top.ne)).trans (mul_le_mul' ih le_rfl)

/-- Reciprocal duality $f_*(\lambda) = f^*(\lambda^{-1})^{-1}$ for $\lambda > 0$ when $f$ is
eventually strictly positive. -/
theorem oRegularLowerIndex_eq_inv_upper {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, 0 < f x)
    {lam : ℝ} (hlam : 0 < lam) :
    oRegularLowerIndex f lam = (oRegularUpperIndex f lam⁻¹)⁻¹ := by
  rw [oRegularLowerIndex_def, oRegularUpperIndex_def]
  have hpos_inv : ∀ᶠ y in atTop, 0 < f (lam⁻¹ * y) :=
    (tendsto_id.const_mul_atTop (inv_pos.mpr hlam)).eventually hf
  have hcongr :
      (fun y ↦ (ENNReal.ofReal (f (lam⁻¹ * y) / f y))⁻¹) =ᶠ[atTop]
        fun y ↦ ENNReal.ofReal (f (lam * (lam⁻¹ * y)) / f (lam⁻¹ * y)) := by
    filter_upwards [hf, hpos_inv] with y hfy hfy_inv
    have hmul : lam * (lam⁻¹ * y) = y := by field_simp [hlam.ne']
    rw [hmul, ← ENNReal.ofReal_inv_of_pos (div_pos hfy_inv hfy), inv_div]
  calc
    atTop.liminf (fun x ↦ ENNReal.ofReal (f (lam * x) / f x))
      = atTop.liminf (fun y ↦ ENNReal.ofReal (f (lam * (lam⁻¹ * y)) / f (lam⁻¹ * y))) := by
        rw [← liminf_comp_const_mul (fun x ↦ ENNReal.ofReal (f (lam * x) / f x))
          (inv_pos.mpr hlam)]
    _ = atTop.liminf (fun y ↦ (ENNReal.ofReal (f (lam⁻¹ * y) / f y))⁻¹) :=
        (liminf_congr hcongr).symm
    _ = (atTop.limsup fun y ↦ ENNReal.ofReal (f (lam⁻¹ * y) / f y))⁻¹ := by
        simpa using (ENNReal.inv_limsup (x := fun y ↦ ENNReal.ofReal (f (lam⁻¹ * y) / f y))
          (l := atTop)).symm

/-- Dual reciprocal identity $f^*(\lambda^{-1}) = f_*(\lambda)^{-1}$ for $\lambda > 0$ when
$f$ is eventually strictly positive. -/
lemma oRegularUpperIndex_inv {f : ℝ → ℝ} (hf : ∀ᶠ x in atTop, 0 < f x)
    {lam : ℝ} (hlam : 0 < lam) :
    oRegularUpperIndex f lam⁻¹ = (oRegularLowerIndex f lam)⁻¹ := by
  rw [oRegularLowerIndex_eq_inv_upper hf hlam, inv_inv]

/-! ### 2. Equivalent Characterization Predicates -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ satisfies the positive-measure upper-index
property if $f(x) > 0$ eventually as $x \to +\infty$ and there exists a Lebesgue measurable subset
$E \subseteq (1, \infty)$ of strictly positive measure on which $f^*(\lambda) < \infty$. -/
def HasORegularPositiveMeasureUpperBound (f : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < f x) ∧
    ∃ E ⊆ Set.Ioi (1 : ℝ), MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
      ∀ lam ∈ E, oRegularUpperIndex f lam < ⊤

/-- Characterization of `HasORegularPositiveMeasureUpperBound f`. -/
@[simp, grind =]
lemma hasORegularPositiveMeasureUpperBound_iff {f : ℝ → ℝ} :
    HasORegularPositiveMeasureUpperBound f ↔
      (∀ᶠ x in atTop, 0 < f x) ∧
        ∃ E ⊆ Set.Ioi (1 : ℝ), MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
          ∀ lam ∈ E, oRegularUpperIndex f lam < ⊤ := Iff.rfl

/-- Definitional unfolding of `HasORegularPositiveMeasureUpperBound f`. -/
lemma hasORegularPositiveMeasureUpperBound_def (f : ℝ → ℝ) :
    HasORegularPositiveMeasureUpperBound f =
      ((∀ᶠ x in atTop, 0 < f x) ∧
        ∃ E ⊆ Set.Ioi (1 : ℝ), MeasurableSet E ∧ 0 < MeasureTheory.volume E ∧
          ∀ lam ∈ E, oRegularUpperIndex f lam < ⊤) := by rfl

/-- Bingham--Goldie--Teugels measurability criterion for O-regular variation:
`HasORegularPositiveMeasureUpperBound f`, together with tail finiteness $f^*(\lambda) < \infty$
for $\lambda \ge a_0 \ge 1$ and lower-index positivity $f_*(\lambda_0) > 0$ for some
$\lambda_0 > 2 a_0$. -/
def HasORegularBgtCriterion (f : ℝ → ℝ) : Prop :=
  HasORegularPositiveMeasureUpperBound f ∧
    ∃ a₀ ≥ 1, (∀ lam ≥ a₀, oRegularUpperIndex f lam < ⊤) ∧
      ∃ lam₀ > 2 * a₀, 0 < oRegularLowerIndex f lam₀

/-- Characterization of `HasORegularBgtCriterion f`. -/
@[simp, grind =]
lemma hasORegularBgtCriterion_iff {f : ℝ → ℝ} :
    HasORegularBgtCriterion f ↔
      HasORegularPositiveMeasureUpperBound f ∧
        ∃ a₀ ≥ 1, (∀ lam ≥ a₀, oRegularUpperIndex f lam < ⊤) ∧
          ∃ lam₀ > 2 * a₀, 0 < oRegularLowerIndex f lam₀ := Iff.rfl

/-- Definitional unfolding of `HasORegularBgtCriterion f`. -/
lemma hasORegularBgtCriterion_def (f : ℝ → ℝ) :
    HasORegularBgtCriterion f =
      (HasORegularPositiveMeasureUpperBound f ∧
        ∃ a₀ ≥ 1, (∀ lam ≥ a₀, oRegularUpperIndex f lam < ⊤) ∧
          ∃ lam₀ > 2 * a₀, 0 < oRegularLowerIndex f lam₀) := by rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ has finite and positive O-regular scaling indices
if $f(x) > 0$ eventually as $x \to +\infty$ and $0 < f_*(\lambda) \le f^*(\lambda) < \infty$ for
all $\lambda \ge 1$. -/
def HasFiniteORegularIndices (f : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < f x) ∧
    ∀ lam ≥ 1, 0 < oRegularLowerIndex f lam ∧ oRegularUpperIndex f lam < ⊤

/-- Characterization of `HasFiniteORegularIndices f`. -/
@[simp, grind =]
lemma hasFiniteORegularIndices_iff {f : ℝ → ℝ} :
    HasFiniteORegularIndices f ↔
      (∀ᶠ x in atTop, 0 < f x) ∧
        ∀ lam ≥ 1, 0 < oRegularLowerIndex f lam ∧ oRegularUpperIndex f lam < ⊤ := Iff.rfl

/-- Definitional unfolding of `HasFiniteORegularIndices f`. -/
lemma hasFiniteORegularIndices_def (f : ℝ → ℝ) :
    HasFiniteORegularIndices f =
      ((∀ᶠ x in atTop, 0 < f x) ∧
        ∀ lam ≥ 1, 0 < oRegularLowerIndex f lam ∧ oRegularUpperIndex f lam < ⊤) := by rfl

/-- Polynomial two-sided growth bounds characterization of O-regular variation: there exist
exponents $\alpha < \beta$, constants $A, B > 0$, and $X > 0$ such that $f > 0$ on $[X, \infty)$
and $B (y / x)^\alpha \le f(y) / f(x) \le A (y / x)^\beta$ for all $y \ge x \ge X$. -/
def HasORegularPolyBounds (f : ℝ → ℝ) : Prop :=
  ∃ α β A B X : ℝ, α < β ∧ 0 < A ∧ 0 < B ∧ 0 < X ∧ (∀ x ≥ X, 0 < f x) ∧
    ∀ x ≥ X, ∀ y, x ≤ y → B * (y / x) ^ α ≤ f y / f x ∧ f y / f x ≤ A * (y / x) ^ β

/-- Characterization of `HasORegularPolyBounds f`. -/
@[simp, grind =]
lemma hasORegularPolyBounds_iff {f : ℝ → ℝ} :
    HasORegularPolyBounds f ↔
      ∃ α β A B X : ℝ, α < β ∧ 0 < A ∧ 0 < B ∧ 0 < X ∧ (∀ x ≥ X, 0 < f x) ∧
        ∀ x ≥ X, ∀ y, x ≤ y → B * (y / x) ^ α ≤ f y / f x ∧ f y / f x ≤ A * (y / x) ^ β :=
  Iff.rfl

/-- Definitional unfolding of `HasORegularPolyBounds f`. -/
lemma hasORegularPolyBounds_def (f : ℝ → ℝ) :
    HasORegularPolyBounds f =
      (∃ α β A B X : ℝ, α < β ∧ 0 < A ∧ 0 < B ∧ 0 < X ∧ (∀ x ≥ X, 0 < f x) ∧
        ∀ x ≥ X, ∀ y, x ≤ y → B * (y / x) ^ α ≤ f y / f x ∧ f y / f x ≤ A * (y / x) ^ β) := by
  rfl

/-- All-ratios characterization of O-regular variation: for every $c_0, c_1 \ge 1$ with
$c_0 > 1$ or $c_1 > 1$, there exist $0 < C_0 \le C_1$ and $X > 0$ such that $f > 0$ on
$(X, \infty)$ and $C_0 \le f(y) / f(x) \le C_1$ whenever $x > X$ and $x / c_0 \le y \le c_1 x$. -/
def IsORegularAllRatios (f : ℝ → ℝ) : Prop :=
  ∀ c₀ c₁ : ℝ, 1 ≤ c₀ → 1 ≤ c₁ → (1 < c₀ ∨ 1 < c₁) →
    ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
      ∀ x > X, ∀ y, x / c₀ ≤ y → y ≤ c₁ * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁

/-- Characterization of `IsORegularAllRatios f`. -/
@[simp, grind =]
lemma isORegularAllRatios_iff {f : ℝ → ℝ} :
    IsORegularAllRatios f ↔
      ∀ c₀ c₁ : ℝ, 1 ≤ c₀ → 1 ≤ c₁ → (1 < c₀ ∨ 1 < c₁) →
        ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
          ∀ x > X, ∀ y, x / c₀ ≤ y → y ≤ c₁ * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁ :=
  Iff.rfl

/-- Definitional unfolding of `IsORegularAllRatios f`. -/
lemma isORegularAllRatios_def (f : ℝ → ℝ) :
    IsORegularAllRatios f =
      (∀ c₀ c₁ : ℝ, 1 ≤ c₀ → 1 ≤ c₁ → (1 < c₀ ∨ 1 < c₁) →
        ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
          ∀ x > X, ∀ y, x / c₀ ≤ y → y ≤ c₁ * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁) := by rfl

/-- Some-ratios characterization of O-regular variation: there exist $c_0, c_1 \ge 1$ with
$c_0 > 1$ or $c_1 > 1$, constants $0 < C_0 \le C_1$, and $X > 0$ such that $f > 0$ on
$(X, \infty)$ and $C_0 \le f(y) / f(x) \le C_1$ whenever $x > X$ and $x / c_0 \le y \le c_1 x$. -/
def IsORegularSomeRatios (f : ℝ → ℝ) : Prop :=
  ∃ c₀ c₁ : ℝ, 1 ≤ c₀ ∧ 1 ≤ c₁ ∧ (1 < c₀ ∨ 1 < c₁) ∧
    ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
      ∀ x > X, ∀ y, x / c₀ ≤ y → y ≤ c₁ * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁

/-- Characterization of `IsORegularSomeRatios f`. -/
@[simp, grind =]
lemma isORegularSomeRatios_iff {f : ℝ → ℝ} :
    IsORegularSomeRatios f ↔
      ∃ c₀ c₁ : ℝ, 1 ≤ c₀ ∧ 1 ≤ c₁ ∧ (1 < c₀ ∨ 1 < c₁) ∧
        ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
          ∀ x > X, ∀ y, x / c₀ ≤ y → y ≤ c₁ * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁ :=
  Iff.rfl

/-- Definitional unfolding of `IsORegularSomeRatios f`. -/
lemma isORegularSomeRatios_def (f : ℝ → ℝ) :
    IsORegularSomeRatios f =
      (∃ c₀ c₁ : ℝ, 1 ≤ c₀ ∧ 1 ≤ c₁ ∧ (1 < c₀ ∨ 1 < c₁) ∧
        ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
          ∀ x > X, ∀ y, x / c₀ ≤ y → y ≤ c₁ * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁) := by rfl

/-! ### 3. Steinhaus Argument and Propagation of Index Bounds -/

private lemma exists_interval_subset_add_self {S₀ : Set ℝ} (hS₀_meas : MeasurableSet S₀)
    (hS₀_pos : 0 < volume S₀) (hS₀_ne_top : volume S₀ ≠ ⊤) :
    ∃ y₀ δ : ℝ, 0 < δ ∧ Ioo (y₀ - δ) (y₀ + δ) ⊆ S₀ + S₀ := by
  let φ : ℝ → ℝ≥0∞ := S₀.indicator fun _ ↦ (1 : ℝ≥0∞)
  have hφ_meas : Measurable φ := measurable_const.indicator hS₀_meas
  have hprod_meas : Measurable (Function.uncurry fun y x : ℝ ↦ φ x * φ (y - x)) :=
    (hφ_meas.comp measurable_snd).mul (hφ_meas.comp (measurable_fst.sub measurable_snd))
  have htonelli : (∫⁻ y : ℝ, ∫⁻ x : ℝ, φ x * φ (y - x)) = volume S₀ * volume S₀ := by
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, φ x * φ (y - x)) = φ x * volume S₀ := fun x ↦ by
      have hm : Measurable fun y : ℝ ↦ φ (y - x) := hφ_meas.comp (measurable_sub_const x)
      rw [lintegral_const_mul _ hm, show (∫⁻ y : ℝ, φ (y - x)) = ∫⁻ y : ℝ, φ y by
        simpa [sub_eq_add_neg] using lintegral_add_right_eq_self (μ := volume) φ (-x)]
      simp [φ, lintegral_indicator hS₀_meas]
    simp_rw [hinner, lintegral_mul_const _ hφ_meas]
    simp [φ, lintegral_indicator hS₀_meas]
  have hint_pos : 0 < ∫⁻ y : ℝ, ∫⁻ x : ℝ, φ x * φ (y - x) :=
    htonelli ▸ ENNReal.mul_pos hS₀_pos.ne' hS₀_pos.ne'
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, 0 < ∫⁻ x : ℝ, φ x * φ (y₀ - x) := by
    by_contra hnone; push Not at hnone
    simp_rw [fun y ↦ nonpos_iff_eq_zero.mp (hnone y)] at hint_pos; simp at hint_pos
  let A : Set ℝ := S₀ ∩ (fun x ↦ y₀ - x) ⁻¹' S₀
  have hA_meas : MeasurableSet A :=
    hS₀_meas.inter (hS₀_meas.preimage (measurable_const.sub measurable_id))
  have hA_eq : A.indicator (fun _ ↦ (1 : ℝ≥0∞)) = fun x ↦ φ x * φ (y₀ - x) := by
    ext x; by_cases hx1 : x ∈ S₀ <;> by_cases hx2 : y₀ - x ∈ S₀ <;> simp [A, φ, hx1, hx2]
  have hA_vol : volume A = ∫⁻ x : ℝ, φ x * φ (y₀ - x) := by
    rw [← hA_eq, lintegral_indicator hA_meas]; simp
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume A hA_meas
      (hA_vol ▸ hy₀) (ne_top_of_le_ne_top hS₀_ne_top (measure_mono inter_subset_left)))
  refine ⟨y₀, δ, hδ_pos, fun z hz ↦ ?_⟩
  have hmem : z - y₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, ha_sub⟩ := Set.mem_sub.mp (hδ_ball hmem)
  exact Set.mem_add.mpr ⟨a₁, ha₁.1, y₀ - a₂, ha₂.2, by linarith⟩

/-- Steinhaus tail finiteness: if $f(x) > 0$ eventually as $x \to +\infty$ and $f^*(\lambda) <
\infty$ on a Lebesgue measurable subset $E \subseteq (1, \infty)$ of positive measure, then
there exists $a_0 \ge 1$ such that $f^*(\lambda) < \infty$ for all $\lambda \ge a_0$. -/
theorem HasORegularPositiveMeasureUpperBound.exists_tail_oRegularUpperIndex_lt_top
    {f : ℝ → ℝ} (hf : HasORegularPositiveMeasureUpperBound f) :
    ∃ a₀ ≥ 1, ∀ lam ≥ a₀, oRegularUpperIndex f lam < ⊤ := by
  rcases hf with ⟨hf_pos, E, hE_sub, hE_meas, hE_pos, hE_bd⟩
  let S : Set ℝ := Real.exp ⁻¹' E ∩ Ioi 0
  have hS_meas : MeasurableSet S := (hE_meas.preimage Real.measurable_exp).inter measurableSet_Ioi
  have hexp_image : Real.exp '' S = E := by
    ext lam
    refine ⟨by rintro ⟨t, ht, rfl⟩; exact ht.1, fun hlam ↦ ?_⟩
    have hlam1 : 1 < lam := hE_sub hlam
    exact ⟨Real.log lam, ⟨by simpa [Real.exp_log (zero_lt_one.trans hlam1)] using hlam,
      Real.log_pos hlam1⟩, Real.exp_log (zero_lt_one.trans hlam1)⟩
  have hS_pos : 0 < volume S := by
    by_contra h0
    have hE0 := MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume Real.differentiable_exp.differentiableOn (nonpos_iff_eq_zero.mp (not_lt.mp h0))
    exact hE_pos.ne' (hexp_image ▸ hE0)
  have hS_union : S = ⋃ n : ℕ, (S ∩ Icc 0 (n : ℝ)) := by
    ext t; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, ht, ht.2.le, hn⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  obtain ⟨R, hR_pos⟩ : ∃ n : ℕ, 0 < volume (S ∩ Icc 0 (n : ℝ)) := by
    by_contra hnone; push Not at hnone
    exact hS_pos.ne' (hS_union ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hnone n))
  let S₀ : Set ℝ := S ∩ Icc 0 (R : ℝ)
  obtain ⟨y₀, δ, hδ_pos, hIoo_sub⟩ := exists_interval_subset_add_self
    (hS_meas.inter measurableSet_Icc) hR_pos
    (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right))
  have hy₀_mem : y₀ ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hs_eq⟩ := Set.mem_add.mp (hIoo_sub hy₀_mem)
  have hy₀_pos : 0 < y₀ := by linarith [add_pos hs₁.1.2 hs₂.1.2]
  let δ' : ℝ := min δ (y₀ / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (half_pos hy₀_pos)
  let a : ℝ := y₀ - δ'
  let b : ℝ := y₀ + δ'
  have ha_pos : 0 < a := by linarith [min_le_right δ (y₀ / 2)]
  have hab : a < b := by linarith
  have hIoo_bd : ∀ t ∈ Ioo a b, oRegularUpperIndex f (Real.exp t) < ⊤ := by
    intro t ht
    have ht' : t ∈ Ioo (y₀ - δ) (y₀ + δ) :=
      ⟨by linarith [ht.1, min_le_left δ (y₀ / 2)], by linarith [ht.2, min_le_left δ (y₀ / 2)]⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Set.mem_add.mp (hIoo_sub ht')
    rw [Real.exp_add]
    exact (oRegularUpperIndex_mul_le hf_pos (Real.exp_pos u₁) (Real.exp_pos u₂)
      (Or.inr (hE_bd _ hu₂.1.1).ne) (Or.inl (hE_bd _ hu₁.1.1).ne)).trans_lt
      (ENNReal.mul_lt_top (hE_bd _ hu₁.1.1) (hE_bd _ hu₂.1.1))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (a / (b - a))
  let N : ℕ := max 1 N₀
  have hN_gap : a < (N : ℝ) * (b - a) :=
    (div_lt_iff₀ (sub_pos.mpr hab)).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨max 1 (Real.exp ((N : ℝ) * a) + 1), le_max_left _ _, fun lam hlam ↦ ?_⟩
  have hlam_gt : Real.exp ((N : ℝ) * a) < lam := by linarith [(le_max_right _ _).trans hlam]
  have hlam_pos : 0 < lam := (Real.exp_pos _).trans hlam_gt
  let t : ℝ := Real.log lam
  have ht_gt : (N : ℝ) * a < t := by
    rw [← Real.log_exp ((N : ℝ) * a)]; exact Real.log_lt_log (Real.exp_pos _) hlam_gt
  have hex : ∃ n : ℕ, N ≤ n ∧ t < (n : ℝ) * b := by
    obtain ⟨m, hm⟩ := exists_nat_gt (t / b)
    exact ⟨max N m, le_max_left _ _,
      (div_lt_iff₀ (ha_pos.trans hab)).mp (hm.trans_le (Nat.cast_le.mpr (le_max_right _ _)))⟩
  classical
  let n : ℕ := Nat.find hex
  have hn_spec : N ≤ n ∧ t < (n : ℝ) * b := Nat.find_spec hex
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hn_spec.1
  have hn_low : (n : ℝ) * a < t := by
    rcases eq_or_lt_of_le hn_spec.1 with h_eq | h_lt
    · simpa [h_eq] using ht_gt
    · obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn_pos).symm⟩
      have hm_ge : N ≤ m := by omega
      have hm_le : (m : ℝ) * b ≤ t := not_lt.mp fun h ↦ Nat.find_min hex (by omega) ⟨hm_ge, h⟩
      have hm_gap : a < (m : ℝ) * (b - a) :=
        hN_gap.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_ge) (sub_pos.mpr hab).le)
      rw [hm_eq, Nat.cast_add, Nat.cast_one]; linarith
  have htn_mem : t / (n : ℝ) ∈ Ioo a b :=
    ⟨(lt_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith),
      (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith [hn_spec.2])⟩
  have hexp_eq : lam = (Real.exp (t / (n : ℝ))) ^ n := by
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn_pos).ne']
    exact (Real.exp_log hlam_pos).symm
  rw [hexp_eq]
  exact (oRegularUpperIndex_pow_le hf_pos (Real.exp_pos _) (hIoo_bd _ htn_mem) n).trans_lt
    (ENNReal.pow_lt_top (hIoo_bd _ htn_mem))

/-- Measurable-free propagation of scaling-index bounds: if $f(x) > 0$ eventually as
$x \to +\infty$, $f^*(\lambda) < \infty$ for all $\lambda \ge a_0 \ge 1$, and
$f_*(\lambda_0) > 0$ for some $\lambda_0 \ge 2 a_0$, then $0 < f_*(\lambda)$ and
$f^*(\lambda) < \infty$ for all $\lambda > 0$. -/
theorem forall_pos_oRegularIndex_bounds {f : ℝ → ℝ}
    (hf_pos : ∀ᶠ x in atTop, 0 < f x) {a₀ : ℝ} (ha₀ : 1 ≤ a₀)
    (hupper : ∀ lam ≥ a₀, oRegularUpperIndex f lam < ⊤)
    (hlower : ∃ lam₀ ≥ 2 * a₀, 0 < oRegularLowerIndex f lam₀) :
    ∀ lam > 0, 0 < oRegularLowerIndex f lam ∧ oRegularUpperIndex f lam < ⊤ := by
  obtain ⟨lam₀, hlam₀_ge, hlam₀_pos⟩ := hlower
  have hlam₀_gt : 1 < lam₀ := by linarith
  have hlam₀_p : 0 < lam₀ := zero_lt_one.trans hlam₀_gt
  have hinv_lt_top : oRegularUpperIndex f lam₀⁻¹ < ⊤ := by
    rw [oRegularLowerIndex_eq_inv_upper hf_pos hlam₀_p] at hlam₀_pos
    exact (ENNReal.inv_pos.mp hlam₀_pos).lt_top
  have h_all_upper : ∀ lam > 0, oRegularUpperIndex f lam < ⊤ := by
    intro lam hlam
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a₀ / lam) hlam₀_gt
    have hmul_ge : a₀ ≤ lam * lam₀ ^ n := ((div_lt_iff₀ hlam).mp hn).le.trans_eq (by ring)
    have hpow_inv : oRegularUpperIndex f ((lam₀⁻¹) ^ n) < ⊤ :=
      (oRegularUpperIndex_pow_le hf_pos (inv_pos.mpr hlam₀_p) hinv_lt_top n).trans_lt
        (ENNReal.pow_lt_top hinv_lt_top)
    have heq : lam = (lam * lam₀ ^ n) * (lam₀⁻¹) ^ n := by
      rw [inv_pow]
      field_simp [hlam₀_p.ne']
    rw [heq]
    exact (oRegularUpperIndex_mul_le hf_pos (mul_pos hlam (pow_pos hlam₀_p n))
      (pow_pos (inv_pos.mpr hlam₀_p) n) (Or.inr hpow_inv.ne)
      (Or.inl (hupper _ hmul_ge).ne)).trans_lt (ENNReal.mul_lt_top (hupper _ hmul_ge) hpow_inv)
  intro lam hlam
  refine ⟨?_, h_all_upper lam hlam⟩
  rw [oRegularLowerIndex_eq_inv_upper hf_pos hlam]
  exact ENNReal.inv_pos.mpr (h_all_upper lam⁻¹ (inv_pos.mpr hlam)).ne

/-- The Bingham--Goldie--Teugels criterion implies finite positive scaling indices for all
$\lambda \ge 1$. -/
theorem HasORegularBgtCriterion.hasFiniteORegularIndices {f : ℝ → ℝ}
    (hf : HasORegularBgtCriterion f) : HasFiniteORegularIndices f := by
  rcases hf with ⟨⟨hf_pos, _⟩, a₀, ha₀, hupper, lam₀, hlam₀, hlow⟩
  exact ⟨hf_pos, fun lam hlam ↦
    forall_pos_oRegularIndex_bounds hf_pos ha₀ hupper ⟨lam₀, hlam₀.le, hlow⟩ lam
      (zero_lt_one.trans_le hlam)⟩

/-- Every O-regularly varying function at $+\infty$ has finite positive scaling indices for all
$\lambda \ge 1$. -/
theorem IsORegular.hasFiniteORegularIndices {f : ℝ → ℝ} (hf : IsORegular f) :
    HasFiniteORegularIndices f := by
  rcases hf with ⟨hf_pos, x₀, hx₀, hf_on⟩
  refine ⟨hf_pos, fun lam hlam ↦ ?_⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_gt
  · have hf_ne : ∀ᶠ x in atTop, f x ≠ 0 := hf_pos.mono fun _ hx ↦ hx.ne'
    simp [oRegularLowerIndex_one hf_ne, oRegularUpperIndex_one hf_ne]
  · obtain ⟨A, B, hA, _, h1B, hbd⟩ := hf_on.exists_bounds_for_c hlam_gt
    have hB_pos : 0 < B := zero_lt_one.trans_le h1B
    have hev : ∀ᶠ x in atTop, B⁻¹ ≤ f (lam * x) / f x ∧ f (lam * x) / f x ≤ A⁻¹ := by
      have hpos_lam : ∀ᶠ x in atTop, 0 < f (lam * x) :=
        (tendsto_id.const_mul_atTop (zero_lt_one.trans hlam_gt)).eventually hf_pos
      filter_upwards [eventually_gt_atTop x₀, hf_pos, hpos_lam] with x hx hfx _
      have hlx_gt : x₀ < lam * x := hx.trans (lt_mul_of_one_lt_left (lt_trans hx₀ hx) hlam_gt)
      have hstep := hbd (lam * x) hlx_gt x hx.le
        (by rw [mul_div_cancel_left₀ _ (zero_lt_one.trans hlam_gt).ne'])
        (le_mul_of_one_le_left (le_trans hx₀.le hx.le) hlam_gt.le)
      refine ⟨(le_div_iff₀ hfx).mpr ((inv_mul_le_iff₀ hB_pos).mpr (by linarith [hstep.2])),
        (div_le_iff₀ hfx).mpr ((le_inv_mul_iff₀ hA).mpr (by linarith [hstep.1]))⟩
    exact ⟨pos_oRegularLowerIndex_iff.mpr ⟨B⁻¹, inv_pos.mpr hB_pos, hev.mono fun _ h ↦ h.1⟩,
      oRegularUpperIndex_lt_top_iff.mpr ⟨A⁻¹, inv_pos.mpr hA, hev.mono fun _ h ↦ h.2⟩⟩

/-- Every O-regularly varying function at $+\infty$ satisfies the Bingham--Goldie--Teugels
criterion. -/
theorem IsORegular.hasORegularBgtCriterion {f : ℝ → ℝ} (hf : IsORegular f) :
    HasORegularBgtCriterion f := by
  have hfin := hf.hasFiniteORegularIndices
  refine ⟨⟨hfin.1, Ioo (1 : ℝ) 2, Ioo_subset_Ioi_self, measurableSet_Ioo,
    by simp [Real.volume_Ioo], fun lam hlam ↦ (hfin.2 lam hlam.1.le).2⟩,
    1, le_rfl, fun lam hlam ↦ (hfin.2 lam hlam).2, 3, by norm_num, (hfin.2 3 (by norm_num)).1⟩

/-! ### 4. Uniform Boundedness Theorem and Equivalences -/

private lemma exists_unif_bound_sub_of_pointwise {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hpointwise : ∀ t ∈ Icc (0 : ℝ) 2, ∃ M : ℕ, ∃ U₀ : ℝ, ∀ u ≥ U₀, |g (u + t) - g u| ≤ M) :
    ∃ M : ℝ, ∃ U₁ : ℝ, ∀ u ≥ U₁, ∀ s ∈ Icc (0 : ℝ) 1, |g (u + s) - g u| ≤ M := by
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ p : ℝ × ℝ, (n : ℝ) ≤ p.1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧
      (n : ℝ) < |g (p.1 + p.2) - g p.1| := fun n ↦
    let ⟨u, hu, s, hs, hd⟩ := hnot (n : ℝ) (n : ℝ); ⟨(u, s), hu, hs, hd⟩
  choose p hp_ge hp_mem hp_dist using hseq
  let u : ℕ → ℝ := fun n ↦ (p n).1
  let s : ℕ → ℝ := fun n ↦ (p n).2
  let A : ℕ → Set ℝ := fun K ↦
    ⋂ n ∈ Ici K, { y ∈ Icc (0 : ℝ) 2 | |g (u n + y) - g (u n)| ≤ (K : ℝ) }
  let B : ℕ → Set ℝ := fun K ↦
    ⋂ n ∈ Ici K, { z ∈ Icc (0 : ℝ) 1 | |g (u n + s n + z) - g (u n + s n)| ≤ (K : ℝ) }
  have hB_meas : ∀ K : ℕ, MeasurableSet (B K) := fun K ↦
    MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ measurableSet_Icc.inter
      (measurableSet_le (continuous_abs.measurable.comp
        ((hg_meas.comp (measurable_const.add measurable_id)).sub measurable_const))
        measurable_const)
  have hA_mono : Monotone A := fun K₁ K₂ hK y hy ↦ by
    simp only [A, mem_iInter, mem_Ici, mem_sep_iff] at hy ⊢
    exact fun n hn ↦ ⟨(hy n (hK.trans hn)).1, (hy n (hK.trans hn)).2.trans (Nat.cast_le.mpr hK)⟩
  have hB_mono : Monotone B := fun K₁ K₂ hK z hz ↦ by
    simp only [B, mem_iInter, mem_Ici, mem_sep_iff] at hz ⊢
    exact fun n hn ↦ ⟨(hz n (hK.trans hn)).1, (hz n (hK.trans hn)).2.trans (Nat.cast_le.mpr hK)⟩
  have hA_union : (⋃ K : ℕ, A K) = Icc (0 : ℝ) 2 := by
    ext y; simp only [A, mem_iUnion, mem_iInter, mem_Ici, mem_sep_iff]
    refine ⟨fun ⟨K, hK⟩ ↦ (hK K le_rfl).1, fun hy ↦ ?_⟩
    obtain ⟨M, U₀, hU₀⟩ := hpointwise y hy; obtain ⟨N₀, hN₀⟩ := exists_nat_ge U₀
    refine ⟨max M N₀, fun n hn ↦ ⟨hy, ?_⟩⟩
    have hn_ge : U₀ ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.mpr ((le_max_right M N₀).trans hn))
    exact (hU₀ (u n) (hn_ge.trans (hp_ge n))).trans (Nat.cast_le.mpr (le_max_left M N₀))
  have hB_union : (⋃ K : ℕ, B K) = Icc (0 : ℝ) 1 := by
    ext z; simp only [B, mem_iUnion, mem_iInter, mem_Ici, mem_sep_iff]
    refine ⟨fun ⟨K, hK⟩ ↦ (hK K le_rfl).1, fun hz ↦ ?_⟩
    obtain ⟨M, U₀, hU₀⟩ := hpointwise z ⟨hz.1, hz.2.trans (by norm_num)⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge U₀
    refine ⟨max M N₀, fun n hn ↦ ⟨hz, ?_⟩⟩
    have hn_ge : U₀ ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.mpr ((le_max_right M N₀).trans hn))
    exact (hU₀ (u n + s n) (by linarith [(hp_mem n).1, hp_ge n])).trans
      (Nat.cast_le.mpr (le_max_left M N₀))
  have hA_sup : (⨆ K : ℕ, volume (A K)) = ENNReal.ofReal 2 := by
    rw [← hA_mono.measure_iUnion, hA_union, Real.volume_Icc]; norm_num
  have hB_sup : (⨆ K : ℕ, volume (B K)) = ENNReal.ofReal 1 := by
    rw [← hB_mono.measure_iUnion, hB_union, Real.volume_Icc]; norm_num
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, ENNReal.ofReal (3 / 2) < volume (A K₁) :=
    lt_iSup_iff.mp (hA_sup.symm ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, ENNReal.ofReal (2 / 3) < volume (B K₂) :=
    lt_iSup_iff.mp (hB_sup.symm ▸ (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  let K : ℕ := max K₁ K₂; let n : ℕ := 2 * K + 1
  have hAK : ENNReal.ofReal (3 / 2) < volume (A K) :=
    hK₁.trans_le (measure_mono (hA_mono (le_max_left _ _)))
  have hBK : ENNReal.ofReal (2 / 3) < volume (B K) :=
    hK₂.trans_le (measure_mono (hB_mono (le_max_right _ _)))
  let C : Set ℝ := (fun z ↦ s n + z) '' B K
  have hC_meas : MeasurableSet C := by
    simpa [C, Set.image_add_left] using (hB_meas K).preimage (measurable_const_add (-s n))
  have hC_vol : volume C = volume (B K) := by
    simp only [C, Set.image_add_left, measure_preimage_add]
  have hAK_sub : A K ⊆ Icc (0 : ℝ) 2 := fun y hy ↦ by
    simp only [A, mem_iInter, mem_Ici, mem_sep_iff] at hy; exact (hy K le_rfl).1
  have hC_sub : C ⊆ Icc (0 : ℝ) 2 := by
    rintro _ ⟨z, hz, rfl⟩; simp only [B, mem_iInter, mem_Ici, mem_sep_iff] at hz
    exact ⟨add_nonneg (hp_mem n).1 (hz K le_rfl).1.1,
      by linarith [(hp_mem n).2, (hz K le_rfl).1.2]⟩
  have h_inter : (A K ∩ C).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h_le2 : volume (A K) + volume (B K) ≤ ENNReal.ofReal 2 := by
      rw [← hC_vol, ← measure_union (Set.disjoint_iff_inter_eq_empty.mpr hempty) hC_meas]
      calc volume (A K ∪ C) ≤ volume (Icc (0 : ℝ) 2) := measure_mono (union_subset hAK_sub hC_sub)
        _ = ENNReal.ofReal 2 := by rw [Real.volume_Icc]; norm_num
    have hsum : ENNReal.ofReal 2 < ENNReal.ofReal (3 / 2) + ENNReal.ofReal (2 / 3) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact (lt_of_lt_of_le (hsum.trans_le (add_le_add hAK.le hBK.le)) h_le2).false
  obtain ⟨_, hyA, z, hzB, rfl⟩ := h_inter
  simp only [A, mem_iInter, mem_Ici, mem_sep_iff] at hyA
  simp only [B, mem_iInter, mem_Ici, mem_sep_iff] at hzB
  have heq : g (u n + s n) - g (u n) =
      (g (u n + (s n + z)) - g (u n)) - (g (u n + s n + z) - g (u n + s n)) := by
    rw [add_assoc]; ring
  have hbd_n : |g (u n + s n) - g (u n)| ≤ (2 * K : ℕ) := by
    rw [heq, Nat.cast_mul, Nat.cast_two]
    exact (abs_sub _ _).trans (by linarith [(hyA n (by omega)).2, (hzB n (by omega)).2])
  have hlt_nat : ((2 * K : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  dsimp only [u, s] at hbd_n; linarith [hp_dist n]

/-- Uniform Boundedness Theorem for Borel measurable O-regularly varying functions: if $f$ is
Borel measurable and satisfies `HasFiniteORegularIndices f`, then $f$ is O-regularly varying at
$+\infty$. -/
theorem HasFiniteORegularIndices.isORegular {f : ℝ → ℝ} (hf : HasFiniteORegularIndices f)
    (hmeas : Measurable f) : IsORegular f := by
  rcases hf with ⟨hf_pos, hidx⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hf_pos
  let g : ℝ → ℝ := fun u ↦ Real.log (f (Real.exp u))
  have hpointwise : ∀ t ∈ Icc (0 : ℝ) 2, ∃ M : ℕ, ∃ U₀ : ℝ,
      ∀ u ≥ U₀, |g (u + t) - g u| ≤ (M : ℝ) := by
    intro t ht
    have hlam_ge : 1 ≤ Real.exp t := Real.one_le_exp ht.1
    obtain ⟨c, hc_pos, hc_ev⟩ := pos_oRegularLowerIndex_iff.mp (hidx (Real.exp t) hlam_ge).1
    obtain ⟨C, _, hC_ev⟩ := oRegularUpperIndex_lt_top_iff.mp (hidx (Real.exp t) hlam_ge).2
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hc_ev
    obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp hC_ev
    let X : ℝ := max 1 (max X₀ (max X₁ X₂))
    obtain ⟨M, hM⟩ := exists_nat_ge (max (|Real.log c|) (|Real.log C|))
    refine ⟨M, Real.log X, fun u hu ↦ ?_⟩
    have hexp_ge_X : X ≤ Real.exp u :=
      (Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mp hu
    have hfx_pos : 0 < f (Real.exp u) := hX₀ _ (le_trans (by simp [X]) hexp_ge_X)
    have hflx_pos : 0 < f (Real.exp t * Real.exp u) :=
      hX₀ _ ((le_trans (by simp [X]) hexp_ge_X).trans
        (le_mul_of_one_le_left (Real.exp_pos u).le hlam_ge))
    have hdiff : g (u + t) - g u = Real.log (f (Real.exp t * Real.exp u) / f (Real.exp u)) := by
      dsimp only [g]; rw [add_comm u t, Real.exp_add, Real.log_div hflx_pos.ne' hfx_pos.ne']
    rw [hdiff, abs_le]
    have hlog_low := Real.log_le_log hc_pos (hX₁ _ (le_trans (by simp [X]) hexp_ge_X))
    have hlog_up := Real.log_le_log (div_pos hflx_pos hfx_pos)
      (hX₂ _ (le_trans (by simp [X]) hexp_ge_X))
    exact ⟨by linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|],
      by linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]⟩
  obtain ⟨M, U₁, hU₁⟩ := exists_unif_bound_sub_of_pointwise
    (Real.measurable_log.comp (hmeas.comp Real.measurable_exp)) hpointwise
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hU₁ U₁ le_rfl 0 ⟨le_rfl, zero_le_one⟩)
  let x₀ : ℝ := max 1 (max X₀ (Real.exp (U₁ + 1)))
  have hx₀_pos : 0 < x₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨hf_pos, x₀, hx₀_pos, hx₀_pos.le, fun x hx ↦
    (hX₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)).le,
    Real.exp (-M), Real.exp M, 2, Real.exp_pos (-M), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM_nn),
    Real.one_le_exp hM_nn, one_lt_two, fun x hx t ht hlow hup ↦ ?_⟩
  have ht_pos : 0 < t := hx₀_pos.trans_le ht
  have hx_pos : 0 < x := hx₀_pos.trans hx
  have hfx_pos : 0 < f x := hX₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx.le)
  have hft_pos : 0 < f t := hX₀ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)
  let u : ℝ := Real.log t; let s : ℝ := Real.log (x / t)
  have hu_ge : U₁ ≤ u := by
    linarith [(Real.log_exp (U₁ + 1)) ▸ Real.log_le_log (Real.exp_pos _)
      (((le_max_right _ _).trans (le_max_right _ _)).trans ht)]
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Real.log_nonneg ((one_le_div ht_pos).mpr hup), ?_⟩
    have hxt_le : x / t ≤ 2 :=
      (div_le_iff₀ ht_pos).mpr (by linarith [(div_le_iff₀ two_pos).mp hlow])
    have h2_exp : (2 : ℝ) ≤ Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
    exact (Real.log_exp (1 : ℝ)) ▸ Real.log_le_log (div_pos hx_pos ht_pos) (hxt_le.trans h2_exp)
  have hus_eq : Real.exp (u + s) = x := by
    rw [Real.exp_add, Real.exp_log ht_pos, Real.exp_log (div_pos hx_pos ht_pos)]
    field_simp [ht_pos.ne']
  have hdiff : g (u + s) - g u = Real.log (f x / f t) := by
    dsimp only [g]; rw [hus_eq, Real.exp_log ht_pos, Real.log_div hfx_pos.ne' hft_pos.ne']
  have hlog_bd := abs_le.mp (hdiff ▸ hU₁ u hu_ge s hs_mem)
  have h1 : f x / f t ≤ Real.exp M :=
    (Real.exp_log (div_pos hfx_pos hft_pos)) ▸ Real.exp_le_exp.mpr hlog_bd.2
  have h2 : (Real.exp M)⁻¹ ≤ f x / f t := by
    rw [← Real.exp_neg]
    exact (Real.exp_log (div_pos hfx_pos hft_pos)) ▸ Real.exp_le_exp.mpr hlog_bd.1
  exact ⟨Real.exp_neg M ▸ (inv_mul_le_iff₀ (Real.exp_pos M)).mpr ((div_le_iff₀ hft_pos).mp h1),
    (inv_mul_le_iff₀ (Real.exp_pos M)).mp ((le_div_iff₀ hft_pos).mp h2)⟩

/-- An O-regularly varying function at $+\infty$ satisfies polynomial two-sided growth bounds. -/
theorem IsORegular.hasORegularPolyBounds {f : ℝ → ℝ} (hf : IsORegular f) :
    HasORegularPolyBounds f := by
  rcases hf with ⟨hf_pos, x₀, hx₀, hf_on⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hf_pos
  let X : ℝ := max x₀ X₁
  have hX_pos : 0 < X := lt_of_lt_of_le hx₀ (le_max_left _ _)
  have hf_pos_X : ∀ x ≥ X, 0 < f x := fun x hx ↦ hX₁ x ((le_max_right _ _).trans hx)
  obtain ⟨A₀, B₀, hA₀, _, _, hbd₀⟩ :=
    (hf_on.mono_domain (le_max_left _ _)).exists_bounds_for_c one_lt_two
  let A₁ : ℝ := min A₀ (1 / 2); let B₁ : ℝ := max B₀ 2
  have hA₁_pos : 0 < A₁ := lt_min hA₀ (by norm_num)
  have hA₁_le : A₁ ≤ 1 / 2 := min_le_right _ _
  have hB₁_ge : 2 ≤ B₁ := le_max_right _ _
  have hB₁_pos : 0 < B₁ := by linarith
  have hstep_inv : ∀ x > X, ∀ t ≥ X, x / 2 ≤ t → t ≤ x →
      B₁⁻¹ * f t ≤ f x ∧ f x ≤ A₁⁻¹ * f t := fun x hx t ht hlow hup ↦ by
    have h := hbd₀ x hx t ht hlow hup; have hfx_nn := (hf_pos_X x hx.le).le
    have h1 : A₁ * f x ≤ f t := (mul_le_mul_of_nonneg_right (min_le_left _ _) hfx_nn).trans h.1
    have h2 : f t ≤ B₁ * f x := h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfx_nn)
    exact ⟨(inv_mul_le_iff₀ hB₁_pos).mpr (by linarith), (le_inv_mul_iff₀ hA₁_pos).mpr (by linarith)⟩
  have hiter : ∀ k : ℕ, ∀ x ≥ X, ∀ y : ℝ, x * 2 ^ k ≤ y →
      (B₁⁻¹) ^ k * f (y / 2 ^ k) ≤ f y ∧ f y ≤ (A₁⁻¹) ^ k * f (y / 2 ^ k) := by
    intro k; induction k with
    | zero => intro x _ y _; simp
    | succ k ih =>
      intro x hx y hy
      have hx2k : x * 2 ^ k ≤ y / 2 :=
        (le_div_iff₀ two_pos).mpr (by simpa [pow_succ, mul_assoc] using hy)
      have hrec := ih x hx (y / 2) hx2k
      have hy2_ge : X ≤ y / 2 := hx.trans
        ((le_mul_of_one_le_right (hX_pos.trans_le hx).le (one_le_pow₀ one_le_two)).trans hx2k)
      have hlast := hstep_inv y (by linarith [hX_pos.trans_le hy2_ge]) (y / 2) hy2_ge le_rfl
        (by linarith)
      rw [div_div, ← pow_succ'] at hrec
      exact ⟨by rw [pow_succ', mul_assoc]; exact
          (mul_le_mul_of_nonneg_left hrec.1 (inv_nonneg.mpr hB₁_pos.le)).trans hlast.1,
        by rw [pow_succ', mul_assoc]; exact
          hlast.2.trans (mul_le_mul_of_nonneg_left hrec.2 (inv_nonneg.mpr hA₁_pos.le))⟩
  let α : ℝ := -Real.log B₁ / Real.log 2; let β : ℝ := Real.log A₁⁻¹ / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA₁_inv_ge : 2 ≤ A₁⁻¹ := by rw [← inv_inv (2 : ℝ)]; exact inv_anti₀ hA₁_pos (by linarith)
  have hα_neg : α < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos (by linarith))) hlog2_pos
  have hβ_pos : 0 < β := div_pos (Real.log_pos (by linarith)) hlog2_pos
  refine ⟨α, β, A₁⁻¹, B₁⁻¹, X, hα_neg.trans hβ_pos, inv_pos.mpr hA₁_pos, inv_pos.mpr hB₁_pos,
    hX_pos, hf_pos_X, fun x hx y hxy ↦ ?_⟩
  have hx_pos : 0 < x := hX_pos.trans_le hx; have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hfx_pos : 0 < f x := hf_pos_X x hx
  let k : ℕ := ⌊Real.log (y / x) / Real.log 2⌋₊
  have h2k_le : (2 : ℝ) ^ k ≤ y / x := by
    have h1 : (k : ℝ) * Real.log 2 ≤ Real.log (y / x) := (le_div_iff₀ hlog2_pos).mp
      (Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hx_pos).mpr hxy)) hlog2_pos.le))
    rwa [← Real.log_pow, Real.log_le_log_iff (pow_pos two_pos k) (div_pos hy_pos hx_pos)] at h1
  have hlt_2k1 : y / x < (2 : ℝ) ^ (k + 1) := by
    have h1 : Real.log (y / x) < ((k : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one _)
    rwa [← Nat.cast_add_one, ← Real.log_pow,
      Real.log_lt_log_iff (div_pos hy_pos hx_pos) (pow_pos two_pos _)] at h1
  have hxk_le : x * 2 ^ k ≤ y := (le_div_iff₀' hx_pos).mp h2k_le
  have hstep_k := hiter k x hx y hxk_le
  have hyk_ge : x ≤ y / 2 ^ k := (le_div_iff₀ (pow_pos two_pos k)).mpr hxk_le
  have hyk_lt : y / 2 ^ k < 2 * x := by
    rw [div_lt_iff₀ (pow_pos two_pos k)]
    have h2k1 : y < x * 2 ^ (k + 1) := (div_lt_iff₀' hx_pos).mp hlt_2k1
    linarith [show x * 2 ^ (k + 1) = 2 * x * 2 ^ k by rw [pow_succ]; ring]
  have hrem : B₁⁻¹ * f x ≤ f (y / 2 ^ k) ∧ f (y / 2 ^ k) ≤ A₁⁻¹ * f x := by
    rcases eq_or_lt_of_le hyk_ge with heq | hgt
    · rw [← heq]; exact ⟨mul_le_of_le_one_left hfx_pos.le (inv_le_one_of_one_le₀ (by linarith)),
        le_mul_of_one_le_left hfx_pos.le (by linarith)⟩
    · exact hstep_inv (y / 2 ^ k) (hx.trans_lt hgt) x hx (by linarith) hgt.le
  have hfy_low : (B₁⁻¹) ^ (k + 1) * f x ≤ f y := by
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hrem.1
      (pow_nonneg (inv_nonneg.mpr hB₁_pos.le) k)).trans hstep_k.1
  have hfy_up : f y ≤ (A₁⁻¹) ^ (k + 1) * f x := by
    rw [pow_succ, mul_assoc]
    exact hstep_k.2.trans
      (mul_le_mul_of_nonneg_left hrem.2 (pow_nonneg (inv_nonneg.mpr hA₁_pos.le) k))
  have h2α : (2 : ℝ) ^ α = B₁⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm, div_mul_cancel₀ _ hlog2_pos.ne', Real.exp_neg,
      Real.exp_log hB₁_pos]
  have h2β : (2 : ℝ) ^ β = A₁⁻¹ := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm, div_mul_cancel₀ _ hlog2_pos.ne',
      Real.exp_log (inv_pos.mpr hA₁_pos)]
  have hpow_comm : ∀ γ : ℝ, ((2 : ℝ) ^ γ) ^ k = ((2 : ℝ) ^ k) ^ γ := fun γ ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm,
      Real.rpow_mul two_pos.le, Real.rpow_natCast]
  have h_pow_α : (y / x) ^ α ≤ (B₁⁻¹) ^ k :=
    (Real.rpow_le_rpow_of_nonpos (pow_pos two_pos k) h2k_le hα_neg.le).trans_eq
      ((hpow_comm α).symm.trans (by rw [h2α]))
  have h_pow_β : (A₁⁻¹) ^ k ≤ (y / x) ^ β :=
    ((by rw [h2β] : (A₁⁻¹) ^ k = ((2 : ℝ) ^ β) ^ k).trans (hpow_comm β)).trans_le
      (Real.rpow_le_rpow (pow_pos two_pos k).le h2k_le hβ_pos.le)
  exact ⟨(mul_le_mul_of_nonneg_left h_pow_α (inv_nonneg.mpr hB₁_pos.le)).trans
      ((pow_succ' B₁⁻¹ k).symm ▸ (le_div_iff₀ hfx_pos).mpr hfy_low),
    ((div_le_iff₀ hfx_pos).mpr hfy_up).trans
      ((pow_succ' A₁⁻¹ k) ▸ mul_le_mul_of_nonneg_left h_pow_β (inv_nonneg.mpr hA₁_pos.le))⟩

private lemma rpow_mem_Icc_min_max {t c γ : ℝ} (ht1 : 1 ≤ t) (htc : t ≤ c) :
    min 1 (c ^ γ) ≤ t ^ γ ∧ t ^ γ ≤ max 1 (c ^ γ) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  rcases le_or_gt 0 γ with hγ | hγ
  · exact ⟨(min_le_left _ _).trans (Real.one_le_rpow ht1 hγ),
      (Real.rpow_le_rpow ht_pos.le htc hγ).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos ht_pos htc hγ.le),
      (Real.rpow_le_one_of_one_le_of_nonpos ht1 hγ.le).trans (le_max_left _ _)⟩

/-- Polynomial two-sided growth bounds imply uniform boundedness of $f(y) / f(x)$ over all
compact ratio intervals $x / c_0 \le y \le c_1 x$. -/
theorem HasORegularPolyBounds.isORegularAllRatios {f : ℝ → ℝ} (hf : HasORegularPolyBounds f) :
    IsORegularAllRatios f := by
  rcases hf with ⟨α, β, A, B, X, _, hA, hB, hX, hf_pos, hbd⟩
  intro c₀ c₁ hc₀ hc₁ _
  have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁
  let C₀ : ℝ := min (B * min 1 (c₁ ^ α)) (A⁻¹ * min 1 (c₀ ^ (-β)))
  let C₁ : ℝ := max (A * max 1 (c₁ ^ β)) (B⁻¹ * max 1 (c₀ ^ (-α)))
  have hC₀_pos : 0 < C₀ :=
    lt_min (mul_pos hB (lt_min zero_lt_one (Real.rpow_pos_of_pos hc₁_pos α)))
      (mul_pos (inv_pos.mpr hA) (lt_min zero_lt_one (Real.rpow_pos_of_pos hc₀_pos (-β))))
  have h_one : B ≤ 1 ∧ 1 ≤ A := by
    have h := hbd X le_rfl X le_rfl
    rwa [div_self hX.ne', Real.one_rpow, Real.one_rpow, mul_one, mul_one,
      div_self (hf_pos X le_rfl).ne'] at h
  have hC₀_le_C₁ : C₀ ≤ C₁ :=
    ((min_le_left _ _).trans (mul_le_of_le_one_right hB.le (min_le_left _ _))).trans
      (h_one.1.trans (h_one.2.trans
        ((le_mul_of_one_le_right hA.le (le_max_left _ _)).trans (le_max_left _ _))))
  refine ⟨C₀, C₁, c₀ * X, hC₀_pos, hC₀_le_C₁, mul_pos hc₀_pos hX,
    fun x hx ↦ hf_pos x ((le_mul_of_one_le_left hX.le hc₀).trans hx.le),
    fun x hx y hlow hup ↦ ?_⟩
  have hx_ge : X ≤ x := (le_mul_of_one_le_left hX.le hc₀).trans hx.le
  have hy_ge : X ≤ y := ((lt_div_iff₀ hc₀_pos).mpr (by linarith)).le.trans hlow
  have hx_pos : 0 < x := hX.trans_le hx_ge
  have hy_pos : 0 < y := hX.trans_le hy_ge
  have hfx_pos : 0 < f x := hf_pos x hx_ge
  have hfy_pos : 0 < f y := hf_pos y hy_ge
  rcases le_total x y with hxy | hyx
  · have hstep := hbd x hx_ge y hxy
    have hα_bd := (rpow_mem_Icc_min_max ((one_le_div hx_pos).mpr hxy) ((div_le_iff₀ hx_pos).mpr hup)
      (γ := α)).1
    have hβ_bd := (rpow_mem_Icc_min_max ((one_le_div hx_pos).mpr hxy) ((div_le_iff₀ hx_pos).mpr hup)
      (γ := β)).2
    exact ⟨(min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hα_bd hB.le).trans hstep.1),
      hstep.2.trans ((mul_le_mul_of_nonneg_left hβ_bd hA.le).trans (le_max_left _ _))⟩
  · have hstep := hbd y hy_ge x hyx
    have hr_ge : 1 ≤ x / y := (one_le_div hy_pos).mpr hyx
    have hr_le : x / y ≤ c₀ := (div_le_iff₀ hy_pos).mpr ((div_le_iff₀' hc₀_pos).mp hlow)
    have hr_pow_β : 0 < (x / y) ^ β := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr_ge) β
    have hr_pow_α : 0 < (x / y) ^ α := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr_ge) α
    have h_low_inv : A⁻¹ * (x / y) ^ (-β) ≤ f y / f x := by
      have hmul : f x ≤ A * ((x / y) ^ β * f y) := by
        simpa [mul_assoc] using (div_le_iff₀ hfy_pos).mp hstep.2
      rw [Real.rpow_neg (zero_lt_one.trans_le hr_ge).le, le_div_iff₀ hfx_pos]
      have h1 : A⁻¹ * f x ≤ (x / y) ^ β * f y := (inv_mul_le_iff₀ hA).mpr hmul
      rw [mul_assoc, mul_comm ((x / y) ^ β)⁻¹ (f x), ← mul_assoc, mul_comm (A⁻¹ * f x)]
      exact (inv_mul_le_iff₀ hr_pow_β).mpr h1
    have h_up_inv : f y / f x ≤ B⁻¹ * (x / y) ^ (-α) := by
      have hmul : B * ((x / y) ^ α * f y) ≤ f x := by
        simpa [mul_assoc] using (le_div_iff₀ hfy_pos).mp hstep.1
      rw [Real.rpow_neg (zero_lt_one.trans_le hr_ge).le, div_le_iff₀ hfx_pos]
      have h1 : (x / y) ^ α * f y ≤ B⁻¹ * f x := (le_inv_mul_iff₀ hB).mpr hmul
      rw [mul_assoc, mul_comm ((x / y) ^ α)⁻¹ (f x), ← mul_assoc, mul_comm (B⁻¹ * f x)]
      exact (le_inv_mul_iff₀ hr_pow_α).mpr h1
    exact ⟨(min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
        (rpow_mem_Icc_min_max hr_ge hr_le (γ := -β)).1 (inv_nonneg.mpr hA.le)).trans h_low_inv),
      h_up_inv.trans ((mul_le_mul_of_nonneg_left
        (rpow_mem_Icc_min_max hr_ge hr_le (γ := -α)).2 (inv_nonneg.mpr hB.le)).trans
        (le_max_right _ _))⟩

/-- `IsORegularAllRatios` implies `IsORegularSomeRatios`. -/
theorem IsORegularAllRatios.isORegularSomeRatios {f : ℝ → ℝ} (hf : IsORegularAllRatios f) :
    IsORegularSomeRatios f :=
  ⟨2, 1, one_le_two, le_rfl, Or.inl one_lt_two, hf 2 1 one_le_two le_rfl (Or.inl one_lt_two)⟩

/-- `IsORegularSomeRatios` implies O-regular variation at $+\infty$. -/
theorem IsORegularSomeRatios.isORegular {f : ℝ → ℝ} (hf : IsORegularSomeRatios f) :
    IsORegular f := by
  rcases hf with ⟨c₀, c₁, hc₀, hc₁, hc_lt, C₀, C₁, X, hC₀, hC₀₁, hX, hf_pos, hbd⟩
  refine ⟨eventually_atTop.mpr ⟨2 * X, fun x hx ↦ hf_pos x (by linarith)⟩, 2 * X, by linarith, ?_⟩
  rcases hc_lt with hc₀_gt | hc₁_gt
  · refine ⟨by linarith, fun x hx ↦ (hf_pos x (by linarith)).le,
      min C₀ 1, max C₁ 1, c₀, lt_min hC₀ zero_lt_one, min_le_right _ _, le_max_right _ _,
      hc₀_gt, fun x hx t _ hlow hup ↦ ?_⟩
    have hx_gt : X < x := by linarith
    have hstep := hbd x hx_gt t hlow (hup.trans (le_mul_of_one_le_left (hX.trans hx_gt).le hc₁))
    have hfx_pos := hf_pos x hx_gt
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hfx_pos.le).trans
      ((le_div_iff₀ hfx_pos).mp hstep.1),
      ((div_le_iff₀ hfx_pos).mp hstep.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hfx_pos.le)⟩
  · refine ⟨by linarith, fun x hx ↦ (hf_pos x (by linarith)).le,
      min C₁⁻¹ 1, max C₀⁻¹ 1, c₁, lt_min (inv_pos.mpr (hC₀.trans_le hC₀₁)) zero_lt_one,
      min_le_right _ _, le_max_right _ _, hc₁_gt, fun x hx t ht hlow hup ↦ ?_⟩
    have ht_gt : X < t := by linarith
    have hfx_pos := hf_pos x (by linarith)
    have hft_pos := hf_pos t ht_gt
    have h_up_t : x ≤ c₁ * t := by
      have : x / c₁ * c₁ ≤ t * c₁ := mul_le_mul_of_nonneg_right hlow (zero_lt_one.trans hc₁_gt).le
      rwa [div_mul_cancel₀ _ (zero_lt_one.trans hc₁_gt).ne', mul_comm t c₁] at this
    have hstep := hbd t ht_gt x ((div_le_self (hX.trans ht_gt).le hc₀).trans hup) h_up_t
    have hlow' : C₁⁻¹ * f x ≤ f t :=
      (inv_mul_le_iff₀ (hC₀.trans_le hC₀₁)).mpr (by linarith [(div_le_iff₀ hft_pos).mp hstep.2])
    have hup' : f t ≤ C₀⁻¹ * f x :=
      (le_inv_mul_iff₀ hC₀).mpr (by linarith [(le_div_iff₀ hft_pos).mp hstep.1])
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hfx_pos.le).trans hlow',
      hup'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hfx_pos.le)⟩

/-- Measurable-free four-way equivalence of `IsORegular`, `HasORegularPolyBounds`,
`IsORegularAllRatios`, and `IsORegularSomeRatios`. -/
theorem isORegular_tfae (f : ℝ → ℝ) :
    [IsORegular f, HasORegularPolyBounds f, IsORegularAllRatios f,
      IsORegularSomeRatios f].TFAE := by
  tfae_have 1 → 2 := IsORegular.hasORegularPolyBounds
  tfae_have 2 → 3 := HasORegularPolyBounds.isORegularAllRatios
  tfae_have 3 → 4 := IsORegularAllRatios.isORegularSomeRatios
  tfae_have 4 → 1 := IsORegularSomeRatios.isORegular
  tfae_finish

/-- Equivalence between `IsORegular f` and `HasORegularPolyBounds f`. -/
theorem isORegular_iff_hasORegularPolyBounds {f : ℝ → ℝ} :
    IsORegular f ↔ HasORegularPolyBounds f :=
  (isORegular_tfae f).out 1 2

/-- Equivalence between `IsORegular f` and `IsORegularAllRatios f`. -/
theorem isORegular_iff_isORegularAllRatios {f : ℝ → ℝ} :
    IsORegular f ↔ IsORegularAllRatios f :=
  (isORegular_tfae f).out 1 3

/-- Equivalence between `IsORegular f` and `IsORegularSomeRatios f`. -/
theorem isORegular_iff_isORegularSomeRatios {f : ℝ → ℝ} :
    IsORegular f ↔ IsORegularSomeRatios f :=
  (isORegular_tfae f).out 1 4

/-- Six-way equivalence of all O-regularity characterizations for Borel measurable functions. -/
theorem isORegular_measurable_tfae {f : ℝ → ℝ} (hf : Measurable f) :
    [IsORegular f, HasORegularBgtCriterion f, HasFiniteORegularIndices f,
      HasORegularPolyBounds f, IsORegularAllRatios f, IsORegularSomeRatios f].TFAE := by
  tfae_have 1 → 2 := IsORegular.hasORegularBgtCriterion
  tfae_have 2 → 3 := HasORegularBgtCriterion.hasFiniteORegularIndices
  tfae_have 3 → 1 := fun h ↦ h.isORegular hf
  tfae_have 1 ↔ 4 := isORegular_iff_hasORegularPolyBounds
  tfae_have 1 ↔ 5 := isORegular_iff_isORegularAllRatios
  tfae_have 1 ↔ 6 := isORegular_iff_isORegularSomeRatios
  tfae_finish

/-- Equivalence between `IsORegular f` and `HasORegularBgtCriterion f` for Borel measurable $f$. -/
theorem isORegular_iff_hasORegularBgtCriterion {f : ℝ → ℝ} (hf : Measurable f) :
    IsORegular f ↔ HasORegularBgtCriterion f :=
  (isORegular_measurable_tfae hf).out 1 2

/-- Equivalence between `IsORegular f` and `HasFiniteORegularIndices f` for Borel measurable $f$. -/
theorem isORegular_iff_hasFiniteORegularIndices {f : ℝ → ℝ} (hf : Measurable f) :
    IsORegular f ↔ HasFiniteORegularIndices f :=
  (isORegular_measurable_tfae hf).out 1 3

/-! ### 5. Benchmarks and Sharpness Witnesses -/

/-- Every real power function $x \mapsto x^\rho$ satisfies `HasORegularPolyBounds`. -/
theorem hasORegularPolyBounds_rpow (ρ : ℝ) :
    HasORegularPolyBounds (fun x : ℝ ↦ x ^ ρ) :=
  (isORegular_rpow ρ).hasORegularPolyBounds

/-- Every real power function $x \mapsto x^\rho$ satisfies `HasFiniteORegularIndices`. -/
theorem hasFiniteORegularIndices_rpow (ρ : ℝ) :
    HasFiniteORegularIndices (fun x : ℝ ↦ x ^ ρ) :=
  (isORegular_rpow ρ).hasFiniteORegularIndices

/-- The exponential function fails `HasFiniteORegularIndices`. -/
theorem not_hasFiniteORegularIndices_exp : ¬ HasFiniteORegularIndices Real.exp :=
  fun h ↦ not_isORegular_exp (h.isORegular Real.measurable_exp)

/-- The exponential function fails `HasORegularPolyBounds`. -/
theorem not_hasORegularPolyBounds_exp : ¬ HasORegularPolyBounds Real.exp :=
  fun h ↦ not_isORegular_exp (isORegular_iff_hasORegularPolyBounds.mpr h)

/-- Sharpness witness for the non-degeneracy condition $c_0 > 1 \vee c_1 > 1$ in
`IsORegularSomeRatios`: `Real.exp` satisfies the ratio inequality for $c_0 = c_1 = 1$ yet is not
O-regularly varying. -/
theorem exists_not_isORegular_ratio_one_one :
    ∃ f : ℝ → ℝ, ¬ IsORegular f ∧
      ∃ C₀ C₁ X : ℝ, 0 < C₀ ∧ C₀ ≤ C₁ ∧ 0 < X ∧ (∀ x > X, 0 < f x) ∧
        ∀ x > X, ∀ y, x / 1 ≤ y → y ≤ 1 * x → C₀ ≤ f y / f x ∧ f y / f x ≤ C₁ := by
  refine ⟨Real.exp, not_isORegular_exp, 1, 1, 1, zero_lt_one, le_rfl, zero_lt_one,
    fun x _ ↦ Real.exp_pos x, fun x _ y hlow hup ↦ ?_⟩
  have hyx : y = x := le_antisymm (by linarith) (by linarith)
  simp [hyx]

/-- Sharpness witness showing that `HasORegularPositiveMeasureUpperBound` alone does not imply
`IsORegular`: $x \mapsto \mathrm{e}^{-x}$ has $f^*(\lambda) = 0 < \infty$ for all $\lambda > 1$,
yet fails `HasFiniteORegularIndices` and `IsORegular`. -/
theorem exists_positiveMeasureUpperBound_not_isORegular :
    ∃ f : ℝ → ℝ, HasORegularPositiveMeasureUpperBound f ∧ ¬ IsORegular f := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
  have hf_pos : ∀ᶠ x in atTop, 0 < f x := Eventually.of_forall fun x ↦ Real.exp_pos (-x)
  have hratio : ∀ r x : ℝ, f (r * x) / f x = Real.exp (-(r - 1) * x) := fun r x ↦ by
    dsimp only [f]; rw [← Real.exp_sub]; congr 1; ring
  have hupper : ∀ lam ∈ Ioo (1 : ℝ) 2, oRegularUpperIndex f lam < ⊤ := fun lam hlam ↦
    oRegularUpperIndex_lt_top_iff.mpr ⟨1, zero_lt_one, eventually_atTop.mpr ⟨0, fun x hx ↦
      (hratio lam x).symm ▸ Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [hlam.1]) hx)⟩⟩
  have hnot_fin : ¬ HasFiniteORegularIndices f := fun hfin ↦ by
    obtain ⟨c, hc_pos, hc_ev⟩ := pos_oRegularLowerIndex_iff.mp (hfin.2 2 one_le_two).1
    obtain ⟨X, hX⟩ := eventually_atTop.mp hc_ev
    let x : ℝ := max X (|Real.log c| + 1)
    have hstep := (hratio 2 x).symm ▸ hX x (le_max_left _ _)
    have hlt : Real.exp (-(2 - 1) * x) < c := Real.exp_log hc_pos ▸ Real.exp_lt_exp.mpr
      (by linarith [neg_le_abs (Real.log c), le_max_right X (|Real.log c| + 1)])
    linarith
  exact ⟨f, ⟨hf_pos, Ioo (1 : ℝ) 2, Ioo_subset_Ioi_self, measurableSet_Ioo,
    by simp [Real.volume_Ioo], hupper⟩, fun h ↦ hnot_fin h.hasFiniteORegularIndices⟩

end Asymptotics
