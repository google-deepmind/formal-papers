module

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Symmetric Collision Divergence

This module develops the symmetric collision divergence $D_{\mathrm{coll}}(\mu, \nu)$ on
arbitrary measurable spaces, its convex Csiszár generator, its dominating-measure and `withDensity`
representations, its exact midpoint Pearson $\chi^2$ and direct $f$-divergence bridges, endpoint
characterizations, unconditional data-processing inequalities, and explicit discrete and
continuous examples.

## Main declarations

* `InformationTheory.collisionDivGen`, `InformationTheory.collisionDivGen_def`,
  `InformationTheory.collisionDivGen_zero`, `InformationTheory.collisionDivGen_one`,
  `InformationTheory.collisionDivGen_nonneg`, `InformationTheory.collisionDivGen_eq_sub_add_inv`,
  `InformationTheory.convexOn_collisionDivGen`,
  `InformationTheory.continuousOn_collisionDivGen_Ici`,
  `InformationTheory.measurable_collisionDivGen`:
  the convex collision divergence generator $f_{\mathrm{coll}}(t) = (t - 1)^2 / (2(t + 1))$ on
  $[0, \infty)$.
* `InformationTheory.collisionDiv`, `InformationTheory.collisionDiv_def`,
  `InformationTheory.collisionDiv_symm`, `InformationTheory.collisionDiv_self`,
  `InformationTheory.collisionDiv_nonneg`, `InformationTheory.collisionDiv_le_one`,
  `InformationTheory.collisionDiv_mem_Icc`: unconditional symmetric collision divergence taking
  values in $[0, 1]$ on probability measures.
* `InformationTheory.collisionDiv_eq_integral_of_ac`,
  `InformationTheory.collisionDiv_eq_one_sub_integral`,
  `InformationTheory.collisionDiv_eq_integral_of_withDensity`,
  `InformationTheory.collisionDiv_eq_one_sub_integral_of_withDensity`,
  `InformationTheory.collisionDiv_eq_integral_sub_of_withDensity`: dominating-measure invariance and
  explicit `withDensity` integral identities.
* `InformationTheory.ennreal_ofReal_collisionDiv_eq_chiSqDiv`,
  `InformationTheory.ennreal_ofReal_collisionDiv_eq_fDiv_midpoint`,
  `InformationTheory.ennreal_ofReal_collisionDiv_eq_fDiv_of_ac`: exact midpoint Pearson $\chi^2$
  keystone bridge and direct $f$-divergence representation under absolute continuity.
* `InformationTheory.collisionDiv_eq_zero_iff`, `InformationTheory.collisionDiv_eq_one_iff`:
  characterizations of equality and mutual singularity for probability measures.
* `InformationTheory.collisionDiv_trim_le`, `InformationTheory.collisionDiv_map_le`,
  `InformationTheory.collisionDiv_comp_le`, `InformationTheory.collisionDiv_eq_of_mutual_kernel`:
  unconditional data-processing inequalities and Blackwell mutual-kernel invariance.
* `InformationTheory.collisionDiv_bernoulli_quarter_half`,
  `InformationTheory.collisionDiv_uniform_Icc_zero_two_one_three`: discrete Bernoulli and
  continuous Lebesgue-density examples in $(0, 1)$, plus orthogonal Dirac separation.

## References

* Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon, *Fine-Grained Uncertainty Quantification via
  Collisions*, arXiv:2411.12127 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Convex collision generator -/

section Generator

/-- Convex generator `t ↦ (t - 1) ^ 2 / (2 * (t + 1))` of symmetric collision divergence. -/
noncomputable def collisionDivGen (t : ℝ) : ℝ :=
  (t - 1) ^ 2 / (2 * (t + 1))

/-- Definitional unfolding of `collisionDivGen`. -/
theorem collisionDivGen_def (t : ℝ) :
    collisionDivGen t = (t - 1) ^ 2 / (2 * (t + 1)) := by rfl

/-- Evaluation of `collisionDivGen` at `0`. -/
@[simp, grind =]
theorem collisionDivGen_zero : collisionDivGen 0 = 1 / 2 := by
  rw [collisionDivGen_def]; norm_num

/-- Normalization of `collisionDivGen` at `1`. -/
@[simp, grind =]
theorem collisionDivGen_one : collisionDivGen 1 = 0 := by
  rw [collisionDivGen_def]; norm_num

/-- Nonnegativity of `collisionDivGen` on `[0, ∞)`. -/
theorem collisionDivGen_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ collisionDivGen t := by
  rw [collisionDivGen_def]; positivity

/-- Partial-fraction decomposition `collisionDivGen t = (t - 3) / 2 + 2 / (t + 1)` away from
`t = -1`. -/
theorem collisionDivGen_eq_sub_add_inv {t : ℝ} (ht : t ≠ -1) :
    collisionDivGen t = (t - 3) / 2 + 2 / (t + 1) := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply ht; linarith
  rw [collisionDivGen_def]; field_simp [ht1]; ring

/-- Convexity of `collisionDivGen` on `(0, ∞)`. -/
theorem convexOn_collisionDivGen : ConvexOn ℝ (Set.Ioi (0 : ℝ)) collisionDivGen := by
  have hlin : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 3) / 2) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by linear_combination (3 / 2 : ℝ) * hab)
  have hinv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ 2 / (t + 1)) := by
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx1 : (0 : ℝ) < x + 1 := by linarith [mem_Ioi.mp hx]
    have hy1 : (0 : ℝ) < y + 1 := by linarith [mem_Ioi.mp hy]
    have hc := (convexOn_zpow (-1 : ℤ)).2 hx1 hy1 ha hb hab
    simp only [zpow_neg_one, smul_eq_mul] at hc ⊢
    have hsum : a * x + b * y + 1 = a * (x + 1) + b * (y + 1) := by linear_combination -hab
    rw [hsum, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    linarith
  exact (hlin.add hinv).congr fun t ht ↦
    (collisionDivGen_eq_sub_add_inv (ne_of_gt (lt_trans (by norm_num : (-1 : ℝ) < 0) ht))).symm

/-- Continuity of `collisionDivGen` on `[0, ∞)`. -/
theorem continuousOn_collisionDivGen_Ici : ContinuousOn collisionDivGen (Set.Ici (0 : ℝ)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t - 1) ^ 2 / (2 * (t + 1))) (Set.Ici (0 : ℝ)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by linarith [mem_Ici.mp ht]
  exact hcont.congr fun t _ ↦ collisionDivGen_def t

/-- Measurability of `collisionDivGen`. -/
@[fun_prop]
theorem measurable_collisionDivGen : Measurable collisionDivGen := by
  have h : collisionDivGen = fun t : ℝ ↦ (t - 1) ^ 2 / (2 * (t + 1)) :=
    funext collisionDivGen_def
  rw [h]; fun_prop

end Generator

/-! ### Symmetric collision divergence and dominating-density representations -/

section Definition

variable {α : Type*} [MeasurableSpace α]

/-- Symmetric collision divergence between measures `μ` and `ν`, defined unconditionally with
respect to `μ + ν` as
`∫ x, ((p x - q x) ^ 2) / (2 * (p x + q x)) ∂(μ + ν)`, where `p x = (μ.rnDeriv (μ + ν) x).toReal`
and `q x = (ν.rnDeriv (μ + ν) x).toReal`. -/
noncomputable def collisionDiv (μ ν : Measure α) : ℝ :=
  ∫ x, (((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) ^ 2) /
    (2 * ((μ.rnDeriv (μ + ν) x).toReal + (ν.rnDeriv (μ + ν) x).toReal)) ∂(μ + ν)

/-- Definitional integral formula for `collisionDiv`. -/
theorem collisionDiv_def (μ ν : Measure α) :
    collisionDiv μ ν =
      ∫ x, (((μ.rnDeriv (μ + ν) x).toReal - (ν.rnDeriv (μ + ν) x).toReal) ^ 2) /
        (2 * ((μ.rnDeriv (μ + ν) x).toReal + (ν.rnDeriv (μ + ν) x).toReal)) ∂(μ + ν) := by
  rfl

private lemma collision_integrand_scale (p q r : ℝ) :
    (p * r - q * r) ^ 2 / (2 * (p * r + q * r)) =
      r * ((p - q) ^ 2 / (2 * (p + q))) := by
  by_cases hr : r = 0
  · subst hr; simp
  by_cases hpq : p + q = 0
  · have hsum : p * r + q * r = 0 := by linear_combination r * hpq
    simp [hpq, hsum]
  have hsum : p * r + q * r ≠ 0 := by
    intro h; apply hpq
    have hmul : (p + q) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_right hr
  field_simp [hr, hpq, hsum]

private lemma collision_integrand_add_two_mul {a b : ℝ} :
    (a - b) ^ 2 / (2 * (a + b)) + 2 * a * b / (a + b) = (a + b) / 2 := by
  by_cases hab : a + b = 0
  · simp [hab]
  field_simp [hab]; ring

private lemma collision_integrand_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 / (2 * (a + b)) ≤ (a + b) / 2 := by
  have h2 : 0 ≤ 2 * a * b / (a + b) := by positivity
  linarith [collision_integrand_add_two_mul (a := a) (b := b)]

private lemma two_mul_div_add_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * a * b / (a + b) ≤ (a + b) / 2 := by
  have hsq : 0 ≤ (a - b) ^ 2 / (2 * (a + b)) := by positivity
  linarith [collision_integrand_add_two_mul (a := a) (b := b)]

private lemma mul_div_add_self_add_other {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (a / (a + b)) + a * (b / (a + b)) = a := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · have ha0 : a = 0 := by linarith
    simp [ha0]
  rw [← mul_add, ← add_div, div_self hab.ne', mul_one]

private lemma mul_div_add_le_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (a / (a + b)) ≤ a := by
  have hle : a / (a + b) ≤ 1 := by
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
    · simp [← hab]
    · rw [div_le_one hab]; linarith
  calc a * (a / (a + b)) ≤ a * 1 := mul_le_mul_of_nonneg_left hle ha
    _ = a := mul_one a

private lemma mul_div_add_other_le_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (b / (a + b)) ≤ a := by
  have hle : b / (a + b) ≤ 1 := by
    rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
    · simp [← hab]
    · rw [div_le_one hab]; linarith
  calc a * (b / (a + b)) ≤ a * 1 := mul_le_mul_of_nonneg_left hle ha
    _ = a := mul_one a

private lemma integrable_collision_integrands {ξ : Measure α}
    {f g : α → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_int : Integrable f ξ) (hg_int : Integrable g ξ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    Integrable (fun x ↦ (f x - g x) ^ 2 / (2 * (f x + g x))) ξ ∧
      Integrable (fun x ↦ 2 * f x * g x / (f x + g x)) ξ ∧
      Integrable (fun x ↦ f x * (f x / (f x + g x))) ξ ∧
      Integrable (fun x ↦ f x * (g x / (f x + g x))) ξ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((hf_int.add hg_int).div_const 2).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    have hfx : 0 ≤ f x := hf_nn x
    have hgx : 0 ≤ g x := hg_nn x
    rw [Real.norm_of_nonneg (by positivity)]
    exact collision_integrand_le_half_add hfx hgx
  · refine ((hf_int.add hg_int).div_const 2).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    have hfx : 0 ≤ f x := hf_nn x
    have hgx : 0 ≤ g x := hg_nn x
    rw [Real.norm_of_nonneg (by positivity)]
    exact two_mul_div_add_le_half_add hfx hgx
  · refine hf_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) (div_nonneg (hf_nn x)
      (add_nonneg (hf_nn x) (hg_nn x))))]
    exact mul_div_add_le_left (hf_nn x) (hg_nn x)
  · refine hf_int.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x) (div_nonneg (hg_nn x)
      (add_nonneg (hf_nn x) (hg_nn x))))]
    exact mul_div_add_other_le_left (hf_nn x) (hg_nn x)

/-- Symmetry of `collisionDiv`. -/
theorem collisionDiv_symm (μ ν : Measure α) : collisionDiv μ ν = collisionDiv ν μ := by
  rw [collisionDiv_def, collisionDiv_def, add_comm μ ν]
  congr with x; ring

/-- Self-collision divergence vanishes unconditionally. -/
@[simp, grind =]
theorem collisionDiv_self (μ : Measure α) : collisionDiv μ μ = 0 := by
  simp [collisionDiv_def]

/-- Collision divergence is always nonnegative. -/
theorem collisionDiv_nonneg (μ ν : Measure α) : 0 ≤ collisionDiv μ ν :=
  integral_nonneg fun _ ↦ by positivity

/-- **Dominating-measure invariance of collision divergence**: for finite measures `μ, ν` both
absolutely continuous with respect to a `σ`-finite measure `ξ`, `collisionDiv μ ν` equals the
`ξ`-integral of the squared difference divided by twice the sum of the Radon–Nikodym densities. -/
theorem collisionDiv_eq_integral_of_ac {μ ν ξ : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    collisionDiv μ ν =
      ∫ x, ((μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal) ^ 2 /
        (2 * ((μ.rnDeriv ξ x).toReal + (ν.rnDeriv ξ x).toReal)) ∂ξ := by
  set ρ := μ + ν
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hchain : ∀ᵐ x ∂ξ,
      ((μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal) ^ 2 /
          (2 * ((μ.rnDeriv ξ x).toReal + (ν.rnDeriv ξ x).toReal)) =
        (ρ.rnDeriv ξ x).toReal *
          (((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) ^ 2 /
            (2 * ((μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal))) := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := ξ) hμρ,
      Measure.rnDeriv_mul_rnDeriv (κ := ξ) hνρ] with x hxμ hxν
    rw [show (μ.rnDeriv ξ x).toReal = (μ.rnDeriv ρ x).toReal * (ρ.rnDeriv ξ x).toReal by
        rw [← hxμ, Pi.mul_apply, ENNReal.toReal_mul],
      show (ν.rnDeriv ξ x).toReal = (ν.rnDeriv ρ x).toReal * (ρ.rnDeriv ξ x).toReal by
        rw [← hxν, Pi.mul_apply, ENNReal.toReal_mul]]
    exact collision_integrand_scale _ _ _
  rw [integral_congr_ae hchain, integral_toReal_rnDeriv_mul (hμ.add_left hν), ← collisionDiv_def]

/-- For probability measures `μ` and `ν`, `collisionDiv μ ν ≤ 1`. -/
theorem collisionDiv_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    collisionDiv μ ν ≤ 1 := by
  set ρ := μ + ν
  have hμ_int : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hν_int : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hcoll_int := (integrable_collision_integrands
    (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
    (Measure.measurable_rnDeriv ν ρ).ennreal_toReal
    hμ_int hν_int
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)).1
  rw [collisionDiv_def]
  calc ∫ x, ((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) ^ 2 /
        (2 * ((μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal)) ∂ρ
      ≤ ∫ x, ((μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal) / 2 ∂ρ :=
        integral_mono hcoll_int ((hμ_int.add hν_int).div_const 2)
          fun x ↦ collision_integrand_le_half_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = (μ.real Set.univ + ν.real Set.univ) / 2 := by
        rw [integral_div, integral_add hμ_int hν_int,
          Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right ν),
          Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' μ)]
    _ = 1 := by simp

/-- For probability measures `μ` and `ν`, `collisionDiv μ ν ∈ Set.Icc 0 1`. -/
theorem collisionDiv_mem_Icc (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    collisionDiv μ ν ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨collisionDiv_nonneg μ ν, collisionDiv_le_one μ ν⟩

private lemma collisionDiv_eq_one_sub_integral_aux {ξ : Measure α}
    {f g : α → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_int : Integrable f ξ) (hg_int : Integrable g ξ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_one : ∫ x, f x ∂ξ = 1) (hg_one : ∫ x, g x ∂ξ = 1) :
    ∫ x, (f x - g x) ^ 2 / (2 * (f x + g x)) ∂ξ =
      1 - ∫ x, 2 * f x * g x / (f x + g x) ∂ξ := by
  have hint := integrable_collision_integrands hf_m hg_m hf_int hg_int hf_nn hg_nn
  have hsum_eq :
      (fun x ↦ (f x - g x) ^ 2 / (2 * (f x + g x)) + 2 * f x * g x / (f x + g x)) =
        fun x ↦ (f x + g x) / 2 :=
    funext fun _ ↦ collision_integrand_add_two_mul
  have hint_add :
      ∫ x, ((f x - g x) ^ 2 / (2 * (f x + g x)) + 2 * f x * g x / (f x + g x)) ∂ξ =
        ∫ x, (f x - g x) ^ 2 / (2 * (f x + g x)) ∂ξ +
          ∫ x, 2 * f x * g x / (f x + g x) ∂ξ :=
    integral_add hint.1 hint.2.1
  rw [hsum_eq, integral_div, integral_add hf_int hg_int, hf_one, hg_one] at hint_add
  linarith

private lemma collisionDiv_eq_integral_sub_aux {ξ : Measure α}
    {f g : α → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_int : Integrable f ξ) (hg_int : Integrable g ξ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (hf_one : ∫ x, f x ∂ξ = 1) :
    1 - ∫ x, 2 * f x * g x / (f x + g x) ∂ξ =
      ∫ x, f x * (f x / (f x + g x)) ∂ξ - ∫ x, f x * (g x / (f x + g x)) ∂ξ := by
  have hint := integrable_collision_integrands hf_m hg_m hf_int hg_int hf_nn hg_nn
  have hsplit : (fun x ↦ f x * (f x / (f x + g x)) + f x * (g x / (f x + g x))) = f :=
    funext fun x ↦ mul_div_add_self_add_other (hf_nn x) (hg_nn x)
  have hf_split : ∫ x, f x * (f x / (f x + g x)) ∂ξ + ∫ x, f x * (g x / (f x + g x)) ∂ξ = 1 := by
    rw [← integral_add hint.2.2.1 hint.2.2.2, hsplit, hf_one]
  have h2fg : (fun x ↦ 2 * f x * g x / (f x + g x)) = fun x ↦ 2 * (f x * (g x / (f x + g x))) := by
    ext x; ring
  rw [h2fg, integral_const_mul]
  linarith

/-- One-minus-harmonic-affinity identity for `collisionDiv` with respect to `μ + ν`. -/
theorem collisionDiv_eq_one_sub_integral (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    collisionDiv μ ν =
      1 - ∫ x, 2 * (μ.rnDeriv (μ + ν) x).toReal * (ν.rnDeriv (μ + ν) x).toReal /
        ((μ.rnDeriv (μ + ν) x).toReal + (ν.rnDeriv (μ + ν) x).toReal) ∂(μ + ν) := by
  rw [collisionDiv_def]
  exact collisionDiv_eq_one_sub_integral_aux
    (Measure.measurable_rnDeriv μ (μ + ν)).ennreal_toReal
    (Measure.measurable_rnDeriv ν (μ + ν)).ennreal_toReal
    Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (by rw [Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right ν),
      probReal_univ])
    (by rw [Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' μ),
      probReal_univ])

private lemma toReal_rnDeriv_withDensity_ae_eq {η : Measure α} [SigmaFinite η]
    {μ : Measure α} {f : α → ℝ} (hf : Measurable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hμ : μ = η.withDensity (ENNReal.ofReal ∘ f)) :
    (fun x ↦ (μ.rnDeriv η x).toReal) =ᵐ[η] f := by
  have hrn : μ.rnDeriv η =ᵐ[η] ENNReal.ofReal ∘ f := by
    rw [hμ]; exact Measure.rnDeriv_withDensity η (ENNReal.measurable_ofReal.comp hf)
  filter_upwards [hrn] with x hx
  rw [hx, Function.comp_apply, ENNReal.toReal_ofReal (hf_nn x)]

/-- **Unconditional dominating-density formula**: for any `σ`-finite dominating measure `η` and
measurable nonnegative densities `f, g` defining finite measures `μ` and `ν`,
`collisionDiv μ ν = ∫ x, (f x - g x) ^ 2 / (2 * (f x + g x)) ∂η`. -/
theorem collisionDiv_eq_integral_of_withDensity {η : Measure α} [SigmaFinite η]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hμ : μ = η.withDensity (ENNReal.ofReal ∘ f))
    (hν : ν = η.withDensity (ENNReal.ofReal ∘ g)) :
    collisionDiv μ ν = ∫ x, (f x - g x) ^ 2 / (2 * (f x + g x)) ∂η := by
  have hμ_ac : μ ≪ η := hμ ▸ withDensity_absolutelyContinuous _ _
  have hν_ac : ν ≪ η := hν ▸ withDensity_absolutelyContinuous _ _
  rw [collisionDiv_eq_integral_of_ac hμ_ac hν_ac]
  refine integral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_withDensity_ae_eq hf hf_nn hμ,
    toReal_rnDeriv_withDensity_ae_eq hg hg_nn hν] with x hfx hgx
  rw [hfx, hgx]

/-- **Unconditional dominating-density harmonic-affinity formula**: for any `σ`-finite dominating
measure `η` and measurable nonnegative densities `f, g` defining probability measures `μ` and `ν`,
`collisionDiv μ ν = 1 - ∫ x, 2 * f x * g x / (f x + g x) ∂η`. -/
theorem collisionDiv_eq_one_sub_integral_of_withDensity {η : Measure α} [SigmaFinite η]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hμ : μ = η.withDensity (ENNReal.ofReal ∘ f))
    (hν : ν = η.withDensity (ENNReal.ofReal ∘ g)) :
    collisionDiv μ ν = 1 - ∫ x, 2 * f x * g x / (f x + g x) ∂η := by
  have hf_ae := toReal_rnDeriv_withDensity_ae_eq hf hf_nn hμ
  have hg_ae := toReal_rnDeriv_withDensity_ae_eq hg hg_nn hν
  have hf_int : Integrable f η :=
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := η)).congr hf_ae
  have hg_int : Integrable g η :=
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := η)).congr hg_ae
  have hμ_ac : μ ≪ η := hμ ▸ withDensity_absolutelyContinuous _ _
  have hν_ac : ν ≪ η := hν ▸ withDensity_absolutelyContinuous _ _
  have hf_one : ∫ x, f x ∂η = 1 := by
    rw [← integral_congr_ae hf_ae, Measure.integral_toReal_rnDeriv hμ_ac, probReal_univ]
  have hg_one : ∫ x, g x ∂η = 1 := by
    rw [← integral_congr_ae hg_ae, Measure.integral_toReal_rnDeriv hν_ac, probReal_univ]
  rw [collisionDiv_eq_integral_of_withDensity hf hg hf_nn hg_nn hμ hν]
  exact collisionDiv_eq_one_sub_integral_aux hf hg hf_int hg_int hf_nn hg_nn hf_one hg_one

/-- **Unconditional dominating-density expected-posterior-gap formula**: for any `σ`-finite
dominating measure `η` and measurable nonnegative densities `f, g` defining probability measures `μ`
and `ν`,
`collisionDiv μ ν = ∫ x, f x * (f x / (f x + g x)) ∂η - ∫ x, f x * (g x / (f x + g x)) ∂η`. -/
theorem collisionDiv_eq_integral_sub_of_withDensity {η : Measure α} [SigmaFinite η]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hμ : μ = η.withDensity (ENNReal.ofReal ∘ f))
    (hν : ν = η.withDensity (ENNReal.ofReal ∘ g)) :
    collisionDiv μ ν =
      ∫ x, f x * (f x / (f x + g x)) ∂η - ∫ x, f x * (g x / (f x + g x)) ∂η := by
  have hf_ae := toReal_rnDeriv_withDensity_ae_eq hf hf_nn hμ
  have hg_ae := toReal_rnDeriv_withDensity_ae_eq hg hg_nn hν
  have hf_int : Integrable f η :=
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := η)).congr hf_ae
  have hg_int : Integrable g η :=
    (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := η)).congr hg_ae
  have hμ_ac : μ ≪ η := hμ ▸ withDensity_absolutelyContinuous _ _
  have hf_one : ∫ x, f x ∂η = 1 := by
    rw [← integral_congr_ae hf_ae, Measure.integral_toReal_rnDeriv hμ_ac, probReal_univ]
  rw [collisionDiv_eq_one_sub_integral_of_withDensity hf hg hf_nn hg_nn hμ hν]
  exact collisionDiv_eq_integral_sub_aux hf hg hf_int hg_int hf_nn hg_nn hf_one

end Definition

/-! ### Exact `f`-divergence bridges -/

section Bridges

variable {α : Type*} [MeasurableSpace α]

private lemma isProbabilityMeasure_midpoint {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (μ + ν)) :=
  ⟨by simp [smul_apply, add_apply, ENNReal.inv_two_add_inv_two]⟩

private lemma ac_midpoint_left (μ ν : Measure α) :
    μ ≪ (2⁻¹ : ℝ≥0∞) • (μ + ν) :=
  (Measure.AbsolutelyContinuous.rfl.add_right ν).trans
    (Measure.absolutelyContinuous_smul (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0))

private lemma toReal_rnDeriv_add_ae_eq_one {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ᵐ x ∂(μ + ν),
      (μ.rnDeriv (μ + ν) x).toReal + (ν.rnDeriv (μ + ν) x).toReal = 1 := by
  set ρ := μ + ν
  filter_upwards [Measure.rnDeriv_add μ ν ρ, ρ.rnDeriv_self,
    μ.rnDeriv_ne_top ρ, ν.rnDeriv_ne_top ρ] with x hadd hself hμtop hνtop
  have h1 : μ.rnDeriv ρ x + ν.rnDeriv ρ x = 1 := by
    rw [← Pi.add_apply, ← hadd, hself]
  rw [← ENNReal.toReal_add hμtop hνtop, h1, ENNReal.toReal_one]

/-- **Keystone midpoint `χ²` bridge**: for any probability measures `μ` and `ν`,
`ENNReal.ofReal (collisionDiv μ ν) = chiSqDiv μ ((2⁻¹ : ℝ≥0∞) • (μ + ν))`. -/
theorem ennreal_ofReal_collisionDiv_eq_chiSqDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (collisionDiv μ ν) = chiSqDiv μ ((2⁻¹ : ℝ≥0∞) • (μ + ν)) := by
  set ρ := μ + ν
  set m : Measure α := (2⁻¹ : ℝ≥0∞) • ρ
  have hm_prob : IsProbabilityMeasure m := isProbabilityMeasure_midpoint
  have hμm : μ ≪ m := ac_midpoint_left μ ν
  have hrn_smul : μ.rnDeriv m =ᵐ[ρ] (2 : ℝ≥0∞) • μ.rnDeriv ρ := by
    have h := Measure.rnDeriv_smul_right_of_ne_top μ ρ (r := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by simp)
    simpa [m, inv_inv] using h
  have hχ_eq : chiSqDiv μ m =
      (2⁻¹ : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (((2 : ℝ) * (μ.rnDeriv ρ x).toReal - 1) ^ 2) ∂ρ := by
    rw [chiSqDiv_of_ac hμm, lintegral_smul_measure]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_smul] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by rfl]
  have hp_int : Integrable (fun x ↦ (μ.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable (fun x ↦ (ν.rnDeriv ρ x).toReal) ρ := Measure.integrable_toReal_rnDeriv
  have hcoll_int := (integrable_collision_integrands
    (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
    (Measure.measurable_rnDeriv ν ρ).ennreal_toReal
    hp_int hq_int
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)).1
  have hcoll_eq : ENNReal.ofReal (collisionDiv μ ν) =
      ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal) ^ 2 /
        (2 * ((μ.rnDeriv ρ x).toReal + (ν.rnDeriv ρ x).toReal))) ∂ρ := by
    rw [collisionDiv_def, ofReal_integral_eq_lintegral_ofReal hcoll_int
      (ae_of_all _ fun _ ↦ by positivity)]
  rw [hχ_eq, hcoll_eq, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [toReal_rnDeriv_add_ae_eq_one (μ := μ) (ν := ν)] with x hsum
  have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [hhalf, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hsub : 2 * (μ.rnDeriv ρ x).toReal - 1 =
      (μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal := by linarith
  rw [hsub, hsum, mul_one, div_eq_inv_mul]

/-- **Keystone midpoint `f`-divergence bridge**: for any probability measures `μ` and `ν`,
`ENNReal.ofReal (collisionDiv μ ν) = fDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ ((2⁻¹ : ℝ≥0∞) • (μ + ν))`.
-/
theorem ennreal_ofReal_collisionDiv_eq_fDiv_midpoint (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (collisionDiv μ ν) =
      fDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ ((2⁻¹ : ℝ≥0∞) • (μ + ν)) := by
  have _ : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (μ + ν)) := isProbabilityMeasure_midpoint
  rw [ennreal_ofReal_collisionDiv_eq_chiSqDiv, fDiv_sub_one_sq]

/-- **Direct `f`-divergence bridge under absolute continuity**: when `μ ≪ ν` for probability
measures `μ` and `ν`, `ENNReal.ofReal (collisionDiv μ ν) = fDiv collisionDivGen μ ν`. -/
theorem ennreal_ofReal_collisionDiv_eq_fDiv_of_ac {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    ENNReal.ofReal (collisionDiv μ ν) = fDiv collisionDivGen μ ν := by
  have hcont0 : Tendsto collisionDivGen (𝓝[>] (0 : ℝ)) (𝓝 (collisionDivGen 0)) :=
    (continuousOn_collisionDivGen_Ici (0 : ℝ) (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  rw [fDiv_eq_lintegral_of_nonneg convexOn_collisionDivGen collisionDivGen_one
    (fun _ ht ↦ collisionDivGen_nonneg ht.le) hcont0 hμν,
    collisionDiv_eq_integral_of_ac hμν Measure.AbsolutelyContinuous.rfl]
  have hae : (fun x ↦ ((μ.rnDeriv ν x).toReal - (ν.rnDeriv ν x).toReal) ^ 2 /
        (2 * ((μ.rnDeriv ν x).toReal + (ν.rnDeriv ν x).toReal))) =ᵐ[ν]
      fun x ↦ collisionDivGen (μ.rnDeriv ν x).toReal := by
    filter_upwards [ν.rnDeriv_self] with x hx
    rw [hx, ENNReal.toReal_one, collisionDivGen_def]
  have hint : Integrable (fun x ↦ collisionDivGen (μ.rnDeriv ν x).toReal) ν := by
    refine (((Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ν)).add
      (integrable_const (1 : ℝ))).div_const 2).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (collisionDivGen_nonneg ENNReal.toReal_nonneg), collisionDivGen_def]
    exact collision_integrand_le_half_add ENNReal.toReal_nonneg zero_le_one
  rw [integral_congr_ae hae, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ collisionDivGen_nonneg ENNReal.toReal_nonneg)]

end Bridges

/-! ### Endpoint characterizations -/

section Endpoints

variable {α : Type*} [MeasurableSpace α]

/-- For probability measures `μ` and `ν`, `collisionDiv μ ν = 0` if and only if `μ = ν`. -/
@[simp, grind =]
theorem collisionDiv_eq_zero_iff (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    collisionDiv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ collisionDiv_self ν⟩
  have hm_prob : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (μ + ν)) := isProbabilityMeasure_midpoint
  have hχ : chiSqDiv μ ((2⁻¹ : ℝ≥0∞) • (μ + ν)) = 0 := by
    rw [← ennreal_ofReal_collisionDiv_eq_chiSqDiv, h, ENNReal.ofReal_zero]
  have hμm : μ = (2⁻¹ : ℝ≥0∞) • (μ + ν) := (chiSqDiv_eq_zero_iff).mp hχ
  ext s _
  have hs := congrArg (fun ξ : Measure α ↦ ξ s) hμm
  simp only [smul_apply, add_apply, smul_eq_mul] at hs
  have hs2 : 2 * μ s = μ s + ν s := by
    calc 2 * μ s = (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) * (μ s + ν s)) := by rw [← hs]
      _ = ((2 : ℝ≥0∞) * 2⁻¹) * (μ s + ν s) := by ring
      _ = μ s + ν s := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hfin : μ s ≠ ⊤ := measure_ne_top μ s
  have hs_add : μ s + μ s = μ s + ν s := by rw [← two_mul, hs2]
  exact (ENNReal.add_right_inj hfin).mp hs_add

/-- For probability measures `μ` and `ν`, `collisionDiv μ ν = 1` if and only if `μ ⟂ₘ ν`. -/
@[simp, grind =]
theorem collisionDiv_eq_one_iff (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    collisionDiv μ ν = 1 ↔ μ ⟂ₘ ν := by
  set ρ := μ + ν
  set p : α → ℝ := fun x ↦ (μ.rnDeriv ρ x).toReal
  set q : α → ℝ := fun x ↦ (ν.rnDeriv ρ x).toReal
  set h : α → ℝ := fun x ↦ 2 * p x * q x / (p x + q x)
  have hp_int : Integrable p ρ := Measure.integrable_toReal_rnDeriv
  have hq_int : Integrable q ρ := Measure.integrable_toReal_rnDeriv
  have hh_int : Integrable h ρ := (integrable_collision_integrands
    (Measure.measurable_rnDeriv μ ρ).ennreal_toReal
    (Measure.measurable_rnDeriv ν ρ).ennreal_toReal
    hp_int hq_int
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)).2.1
  have hh_nn : 0 ≤ᵐ[ρ] h := ae_of_all _ fun x ↦ by dsimp [h]; positivity
  have hcoll_eq : collisionDiv μ ν = 1 - ∫ x, h x ∂ρ := collisionDiv_eq_one_sub_integral μ ν
  have hpq_ae : ∀ᵐ x ∂ρ, p x * q x = 0 ↔ h x = 0 := by
    filter_upwards [toReal_rnDeriv_add_ae_eq_one (μ := μ) (ν := ν)] with x hx
    dsimp [h]
    rw [hx, div_one, mul_assoc]
    simp [mul_eq_zero]
  have hiff_ae : collisionDiv μ ν = 1 ↔ ∀ᵐ x ∂ρ, p x * q x = 0 := by
    rw [hcoll_eq, sub_eq_self, integral_eq_zero_iff_of_nonneg_ae hh_nn hh_int]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · filter_upwards [h0, hpq_ae] with x hx hiff using hiff.mpr hx
    · filter_upwards [h0, hpq_ae] with x hx hiff using hiff.mp hx
  rw [hiff_ae]
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  constructor
  · intro hae
    set s : Set α := {x | μ.rnDeriv ρ x = 0}
    have hs : MeasurableSet s := (μ.measurable_rnDeriv ρ) (measurableSet_singleton 0)
    refine ⟨s, hs, ?_, ?_⟩
    · rw [← Measure.setLIntegral_rnDeriv' hμρ hs]
      refine setLIntegral_eq_zero hs fun x hx ↦ hx
    · rw [← Measure.setLIntegral_rnDeriv' hνρ hs.compl]
      refine (lintegral_eq_zero_iff (ν.measurable_rnDeriv ρ)).mpr ?_
      filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae hae,
        ae_restrict_of_ae (μ.rnDeriv_ne_top ρ),
        ae_restrict_of_ae (ν.rnDeriv_ne_top ρ)] with x hxs hprod hμtop hνtop
      have hp_ne : p x ≠ 0 := by
        intro hp0
        apply hxs
        exact (ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right hμtop
      have hq0 : q x = 0 := (mul_eq_zero.mp hprod).resolve_left hp_ne
      exact (ENNReal.toReal_eq_zero_iff _).mp hq0 |>.resolve_right hνtop
  · rintro ⟨s, _, hμs, hνsc⟩
    have hp_ae : ∀ᵐ x ∂ρ, x ∈ s → p x = 0 :=
      (Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero hμs).mono fun x hx hxs ↦ by simp [p, hx hxs]
    have hq_ae : ∀ᵐ x ∂ρ, x ∈ sᶜ → q x = 0 :=
      (Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero hνsc).mono fun x hx hxsc ↦ by simp [q, hx hxsc]
    filter_upwards [hp_ae, hq_ae] with x hpx hqx
    by_cases hxs : x ∈ s
    · simp [hpx hxs]
    · simp [hqx hxs]

end Endpoints

/-! ### Unconditional data-processing inequalities -/

section DataProcessing

private lemma midpoint_trim {α : Type*} {m m₀ : MeasurableSpace α} (hm : m ≤ m₀)
    (μ ν : @Measure α m₀) :
    ((2⁻¹ : ℝ≥0∞) • (μ + ν)).trim hm = (2⁻¹ : ℝ≥0∞) • (μ.trim hm + ν.trim hm) := by
  refine @Measure.ext α m _ _ fun s hs ↦ ?_
  rw [trim_measurableSet_eq hm hs, smul_apply, add_apply, smul_apply,
    add_apply, trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs]

private lemma midpoint_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) (μ ν : Measure α) :
    κ ∘ₘ ((2⁻¹ : ℝ≥0∞) • (μ + ν)) = (2⁻¹ : ℝ≥0∞) • (κ ∘ₘ μ + κ ∘ₘ ν) := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_smul_measure, lintegral_add_measure,
    smul_apply, add_apply, Measure.bind_apply hs κ.aemeasurable,
    Measure.bind_apply hs κ.aemeasurable]

private lemma isProbabilityMeasure_trim {α : Type*} {m m₀ : MeasurableSpace α}
    (hm : m ≤ m₀) (μ : @Measure α m₀) [IsProbabilityMeasure μ] :
    @IsProbabilityMeasure α m (μ.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ m), measure_univ]⟩

private lemma collisionDiv_le_of_ennreal_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ ν₁ : Measure α} {μ₂ ν₂ : Measure β}
    (h : ENNReal.ofReal (collisionDiv μ₁ ν₁) ≤ ENNReal.ofReal (collisionDiv μ₂ ν₂)) :
    collisionDiv μ₁ ν₁ ≤ collisionDiv μ₂ ν₂ :=
  (ENNReal.ofReal_le_ofReal_iff (collisionDiv_nonneg μ₂ ν₂)).mp h

private lemma convexOn_sub_one_sq : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
  refine ⟨convex_Ioi (0 : ℝ), fun x _ y _ u v hu hv huv ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (mem_univ (x - 1)) (mem_univ (y - 1)) hu hv huv
  simp only [smul_eq_mul] at h ⊢
  rwa [show u * (x - 1) + v * (y - 1) = u * x + v * y - 1 by linarith] at h

/-- **Data-processing inequality for sub-`σ`-algebras**: for probability measures `μ, ν` on
`(α, m₀)` and `hm : m ≤ m₀`, `collisionDiv (μ.trim hm) (ν.trim hm) ≤ collisionDiv μ ν`. -/
theorem collisionDiv_trim_le {α : Type*} {m m₀ : MeasurableSpace α}
    (μ ν : @Measure α m₀) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : m ≤ m₀) :
    @collisionDiv α m (μ.trim hm) (ν.trim hm) ≤ collisionDiv μ ν := by
  have _ : @IsProbabilityMeasure α m (μ.trim hm) := isProbabilityMeasure_trim hm μ
  have _ : @IsProbabilityMeasure α m (ν.trim hm) := isProbabilityMeasure_trim hm ν
  have _ : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (μ + ν)) := isProbabilityMeasure_midpoint
  refine @collisionDiv_le_of_ennreal_le α α m m₀ _ _ _ _ ?_
  rw [@ennreal_ofReal_collisionDiv_eq_fDiv_midpoint α m (μ.trim hm) (ν.trim hm) _ _,
    ennreal_ofReal_collisionDiv_eq_fDiv_midpoint μ ν, ← midpoint_trim hm μ ν]
  exact fDiv_trim_le convexOn_sub_one_sq (by simp) μ ((2⁻¹ : ℝ≥0∞) • (μ + ν)) hm

/-- **Data-processing inequality for measurable maps**: for probability measures `μ, ν` and
measurable `g : α → β`, `collisionDiv (μ.map g) (ν.map g) ≤ collisionDiv μ ν`. -/
theorem collisionDiv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → β} (hg : Measurable g) :
    collisionDiv (μ.map g) (ν.map g) ≤ collisionDiv μ ν := by
  have _ : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (μ + ν)) := isProbabilityMeasure_midpoint
  refine collisionDiv_le_of_ennreal_le ?_
  rw [ennreal_ofReal_collisionDiv_eq_fDiv_midpoint (μ.map g) (ν.map g),
    ennreal_ofReal_collisionDiv_eq_fDiv_midpoint μ ν,
    ← Measure.map_add _ _ hg, ← Measure.map_smul (2⁻¹ : ℝ≥0∞) hg.aemeasurable]
  exact fDiv_map_le convexOn_sub_one_sq (by simp) μ ((2⁻¹ : ℝ≥0∞) • (μ + ν)) hg

/-- **Data-processing inequality for Markov kernels**: for probability measures `μ, ν` and Markov
kernel `κ`, `collisionDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ collisionDiv μ ν`. -/
theorem collisionDiv_comp_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    collisionDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ collisionDiv μ ν := by
  have _ : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (μ + ν)) := isProbabilityMeasure_midpoint
  refine collisionDiv_le_of_ennreal_le ?_
  rw [ennreal_ofReal_collisionDiv_eq_fDiv_midpoint (κ ∘ₘ μ) (κ ∘ₘ ν),
    ennreal_ofReal_collisionDiv_eq_fDiv_midpoint μ ν, ← midpoint_comp κ μ ν]
  exact fDiv_comp_right_le convexOn_sub_one_sq (by simp) μ ((2⁻¹ : ℝ≥0∞) • (μ + ν)) κ

/-- **Blackwell mutual-kernel invariance**: if Markov kernels `κ₁` and `κ₂` map `(μ, ν)` to
`(μ', ν')` and `(μ', ν')` back to `(μ, ν)`, then `collisionDiv μ' ν' = collisionDiv μ ν`. -/
theorem collisionDiv_eq_of_mutual_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {μ' ν' : Measure β} [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    {κ₁ : Kernel α β} [IsMarkovKernel κ₁] {κ₂ : Kernel β α} [IsMarkovKernel κ₂]
    (hμ₁ : κ₁ ∘ₘ μ = μ') (hν₁ : κ₁ ∘ₘ ν = ν')
    (hμ₂ : κ₂ ∘ₘ μ' = μ) (hν₂ : κ₂ ∘ₘ ν' = ν) :
    collisionDiv μ' ν' = collisionDiv μ ν :=
  le_antisymm (hμ₁ ▸ hν₁ ▸ collisionDiv_comp_le μ ν κ₁)
    (hμ₂ ▸ hν₂ ▸ collisionDiv_comp_le μ' ν' κ₂)

end DataProcessing

/-! ### Explicit examples -/

section Examples

/-- **Discrete Bernoulli and orthogonal separation examples on `Bool`**: for
`P = Ber(true, false, 1 / 4)` and `Q = Ber(true, false, 1 / 2)` on `Bool`, one has
`collisionDiv P P = 0`, `collisionDiv P Q = 1 / 15 ∈ (0, 1)`, and
`collisionDiv (Measure.dirac true) (Measure.dirac false) = 1`. -/
theorem collisionDiv_bernoulli_quarter_half :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    collisionDiv P P = 0 ∧
      collisionDiv P Q = 1 / 15 ∧
      0 < collisionDiv P Q ∧
      collisionDiv P Q < 1 ∧
      collisionDiv (Measure.dirac true) (Measure.dirac false) = 1 := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  have h_ac_count (μ : Measure Bool) : μ ≪ Measure.count :=
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
        have h0 := measure_mono_null (Set.singleton_subset_iff.mpr hb) hs
        simp at h0
      rw [hs_empty, measure_empty]
  have hP_ac : P ≪ Measure.count := h_ac_count P
  have hQ_ac : Q ≪ Measure.count := h_ac_count Q
  have hrn_count (μ : Measure Bool) [IsFiniteMeasure μ] (b : Bool) :
      (μ.rnDeriv Measure.count b).toReal = μ.real {b} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by simp) (by simp),
      Measure.count_singleton b, div_one]; rfl
  have hP_false : P.real {false} = 3 / 4 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) rfl]
    norm_num [p]
  have hP_true : P.real {true} = 1 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hQ_false : Q.real {false} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
      (by simp) rfl]
    norm_num [q]
  have hQ_true : Q.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hPQ_eq : collisionDiv P Q = 1 / 15 := by
    rw [collisionDiv_eq_integral_of_ac hP_ac hQ_ac,
      integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [hrn_count, hP_false, hP_true, hQ_false, hQ_true, measureReal_def,
      Measure.count_singleton, ENNReal.toReal_one, one_smul]
    norm_num
  have hdirac_ms : (Measure.dirac true : Measure Bool) ⟂ₘ Measure.dirac false := by
    refine ⟨{false}, measurableSet_singleton false, ?_, ?_⟩
    · rw [Measure.dirac_apply' _ (measurableSet_singleton false)]; simp
    · rw [Measure.dirac_apply' _ (measurableSet_singleton false).compl]; simp
  have hdirac_eq : collisionDiv (Measure.dirac true) (Measure.dirac false) = 1 :=
    (collisionDiv_eq_one_iff _ _).mpr hdirac_ms
  refine ⟨collisionDiv_self P, hPQ_eq, ?_, ?_, hdirac_eq⟩ <;> linarith

/-- **Continuous Lebesgue-density example on `ℝ`**: the uniform probability distributions on
`[0, 2]` and `[1, 3]` on `ℝ` have exact collision divergence `1 / 2 ∈ (0, 1)`. -/
theorem collisionDiv_uniform_Icc_zero_two_one_three :
    let f : ℝ → ℝ := Set.indicator (Set.Icc 0 2) (fun _ ↦ 1 / 2)
    let g : ℝ → ℝ := Set.indicator (Set.Icc 1 3) (fun _ ↦ 1 / 2)
    let μ : Measure ℝ := volume.withDensity (ENNReal.ofReal ∘ f)
    let ν : Measure ℝ := volume.withDensity (ENNReal.ofReal ∘ g)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ = ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 2) ∧
      ν = ProbabilityTheory.cond volume (Set.Icc (1 : ℝ) 3) ∧
      collisionDiv μ ν = 1 / 2 ∧
      0 < collisionDiv μ ν ∧ collisionDiv μ ν < 1 := by
  let f : ℝ → ℝ := Set.indicator (Set.Icc 0 2) (fun _ ↦ 1 / 2)
  let g : ℝ → ℝ := Set.indicator (Set.Icc 1 3) (fun _ ↦ 1 / 2)
  let μ : Measure ℝ := volume.withDensity (ENNReal.ofReal ∘ f)
  let ν : Measure ℝ := volume.withDensity (ENNReal.ofReal ∘ g)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Icc
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Icc
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hμ_cond : μ = ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 2) := by
    have hcomp : ENNReal.ofReal ∘ f = Set.indicator (Set.Icc (0 : ℝ) 2) (fun _ ↦ (2⁻¹ : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 2 <;> simp [f, hx]
    rw [show μ = volume.withDensity (ENNReal.ofReal ∘ f) from rfl, hcomp,
      withDensity_indicator measurableSet_Icc, withDensity_const, ProbabilityTheory.cond,
      Real.volume_Icc, show (2 : ℝ) - 0 = 2 by norm_num, show ENNReal.ofReal 2 = 2 by norm_num]
  have hν_cond : ν = ProbabilityTheory.cond volume (Set.Icc (1 : ℝ) 3) := by
    have hcomp : ENNReal.ofReal ∘ g = Set.indicator (Set.Icc (1 : ℝ) 3) (fun _ ↦ (2⁻¹ : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ Set.Icc (1 : ℝ) 3 <;> simp [g, hx]
    rw [show ν = volume.withDensity (ENNReal.ofReal ∘ g) from rfl, hcomp,
      withDensity_indicator measurableSet_Icc, withDensity_const, ProbabilityTheory.cond,
      Real.volume_Icc, show (3 : ℝ) - 1 = 2 by norm_num, show ENNReal.ofReal 2 = 2 by norm_num]
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [hμ_cond, ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_univ, Real.volume_Icc,
      show (2 : ℝ) - 0 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [hν_cond, ProbabilityTheory.cond_apply measurableSet_Icc, Set.inter_univ, Real.volume_Icc,
      show (3 : ℝ) - 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hprod_eq : (fun x ↦ 2 * f x * g x / (f x + g x)) =
      Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ (1 / 2 : ℝ)) := by
    ext x
    by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 2 <;> by_cases hx2 : x ∈ Set.Icc (1 : ℝ) 3
    · have hx12 : x ∈ Set.Icc (1 : ℝ) 2 := ⟨hx2.1, hx1.2⟩
      simp [f, g, hx1, hx2, hx12]; norm_num
    · have hx12 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ hx2 ⟨h.1, h.2.trans (by norm_num)⟩
      simp [f, g, hx1, hx2, hx12]
    · have hx12 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ hx1 ⟨(by norm_num : (0 : ℝ) ≤ 1).trans h.1, h.2⟩
      simp [f, g, hx1, hx2, hx12]
    · have hx12 : x ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ hx2 ⟨h.1, h.2.trans (by norm_num)⟩
      simp [f, g, hx1, hx2, hx12]
  have hint_val : ∫ x, 2 * f x * g x / (f x + g x) ∂volume = 1 / 2 := by
    rw [hprod_eq, integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      smul_eq_mul]
    norm_num
  have hcoll_eq : collisionDiv μ ν = 1 / 2 := by
    rw [@collisionDiv_eq_one_sub_integral_of_withDensity ℝ _ volume _ μ ν hμ_prob hν_prob f g
      hf_meas hg_meas hf_nn hg_nn rfl rfl, hint_val]
    norm_num
  refine ⟨hμ_prob, hν_prob, hμ_cond, hν_cond, hcoll_eq, ?_, ?_⟩ <;> linarith

end Examples

end InformationTheory
