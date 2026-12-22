module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Probability.ConvexOrder.HigherOrder
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.ConvexOrder.HigherOrderUtility
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Eaton Rademacher Majorization and Pinelis Rademacher-to-Gaussian Comparison

This module develops Eaton's (1970) Rademacher majorization inequality, its product cosh corollary,
and Pinelis's (1994, Corollary 2.7) fourth-order convex-order comparison with centered Gaussians:
1. Smooth convex-square derivative monotonicity and $\sqrt{\cdot}$-convexity on $[0, \infty)$.
2. Eaton's Rademacher majorization comparison for $(b_i^2) \prec (a_i^2)$ and padded equal weights.
3. Eaton's product cosh inequality
   $\prod_i \cosh(\lambda a_i) \le \cosh(\lambda \sqrt{\sum a_i^2/n})^n$.
4. Pinelis's `IsNConvexOrder 4` domination and Rademacher-to-Gaussian comparison for $f \in C^2$
   with convex $f''$, via `ProbabilityTheory.rademacherSymmetricCubic` and the weighted i.i.d. CLT.
5. Concrete `Fin 2` non-vacuity ($4 < 8 < 12$) and concave-$f''$ sharpness witnesses.

## Main declarations

* `ProbabilityTheory.monotoneOn_deriv_div_self_of_even_contDiff_two`,
  `ProbabilityTheory.convexOn_comp_sqrt_of_even_contDiff_two`,
  `ProbabilityTheory.integral_sum_mul_rademacher_le_of_majorizedBy`,
  `ProbabilityTheory.integral_sum_mul_rademacher_le_padded_equal_weight`,
  `ProbabilityTheory.integral_fintype_sum_mul_rademacher_le_padded_equal_weight`
* `ProbabilityTheory.prod_cosh_mul_le_cosh_pow`,
  `ProbabilityTheory.prod_finset_cosh_mul_le_cosh_pow`,
  `ProbabilityTheory.prod_range_cosh_mul_le_cosh_pow`,
  `ProbabilityTheory.prod_fintype_cosh_mul_le_cosh_pow`
* `ProbabilityTheory.rademacherSymmetricCubic`,
  `ProbabilityTheory.isNConvexOrder_four_sum_mul_rademacher_gaussianReal`,
  `ProbabilityTheory.integral_rademacher_le_gaussianReal_of_convex_secondDeriv`,
  `ProbabilityTheory.lintegral_rademacher_le_gaussianReal_of_convex_secondDeriv`,
  `ProbabilityTheory.integral_fin_rademacher_le_gaussianReal_of_convex_secondDeriv`,
  `ProbabilityTheory.lintegral_fin_rademacher_le_gaussianReal_of_convex_secondDeriv`,
  `ProbabilityTheory.integral_range_rademacher_le_gaussianReal_of_convex_secondDeriv`,
  `ProbabilityTheory.lintegral_range_rademacher_le_gaussianReal_of_convex_secondDeriv`
* `ProbabilityTheory.exists_nontrivial_rademacherComparison_witness`,
  `ProbabilityTheory.not_pinelis_comparison_of_concave_secondDeriv`

## References

* Tomas Juškevičius, Matas Šileikis, *Concentration inequalities for vector-valued martingales*,
  arXiv:2610.31449 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Smooth convex-square derivative monotonicity and $\sqrt{\cdot}$-convexity -/

section SmoothSqrtConvexity

private lemma monotoneOn_Ici_zero_of_even_convexOn {φ : ℝ → ℝ} (heven : Function.Even φ)
    (hconv : ConvexOn ℝ Set.univ φ) : MonotoneOn φ (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (show 0 ≤ y from hy) with rfl | hy_pos
  · exact (le_antisymm hxy hx).symm ▸ le_rfl
  · let a : ℝ := (y + x) / (2 * y)
    let b : ℝ := (y - x) / (2 * y)
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hy_pos.ne']; ring
    have hpt : a • y + b • (-y) = x := by
      change a * y + b * (-y) = x; dsimp [a, b]; field_simp [hy_pos.ne']; ring
    have hle := hconv.2 (Set.mem_univ y) (Set.mem_univ (-y))
      (div_nonneg (add_nonneg hy_pos.le hx) (by positivity))
      (div_nonneg (sub_nonneg.mpr hxy) (by positivity)) hab
    rw [hpt, heven y, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul] at hle; exact hle

private lemma deriv_zero_eq_zero_of_even {f : ℝ → ℝ} (heven : Function.Even f)
    (hf : DifferentiableAt ℝ f 0) : deriv f 0 = 0 := by
  have hf0 : DifferentiableAt ℝ f (-0) := by simpa using hf
  have h1 : HasDerivAt (fun x : ℝ ↦ f (-x)) (deriv f (-0) * (-1)) 0 :=
    hf0.hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [show (fun x : ℝ ↦ f (-x)) = f from funext heven, neg_zero] at h1
  linarith [h1.deriv]

private lemma even_iteratedDeriv_two {f : ℝ → ℝ} (heven : Function.Even f) :
    Function.Even (iteratedDeriv 2 f) := fun x ↦ by
  have h := iteratedDeriv_comp_neg 2 f x
  rw [show (fun t ↦ f (-t)) = f from funext heven] at h; simpa using h.symm

/-- If `f : ℝ → ℝ` is even, `C²` on `ℝ`, and has convex second derivative `iteratedDeriv 2 f` on
`ℝ`, then `t ↦ deriv f t / t` is monotone nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_deriv_div_self_of_even_contDiff_two {f : ℝ → ℝ} (heven : Function.Even f)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    MonotoneOn (fun t : ℝ ↦ deriv f t / t) (Set.Ioi 0) := by
  have hf' : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) f := hf
  rw [Nat.cast_add, Nat.cast_one] at hf'
  have hdiff1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp hf').2.2.differentiable one_ne_zero
  have hmono2 := monotoneOn_Ici_zero_of_even_convexOn (even_iteratedDeriv_two heven) hconv
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (hdiff2.continuous.continuousOn.div continuousOn_id fun _ ht ↦ ne_of_gt ht)
    (by rw [interior_Ioi]; exact fun t ht ↦ ((hdiff2 t).hasDerivAt.fun_div (hasDerivAt_id t)
      (ne_of_gt ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ioi] at ht; have ht_pos : 0 < t := ht
  have hhas : HasDerivAt (fun s : ℝ ↦ deriv f s / s)
      ((deriv (deriv f) t * t - deriv f t * 1) / t ^ 2) t :=
    (hdiff2 t).hasDerivAt.fun_div (hasDerivAt_id t) ht_pos.ne'
  rw [hhas.deriv, mul_one,
    show deriv (deriv f) t = iteratedDeriv 2 f t by simp [iteratedDeriv_succ']]
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (deriv f) ht_pos
    hdiff2.continuous.continuousOn hdiff2.differentiableOn
  rw [deriv_zero_eq_zero_of_even heven (hdiff1 0), sub_zero, sub_zero] at hslope
  have hle : deriv f t / t ≤ iteratedDeriv 2 f t := by
    rw [← hslope, show deriv (deriv f) c = iteratedDeriv 2 f c by simp [iteratedDeriv_succ']]
    exact hmono2 hc.1.le ht_pos.le hc.2.le
  have hmul := mul_le_mul_of_nonneg_right hle ht_pos.le
  rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul; exact div_nonneg (by linarith) (sq_nonneg t)

/-- If `f : ℝ → ℝ` is even, `C²` on `ℝ`, and has convex second derivative `iteratedDeriv 2 f` on
`ℝ`, then `y ↦ f (Real.sqrt y)` is convex on `[0, ∞)`. -/
theorem convexOn_comp_sqrt_of_even_contDiff_two {f : ℝ → ℝ} (heven : Function.Even f)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ConvexOn ℝ (Set.Ici 0) (fun y : ℝ ↦ f (Real.sqrt y)) := by
  have hdiff1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hmono_div := monotoneOn_deriv_div_self_of_even_contDiff_two heven hf hconv
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun z : ℝ ↦ f (Real.sqrt z))
      ((1 / 2 : ℝ) * (deriv f (Real.sqrt y) / Real.sqrt y)) y := fun y hy ↦
    ((hdiff1 (Real.sqrt y)).hasDerivAt.comp y (Real.hasDerivAt_sqrt hy.ne')).congr_deriv (by ring)
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (hf.continuous.comp Real.continuous_sqrt).continuousOn
    (by rw [interior_Ici]; exact fun y hy ↦ (hderiv y hy).differentiableAt.differentiableWithinAt)
    fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ ?_
  rw [interior_Ici] at hy₁ hy₂; rw [(hderiv y₁ hy₁).deriv, (hderiv y₂ hy₂).deriv]
  exact mul_le_mul_of_nonneg_left (hmono_div (Real.sqrt_pos.mpr hy₁) (Real.sqrt_pos.mpr hy₂)
    (Real.sqrt_le_sqrt hy₁₂)) (by norm_num)

end SmoothSqrtConvexity

/-! ### 2. Eaton's Rademacher Majorization Comparison -/

section RademacherMajorization

private def radSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] private lemma radSign_true : radSign true = 1 := rfl

@[simp] private lemma radSign_false : radSign false = -1 := rfl

@[simp] private lemma radSign_not (b : Bool) : radSign (!b) = -radSign b := by cases b <;> simp

@[simp] private lemma radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by cases b <;> norm_num

private noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false

private instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin := ⟨by
  simp only [fairCoin, add_apply, smul_apply, MeasurableSet.univ, Measure.dirac_apply',
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply]
  simpa [← ENNReal.coe_add] using ENNReal.inv_two_add_inv_two⟩

private lemma fairCoin_map_radSign :
    fairCoin.map radSign = TauCeti.Probability.rademacherMeasure := by
  have hm : Measurable radSign := .of_discrete
  rw [fairCoin, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm,
    TauCeti.Probability.rademacherMeasure_eq, radSign_true, radSign_false, add_comm]
  congr 2 <;> ext <;> norm_num

private lemma integral_sum_mul_rademacher_eq_sum_bool {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (a : Fin n → ℝ) {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ ω, f (∑ i : Fin n, a i * ξ i ω) ∂P =
      (2⁻¹ : ℝ) ^ n * ∑ ε : Fin n → Bool, f (∑ i : Fin n, a i * radSign (ε i)) := by
  have hpi := hindep.hasLaw_pi hξ
  have hcont : Continuous fun x : Fin n → ℝ ↦ f (∑ i : Fin n, a i * x i) := by fun_prop
  have hmp : MeasurePreserving (fun (ε : Fin n → Bool) (i : Fin n) ↦ radSign (ε i))
      (Measure.pi fun _ : Fin n ↦ fairCoin)
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨.of_discrete, fairCoin_map_radSign⟩
  have hsing : ∀ ε : Fin n → Bool,
      (Measure.pi fun _ : Fin n ↦ fairCoin).real {ε} = (2⁻¹ : ℝ) ^ n := fun ε ↦ by
    have hfc : ∀ b : Bool, fairCoin {b} = (2⁻¹ : ℝ≥0∞) := fun b ↦ by
      cases b <;> simp [fairCoin, ENNReal.coe_inv]
    rw [measureReal_def,
      show {ε} = Set.univ.pi fun i : Fin n ↦ {ε i} from by ext; simp [funext_iff], Measure.pi_pi]
    simp [hfc]
  have hmp_int := hmp.hasLaw.integral_comp hcont.aestronglyMeasurable
  have hpi_int := hpi.integral_comp hcont.aestronglyMeasurable
  dsimp only [Function.comp_def] at hmp_int hpi_int
  rw [hpi_int, ← hmp_int, integral_fintype Integrable.of_finite]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]

private lemma sum_radSign_abs {n : ℕ} (f : ℝ → ℝ) (a : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, f (∑ i : Fin n, a i * radSign (ε i)) =
      ∑ ε : Fin n → Bool, f (∑ i : Fin n, |a i| * radSign (ε i)) := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε i ↦ if 0 ≤ a i then ε i else !(ε i)
      invFun := fun ε i ↦ if 0 ≤ a i then ε i else !(ε i)
      left_inv := fun ε ↦ by ext i; dsimp only; split_ifs <;> simp
      right_inv := fun ε ↦ by ext i; dsimp only; split_ifs <;> simp }
  rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl fun ε _ ↦ congrArg f (Finset.sum_congr rfl fun i _ ↦ ?_)
  dsimp only [flip, Equiv.coe_fn_mk]; split_ifs with ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_neg (not_le.mp ha), radSign_not]; ring

private lemma sum_radSign_comp_perm {n : ℕ} (f : ℝ → ℝ) (a : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∑ ε : Fin n → Bool, f (∑ i : Fin n, (a ∘ σ) i * radSign (ε i)) =
      ∑ ε : Fin n → Bool, f (∑ i : Fin n, a i * radSign (ε i)) := by
  let permBool : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε i ↦ ε (σ i), invFun := fun ε i ↦ ε (σ.symm i)
      left_inv := fun ε ↦ by ext i; simp, right_inv := fun ε ↦ by ext i; simp }
  rw [← Equiv.sum_comp permBool]
  refine Finset.sum_congr rfl fun ε _ ↦ congrArg f ?_
  dsimp only [permBool, Equiv.coe_fn_mk, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ a j * radSign (ε j)

private lemma even_contDiff_convex_symm_shift {f : ℝ → ℝ} (heven : Function.Even f)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) (s : ℝ) :
    Function.Even (fun t : ℝ ↦ (f (t + s) + f (t - s)) / 2) ∧
      ContDiff ℝ 2 (fun t : ℝ ↦ (f (t + s) + f (t - s)) / 2) ∧
      ConvexOn ℝ Set.univ (iteratedDeriv 2 (fun t : ℝ ↦ (f (t + s) + f (t - s)) / 2)) := by
  have hev : Function.Even (fun t : ℝ ↦ (f (t + s) + f (t - s)) / 2) := fun t ↦ by
    dsimp only; rw [show f (-t + s) = f (t - s) by rw [← heven (t - s)]; ring_nf,
      show f (-t - s) = f (t + s) by rw [← heven (t + s)]; ring_nf, add_comm]
  have hf_add : ContDiff ℝ 2 (fun z : ℝ ↦ f (z + s)) := hf.comp (contDiff_id.add contDiff_const)
  have hf_sub : ContDiff ℝ 2 (fun z : ℝ ↦ f (z - s)) := hf.comp (contDiff_id.sub contDiff_const)
  have hder : iteratedDeriv 2 (fun t : ℝ ↦ (f (t + s) + f (t - s)) / 2) =
      fun t : ℝ ↦ (iteratedDeriv 2 f (t + s) + iteratedDeriv 2 f (t - s)) / 2 := funext fun t ↦ by
    rw [iteratedDeriv_div_const,
      show (fun z ↦ f (z + s) + f (z - s)) = (fun z ↦ f (z + s)) + (fun z ↦ f (z - s)) from rfl,
      iteratedDeriv_add hf_add.contDiffAt hf_sub.contDiffAt,
      iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]
  refine ⟨hev, (hf_add.add hf_sub).div_const 2,
    hder ▸ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  have h1 := hconv.2 (Set.mem_univ (x + s)) (Set.mem_univ (y + s)) ha hb hab
  have h2 := hconv.2 (Set.mem_univ (x - s)) (Set.mem_univ (y - s)) ha hb hab
  rw [show a • (x + s) + b • (y + s) = (a • x + b • y) + s by
      simp only [smul_eq_mul]; linear_combination s * hab] at h1
  rw [show a • (x - s) + b • (y - s) = (a • x + b • y) - s by
      simp only [smul_eq_mul]; linear_combination -s * hab] at h2
  simp only [smul_eq_mul] at h1 h2 ⊢; linarith

private lemma convexOn_Ici_add_sub_le {G : ℝ → ℝ} (hG : ConvexOn ℝ (Set.Ici 0) G)
    {s y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hs : 0 ≤ s - y₂) :
    G (s + y₁) + G (s - y₁) ≤ G (s + y₂) + G (s - y₂) := by
  rcases eq_or_lt_of_le (hy₁.trans hy₁₂) with rfl | hy₂_pos
  · rw [le_antisymm hy₁₂ hy₁]
  · let p : ℝ := (y₂ + y₁) / (2 * y₂)
    let q : ℝ := (y₂ - y₁) / (2 * y₂)
    have hp : 0 ≤ p := div_nonneg (add_nonneg hy₂_pos.le hy₁) (by positivity)
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hy₁₂) (by positivity)
    have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hy₂_pos.ne']; ring
    have h1 := hG.2 (by simp only [Set.mem_Ici]; linarith : s + y₂ ∈ Set.Ici 0) hs hp hq hpq
    have h2 := hG.2 (by simp only [Set.mem_Ici]; linarith : s + y₂ ∈ Set.Ici 0) hs hq hp
      (by linarith)
    simp only [smul_eq_mul] at h1 h2
    rw [show p * (s + y₂) + q * (s - y₂) = s + y₁ by
        dsimp [p, q]; field_simp [hy₂_pos.ne']; ring] at h1
    rw [show q * (s + y₂) + p * (s - y₂) = s - y₁ by
        dsimp [p, q]; field_simp [hy₂_pos.ne']; ring] at h2
    linarith [show (p + q) * G (s + y₂) + (q + p) * G (s - y₂) = G (s + y₂) + G (s - y₂) by
      rw [hpq, add_comm q p, hpq]; ring]

private lemma sum_bool_pair_even_comp_sqrt {g : ℝ → ℝ} (hg : Function.Even g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, g (Real.sqrt a * radSign b₁ + Real.sqrt b * radSign b₂) =
      2 * (g (Real.sqrt (a + b + 2 * Real.sqrt (a * b))) +
        g (Real.sqrt (a + b - 2 * Real.sqrt (a * b)))) := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [radSign_true, radSign_false, mul_one, mul_neg]
  have h1 : g (-Real.sqrt a + Real.sqrt b) = g (Real.sqrt a - Real.sqrt b) := by
    rw [← hg]; congr 1; ring
  have h2 : g (-Real.sqrt a + -Real.sqrt b) = g (Real.sqrt a + Real.sqrt b) := by
    rw [← hg]; congr 1; ring
  have hplus : g (Real.sqrt a + Real.sqrt b) = g (Real.sqrt (a + b + 2 * Real.sqrt (a * b))) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    congr 2; rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]; ring
  have hminus : g (Real.sqrt a - Real.sqrt b) = g (Real.sqrt (a + b - 2 * Real.sqrt (a * b))) := by
    have heq_abs : g (Real.sqrt a - Real.sqrt b) = g |Real.sqrt a - Real.sqrt b| := by
      rcases le_total 0 (Real.sqrt a - Real.sqrt b) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hg]
    rw [heq_abs, ← Real.sqrt_sq_eq_abs]
    congr 2; rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_mul ha]; ring
  rw [← sub_eq_add_neg (Real.sqrt a), h1, h2, hplus, hminus]; ring

private lemma sum_fin_split_two {n : ℕ} {i j : Fin n} (hji : j ≠ i) (F : Fin n → ℝ) :
    ∑ k : Fin n, F k = F i + F j + ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, F k.val := by
  classical
  have hsplit_i := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) F (Finset.mem_univ i)
  have hsplit_j := Finset.add_sum_erase (Finset.univ.erase i) F
    (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  rw [← hsplit_i, ← hsplit_j]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, F k =
      ∑ k : {k : Fin n // k ≠ i ∧ k ≠ j}, F k.val :=
    Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
        (Finset.mem_erase.mp hk).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
      (fun k _ ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property.2,
        Finset.mem_erase.mpr ⟨k.property.1, Finset.mem_univ _⟩⟩, rfl⟩) fun _ _ ↦ rfl
  rw [hrest]; ring

private lemma sum_radSign_robinHood_step_le {n : ℕ} {u v : Fin n → ℝ}
    (hstep : TauCeti.IsMonotoneRobinHoodStep u v) (hu0 : ∀ k, 0 ≤ u k)
    {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ∑ ε : Fin n → Bool, f (∑ k : Fin n, Real.sqrt (u k) * radSign (ε k)) ≤
      ∑ ε : Fin n → Bool, f (∑ k : Fin n, Real.sqrt (v k) * radSign (ε k)) := by
  classical
  rcases TauCeti.isMonotoneRobinHoodStep_iff.mp hstep with ⟨_, _, i, j, δ, hij, hδ, hδ', rfl⟩
  have hji : j ≠ i := hij.ne'
  let K := {k : Fin n // k ≠ i ∧ k ≠ j}
  let e : (Bool × Bool) × (K → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ((b₁, b₂), τ) k ↦
        if hk1 : k = i then b₁ else if hk2 : k = j then b₂ else τ ⟨k, hk1, hk2⟩
      invFun := fun ε ↦ ((ε i, ε j), fun k ↦ ε k.val)
      left_inv := fun ((b₁, b₂), τ) ↦ by
        ext
        · simp
        · simp [hji]
        · rename_i k; simp [k.property.1, k.property.2]
      right_inv := fun ε ↦ by
        ext k; by_cases hk1 : k = i <;> by_cases hk2 : k = j <;> simp [hk1, hk2, hji] }
  let tailSum (w : Fin n → ℝ) (τ : K → Bool) : ℝ := ∑ k : K, Real.sqrt (w k.val) * radSign (τ k)
  have hsum_split : ∀ (w : Fin n → ℝ) (b₁ b₂ : Bool) (τ : K → Bool),
      ∑ k : Fin n, Real.sqrt (w k) * radSign (e ((b₁, b₂), τ) k) =
        Real.sqrt (w i) * radSign b₁ + Real.sqrt (w j) * radSign b₂ + tailSum w τ := by
    intro w b₁ b₂ τ; rw [sum_fin_split_two hji]
    have hrest : ∑ k : K, Real.sqrt (w k.val) * radSign (e ((b₁, b₂), τ) k.val) = tailSum w τ :=
      Finset.sum_congr rfl fun k _ ↦ by simp [e, k.property.1, k.property.2]
    rw [hrest, show e ((b₁, b₂), τ) i = b₁ by simp [e],
      show e ((b₁, b₂), τ) j = b₂ by simp [e, hji]]
  have htail_eq : ∀ τ : K → Bool, tailSum (TauCeti.robinHood u j i δ) τ = tailSum u τ :=
    fun τ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [TauCeti.robinHood_apply_of_ne u k.property.2
        k.property.1]
  have hrewrite : ∀ w : Fin n → ℝ, (∀ τ : K → Bool, tailSum w τ = tailSum u τ) →
      (2 : ℝ) * ∑ ε : Fin n → Bool, f (∑ k : Fin n, Real.sqrt (w k) * radSign (ε k)) =
        ∑ τ : K → Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
          (f (Real.sqrt (w i) * radSign b₁ + Real.sqrt (w j) * radSign b₂ + tailSum u τ) +
            f (Real.sqrt (w i) * radSign b₁ + Real.sqrt (w j) * radSign b₂ - tailSum u τ)) := by
    intro w htw; rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    simp_rw [Fintype.sum_prod_type, hsum_split w, htw]
    let flipTail : (K → Bool) ≃ (K → Bool) :=
      { toFun := fun τ k ↦ !(τ k), invFun := fun τ k ↦ !(τ k)
        left_inv := fun τ ↦ by ext k; simp, right_inv := fun τ ↦ by ext k; simp }
    have hneg_tail : ∀ τ : K → Bool, tailSum u (flipTail τ) = -tailSum u τ := fun τ ↦ by
      simp [tailSum, flipTail, Finset.sum_neg_distrib]
    have hS_eq := Equiv.sum_comp flipTail fun τ : K → Bool ↦ ∑ b₁ : Bool, ∑ b₂ : Bool,
      f (Real.sqrt (w i) * radSign b₁ + Real.sqrt (w j) * radSign b₂ - tailSum u τ)
    simp only [hneg_tail, sub_neg_eq_add] at hS_eq
    rw [two_mul]; nth_rw 2 [hS_eq]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun τ _ ↦ by simp_rw [← Finset.sum_add_distrib]
  have hstep_sum :
      2 * ∑ ε : Fin n → Bool, f (∑ k : Fin n, Real.sqrt (u k) * radSign (ε k)) ≤
        2 * ∑ ε : Fin n → Bool,
          f (∑ k : Fin n, Real.sqrt (TauCeti.robinHood u j i δ k) * radSign (ε k)) := by
    rw [hrewrite u (fun _ ↦ rfl), hrewrite (TauCeti.robinHood u j i δ) htail_eq]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    obtain ⟨hg_even, hg_cd, hg_conv⟩ := even_contDiff_convex_symm_shift heven hf hconv (tailSum u τ)
    let g : ℝ → ℝ := fun t ↦ (f (t + tailSum u τ) + f (t - tailSum u τ)) / 2
    have hG_conv := convexOn_comp_sqrt_of_even_contDiff_two hg_even hg_cd hg_conv
    set v := TauCeti.robinHood u j i δ
    have hvi : 0 ≤ v i := by dsimp [v]; rw [TauCeti.robinHood_apply_right u hji]; linarith [hu0 i]
    have hvj : 0 ≤ v j := by dsimp [v]; rw [TauCeti.robinHood_apply_left u hji]; linarith [hu0 i]
    have hrew_g : ∀ w : Fin n → ℝ, (∑ b₁ : Bool, ∑ b₂ : Bool,
        (f (Real.sqrt (w i) * radSign b₁ + Real.sqrt (w j) * radSign b₂ + tailSum u τ) +
          f (Real.sqrt (w i) * radSign b₁ + Real.sqrt (w j) * radSign b₂ - tailSum u τ))) =
        2 * ∑ b₁ : Bool, ∑ b₂ : Bool,
          g (Real.sqrt (w i) * radSign b₁ + Real.sqrt (w j) * radSign b₂) := fun w ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b₂ _ ↦ by dsimp only [g]; ring
    rw [hrew_g u, hrew_g v, sum_bool_pair_even_comp_sqrt hg_even (hu0 i) (hu0 j),
      sum_bool_pair_even_comp_sqrt hg_even hvi hvj]
    have hsum_ij : v i + v j = u i + u j := by
      dsimp [v]; rw [TauCeti.robinHood_apply_right u hji, TauCeti.robinHood_apply_left u hji]; ring
    have hprod_le : u i * u j ≤ v i * v j := by
      dsimp [v]; rw [TauCeti.robinHood_apply_right u hji, TauCeti.robinHood_apply_left u hji]
      nlinarith
    have hdiff_nn : 0 ≤ u i + u j - 2 * Real.sqrt (v i * v j) := by
      rw [← hsum_ij, show v i + v j - 2 * Real.sqrt (v i * v j) =
          (Real.sqrt (v i) - Real.sqrt (v j)) ^ 2 by
        rw [sub_sq, Real.sq_sqrt hvi, Real.sq_sqrt hvj, Real.sqrt_mul hvi]; ring]
      exact sq_nonneg _
    rw [hsum_ij]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (convexOn_Ici_add_sub_le hG_conv (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_le) (by norm_num)) hdiff_nn)
      (by norm_num)) (by norm_num)
  linarith

private lemma robinHood_nonneg {n : ℕ} {u v : Fin n → ℝ}
    (hstep : TauCeti.IsMonotoneRobinHoodStep u v) (hu0 : ∀ k, 0 ≤ u k) (k : Fin n) : 0 ≤ v k := by
  rcases TauCeti.isMonotoneRobinHoodStep_iff.mp hstep with ⟨_, _, i, j, δ, hij, hδ, hδ', rfl⟩
  by_cases hkj : k = j
  · rw [hkj, TauCeti.robinHood_apply_left u hij.ne']; linarith [hu0 i]
  · by_cases hki : k = i
    · rw [hki, TauCeti.robinHood_apply_right u hij.ne']; linarith [hu0 i]
    · rw [TauCeti.robinHood_apply_of_ne u hkj hki]; exact hu0 k

/-- **Eaton's Rademacher majorization comparison (1970)**: if `(fun i ↦ b i ^ 2)` is majorized by
`(fun i ↦ a i ^ 2)`, `ξ : Fin n → Ω → ℝ` are mutually independent Rademacher variables, and
`f : ℝ → ℝ` is even, `C²` on `ℝ`, with convex second derivative `iteratedDeriv 2 f`, then
`∫ ω, f (∑ i : Fin n, a i * ξ i ω) ∂P ≤ ∫ ω, f (∑ i : Fin n, b i * ξ i ω) ∂P`. -/
theorem integral_sum_mul_rademacher_le_of_majorizedBy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {a b : Fin n → ℝ}
    (hmaj : TauCeti.MajorizedBy (fun i ↦ b i ^ 2) (fun i ↦ a i ^ 2))
    {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P)
    {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ∫ ω, f (∑ i : Fin n, a i * ξ i ω) ∂P ≤ ∫ ω, f (∑ i : Fin n, b i * ξ i ω) ∂P := by
  rw [integral_sum_mul_rademacher_eq_sum_bool a hindep hξ hf.continuous,
    integral_sum_mul_rademacher_eq_sum_bool b hindep hξ hf.continuous]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set a2 : Fin n → ℝ := fun i ↦ a i ^ 2; set b2 : Fin n → ℝ := fun i ↦ b i ^ 2
  obtain ⟨σa, hσa⟩ := TauCeti.exists_perm_incSort a2
  obtain ⟨σb, hσb⟩ := TauCeti.exists_perm_incSort b2
  have hrew : ∀ (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
      TauCeti.incSort (fun i ↦ c i ^ 2) = (fun i ↦ c i ^ 2) ∘ σ →
      ∑ ε : Fin n → Bool, f (∑ i : Fin n, c i * radSign (ε i)) = ∑ ε : Fin n → Bool,
        f (∑ i : Fin n, Real.sqrt (TauCeti.incSort (fun i ↦ c i ^ 2) i) * radSign (ε i)) :=
    fun c σ hσ ↦ by
      have heq : ∀ i, Real.sqrt (TauCeti.incSort (fun i ↦ c i ^ 2) i) = |c (σ i)| := fun i ↦ by
        rw [hσ, Function.comp_apply]; exact Real.sqrt_sq_eq_abs _
      have h1 := sum_radSign_abs f (c ∘ σ); have h2 := sum_radSign_comp_perm f c σ
      dsimp only [Function.comp_apply] at h1 h2; simp_rw [heq]; rw [← h1, h2]
  rw [hrew a σa hσa, hrew b σb hσb]
  obtain ⟨m, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_monotone_robinHood_chain_of_majorizedBy (TauCeti.incSort_monotone b2)
      (TauCeti.incSort_monotone a2)
      (by rw [hσb, hσa]; exact (hmaj.comp_perm_left σb).comp_perm_right σa)
  have hchain : ∀ k : ℕ, (hk : k ≤ m) → (∀ i, 0 ≤ u ⟨k, Nat.lt_succ_of_le hk⟩ i) ∧
      ∑ ε : Fin n → Bool, f (∑ i : Fin n, Real.sqrt (u 0 i) * radSign (ε i)) ≤
        ∑ ε : Fin n → Bool,
          f (∑ i : Fin n, Real.sqrt (u ⟨k, Nat.lt_succ_of_le hk⟩ i) * radSign (ε i)) := by
    intro k hk; induction k with
    | zero => refine ⟨fun i ↦ ?_, le_rfl⟩; change 0 ≤ u 0 i; rw [hu0, hσa]; exact sq_nonneg _
    | succ k ih =>
      obtain ⟨ih_nn, ih_le⟩ := ih (Nat.le_of_succ_le hk)
      have hst : TauCeti.IsMonotoneRobinHoodStep (u ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩)
          (u ⟨k + 1, Nat.lt_succ_of_le hk⟩) := hustep ⟨k, hk⟩
      exact ⟨fun i ↦ robinHood_nonneg hst ih_nn i,
        ih_le.trans (sum_radSign_robinHood_step_le hst ih_nn heven hf hconv)⟩
  have hres := (hchain m le_rfl).2
  rwa [hu0, show (⟨m, Nat.lt_succ_of_le le_rfl⟩ : Fin (m + 1)) = Fin.last m from rfl, hulast]
    at hres

private lemma card_fin_filter_val_lt {M k : ℕ} (hk : k ≤ M) :
    #(Finset.univ.filter fun i : Fin M ↦ i.val < k) = k := by
  have hbij : (Finset.univ.filter fun i : Fin M ↦ i.val < k) = Finset.univ.map (Fin.castLEEmb hk) :=
    Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma majorizedBy_const_div_card {M : ℕ} (hM : 0 < M) (x : Fin M → ℝ) :
    TauCeti.MajorizedBy (fun _ : Fin M ↦ (∑ j : Fin M, x j) / M) x := by
  set avg : ℝ := (∑ j : Fin M, x j) / M
  have hsum : ∑ _ : Fin M, avg = ∑ j : Fin M, x j := by
    simp only [sum_const, card_fin, nsmul_eq_mul, avg]; field_simp [(Nat.cast_pos.mpr hM).ne']
  refine TauCeti.majorizedBy_def.mpr ⟨TauCeti.weaklySupermajorizedBy_def.mpr fun k ↦ ?_, hsum⟩
  rw [TauCeti.incSort_eq_self_of_monotone monotone_const]
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · rcases le_or_gt M k with hMk | hkM
    · rw [TauCeti.prefixSum_of_le hMk, TauCeti.prefixSum_of_le hMk, TauCeti.sum_incSort, hsum]
    · have hkM' : k ≤ M := hkM.le; set t : ℝ := TauCeti.incSort x ⟨k, hkM⟩
      have hcard := card_fin_filter_val_lt hkM'
      have hle_t : TauCeti.prefixSum k (TauCeti.incSort x) ≤ (k : ℝ) * t := by
        rw [TauCeti.prefixSum_def]; exact (Finset.sum_le_card_nsmul _ _ t fun i hi ↦
          TauCeti.incSort_monotone x (Fin.le_def.mpr (Finset.mem_filter.mp hi).2.le)).trans_eq
          (by rw [hcard, nsmul_eq_mul])
      have ht_le : ((M - k : ℕ) : ℝ) * t ≤
          (∑ j : Fin M, TauCeti.incSort x j) - TauCeti.prefixSum k (TauCeti.incSort x) := by
        rw [TauCeti.prefixSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin M ↦ i.val < k) (TauCeti.incSort x), add_sub_cancel_left]
        refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ t fun i hi ↦ TauCeti.incSort_monotone x
          (Fin.le_def.mpr (not_lt.mp (Finset.mem_filter.mp hi).2)))
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin M))) (p := fun i : Fin M ↦ i.val < k)
        rw [Finset.card_univ, Fintype.card_fin, hcard] at htot
        rw [show #(Finset.univ.filter fun i : Fin M ↦ ¬i.val < k) = M - k by omega, nsmul_eq_mul]
      have hM_mul : (M : ℝ) * TauCeti.prefixSum k (TauCeti.incSort x) ≤
          (k : ℝ) * ∑ j : Fin M, x j := by
        rw [TauCeti.sum_incSort] at ht_le
        have h1 := mul_le_mul_of_nonneg_left hle_t (Nat.cast_nonneg (M - k))
        have h2 := mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg k)
        rw [Nat.cast_sub hkM'] at h1 h2; linarith
      rw [show TauCeti.prefixSum k (fun _ : Fin M ↦ avg) = (k : ℝ) * avg by
        rw [TauCeti.prefixSum_def, Finset.sum_const, hcard, nsmul_eq_mul]]
      dsimp only [avg]; rw [mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr hM), mul_comm _ (M : ℝ)]
      exact hM_mul

/-- **Padded equal-weight Rademacher majorization comparison (`Fin n` version)**: for `n ≤ M` with
`0 < M`, comparing `a : Fin n → ℝ` against the uniform equal-weight tuple of length `M` with the
same sum of squares `∑ i, a i ^ 2`. -/
theorem integral_sum_mul_rademacher_le_padded_equal_weight
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {n M : ℕ} (hnM : n ≤ M) (hM : 0 < M) (a : Fin n → ℝ)
    {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P)
    {η : Fin M → Ω' → ℝ} (hindep' : iIndepFun η P')
    (hη : ∀ j, HasLaw (η j) TauCeti.Probability.rademacherMeasure P')
    {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ∫ ω, f (∑ i : Fin n, a i * ξ i ω) ∂P ≤
      ∫ ω', f (Real.sqrt ((∑ i : Fin n, a i ^ 2) / M) * ∑ j : Fin M, η j ω') ∂P' := by
  let aPad : Fin M → ℝ := fun j ↦ if h : j.val < n then a ⟨j.val, h⟩ else 0
  let bConst : Fin M → ℝ := fun _ ↦ Real.sqrt ((∑ i : Fin n, a i ^ 2) / M)
  have hsum_pad : ∀ (g : Fin n → ℝ) (y : Fin M → ℝ), (∀ i : Fin n, y (Fin.castLE hnM i) = g i) →
      ∑ j : Fin M, aPad j * y j = ∑ i : Fin n, a i * g i := fun g y hy ↦ by
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬j.val < n), aPad j * y j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [aPad, (Finset.mem_filter.mp hj).2]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M))
      (fun j : Fin M ↦ j.val < n) (fun j ↦ aPad j * y j), hzero, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨Fin.castLE hnM i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      fun j hj ↦ ?_
    have hj_lt : j.val < n := (Finset.mem_filter.mp hj).2
    rw [← hy ⟨j.val, hj_lt⟩, show Fin.castLE hnM ⟨j.val, hj_lt⟩ = j from Fin.ext rfl]
    simp [aPad, hj_lt]
  have hsum_sq : ∑ j : Fin M, aPad j ^ 2 = ∑ i : Fin n, a i ^ 2 := by
    simpa only [sq] using hsum_pad a aPad fun i ↦ by simp [aPad, i.isLt]
  have hmaj : TauCeti.MajorizedBy (fun j ↦ bConst j ^ 2) (fun j ↦ aPad j ^ 2) := by
    have hb2 : (fun j : Fin M ↦ bConst j ^ 2) = fun _ ↦ (∑ j : Fin M, aPad j ^ 2) / M := by
      ext _; rw [hsum_sq]
      exact Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M))
    exact hb2 ▸ majorizedBy_const_div_card hM (fun j ↦ aPad j ^ 2)
  have heq_LHS : ∫ ω, f (∑ i : Fin n, a i * ξ i ω) ∂P =
      ∫ ω', f (∑ j : Fin M, aPad j * η j ω') ∂P' := by
    simp_rw [fun ω' ↦ hsum_pad (fun i ↦ η (Fin.castLE hnM i) ω') (fun j ↦ η j ω') fun _ ↦ rfl]
    rw [integral_sum_mul_rademacher_eq_sum_bool a hindep hξ hf.continuous,
      integral_sum_mul_rademacher_eq_sum_bool a (hindep'.precomp (Fin.castLE_injective hnM))
        (fun i ↦ hη (Fin.castLE hnM i)) hf.continuous]
  rw [heq_LHS]; simpa only [bConst, ← Finset.mul_sum] using
    integral_sum_mul_rademacher_le_of_majorizedBy hmaj hindep' hη heven hf hconv

/-- **Padded equal-weight Rademacher majorization comparison (`Fintype ι` version)**. -/
theorem integral_fintype_sum_mul_rademacher_le_padded_equal_weight
    {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {M : ℕ} (hM_card : Fintype.card ι ≤ M) (hM : 0 < M)
    (a : ι → ℝ) {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) {η : Fin M → Ω' → ℝ}
    (hindep' : iIndepFun η P') (hη : ∀ j, HasLaw (η j) TauCeti.Probability.rademacherMeasure P')
    {f : ℝ → ℝ} (heven : Function.Even f) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ∫ ω, f (∑ i : ι, a i * ξ i ω) ∂P ≤
      ∫ ω', f (Real.sqrt ((∑ i : ι, a i ^ 2) / M) * ∑ j : Fin M, η j ω') ∂P' := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  simp_rw [← e.sum_comp fun i ↦ a i * ξ i _, ← e.sum_comp fun i ↦ a i ^ 2]
  exact integral_sum_mul_rademacher_le_padded_equal_weight hM_card hM (a ∘ e)
    (hindep.precomp e.injective) (fun k ↦ hξ (e k)) hindep' hη heven hf hconv

end RademacherMajorization

/-! ### 3. Eaton's (1970) Product Hyperbolic-Cosine Inequality -/

section EatonCosh

private lemma even_contDiff_convex_cosh_mul (lam : ℝ) :
    Function.Even (fun t : ℝ ↦ Real.cosh (lam * t)) ∧
      ContDiff ℝ 2 (fun t : ℝ ↦ Real.cosh (lam * t)) ∧
      ConvexOn ℝ Set.univ (iteratedDeriv 2 (fun t : ℝ ↦ Real.cosh (lam * t))) := by
  have hd_c : ∀ c t : ℝ, HasDerivAt (fun x ↦ c * Real.cosh (lam * x))
      (c * lam * Real.sinh (lam * t)) t := fun c t ↦ (((Real.hasDerivAt_cosh (lam * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul lam)).const_mul c).congr_deriv (by ring)
  have hd_s : ∀ c t : ℝ, HasDerivAt (fun x ↦ c * Real.sinh (lam * x))
      (c * lam * Real.cosh (lam * t)) t := fun c t ↦ (((Real.hasDerivAt_sinh (lam * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul lam)).const_mul c).congr_deriv (by ring)
  have hd1 : deriv (fun t : ℝ ↦ Real.cosh (lam * t)) = fun t ↦ (1 * lam) * Real.sinh (lam * t) :=
    funext fun t ↦ by simpa using (hd_c 1 t).deriv
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ Real.cosh (lam * t)) =
      fun t : ℝ ↦ lam ^ 2 * Real.cosh (lam * t) := funext fun t ↦ by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, (hd_s (1 * lam) t).deriv]; ring
  have hd3 : deriv (fun t : ℝ ↦ lam ^ 2 * Real.cosh (lam * t)) =
      fun t ↦ lam ^ 3 * Real.sinh (lam * t) := funext fun t ↦ by rw [(hd_c (lam ^ 2) t).deriv]; ring
  refine ⟨fun t ↦ by dsimp only; rw [mul_neg, Real.cosh_neg],
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).of_le le_top,
    hd2 ▸ convexOn_univ_of_deriv2_nonneg (by fun_prop) (by rw [hd3]; fun_prop) fun t ↦ ?_⟩
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd3,
    (hd_s (lam ^ 3) t).deriv, show lam ^ 3 * lam = lam ^ 4 by ring]
  exact mul_nonneg (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _)
    (Real.cosh_pos _).le

private lemma integral_cosh_sum_rademacher {n : ℕ} (c : Fin n → ℝ) (lam : ℝ) :
    ∫ x : Fin n → ℝ, Real.cosh (lam * ∑ i : Fin n, c i * x i)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      ∏ i : Fin n, Real.cosh (lam * c i) := by
  have hprod : ∀ s : ℝ, (fun x : Fin n → ℝ ↦ Real.exp (s * ∑ i : Fin n, c i * x i)) =
      fun x ↦ ∏ i : Fin n, Real.exp ((s * c i) * x i) := fun s ↦ funext fun x ↦ by
    rw [Finset.mul_sum, Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ by ring_nf
  have hexp : ∀ s : ℝ, ∫ x : Fin n → ℝ, Real.exp (s * ∑ i : Fin n, c i * x i)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      ∏ i : Fin n, Real.cosh (s * c i) := fun s ↦ by
    rw [hprod s, integral_fintype_prod_eq_prod (f := fun i y ↦ Real.exp (s * c i * y))]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simpa [mgf, id_eq] using TauCeti.Probability.mgf_id_rademacherMeasure (s * c i)
  have hint : ∀ s : ℝ, Integrable (fun x : Fin n → ℝ ↦ Real.exp (s * ∑ i : Fin n, c i * x i))
      (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := fun s ↦ by
    rw [hprod s]; exact Integrable.fintype_prod fun i ↦
      TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure (s * c i)
  rw [show (fun x : Fin n → ℝ ↦ Real.cosh (lam * ∑ i : Fin n, c i * x i)) = fun x ↦
      (Real.exp (lam * ∑ i : Fin n, c i * x i) + Real.exp ((-lam) * ∑ i : Fin n, c i * x i)) / 2
      from funext fun x ↦ by rw [Real.cosh_eq, neg_mul],
    integral_div, integral_add (hint lam) (hint (-lam)), hexp lam, hexp (-lam),
    show ∏ i : Fin n, Real.cosh (-lam * c i) = ∏ i : Fin n, Real.cosh (lam * c i) from
      Finset.prod_congr rfl fun i _ ↦ by rw [neg_mul, Real.cosh_neg]]; ring

/-- **Eaton's (1970) product hyperbolic-cosine inequality (`Fin n` version)**. -/
theorem prod_cosh_mul_le_cosh_pow {n : ℕ} (a : Fin n → ℝ) (lam : ℝ) :
    ∏ i : Fin n, Real.cosh (lam * a i) ≤
      Real.cosh (lam * Real.sqrt ((∑ i : Fin n, a i ^ 2) / n)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let P := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
    let ξ : Fin n → (Fin n → ℝ) → ℝ := fun i x ↦ x i
    have hindep : iIndepFun ξ P := iIndepFun_pi fun _ ↦ aemeasurable_id
    have hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P := fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw
    obtain ⟨heven, hcd, hconv⟩ := even_contDiff_convex_cosh_mul lam
    have hcmp := integral_sum_mul_rademacher_le_padded_equal_weight le_rfl hn a
      hindep hξ hindep hξ heven hcd hconv
    have hL := integral_cosh_sum_rademacher a lam
    have hR : ∫ x, Real.cosh (lam * (Real.sqrt ((∑ i : Fin n, a i ^ 2) / n) *
          ∑ j : Fin n, ξ j x)) ∂P =
        Real.cosh (lam * Real.sqrt ((∑ i : Fin n, a i ^ 2) / n)) ^ n := by
      rw [show (fun x : Fin n → ℝ ↦
            Real.cosh (lam * (Real.sqrt ((∑ i : Fin n, a i ^ 2) / n) * ∑ j : Fin n, ξ j x))) =
          fun x ↦ Real.cosh (lam * ∑ j : Fin n, Real.sqrt ((∑ i : Fin n, a i ^ 2) / n) * x j)
        from funext fun x ↦ by congr 2; rw [← Finset.mul_sum],
        integral_cosh_sum_rademacher, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    linarith

/-- **Eaton's (1970) product hyperbolic-cosine inequality (`Finset` version)**. -/
theorem prod_finset_cosh_mul_le_cosh_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (lam : ℝ) :
    ∏ i ∈ s, Real.cosh (lam * a i) ≤
      Real.cosh (lam * Real.sqrt ((∑ i ∈ s, a i ^ 2) / s.card)) ^ s.card := by
  classical
  let e : s ≃ Fin s.card := Finset.equivFin s
  rw [← Finset.prod_coe_sort s fun i ↦ Real.cosh (lam * a i),
    ← Equiv.prod_comp e.symm fun i : s ↦ Real.cosh (lam * a i.val),
    ← Finset.sum_coe_sort s fun i ↦ a i ^ 2, ← Equiv.sum_comp e.symm fun i : s ↦ a i.val ^ 2]
  exact prod_cosh_mul_le_cosh_pow (fun k ↦ a (e.symm k).val) lam

/-- **Eaton's (1970) product hyperbolic-cosine inequality (`Finset.range` version)**. -/
theorem prod_range_cosh_mul_le_cosh_pow (n : ℕ) (a : ℕ → ℝ) (lam : ℝ) :
    ∏ i ∈ Finset.range n, Real.cosh (lam * a i) ≤
      Real.cosh (lam * Real.sqrt ((∑ i ∈ Finset.range n, a i ^ 2) / n)) ^ n := by
  simpa using prod_finset_cosh_mul_le_cosh_pow (Finset.range n) a lam

/-- **Eaton's (1970) product hyperbolic-cosine inequality (`Fintype` version)**. -/
theorem prod_fintype_cosh_mul_le_cosh_pow {ι : Type*} [Fintype ι] (a : ι → ℝ) (lam : ℝ) :
    ∏ i : ι, Real.cosh (lam * a i) ≤
      Real.cosh (lam * Real.sqrt ((∑ i : ι, a i ^ 2) / Fintype.card ι)) ^ Fintype.card ι := by
  simpa using prod_finset_cosh_mul_le_cosh_pow Finset.univ a lam

end EatonCosh

/-! ### 4. Pinelis's (1994) Rademacher-to-Gaussian Comparison -/

section PinelisComparison

/-- Symmetric cubic test function `t ↦ max (t - u) 0 ^ 3 + max (-t - u) 0 ^ 3`. -/
def rademacherSymmetricCubic (u t : ℝ) : ℝ := max (t - u) 0 ^ 3 + max (-t - u) 0 ^ 3

/-- Definitional unfolding of `ProbabilityTheory.rademacherSymmetricCubic`. -/
theorem rademacherSymmetricCubic_def (u : ℝ) :
    rademacherSymmetricCubic u = fun t ↦ max (t - u) 0 ^ 3 + max (-t - u) 0 ^ 3 := by rfl

/-- Evaluation formula for `ProbabilityTheory.rademacherSymmetricCubic`. -/
@[simp, grind =] theorem rademacherSymmetricCubic_apply (u t : ℝ) :
    rademacherSymmetricCubic u t = max (t - u) 0 ^ 3 + max (-t - u) 0 ^ 3 := by rfl

/-- Symmetry of `ProbabilityTheory.rademacherSymmetricCubic` under sign negation. -/
theorem rademacherSymmetricCubic_neg (u t : ℝ) :
    rademacherSymmetricCubic u (-t) = rademacherSymmetricCubic u t := by
  simp only [rademacherSymmetricCubic_apply, neg_neg, add_comm]

/-- `ProbabilityTheory.rademacherSymmetricCubic u` is an even function for every `u : ℝ`. -/
theorem even_rademacherSymmetricCubic (u : ℝ) : Function.Even (rademacherSymmetricCubic u) :=
  rademacherSymmetricCubic_neg u

/-- `ProbabilityTheory.rademacherSymmetricCubic u t` is nonnegative everywhere. -/
theorem rademacherSymmetricCubic_nonneg (u t : ℝ) : 0 ≤ rademacherSymmetricCubic u t := by
  rw [rademacherSymmetricCubic_apply]; positivity

/-- For nonnegative threshold `u ≥ 0`, `rademacherSymmetricCubic u t ≤ |t| ^ 3` for all `t`. -/
theorem rademacherSymmetricCubic_le_abs_pow_three {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    rademacherSymmetricCubic u t ≤ |t| ^ 3 := by
  rw [rademacherSymmetricCubic_apply]; rcases le_total t u with htu | hut
  · rw [max_eq_right (sub_nonpos.mpr htu), zero_pow (by norm_num), zero_add]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [neg_le_abs t]) (abs_nonneg t)) 3
  · rw [max_eq_right (by linarith : -t - u ≤ 0), zero_pow (by norm_num), add_zero]
    exact pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [le_abs_self t]) (abs_nonneg t)) 3

private lemma hasDerivAt_mul_posPart_pow (c : ℝ) (k : ℕ) (hk : 1 ≤ k) (u t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * max (s - u) 0 ^ (k + 1))
      (c * ((k + 1 : ℕ) : ℝ) * max (t - u) 0 ^ k) t := by
  rcases lt_trichotomy t u with htu | rfl | hut
  · rw [max_eq_right (sub_nonpos.mpr htu.le), zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds htu] with s (hs : s < u)
      rw [max_eq_right (sub_nonpos.mpr hs.le), zero_pow (Nat.succ_ne_zero k), mul_zero]
  · rw [sub_self, max_self, zero_pow (by omega), mul_zero,
      hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous fun s : ℝ ↦ |c| * ((k + 1 : ℕ) : ℝ) * |s - t| ^ k := by fun_prop
    have htend : Tendsto (fun s : ℝ ↦ |c| * ((k + 1 : ℕ) : ℝ) * |s - t| ^ k) (𝓝[≠] t) (𝓝 0) :=
      (by simp [sub_self, zero_pow (by omega : k ≠ 0)] :
        |c| * ((k + 1 : ℕ) : ℝ) * |t - t| ^ k = 0) ▸
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) htend
    rw [slope_def_field, sub_self, max_self, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero,
      Real.norm_eq_abs]
    rcases le_or_gt s t with hst | hts
    · rw [max_eq_right (sub_nonpos.mpr hst), zero_pow (Nat.succ_ne_zero k), mul_zero, zero_div,
        abs_zero]; positivity
    · have hpos : 0 < s - t := sub_pos.mpr hts
      rw [max_eq_left hpos.le, pow_succ, show c * ((s - t) ^ k * (s - t)) / (s - t) =
          c * (s - t) ^ k by field_simp [hpos.ne'], abs_mul, abs_pow, abs_of_nonneg hpos.le]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg c)
        (by exact_mod_cast Nat.le_add_left 1 k)) (pow_nonneg hpos.le k)
  · rw [max_eq_left (sub_nonneg.mpr hut.le)]
    have hpow : HasDerivAt (fun s : ℝ ↦ c * (s - u) ^ (k + 1))
        (c * ((k + 1 : ℕ) : ℝ) * (t - u) ^ k) t := by
      simpa using ((((hasDerivAt_id t).sub_const u).pow (k + 1)).const_mul c).congr_deriv
        (by simp; ring)
    exact hpow.congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hut] with s (hs : u < s)
      rw [max_eq_left (sub_nonneg.mpr hs.le)]

private lemma contDiff_posPart_cube (u : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ max (t - u) 0 ^ 3) ∧
      iteratedDeriv 2 (fun t : ℝ ↦ max (t - u) 0 ^ 3) = fun t : ℝ ↦ 6 * max (t - u) 0 := by
  have hd1 : deriv (fun t : ℝ ↦ max (t - u) 0 ^ 3) = fun t ↦ 3 * max (t - u) 0 ^ 2 :=
    funext fun t ↦ by simpa using (hasDerivAt_mul_posPart_pow 1 2 (by norm_num) u t).deriv
  have hd2 : deriv (fun t : ℝ ↦ 3 * max (t - u) 0 ^ 2) = fun t ↦ 6 * max (t - u) 0 :=
    funext fun t ↦ by
      have h := (hasDerivAt_mul_posPart_pow 3 1 le_rfl u t).deriv
      rw [show (3 : ℝ) * ((1 + 1 : ℕ) : ℝ) = 6 by norm_num, pow_one] at h; exact h
  have hcd0 : ContDiff ℝ 0 (fun t : ℝ ↦ 6 * max (t - u) 0) := by rw [contDiff_zero]; fun_prop
  have hcd1 : ContDiff ℝ 1 (fun t : ℝ ↦ 3 * max (t - u) 0 ^ 2) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_cast]
    exact contDiff_succ_iff_deriv.mpr ⟨fun t ↦ by
      simpa using (hasDerivAt_mul_posPart_pow 3 1 le_rfl u t).differentiableAt, by simp, hd2 ▸ hcd0⟩
  have hcd2 : ContDiff ℝ 2 (fun t : ℝ ↦ max (t - u) 0 ^ 3) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) + 1 : ℕ) by norm_cast]
    exact contDiff_succ_iff_deriv.mpr ⟨fun t ↦ by
      simpa using (hasDerivAt_mul_posPart_pow 1 2 (by norm_num) u t).differentiableAt,
      by simp, hd1 ▸ hcd1⟩
  exact ⟨hcd2, funext fun t ↦ by rw [iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2]⟩

/-- `ProbabilityTheory.rademacherSymmetricCubic u` is twice continuously differentiable on `ℝ`. -/
theorem contDiff_rademacherSymmetricCubic (u : ℝ) : ContDiff ℝ 2 (rademacherSymmetricCubic u) := by
  rw [rademacherSymmetricCubic_def]
  exact (contDiff_posPart_cube u).1.add ((contDiff_posPart_cube u).1.comp contDiff_neg)

/-- Second derivative formula for `ProbabilityTheory.rademacherSymmetricCubic u`. -/
theorem iteratedDeriv_two_rademacherSymmetricCubic (u t : ℝ) :
    iteratedDeriv 2 (rademacherSymmetricCubic u) t = 6 * max (t - u) 0 + 6 * max (-t - u) 0 := by
  let φ : ℝ → ℝ := fun x ↦ max (x - u) 0 ^ 3
  have h1 := (contDiff_posPart_cube u).1; have h2 := (contDiff_posPart_cube u).2
  have h1neg : ContDiff ℝ 2 (fun s : ℝ ↦ φ (-s)) := h1.comp contDiff_neg
  change iteratedDeriv 2 (φ + fun s ↦ φ (-s)) t = _
  rw [iteratedDeriv_add h1.contDiffAt h1neg.contDiffAt,
    show iteratedDeriv 2 (fun s : ℝ ↦ φ (-s)) t = 6 * max (-t - u) 0 by
      rw [iteratedDeriv_comp_neg 2 φ t, h2]; simp, h2]

/-- The second derivative of `ProbabilityTheory.rademacherSymmetricCubic u` is convex on `ℝ`. -/
theorem convexOn_iteratedDeriv_two_rademacherSymmetricCubic (u : ℝ) :
    ConvexOn ℝ Set.univ (iteratedDeriv 2 (rademacherSymmetricCubic u)) := by
  rw [show iteratedDeriv 2 (rademacherSymmetricCubic u) =
      fun t : ℝ ↦ 6 * max (t - u) 0 + 6 * max (-t - u) 0 from
    funext (iteratedDeriv_two_rademacherSymmetricCubic u)]
  exact ((ConvexOn.sup ((convexOn_id convex_univ).sub (concaveOn_const u convex_univ))
      (convexOn_const 0 convex_univ)).smul (by norm_num)).add
    ((ConvexOn.sup (((convexOn_id convex_univ).comp_linearMap (-LinearMap.id)).sub
      (concaveOn_const u convex_univ)) (convexOn_const 0 convex_univ)).smul (by norm_num))

private lemma ae_abs_eq_one_of_hasLaw_rademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} (hξ : HasLaw ξ TauCeti.Probability.rademacherMeasure P) :
    ∀ᵐ ω ∂P, |ξ ω| = 1 :=
  (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hξ.map_eq).mono
    fun _ h ↦ h.elim (fun h1 ↦ by simp [h1]) (fun h2 ↦ by simp [h2])

private lemma integrable_pow_sum_mul_rademacher {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (a : ι → ℝ) {ξ : ι → Ω → ℝ}
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) (k : ℕ) :
    Integrable (fun ω ↦ (∑ i : ι, a i * ξ i ω) ^ k) P ∧
      Integrable (fun ω ↦ |∑ i : ι, a i * ξ i ω| ^ k) P := by
  have hS_meas : AEStronglyMeasurable (fun ω ↦ ∑ i : ι, a i * ξ i ω) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hξ i).aemeasurable.aestronglyMeasurable.const_mul _
  have hbound : ∀ᵐ ω ∂P, |∑ i : ι, a i * ξ i ω| ≤ ∑ i : ι, |a i| :=
    (ae_all_iff.mpr fun i ↦ ae_abs_eq_one_of_hasLaw_rademacher (hξ i)).mono fun ω hω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, hω i, mul_one]
  refine ⟨Integrable.of_bound (hS_meas.pow k) ((∑ i : ι, |a i|) ^ k)
      (hbound.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hω k),
    Integrable.of_bound ((continuous_abs.comp_aestronglyMeasurable hS_meas).pow k)
      ((∑ i : ι, |a i|) ^ k) (hbound.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω k)⟩

private lemma integrable_comp_cont_of_hasLaw_rademacher {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (a : ι → ℝ)
    {ξ : ι → Ω → ℝ} (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun ω ↦ f (∑ i : ι, a i * ξ i ω)) P := by
  have hbound : ∀ᵐ ω ∂P, |∑ i : ι, a i * ξ i ω| ≤ ∑ i : ι, |a i| :=
    (ae_all_iff.mpr fun i ↦ ae_abs_eq_one_of_hasLaw_rademacher (hξ i)).mono fun ω hω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, hω i, mul_one]
  have hS_aem : AEMeasurable (fun ω ↦ ∑ i : ι, a i * ξ i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hξ i).aemeasurable.const_mul (a i)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(∑ i : ι, |a i|)) (b := ∑ i : ι, |a i|)).bddAbove_image
    hf.norm.continuousOn
  exact Integrable.of_bound (hf.measurable.comp_aemeasurable hS_aem).aestronglyMeasurable M
    (hbound.mono fun ω hω ↦ hM ⟨_, abs_le.mp hω, rfl⟩)

private lemma integrable_pow_sum_infinitePi_rademacher
    {P₀ : Measure (ℕ → ℝ)} [IsProbabilityMeasure P₀] {η : ℕ → (ℕ → ℝ) → ℝ}
    (hη : ∀ j, HasLaw (η j) TauCeti.Probability.rademacherMeasure P₀)
    (hη_meas : ∀ j, Measurable (η j)) (s : Finset ℕ) (k : ℕ) :
    Integrable (fun ω₀ ↦ (∑ j ∈ s, η j ω₀) ^ k) P₀ := by
  have hsum_meas : Measurable (fun ω₀ ↦ ∑ j ∈ s, η j ω₀) :=
    Finset.measurable_sum s fun j _ ↦ hη_meas j
  have hae : ∀ᵐ ω₀ ∂P₀, ∀ j ∈ s, |η j ω₀| = 1 :=
    (ae_all_iff.mpr fun j : s ↦ ae_abs_eq_one_of_hasLaw_rademacher (hη j.val)).mono
      fun ω₀ hω₀ j hj ↦ hω₀ ⟨j, hj⟩
  refine Integrable.of_bound (hsum_meas.pow_const k).aestronglyMeasurable ((s.card : ℝ) ^ k)
    (hae.mono fun ω₀ hω₀ ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq <| by
    rw [Finset.sum_congr rfl fun j hj ↦ hω₀ j hj, Finset.sum_const, nsmul_eq_mul, mul_one]) k

private lemma integral_sum_rademacher_sq_and_pow_four
    {P₀ : Measure (ℕ → ℝ)} [IsProbabilityMeasure P₀] {η : ℕ → (ℕ → ℝ) → ℝ}
    (hindep : iIndepFun η P₀) (hη : ∀ j, HasLaw (η j) TauCeti.Probability.rademacherMeasure P₀)
    (hη_meas : ∀ j, Measurable (η j)) (s : Finset ℕ) :
    ∫ ω₀, (∑ j ∈ s, η j ω₀) ^ 2 ∂P₀ = s.card ∧
      ∫ ω₀, (∑ j ∈ s, η j ω₀) ^ 4 ∂P₀ ≤ 3 * (s.card : ℝ) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    obtain ⟨ih2, ih4⟩ := ih
    let U : (ℕ → ℝ) → ℝ := fun ω₀ ↦ ∑ k ∈ s, η k ω₀
    let V : (ℕ → ℝ) → ℝ := η j
    have hUV : U ⟂ᵢ[P₀] V := by
      have h0 := hindep.indepFun_finsetSum_of_notMem hη_meas hj
      rwa [show (∑ k ∈ s, η k) = U from funext fun ω₀ ↦ Finset.sum_apply ω₀ s η] at h0
    have hU_meas : Measurable U := Finset.measurable_sum s fun k _ ↦ hη_meas k
    have hU_int := fun m ↦ integrable_pow_sum_infinitePi_rademacher hη hη_meas s m
    have hV_int : ∀ m : ℕ, Integrable (fun ω₀ ↦ V ω₀ ^ m) P₀ := fun m ↦ by
      simpa [V] using integrable_pow_sum_infinitePi_rademacher hη hη_meas {j} m
    have hV_mom : ∀ m : ℕ, ∫ ω₀, V ω₀ ^ m ∂P₀ = if Even m then 1 else 0 := fun m ↦ by
      simpa [V, TauCeti.Probability.integral_pow_rademacherMeasure m] using
        (hη j).integral_comp (f := fun x : ℝ ↦ x ^ m) (by fun_prop)
    have hcross : ∀ p q : ℕ, Integrable (fun ω₀ ↦ U ω₀ ^ p * V ω₀ ^ q) P₀ ∧
        ∫ ω₀, U ω₀ ^ p * V ω₀ ^ q ∂P₀ = (∫ ω₀, U ω₀ ^ p ∂P₀) * ∫ ω₀, V ω₀ ^ q ∂P₀ :=
      fun p q ↦ let hind : (fun ω₀ ↦ U ω₀ ^ p) ⟂ᵢ[P₀] (fun ω₀ ↦ V ω₀ ^ q) :=
          hUV.comp (measurable_id.pow_const p) (measurable_id.pow_const q)
        ⟨hind.integrable_mul (hU_int p) (hV_int q), hind.integral_fun_mul_eq_mul_integral
          (hU_meas.pow_const p).aestronglyMeasurable ((hη_meas j).pow_const q).aestronglyMeasurable⟩
    have h11 := hcross 1 1; have h31 := hcross 3 1; have h22 := hcross 2 2; have h13 := hcross 1 3
    simp only [pow_one] at h11 h31 h13
    have hV1 : ∫ ω₀, V ω₀ ∂P₀ = 0 := by simpa using hV_mom 1
    refine ⟨?_, ?_⟩
    · rw [show (fun ω₀ ↦ (∑ k ∈ insert j s, η k ω₀) ^ 2) =
          fun ω₀ ↦ U ω₀ ^ 2 + 2 * (U ω₀ * V ω₀) + V ω₀ ^ 2 from
        funext fun ω₀ ↦ by rw [Finset.sum_insert hj]; dsimp only [U, V]; ring,
        integral_add ((hU_int 2).fun_add (h11.1.const_mul 2)) (hV_int 2),
        integral_add (hU_int 2) (h11.1.const_mul 2), integral_const_mul,
        h11.2, ih2, hV1, hV_mom 2, Finset.card_insert_of_notMem hj]; simp
    · rw [show (fun ω₀ ↦ (∑ k ∈ insert j s, η k ω₀) ^ 4) = fun ω₀ ↦ U ω₀ ^ 4 +
          4 * (U ω₀ ^ 3 * V ω₀) + 6 * (U ω₀ ^ 2 * V ω₀ ^ 2) + 4 * (U ω₀ * V ω₀ ^ 3) + V ω₀ ^ 4
          from funext fun ω₀ ↦ by rw [Finset.sum_insert hj]; dsimp only [U, V]; ring,
        integral_add ((((hU_int 4).fun_add (h31.1.const_mul 4)).fun_add
          (h22.1.const_mul 6)).fun_add (h13.1.const_mul 4)) (hV_int 4),
        integral_add (((hU_int 4).fun_add (h31.1.const_mul 4)).fun_add
          (h22.1.const_mul 6)) (h13.1.const_mul 4),
        integral_add ((hU_int 4).fun_add (h31.1.const_mul 4)) (h22.1.const_mul 6),
        integral_add (hU_int 4) (h31.1.const_mul 4), integral_const_mul, integral_const_mul,
        integral_const_mul, h31.2, h22.2, h13.2, ih2, hV1, hV_mom 2, hV_mom 3, hV_mom 4,
        Finset.card_insert_of_notMem hj]
      simp only [even_two, ↓reduceIte, mul_one, show ¬Even 3 by decide, mul_zero,
        show Even 4 by decide, Nat.cast_add, Nat.cast_one]; linarith [ih4]

private lemma integrable_of_nonneg_le_abs_pow_three {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hX4 : Integrable (fun ω ↦ X ω ^ 4) μ) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ t, 0 ≤ g t) (hg_le : ∀ t, g t ≤ |t| ^ 3) : Integrable (fun ω ↦ g (X ω)) μ := by
  refine ((integrable_const (1 : ℝ)).fun_add hX4).mono'
    (hg_cont.measurable.comp_aemeasurable hX).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hg_nn _)]
  have h4nn : 0 ≤ X ω ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _
  rcases le_or_gt |X ω| 1 with h1 | h1
  · linarith [hg_le (X ω), pow_le_one₀ (abs_nonneg _) h1 (n := 3)]
  · have hle : |X ω| ^ 3 ≤ X ω ^ 4 := by
      have h := pow_le_pow_right₀ h1.le (by norm_num : 3 ≤ 4)
      rwa [show |X ω| ^ 4 = X ω ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]] at h
    linarith [hg_le (X ω)]

private lemma integrable_bcf_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (gL : ℝ →ᵇ ℝ) {X : Ω → ℝ} (hX : AEMeasurable X μ) :
    Integrable (fun ω ↦ gL (X ω)) μ :=
  Integrable.of_bound (gL.continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable ‖gL‖
    (ae_of_all _ fun ω ↦ gL.norm_coe_le_norm (X ω))

private lemma integrable_pow_four_gaussianReal (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z ^ 4) (gaussianReal 0 v) :=
  ((memLp_id_gaussianReal (μ := 0) (v := v) (4 : ℝ≥0)).integrable_norm_rpow (by norm_num)
    (by simp)).congr (ae_of_all _ fun z ↦ by
      dsimp only [id_eq]
      rw [Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_ofNat]; norm_cast
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs])

private lemma tendsto_integral_of_tendstoInDistribution_pow_four
    {Ω₀ Ω' : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω₀ → ℝ} {Z : Ω' → ℝ} (htend : TendstoInDistribution W atTop Z (fun _ ↦ P₀) P')
    {B : ℝ} (hW4_int : ∀ M, Integrable (fun ω₀ ↦ W M ω₀ ^ 4) P₀)
    (hW4_le : ∀ᶠ M in atTop, ∫ ω₀, W M ω₀ ^ 4 ∂P₀ ≤ B)
    (hZ4_int : Integrable (fun ω' ↦ Z ω' ^ 4) P')
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) (hg_le : ∀ t, g t ≤ |t| ^ 3) :
    Tendsto (fun M ↦ ∫ ω₀, g (W M ω₀) ∂P₀) atTop (𝓝 (∫ ω', g (Z ω') ∂P')) := by
  have hB_nn : 0 ≤ B := by
    obtain ⟨M, hM⟩ := hW4_le.exists; exact (integral_nonneg fun _ ↦ by positivity).trans hM
  have hg_int_W := fun M ↦ integrable_of_nonneg_le_abs_pow_three (htend.forall_aemeasurable M)
    (hW4_int M) hg_cont hg_nn hg_le
  have hg_int_Z := integrable_of_nonneg_le_abs_pow_three htend.aemeasurable_limit
    hZ4_int hg_cont hg_nn hg_le
  rw [Metric.tendsto_atTop]; intro ε hε
  set Z4 : ℝ := ∫ ω', Z ω' ^ 4 ∂P'; have hZ4_nn : 0 ≤ Z4 := integral_nonneg fun _ ↦ by positivity
  set L : ℝ := (3 * (max B Z4 + 1)) / ε; have hL_pos : 0 < L := by positivity
  have hL3 : (0 : ℝ) ≤ L ^ 3 := by positivity
  let gL : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun t ↦ min (g t) (L ^ 3), hg_cont.min continuous_const⟩ (L ^ 3) fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [le_min (hg_nn x) hL3, min_le_right (g y) (L ^ 3)],
        by linarith [le_min (hg_nn y) hL3, min_le_right (g x) (L ^ 3)]⟩
  have hgL_bound : ∀ t, 0 ≤ g t - gL t ∧ g t - gL t ≤ t ^ 4 / L := fun t ↦ by
    change 0 ≤ g t - min (g t) (L ^ 3) ∧ g t - min (g t) (L ^ 3) ≤ t ^ 4 / L
    refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
    rcases le_or_gt (g t) (L ^ 3) with hle | hlt
    · rw [min_eq_left hle, sub_self]; positivity
    · have hL_lt : L < |t| := by
        by_contra hnot
        exact (hlt.trans_le (hg_le t)).not_ge (pow_le_pow_left₀ (abs_nonneg _) (not_lt.mp hnot) 3)
      calc g t - min (g t) (L ^ 3) ≤ g t := sub_le_self _ (le_min (hg_nn t) (by positivity))
        _ ≤ |t| ^ 3 := hg_le t
        _ ≤ |t| ^ 3 * (|t| / L) :=
            le_mul_of_one_le_right (by positivity) ((one_le_div hL_pos).mpr hL_lt.le)
        _ = t ^ 4 / L := by rw [mul_div_assoc', show |t| ^ 3 * |t| = |t| ^ 4 by ring,
            show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hbcf := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    htend.forall_aemeasurable htend.aemeasurable_limit).mp htend gL
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (hW4_le.and ((Metric.tendsto_nhds.mp hbcf) (ε / 3) (by positivity)))
  refine ⟨M₀, fun M hM ↦ ?_⟩; obtain ⟨hW4_M, hbcf_M⟩ := hM₀ M hM; rw [Real.dist_eq] at hbcf_M ⊢
  have herr_W : |∫ ω₀, g (W M ω₀) ∂P₀ - ∫ ω₀, gL (W M ω₀) ∂P₀| ≤ B / L := by
    rw [← integral_sub (hg_int_W M) (integrable_bcf_comp gL (htend.forall_aemeasurable M)),
      abs_of_nonneg (integral_nonneg fun ω₀ ↦ (hgL_bound (W M ω₀)).1)]
    exact ((integral_mono ((hg_int_W M).sub (integrable_bcf_comp gL (htend.forall_aemeasurable M)))
      ((hW4_int M).div_const L) fun ω₀ ↦ (hgL_bound _).2).trans_eq (integral_div _ _)).trans
      (div_le_div_of_nonneg_right hW4_M hL_pos.le)
  have herr_Z : |∫ ω', g (Z ω') ∂P' - ∫ ω', gL (Z ω') ∂P'| ≤ Z4 / L := by
    rw [← integral_sub hg_int_Z (integrable_bcf_comp gL htend.aemeasurable_limit),
      abs_of_nonneg (integral_nonneg fun ω' ↦ (hgL_bound (Z ω')).1)]
    exact (integral_mono (hg_int_Z.sub (integrable_bcf_comp gL htend.aemeasurable_limit))
      (hZ4_int.div_const L) fun ω' ↦ (hgL_bound _).2).trans_eq (integral_div _ _)
  have hdiv : ∀ x, x ≤ max B Z4 → x / L < ε / 3 := fun x hx ↦ by
    dsimp only [L]; rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [hx.trans_lt (lt_add_one _)]
  have hBL := hdiv B (le_max_left B Z4); have hZL := hdiv Z4 (le_max_right B Z4)
  have htri := abs_sub_le (∫ ω₀, g (W M ω₀) ∂P₀) (∫ ω₀, gL (W M ω₀) ∂P₀) (∫ ω', g (Z ω') ∂P')
  have htri2 := abs_sub_le (∫ ω₀, gL (W M ω₀) ∂P₀) (∫ ω', gL (Z ω') ∂P') (∫ ω', g (Z ω') ∂P')
  rw [abs_sub_comm (∫ ω', gL (Z ω') ∂P')] at htri2; linarith

private lemma rademacher_sum_symmetry_and_moments {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (a : ι → ℝ) {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) :
    let S : Ω → ℝ := fun ω ↦ ∑ i : ι, a i * ξ i ω
    P.map (-S) = P.map S ∧ ∫ ω, S ω ∂P = 0 ∧
      ∫ ω, S ω ^ 2 ∂P = ∑ i : ι, a i ^ 2 ∧ ∫ ω, S ω ^ 3 ∂P = 0 := by
  have := hindep.isProbabilityMeasure; intro S
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hξ i).aemeasurable.const_mul (a i)
  have hξ_neg_law : ∀ i, HasLaw (fun ω ↦ -ξ i ω) TauCeti.Probability.rademacherMeasure P :=
    fun i ↦ HasLaw.comp ⟨measurable_neg.aemeasurable, TauCeti.Probability.rademacherMeasure_map_neg⟩
      (hξ i)
  have hsum_map : P.map (-S) = P.map S := by
    have hcont : Continuous (fun x : ι → ℝ ↦ ∑ i : ι, a i * x i) := by fun_prop
    have hneg_ind := hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
    rw [show -S = (fun x : ι → ℝ ↦ ∑ i : ι, a i * x i) ∘ (fun ω i ↦ -ξ i ω) from
        funext fun ω ↦ by simp [S, mul_neg, Finset.sum_neg_distrib],
      show S = (fun x : ι → ℝ ↦ ∑ i : ι, a i * x i) ∘ (fun ω i ↦ ξ i ω) from rfl,
      ← hcont.measurable.aemeasurable.map_map_of_aemeasurable
        (hneg_ind.hasLaw_pi hξ_neg_law).aemeasurable,
      ← hcont.measurable.aemeasurable.map_map_of_aemeasurable (hindep.hasLaw_pi hξ).aemeasurable,
      (hneg_ind.hasLaw_pi hξ_neg_law).map_eq, (hindep.hasLaw_pi hξ).map_eq]
  have hmean : ∫ ω, S ω ∂P = 0 := by
    have hm1 := integral_map hS_aem.neg aestronglyMeasurable_id
    have hm2 := integral_map hS_aem aestronglyMeasurable_id; rw [hsum_map] at hm1
    have heq : ∫ ω, -S ω ∂P = ∫ ω, S ω ∂P := by simpa using hm1.symm.trans hm2
    rw [integral_neg] at heq; linarith
  have hmom3 : ∫ ω, S ω ^ 3 ∂P = 0 := by
    have hm1 := integral_map hS_aem.neg (f := fun y : ℝ ↦ y ^ 3) (by fun_prop)
    have hm2 := integral_map hS_aem (f := fun y : ℝ ↦ y ^ 3) (by fun_prop); rw [hsum_map] at hm1
    have heq : ∫ ω, (-S ω) ^ 3 ∂P = ∫ ω, S ω ^ 3 ∂P := by simpa using hm1.symm.trans hm2
    have hneg3 : ∫ ω, (-S ω) ^ 3 ∂P = -∫ ω, S ω ^ 3 ∂P := by
      simp_rw [show ∀ ω, (-S ω) ^ 3 = -(S ω ^ 3) from fun ω ↦ by ring]; exact integral_neg _
    linarith
  have hmom2 : ∫ ω, S ω ^ 2 ∂P = ∑ i : ι, a i ^ 2 := by
    classical
    have hexpand : (fun ω ↦ S ω ^ 2) = fun ω ↦ ∑ i : ι, ∑ j : ι, (a i * a j) * (ξ i ω * ξ j ω) :=
      funext fun ω ↦ by
        dsimp only [S]; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij : ∀ i j : ι, Integrable (fun ω ↦ (a i * a j) * (ξ i ω * ξ j ω)) P := fun i j ↦
      Integrable.of_bound (((hξ i).aemeasurable.mul (hξ j).aemeasurable).const_mul
        (a i * a j)).aestronglyMeasurable |a i * a j|
        (((ae_abs_eq_one_of_hasLaw_rademacher (hξ i)).and
          (ae_abs_eq_one_of_hasLaw_rademacher (hξ j))).mono fun ω ⟨hi, hj⟩ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul (ξ i ω), hi, hj, mul_one, mul_one])
    rw [hexpand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [integral_const_mul, (hindep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
            (hξ i).aemeasurable.aestronglyMeasurable (hξ j).aemeasurable.aestronglyMeasurable,
          (hξ i).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure, zero_mul,
          mul_zero]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp_rw [integral_const_mul, ← sq]
    have hsq : ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ ξ i) ω ∂P = 1 := by
      rw [(hξ i).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)]
      simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]
    dsimp only [Function.comp_apply] at hsq; rw [hsq]; ring
  exact ⟨hsum_map, hmean, hmom2, hmom3⟩

private lemma integral_callPayoff_cube_rademacher_le_gaussianReal_nonneg
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    (a : ι → ℝ) {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P)
    {v : ℝ≥0} (hv : (v : ℝ) = ∑ i : ι, a i ^ 2)
    (hS_symm : P.map (-(fun ω ↦ ∑ i : ι, a i * ξ i ω)) =
      P.map (fun ω ↦ ∑ i : ι, a i * ξ i ω))
    (hS_abs3 : Integrable (fun y : ℝ ↦ |y| ^ 3) (P.map fun ω ↦ ∑ i : ι, a i * ξ i ω))
    (hZ_abs3 : Integrable (fun y : ℝ ↦ |y| ^ 3) (gaussianReal 0 v))
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ y : ℝ, (callPayoff u y) ^ 3 ∂(P.map fun ω ↦ ∑ i : ι, a i * ξ i ω) ≤
      ∫ y : ℝ, (callPayoff u y) ^ 3 ∂gaussianReal 0 v := by
  have := hindep.isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ ∑ i : ι, a i * ξ i ω
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hξ i).aemeasurable.const_mul (a i)
  let g : ℝ → ℝ := rademacherSymmetricCubic u
  have hg_cd : ContDiff ℝ 2 g := contDiff_rademacherSymmetricCubic u
  have hg_main : ∫ ω, g (S ω) ∂P ≤ ∫ z : ℝ, g z ∂gaussianReal 0 v := by
    rcases eq_or_lt_of_le (show 0 ≤ (v : ℝ) from v.coe_nonneg) with hv0 | _
    · have ha0 : ∀ i : ι, a i = 0 := fun i ↦ sq_eq_zero_iff.mp <| le_antisymm
        (by have hle := Finset.single_le_sum (f := fun j ↦ a j ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i); rw [← hv] at hle; linarith) (sq_nonneg _)
      have hS0 : S = fun _ ↦ 0 := funext fun ω ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [ha0 i, zero_mul]
      have hv0' : v = 0 := NNReal.eq hv0.symm
      rw [hv0', gaussianReal_zero_var, integral_dirac, hS0]; simp
    · let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦
        TauCeti.Probability.rademacherMeasure
      let η : ℕ → (ℕ → ℝ) → ℝ := fun j ω₀ ↦ ω₀ j
      have hη_indep : iIndepFun η P₀ :=
        iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
      have hη_law : ∀ j, HasLaw (η j) TauCeti.Probability.rademacherMeasure P₀ := fun j ↦
        ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
      let W : ℕ → (ℕ → ℝ) → ℝ :=
        fun M ω₀ ↦ ∑ j ∈ Finset.range M, (Real.sqrt (v : ℝ) / Real.sqrt M) * η j ω₀
      have hpad : ∀ M : ℕ, max (Fintype.card ι) 1 ≤ M →
          ∫ ω, g (S ω) ∂P ≤ ∫ ω₀, g (W M ω₀) ∂P₀ := fun M hM ↦ by
        have hle := integral_fintype_sum_mul_rademacher_le_padded_equal_weight
          ((le_max_left _ _).trans hM)
          (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hM))
          a hindep hξ (hη_indep.precomp Fin.val_injective) (fun j ↦ hη_law j.val)
          (even_rademacherSymmetricCubic u) hg_cd
          (convexOn_iteratedDeriv_two_rademacherSymmetricCubic u)
        have hrhs : ∀ ω₀, Real.sqrt ((∑ i : ι, a i ^ 2) / M) * ∑ j : Fin M, η j.val ω₀ = W M ω₀ :=
          fun ω₀ ↦ by
            rw [← hv, Real.sqrt_div v.coe_nonneg, Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        simpa only [g, S, hrhs] using hle
      have hc_sq : Tendsto (fun M ↦ ∑ _ ∈ Finset.range M, (Real.sqrt (v : ℝ) / Real.sqrt M) ^ 2)
          atTop (𝓝 (v : ℝ)) := tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow, Real.sq_sqrt v.coe_nonneg,
          Real.sq_sqrt hM_pos.le]; field_simp [hM_pos.ne'])
      have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ (M : ℕ) in atTop,
          ∀ j < M, |Real.sqrt (v : ℝ) / Real.sqrt M| ≤ ε := fun ε hε ↦ by
        have ht_inv : Tendsto (fun M : ℕ ↦ Real.sqrt (v : ℝ) / Real.sqrt M) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
            tendsto_natCast_atTop_atTop)).const_mul (Real.sqrt (v : ℝ))
        filter_upwards [(tendsto_order.mp ht_inv).2 ε hε] with M (hM : _ < ε) j _
        exact (abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).symm ▸ hM.le
      have htend_W : TendstoInDistribution W atTop id (fun _ ↦ P₀) (gaussianReal 0 v) :=
        tendstoInDistribution_sum_mul_of_identDistrib
          (by rw [(hη_law 0).integral_eq, TauCeti.Probability.integral_id_rademacherMeasure])
          (by rw [show (fun ω₀ ↦ η 0 ω₀ ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ η 0 from rfl,
                (hη_law 0).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)]
              simp [TauCeti.Probability.integral_pow_rademacherMeasure 2])
          hη_indep (fun j ↦ ⟨(hη_law j).aemeasurable, (hη_law 0).aemeasurable,
            (hη_law j).map_eq.trans (hη_law 0).map_eq.symm⟩) hc_sq hc_max HasLaw.id
      have hW4_int : ∀ M, Integrable (fun ω₀ ↦ W M ω₀ ^ 4) P₀ := fun M ↦
        ((integrable_pow_sum_infinitePi_rademacher hη_law (fun j ↦ measurable_pi_apply j)
          (Finset.range M) 4).const_mul ((Real.sqrt (v : ℝ) / Real.sqrt M) ^ 4)).congr
          (ae_of_all _ fun ω₀ ↦ by dsimp only [W]; rw [← Finset.mul_sum, mul_pow])
      have hW4_le : ∀ᶠ M in atTop, ∫ ω₀, W M ω₀ ^ 4 ∂P₀ ≤ 3 * (v : ℝ) ^ 2 := by
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
        rw [show (fun ω₀ ↦ W M ω₀ ^ 4) = fun ω₀ ↦
            ((v : ℝ) ^ 2 / (M : ℝ) ^ 2) * (∑ j ∈ Finset.range M, η j ω₀) ^ 4 from funext fun ω₀ ↦
          by dsimp only [W]; rw [← Finset.mul_sum, mul_pow, div_pow,
            show (Real.sqrt (v : ℝ)) ^ 4 = (Real.sqrt (v : ℝ) ^ 2) ^ 2 by ring,
            show (Real.sqrt M) ^ 4 = (Real.sqrt M ^ 2) ^ 2 by ring,
            Real.sq_sqrt v.coe_nonneg, Real.sq_sqrt hM_pos.le], integral_const_mul]
        have hmom4 := (integral_sum_rademacher_sq_and_pow_four hη_indep hη_law
          (fun j ↦ measurable_pi_apply j) (Finset.range M)).2
        rw [Finset.card_range] at hmom4
        calc ((v : ℝ) ^ 2 / (M : ℝ) ^ 2) * ∫ ω₀, (∑ j ∈ Finset.range M, η j ω₀) ^ 4 ∂P₀
            ≤ ((v : ℝ) ^ 2 / (M : ℝ) ^ 2) * (3 * (M : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hmom4 (by positivity)
          _ = 3 * (v : ℝ) ^ 2 := by field_simp [hM_pos.ne']
      exact ge_of_tendsto (tendsto_integral_of_tendstoInDistribution_pow_four htend_W hW4_int hW4_le
        (integrable_pow_four_gaussianReal v) hg_cd.continuous (rademacherSymmetricCubic_nonneg u)
        (rademacherSymmetricCubic_le_abs_pow_three hu))
        (by simpa using eventually_atTop.mpr ⟨max (Fintype.card ι) 1, hpad⟩)
  have hdouble : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], Integrable (fun y : ℝ ↦ |y| ^ 3) μ →
      μ.map (fun y : ℝ ↦ -y) = μ → ∫ y : ℝ, g y ∂μ = 2 * ∫ y : ℝ, (callPayoff u y) ^ 3 ∂μ :=
    fun μ _ hμ hsym ↦ by
      have hc := integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hμ u
      have hcn : Integrable (fun y : ℝ ↦ callPayoff u (-y) ^ 3) μ := by
        have hc' := hc; rw [← hsym] at hc'; exact hc'.comp_measurable measurable_neg
      simp_rw [g, rademacherSymmetricCubic_apply, ← callPayoff_apply]; rw [integral_add hc hcn]
      have hmap := integral_map (μ := μ) measurable_neg.aemeasurable
        (f := fun y : ℝ ↦ (callPayoff u y) ^ 3)
        ((lipschitzWith_one_callPayoff_right u).continuous.pow 3).aestronglyMeasurable
      rw [hsym] at hmap; rw [← hmap]; ring
  have hprob_S : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  have hS_double : ∫ ω, g (S ω) ∂P = 2 * ∫ y : ℝ, (callPayoff u y) ^ 3 ∂(P.map S) := by
    rw [← integral_map hS_aem hg_cd.continuous.aestronglyMeasurable]
    exact hdouble (P.map S) hS_abs3 (by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hS_aem]; exact hS_symm)
  have hZ_double := hdouble (gaussianReal 0 v) hZ_abs3
    (by simpa using gaussianReal_map_neg (μ := 0) (v := v))
  linarith

private lemma integral_sub_cube_of_moments_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v : ℝ} (hμ : Integrable (fun y : ℝ ↦ |y| ^ 3) μ) (h1 : ∫ y : ℝ, y ∂μ = 0)
    (h2 : ∫ y : ℝ, y ^ 2 ∂μ = v) (h3 : ∫ y : ℝ, y ^ 3 ∂μ = 0) (u : ℝ) :
    Integrable (fun y : ℝ ↦ (y - u) ^ 3) μ ∧ ∫ y : ℝ, (y - u) ^ 3 ∂μ = -3 * u * v - u ^ 3 := by
  have hp : ∀ k ≤ 3, Integrable (fun y : ℝ ↦ y ^ k) μ :=
    fun k hk ↦ integrable_pow_of_integrable_abs_pow hk hμ
  rw [show (fun y : ℝ ↦ (y - u) ^ 3) = fun y ↦
      y ^ 3 + (-3 * u) * y ^ 2 + (3 * u ^ 2) * y ^ 1 + (-u ^ 3) from funext fun y ↦ by ring]
  refine ⟨(((hp 3 le_rfl).fun_add ((hp 2 (by norm_num)).const_mul _)).fun_add
      ((hp 1 (by norm_num)).const_mul _)).fun_add (integrable_const _), ?_⟩
  rw [integral_add (((hp 3 le_rfl).fun_add ((hp 2 (by norm_num)).const_mul _)).fun_add
      ((hp 1 (by norm_num)).const_mul _)) (integrable_const _),
    integral_add ((hp 3 le_rfl).fun_add ((hp 2 (by norm_num)).const_mul _))
      ((hp 1 (by norm_num)).const_mul _),
    integral_add (hp 3 le_rfl) ((hp 2 (by norm_num)).const_mul _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    show ∫ y : ℝ, y ^ 1 ∂μ = 0 by simpa using h1, h2, h3]; ring

private lemma integral_callPayoff_cube_sub_of_symm {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map (fun y : ℝ ↦ -y) = μ) (hμ : Integrable (fun y : ℝ ↦ |y| ^ 3) μ)
    {u : ℝ} (hint_poly : Integrable (fun y : ℝ ↦ (y - u) ^ 3) μ) :
    ∫ y : ℝ, (callPayoff u y) ^ 3 ∂μ =
      ∫ y : ℝ, (callPayoff (-u) y) ^ 3 ∂μ + ∫ y : ℝ, (y - u) ^ 3 ∂μ := by
  have hint_p : Integrable (fun y : ℝ ↦ max (-y - (-u)) 0 ^ 3) μ := by
    have hc := integrable_callPayoff_pow_of_integrable_abs_pow le_rfl hμ (-u)
    rw [← hsym] at hc; simpa [Function.comp_def, callPayoff_apply] using
      hc.comp_measurable measurable_neg
  have hrew : (fun y : ℝ ↦ (callPayoff u y) ^ 3) =
      fun y ↦ max (-y - (-u)) 0 ^ 3 + (y - u) ^ 3 := funext fun y ↦ by
    rw [callPayoff_apply]; rcases le_total u y with huy | hyu
    · rw [max_eq_left (sub_nonneg.mpr huy), max_eq_right (by linarith), zero_pow (by norm_num),
        zero_add]
    · rw [max_eq_right (sub_nonpos.mpr hyu), max_eq_left (by linarith)]; ring
  rw [hrew, integral_add hint_p hint_poly]; congr 1
  have hmap : ∫ y : ℝ, max (y - (-u)) 0 ^ 3 ∂(μ.map fun x : ℝ ↦ -x) =
      ∫ y : ℝ, max (-y - (-u)) 0 ^ 3 ∂μ := integral_map measurable_neg.aemeasurable (by fun_prop)
  rw [← hmap, hsym]; simp [callPayoff_apply]

/-- **Pinelis's (1994, Corollary 2.7) fourth-order convex-order domination**: for any finite
collection of weights `a : ι → ℝ` and mutually independent Rademacher random variables
`ξ : ι → Ω → ℝ`, the weighted sum `∑ i, a i * ξ i` is dominated in the `4`-convex order
(`IsNConvexOrder 4`) by the centered Gaussian law `gaussianReal 0 v` with `v = ∑ i, a i ^ 2`. -/
theorem isNConvexOrder_four_sum_mul_rademacher_gaussianReal
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    (a : ι → ℝ) {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P)
    {v : ℝ≥0} (hv : (v : ℝ) = ∑ i : ι, a i ^ 2) :
    IsNConvexOrder 4 (P.map (fun ω ↦ ∑ i : ι, a i * ξ i ω)) (gaussianReal 0 v) := by
  have := hindep.isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ ∑ i : ι, a i * ξ i ω
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hξ i).aemeasurable.const_mul (a i)
  have hprob_S : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_aem).mpr inferInstance
  obtain ⟨hS_symm, hS1, hS2, hS3⟩ := rademacher_sum_symmetry_and_moments a hindep hξ
  have hS_abs3 : Integrable (fun y : ℝ ↦ |y| ^ 3) (P.map S) :=
    (integrable_map_measure (by fun_prop) hS_aem).mpr (integrable_pow_sum_mul_rademacher a hξ 3).2
  have hZ_abs3 : Integrable (fun y : ℝ ↦ |y| ^ 3) (gaussianReal 0 v) := by
    simpa [Real.norm_eq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := v) 3).integrable_norm_rpow (by norm_num) (by simp)
  have hZ1 : ∫ y : ℝ, y ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  have hZ2 : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  have hZ3 : ∫ y : ℝ, y ^ 3 ∂gaussianReal 0 v = 0 := by
    simpa [centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
  have hmom_S : ∀ k : ℕ, ∫ y : ℝ, y ^ k ∂(P.map S) = ∫ ω, S ω ^ k ∂P := fun k ↦
    integral_map hS_aem (by fun_prop)
  have hS_m1 : ∫ y : ℝ, y ∂(P.map S) = 0 := by
    simpa only [pow_one] using (hmom_S 1).trans (by simpa only [pow_one] using hS1)
  refine isNConvexOrder_iff.mpr ⟨isWeakNConvexOrder_iff_callPayoff.mpr ⟨by norm_num, hprob_S,
      inferInstance, hS_abs3, hZ_abs3, fun k hk ↦ ?_, fun u ↦ ?_⟩, ?_⟩
  · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk; rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · simpa only [pow_one] using hS_m1.trans hZ1.symm
    · rw [hmom_S 2, hS2, hZ2, hv]
  · rcases le_total 0 u with hu | hu
    · exact integral_callPayoff_cube_rademacher_le_gaussianReal_nonneg
        a hindep hξ hv hS_symm hS_abs3 hZ_abs3 hu
    · have hneg_call := integral_callPayoff_cube_rademacher_le_gaussianReal_nonneg
        a hindep hξ hv hS_symm hS_abs3 hZ_abs3 (neg_nonneg.mpr hu)
      obtain ⟨hSp_int, hSp_eq⟩ := integral_sub_cube_of_moments_zero hS_abs3
        hS_m1 ((hmom_S 2).trans (hS2.trans hv.symm)) ((hmom_S 3).trans hS3) u
      obtain ⟨hZp_int, hZp_eq⟩ := integral_sub_cube_of_moments_zero hZ_abs3 hZ1 hZ2 hZ3 u
      rw [integral_callPayoff_cube_sub_of_symm
          (by rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hS_aem]
              exact hS_symm) hS_abs3 hSp_int,
        integral_callPayoff_cube_sub_of_symm
          (by simpa using gaussianReal_map_neg (μ := 0) (v := v)) hZ_abs3 hZp_int,
        hSp_eq, hZp_eq]; linarith
  · rw [show (4 - 1 : ℕ) = 3 from rfl, hmom_S 3, hS3, hZ3]

/-- **Pinelis's (1994, *Ann. Stat.* Corollary 2.7) Rademacher-to-Gaussian comparison**: for any
finite index type `ι`, real weights `a : ι → ℝ`, mutually independent Rademacher variables
`ξ : ι → Ω → ℝ`, Gaussian variable `Z` with law `gaussianReal 0 v` (`v = ∑ i, a i ^ 2`), and
`f : ℝ → ℝ` with `ContDiff ℝ 2 f`, convex second derivative `iteratedDeriv 2 f`, and
`Integrable (fun ω' ↦ f (Z ω')) P'`, `∫ ω, f (∑ i, a i * ξ i ω) ∂P ≤ ∫ ω', f (Z ω') ∂P'`. -/
theorem integral_rademacher_le_gaussianReal_of_convex_secondDeriv
    {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} (a : ι → ℝ) {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) {v : ℝ≥0}
    (hv : (v : ℝ) = ∑ i : ι, a i ^ 2) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P')
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f))
    (hint : Integrable (fun ω' ↦ f (Z ω')) P') :
    ∫ ω, f (∑ i : ι, a i * ξ i ω) ∂P ≤ ∫ ω', f (Z ω') ∂P' := by
  have := hindep.isProbabilityMeasure; let S : Ω → ℝ := fun ω ↦ ∑ i : ι, a i * ξ i ω
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hξ i).aemeasurable.const_mul (a i)
  have hord := isNConvexOrder_four_sum_mul_rademacher_gaussianReal a hindep hξ hv
  have hf_int_S : Integrable f (P.map S) := (integrable_map_measure
    hf.continuous.aestronglyMeasurable hS_aem).mpr
    (integrable_comp_cont_of_hasLaw_rademacher a hξ hf.continuous)
  have hf_int_Z : Integrable f (gaussianReal 0 v) := by
    rw [← hZ.map_eq]; exact (integrable_map_measure hf.continuous.aestronglyMeasurable
      hZ.aemeasurable).mpr hint
  have hle := ((isNConvexOrder_iff_integral_le_of_contDiff (n := 4) (by norm_num)
    hord.integrable_abs_pow_left hord.integrable_abs_pow_right).mp hord) f hf hconv hf_int_S
    hf_int_Z
  rwa [integral_map hS_aem hf.continuous.aestronglyMeasurable, ← hZ.map_eq,
    integral_map hZ.aemeasurable hf.continuous.aestronglyMeasurable] at hle

/-- **Pinelis's (1994, Corollary 2.7) Rademacher-to-Gaussian comparison (`lintegral` version)**:
for nonnegative `f : ℝ → ℝ` with `ContDiff ℝ 2 f` and `ConvexOn ℝ Set.univ (iteratedDeriv 2 f)`,
the lower-integral comparison holds unconditionally without an integrability hypothesis. -/
theorem lintegral_rademacher_le_gaussianReal_of_convex_secondDeriv
    {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} (a : ι → ℝ) {ξ : ι → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) {v : ℝ≥0}
    (hv : (v : ℝ) = ∑ i : ι, a i ^ 2) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P')
    {f : ℝ → ℝ} (hf_nonneg : ∀ t : ℝ, 0 ≤ f t) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ∫⁻ ω, ENNReal.ofReal (f (∑ i : ι, a i * ξ i ω)) ∂P ≤
      ∫⁻ ω', ENNReal.ofReal (f (Z ω')) ∂P' := by
  have := hindep.isProbabilityMeasure
  by_cases htop : ∫⁻ ω', ENNReal.ofReal (f (Z ω')) ∂P' = ⊤
  · rw [htop]; exact le_top
  · have hZ_fin : HasFiniteIntegral (fun ω' ↦ f (Z ω')) P' := by
      rw [hasFiniteIntegral_iff_eNorm, show (fun ω' ↦ ‖f (Z ω')‖ₑ) = fun ω' ↦
        ENNReal.ofReal (f (Z ω')) from funext fun ω' ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg _)]]
      exact lt_top_iff_ne_top.mpr htop
    have hint_Z : Integrable (fun ω' ↦ f (Z ω')) P' :=
      ⟨(hf.continuous.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable, hZ_fin⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_comp_cont_of_hasLaw_rademacher a hξ
        hf.continuous) (ae_of_all _ fun _ ↦ hf_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_Z (ae_of_all _ fun _ ↦ hf_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (integral_rademacher_le_gaussianReal_of_convex_secondDeriv a hindep hξ hv hZ hf hconv hint_Z)

/-- Specialization of `integral_rademacher_le_gaussianReal_of_convex_secondDeriv` to `Fin n`. -/
theorem integral_fin_rademacher_le_gaussianReal_of_convex_secondDeriv
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {n : ℕ} (a : Fin n → ℝ) {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) {v : ℝ≥0}
    (hv : (v : ℝ) = ∑ i : Fin n, a i ^ 2) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P')
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f))
    (hint : Integrable (fun ω' ↦ f (Z ω')) P') :
    ∫ ω, f (∑ i : Fin n, a i * ξ i ω) ∂P ≤ ∫ ω', f (Z ω') ∂P' :=
  integral_rademacher_le_gaussianReal_of_convex_secondDeriv a hindep hξ hv hZ hf hconv hint

/-- Specialization of `lintegral_rademacher_le_gaussianReal_of_convex_secondDeriv` to `Fin n`. -/
theorem lintegral_fin_rademacher_le_gaussianReal_of_convex_secondDeriv
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {n : ℕ} (a : Fin n → ℝ) {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) {v : ℝ≥0}
    (hv : (v : ℝ) = ∑ i : Fin n, a i ^ 2) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P')
    {f : ℝ → ℝ} (hf_nonneg : ∀ t : ℝ, 0 ≤ f t) (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ∫⁻ ω, ENNReal.ofReal (f (∑ i : Fin n, a i * ξ i ω)) ∂P ≤
      ∫⁻ ω', ENNReal.ofReal (f (Z ω')) ∂P' :=
  lintegral_rademacher_le_gaussianReal_of_convex_secondDeriv a hindep hξ hv hZ hf_nonneg hf hconv

/-- Specialization of `integral_rademacher_le_gaussianReal_of_convex_secondDeriv` to
`Finset.range n`. -/
theorem integral_range_rademacher_le_gaussianReal_of_convex_secondDeriv
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (n : ℕ) (a : ℕ → ℝ) {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i < n, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) {v : ℝ≥0}
    (hv : (v : ℝ) = ∑ i ∈ Finset.range n, a i ^ 2) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 v) P') {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) (hint : Integrable (fun ω' ↦ f (Z ω')) P') :
    ∫ ω, f (∑ i ∈ Finset.range n, a i * ξ i ω) ∂P ≤ ∫ ω', f (Z ω') ∂P' := by
  simp_rw [← Fin.sum_univ_eq_sum_range] at hv ⊢
  exact integral_rademacher_le_gaussianReal_of_convex_secondDeriv (fun i : Fin n ↦ a i.val)
    (hindep.precomp Fin.val_injective) (fun i ↦ hξ i.val i.isLt) hv hZ hf hconv hint

/-- Specialization of `lintegral_rademacher_le_gaussianReal_of_convex_secondDeriv` to
`Finset.range n`. -/
theorem lintegral_range_rademacher_le_gaussianReal_of_convex_secondDeriv
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    (n : ℕ) (a : ℕ → ℝ) {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hξ : ∀ i < n, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) {v : ℝ≥0}
    (hv : (v : ℝ) = ∑ i ∈ Finset.range n, a i ^ 2) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 v) P') {f : ℝ → ℝ} (hf_nonneg : ∀ t : ℝ, 0 ≤ f t)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ (iteratedDeriv 2 f)) :
    ∫⁻ ω, ENNReal.ofReal (f (∑ i ∈ Finset.range n, a i * ξ i ω)) ∂P ≤
      ∫⁻ ω', ENNReal.ofReal (f (Z ω')) ∂P' := by
  simp_rw [← Fin.sum_univ_eq_sum_range] at hv ⊢
  exact lintegral_rademacher_le_gaussianReal_of_convex_secondDeriv (fun i : Fin n ↦ a i.val)
    (hindep.precomp Fin.val_injective) (fun i ↦ hξ i.val i.isLt) hv hZ hf_nonneg hf hconv

end PinelisComparison

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma contDiff_and_iteratedDeriv_two_pow_four :
    ContDiff ℝ 2 (fun t : ℝ ↦ t ^ 4) ∧
      iteratedDeriv 2 (fun t : ℝ ↦ t ^ 4) = fun t : ℝ ↦ 12 * t ^ 2 :=
  ⟨(contDiff_id.pow 4).of_le le_top, funext fun t ↦ by
    simp only [iteratedDeriv_pow]; norm_num [Nat.descFactorial]⟩

private lemma convexOn_univ_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
  convexOn_univ_of_deriv2_nonneg (by fun_prop)
    (by rw [show deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t from
      funext fun t ↦ by simp]; fun_prop) fun t ↦ by
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
        show deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s from funext fun s ↦ by simp,
        show deriv (fun s : ℝ ↦ 2 * s) t = 2 from by simp]; norm_num

private lemma integral_fin2_ones_pow_four :
    ∫ ω : Fin 2 → ℝ, (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * ω i) ^ 4
        ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) = 8 := by
  let P := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let ξ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  have hind : iIndepFun ξ P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hrew := integral_sum_mul_rademacher_eq_sum_bool (n := 2) ![1, 1] hind (fun i ↦
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw)
    (continuous_pow 4)
  change ∫ ω : Fin 2 → ℝ, (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i * ξ i ω) ^ 4 ∂P = 8; rw [hrew]
  let e2 : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun (b0, b1) ↦ ![b0, b1], invFun := fun ε ↦ (ε 0, ε 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ε ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
  simp only [e2, Equiv.coe_fn_mk, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, Fintype.sum_bool, radSign_true, radSign_false]; norm_num

/-- Non-vacuity and strict separation witness on `Fin 2`: for `a = ![0, √2]`, `b = ![1, 1]`,
`v = 2`, and `f(t) = t ^ 4`, all hypotheses of Eaton's majorization comparison and Pinelis's
Gaussian comparison hold jointly, with strict inequalities `4 < 8 < 12`. -/
theorem exists_nontrivial_rademacherComparison_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (ξ : Fin 2 → (Fin 2 → ℝ) → ℝ)
      (a b : Fin 2 → ℝ) (v : ℝ≥0) (f : ℝ → ℝ),
      iIndepFun ξ P ∧ (∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) ∧
      TauCeti.MajorizedBy (fun i ↦ b i ^ 2) (fun i ↦ a i ^ 2) ∧ (v : ℝ) = ∑ i, a i ^ 2 ∧
      Function.Even f ∧ ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ (iteratedDeriv 2 f) ∧
      ∫ ω, f (∑ i, a i * ξ i ω) ∂P < ∫ ω, f (∑ i, b i * ξ i ω) ∂P ∧
      ∫ ω, f (∑ i, b i * ξ i ω) ∂P < ∫ z, f z ∂gaussianReal 0 v := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let ξ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let a : Fin 2 → ℝ := ![0, Real.sqrt 2]; let b : Fin 2 → ℝ := ![1, 1]
  let v : ℝ≥0 := 2; let f : ℝ → ℝ := fun t ↦ t ^ 4
  have hindep : iIndepFun ξ P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P := fun i ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw
  have hv : (v : ℝ) = ∑ i : Fin 2, a i ^ 2 := by
    rw [Fin.sum_univ_two]; dsimp only [a, v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), NNReal.coe_ofNat]
  have hcd := contDiff_and_iteratedDeriv_two_pow_four.1
  have hIntA : ∫ ω, f (∑ i, a i * ξ i ω) ∂P = 4 := by
    rw [integral_sum_mul_rademacher_eq_sum_bool a hindep hξ hcd.continuous]
    have hterm : ∀ ε : Fin 2 → Bool, f (∑ i : Fin 2, a i * radSign (ε i)) = 4 := fun ε ↦ by
      rw [Fin.sum_univ_two]; dsimp [f, a]
      rw [zero_mul, zero_add, mul_pow, show radSign (ε 1) ^ 4 = (radSign (ε 1) ^ 2) ^ 2 by ring,
        radSign_sq, one_pow, mul_one, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    dsimp only [f] at hterm ⊢; simp only [hterm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num
  have hIntG : ∫ z, f z ∂gaussianReal 0 v = 12 := by
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    simp only [sub_zero] at h; rw [h]; dsimp only [v]; norm_num
  refine ⟨P, ξ, a, b, v, f, hindep, hξ,
    by rw [show (fun i ↦ b i ^ 2) = ![1, 1] by ext i; fin_cases i <;> simp [b],
        show (fun i ↦ a i ^ 2) = ![0, 2] by ext i; fin_cases i <;>
          simp [a, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
        TauCeti.majorizedBy_fin2_iff]; norm_num,
    hv, fun t ↦ by dsimp [f]; ring, hcd,
    by rw [show f = fun t : ℝ ↦ t ^ 4 from rfl, contDiff_and_iteratedDeriv_two_pow_four.2]
       exact convexOn_univ_sq.smul (by norm_num),
    by linarith [hIntA, integral_fin2_ones_pow_four],
    by linarith [hIntG, integral_fin2_ones_pow_four]⟩

/-- Sharpness witness for Pinelis's comparison theorem: convexity of `iteratedDeriv 2 f` cannot be
weakened to concavity (`n = 2`, `a = ![1, 1]`, `v = 2`, `f(t) = -t ^ 4`, `-12 < -8`). -/
theorem not_pinelis_comparison_of_concave_secondDeriv :
    ∃ (P : Measure (Fin 2 → ℝ)) (ξ : Fin 2 → (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ℝ) (v : ℝ≥0)
      (f : ℝ → ℝ), iIndepFun ξ P ∧ (∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure P) ∧
      (v : ℝ) = ∑ i, a i ^ 2 ∧ ContDiff ℝ 2 f ∧ ConcaveOn ℝ Set.univ (iteratedDeriv 2 f) ∧
      Integrable f (gaussianReal 0 v) ∧
      ∫ z, f z ∂gaussianReal 0 v < ∫ ω, f (∑ i, a i * ξ i ω) ∂P := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure
  let ξ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let a : Fin 2 → ℝ := ![1, 1]; let v : ℝ≥0 := 2; let f : ℝ → ℝ := fun t ↦ -(t ^ 4)
  have hIntA : ∫ ω, f (∑ i, a i * ξ i ω) ∂P = -8 := by
    change ∫ ω, -((∑ i, a i * ξ i ω) ^ 4) ∂P = -8
    rw [integral_neg]; linarith [integral_fin2_ones_pow_four]
  have hIntG : ∫ z, f z ∂gaussianReal 0 v = -12 := by
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    simp only [sub_zero] at h; change ∫ z, -(z ^ 4) ∂gaussianReal 0 v = -12
    rw [integral_neg, h]; dsimp only [v]; norm_num
  exact ⟨P, ξ, a, v, f, iIndepFun_pi fun _ ↦ aemeasurable_id, fun i ↦
      (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) i).hasLaw,
    by rw [Fin.sum_univ_two]; simp [v, a]; norm_num, contDiff_and_iteratedDeriv_two_pow_four.1.neg,
    by rw [show iteratedDeriv 2 f = fun t : ℝ ↦ -(12 * t ^ 2) from funext fun t ↦ by
         dsimp only [f]; rw [iteratedDeriv_fun_neg, contDiff_and_iteratedDeriv_two_pow_four.2]]
       exact (convexOn_univ_sq.smul (by norm_num)).neg,
    (integrable_pow_four_gaussianReal v).neg, by linarith⟩

end Witnesses

end ProbabilityTheory
