module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Transform for Sum-of-Ratios Fractional Programming and Perspective Log-Concavity

This module develops the quadratic transform for sum-of-ratios fractional programs, perspective
concavity of logarithmic rate functions, and Dinkelbach's parametric fractional-programming
equivalence:

1. **Scalar and sum-of-ratios quadratic transform**:
   `Optimization.quadraticTransformTerm` and `Optimization.quadraticTransformSum`, together with
   the global bound `Optimization.div_le_quadraticTransformTerm`, the equality characterization
   `Optimization.div_eq_quadraticTransformTerm_iff`, optimal auxiliary weight attainment
   `Optimization.div_eq_quadraticTransformTerm_opt`, and finite-sum counterparts
   `Optimization.sum_div_le_quadraticTransformSum` and
   `Optimization.sum_div_eq_quadraticTransformSum_opt`.
2. **Convexity and concavity preservation**:
   convexity and antitonicity of `t ↦ 1 / (4 * t ^ 2 * z)` on `(0, ∞)`
   (`Optimization.convexOn_inv_sq_mul`, `Optimization.antitoneOn_inv_sq_mul`), convexity of the
   quadratic-transform surrogate for convex numerators and positive concave denominators
   (`Optimization.convexOn_quadraticTransformTerm_comp`,
   `Optimization.concaveOn_neg_quadraticTransformSum`), joint concavity of the perspective
   logarithmic rate `b * Real.logb 2 (1 + c * p / b)` (`Optimization.concaveOn_perspectiveLogRate`),
   and concavity of log-affine utilities (`Optimization.concaveOn_log_one_add_affine`).
3. **Dinkelbach parametric equivalence and monotone ascent**:
   `Optimization.dinkelbachSubproblem`, `Optimization.div_ge_iff_dinkelbachSubproblem_nonneg`,
   and `Optimization.dinkelbach_monotone_step`.

## Main declarations

- `Optimization.quadraticTransformTerm`, `Optimization.quadraticTransformTerm_def`,
  `Optimization.quadraticTransformTerm_apply`, `Optimization.div_le_quadraticTransformTerm`,
  `Optimization.div_eq_quadraticTransformTerm_iff`, `Optimization.quadraticTransform_opt_weight`,
  `Optimization.div_eq_quadraticTransformTerm_opt`.
- `Optimization.quadraticTransformSum`, `Optimization.quadraticTransformSum_def`,
  `Optimization.quadraticTransformSum_apply`, `Optimization.sum_div_le_quadraticTransformSum`,
  `Optimization.sum_div_eq_quadraticTransformSum_opt`.
- `Optimization.convexOn_inv_sq_mul`, `Optimization.antitoneOn_inv_sq_mul`,
  `Optimization.convexOn_quadraticTransformTerm_comp`,
  `Optimization.concaveOn_neg_quadraticTransformSum`.
- `Optimization.perspectiveLogRate`, `Optimization.perspectiveLogRate_def`,
  `Optimization.perspectiveLogRate_apply`, `Optimization.concaveOn_perspectiveLogbRate`,
  `Optimization.concaveOn_perspectiveLogRate`, `Optimization.concaveOn_log_add_affine`,
  `Optimization.concaveOn_log_one_add_affine`.
- `Optimization.dinkelbachSubproblem`, `Optimization.dinkelbachSubproblem_def`,
  `Optimization.dinkelbachSubproblem_apply`, `Optimization.div_ge_iff_dinkelbachSubproblem_nonneg`,
  `Optimization.dinkelbach_monotone_step`.

## References

* Liangxin Qian, Jun Zhao, *User Association and Resource Allocation in Large Language Model
  Based Mobile Edge Computing System over 6G Wireless Communications*, arXiv:2310.17872 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Scalar and Sum-of-Ratios Quadratic Transform -/

/-- The quadratic-transform surrogate `a ^ 2 * z + 1 / (4 * b ^ 2 * z)` replacing the ratio
`a / b` with auxiliary multiplier `z`. -/
@[expose] noncomputable def quadraticTransformTerm (a b z : ℝ) : ℝ :=
  a ^ 2 * z + 1 / (4 * b ^ 2 * z)

lemma quadraticTransformTerm_def (a b z : ℝ) :
    quadraticTransformTerm a b z = a ^ 2 * z + 1 / (4 * b ^ 2 * z) :=
  rfl

lemma quadraticTransformTerm_apply (a b z : ℝ) :
    quadraticTransformTerm a b z = a ^ 2 * z + 1 / (4 * b ^ 2 * z) :=
  rfl

/-- Fundamental quadratic-transform upper bound: for `b > 0` and `z > 0`, the ratio `a / b` is
bounded above by `a ^ 2 * z + 1 / (4 * b ^ 2 * z)`. -/
theorem div_le_quadraticTransformTerm {a b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    a / b ≤ quadraticTransformTerm a b z := by
  rw [quadraticTransformTerm_apply]
  have hden : 0 < 4 * b ^ 2 * z := by positivity
  rw [add_div', le_div_iff₀ hden]
  · have hmul : a / b * (4 * b ^ 2 * z) = 4 * a * b * z := by field_simp
    have hsq : 0 ≤ (2 * a * b * z - 1) ^ 2 := sq_nonneg _
    nlinarith
  · positivity

/-- Equality in the quadratic-transform inequality holds for `b > 0` and `z > 0` if and only if
`2 * a * b * z = 1`. -/
theorem div_eq_quadraticTransformTerm_iff {a b z : ℝ} (hb : 0 < b) (hz : 0 < z) :
    a / b = quadraticTransformTerm a b z ↔ 2 * a * b * z = 1 := by
  rw [quadraticTransformTerm_apply]
  have hden : 0 < 4 * b ^ 2 * z := by positivity
  rw [add_div', eq_div_iff (ne_of_gt hden)]
  · have hmul : a / b * (4 * b ^ 2 * z) = 4 * a * b * z := by field_simp
    constructor
    · intro h
      have hsq : (2 * a * b * z - 1) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro h
      nlinarith
  · positivity

/-- Positivity of the optimal quadratic-transform auxiliary weight `1 / (2 * a * b)` when
`a > 0` and `b > 0`. -/
theorem quadraticTransform_opt_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < 1 / (2 * a * b) := by
  positivity

/-- Exactness of the quadratic transform at the optimal auxiliary weight `z = 1 / (2 * a * b)`. -/
theorem div_eq_quadraticTransformTerm_opt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / b = quadraticTransformTerm a b (1 / (2 * a * b)) := by
  rw [div_eq_quadraticTransformTerm_iff hb (quadraticTransform_opt_weight ha hb)]
  field_simp

/-- Sum-of-ratios quadratic-transform surrogate over a finite index type `ι`. -/
@[expose] noncomputable def quadraticTransformSum {ι : Type*} [Fintype ι] (a b z : ι → ℝ) : ℝ :=
  ∑ i, quadraticTransformTerm (a i) (b i) (z i)

lemma quadraticTransformSum_def {ι : Type*} [Fintype ι] (a b z : ι → ℝ) :
    quadraticTransformSum a b z = ∑ i, quadraticTransformTerm (a i) (b i) (z i) :=
  rfl

lemma quadraticTransformSum_apply {ι : Type*} [Fintype ι] (a b z : ι → ℝ) :
    quadraticTransformSum a b z = ∑ i, quadraticTransformTerm (a i) (b i) (z i) :=
  rfl

/-- Finite sum-of-ratios quadratic-transform upper bound. -/
theorem sum_div_le_quadraticTransformSum {ι : Type*} [Fintype ι] {a b z : ι → ℝ}
    (hb : ∀ i, 0 < b i) (hz : ∀ i, 0 < z i) :
    ∑ i, a i / b i ≤ quadraticTransformSum a b z := by
  rw [quadraticTransformSum_apply]
  exact Finset.sum_le_sum fun i _ ↦ div_le_quadraticTransformTerm (hb i) (hz i)

/-- Exactness of the sum-of-ratios quadratic transform at `z i = 1 / (2 * a i * b i)`. -/
theorem sum_div_eq_quadraticTransformSum_opt {ι : Type*} [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∑ i, a i / b i = quadraticTransformSum a b (fun i ↦ 1 / (2 * a i * b i)) := by
  rw [quadraticTransformSum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ div_eq_quadraticTransformTerm_opt (ha i) (hb i)

/-! ### Convexity and Concavity Preservation -/

/-- For `z > 0`, the scalar function `t ↦ 1 / (4 * t ^ 2 * z)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_inv_sq_mul {z : ℝ} (hz : 0 < z) :
    AntitoneOn (fun t : ℝ ↦ 1 / (4 * t ^ 2 * z)) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁' : 0 < t₁ := ht₁
  have ht₂' : 0 < t₂ := ht₂
  have hden₁ : 0 < 4 * t₁ ^ 2 * z := by positivity
  have hden₂ : 0 < 4 * t₂ ^ 2 * z := by positivity
  rw [div_le_div_iff₀ hden₂ hden₁, one_mul, one_mul]
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  nlinarith

/-- For `z > 0`, the scalar function `t ↦ 1 / (4 * t ^ 2 * z)` is convex on `(0, ∞)`. -/
theorem convexOn_inv_sq_mul {z : ℝ} (hz : 0 < z) :
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ 1 / (4 * t ^ 2 * z)) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hxy : 0 < u * x + v * y := by
    rcases eq_or_lt_of_le hu with rfl | hu'
    · simp only [zero_mul, zero_add] at huv ⊢
      rw [huv, one_mul]
      exact hy'
    · nlinarith
  have hden_c : 0 < 4 * (u * x + v * y) ^ 2 * z := by positivity
  have hden_x : 0 < 4 * x ^ 2 * z := by positivity
  have hden_y : 0 < 4 * y ^ 2 * z := by positivity
  simp only [smul_eq_mul]
  rw [div_le_iff₀ hden_c]
  have h1 : u * (1 / (4 * x ^ 2 * z)) * (4 * (u * x + v * y) ^ 2 * z) =
      u * (u * x + v * y) ^ 2 / x ^ 2 := by
    field_simp
  have h2 : v * (1 / (4 * y ^ 2 * z)) * (4 * (u * x + v * y) ^ 2 * z) =
      v * (u * x + v * y) ^ 2 / y ^ 2 := by
    field_simp
  rw [add_mul, h1, h2]
  have hv_eq : v = 1 - u := by linarith
  have hdiff : u * (u * x + v * y) ^ 2 / x ^ 2 + v * (u * x + v * y) ^ 2 / y ^ 2 - 1 =
      (u * v * (x - y) ^ 2 * (u * x ^ 2 + 2 * x * y + v * y ^ 2)) / (x ^ 2 * y ^ 2) := by
    subst hv_eq
    field_simp
    ring
  have hnum : 0 ≤ (u * v * (x - y) ^ 2 * (u * x ^ 2 + 2 * x * y + v * y ^ 2)) /
      (x ^ 2 * y ^ 2) := by
    positivity
  linarith

/-- Convexity of the quadratic-transform surrogate `x ↦ a(x) ^ 2 * z + 1 / (4 * b(x) ^ 2 * z)` on a
convex set `S` whenever `z > 0`, `a` is nonnegative and convex on `S`, and `b` is strictly
positive and concave on `S`. -/
theorem convexOn_quadraticTransformTerm_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {a b : E → ℝ} {z : ℝ} (hz : 0 < z)
    (ha_nonneg : ∀ x ∈ S, 0 ≤ a x) (ha_conv : ConvexOn ℝ S a)
    (hb_pos : ∀ x ∈ S, 0 < b x) (hb_conc : ConcaveOn ℝ S b) :
    ConvexOn ℝ S (fun x ↦ quadraticTransformTerm (a x) (b x) z) := by
  have hsq : ConvexOn ℝ S (fun x ↦ a x ^ 2 * z) := by
    refine ⟨ha_conv.1, ?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul]
    have ha_ineq : a (u • x + v • y) ≤ u * a x + v * a y := by
      simpa [smul_eq_mul] using ha_conv.2 hx hy hu hv huv
    have ha_c : 0 ≤ a (u • x + v • y) := ha_nonneg _ (ha_conv.1 hx hy hu hv huv)
    have hsq_le : a (u • x + v • y) ^ 2 ≤ (u * a x + v * a y) ^ 2 :=
      pow_le_pow_left₀ ha_c ha_ineq 2
    have hconv_sq : (u * a x + v * a y) ^ 2 ≤ u * a x ^ 2 + v * a y ^ 2 := by
      have hnonneg : 0 ≤ u * v * (a x - a y) ^ 2 := by positivity
      nlinarith
    nlinarith
  have hinv : ConvexOn ℝ S (fun x ↦ 1 / (4 * b x ^ 2 * z)) := by
    refine ⟨hb_conc.1, ?_⟩
    intro x hx y hy u v hu hv huv
    have hx' : 0 < b x := hb_pos x hx
    have hy' : 0 < b y := hb_pos y hy
    have hxy_pos : 0 < u * b x + v * b y := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [zero_mul, zero_add] at huv ⊢
        rw [huv, one_mul]
        exact hy'
      · nlinarith
    have hconc := hb_conc.2 hx hy hu hv huv
    simp only [smul_eq_mul] at hconc ⊢
    have hmono := antitoneOn_inv_sq_mul hz hxy_pos
      (hb_pos (u • x + v • y) (hb_conc.1 hx hy hu hv huv)) hconc
    have hconv := (convexOn_inv_sq_mul hz).2 hx' hy' hu hv huv
    simp only [smul_eq_mul] at hconv
    linarith
  exact hsq.add hinv

/-- Joint concavity of the negated weighted sum-of-ratios quadratic-transform surrogate
`-∑ i, w i * quadraticTransformTerm (a i x) (b i x) (z i)` for nonnegative weights `w i ≥ 0`. -/
theorem concaveOn_neg_quadraticTransformSum {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] {S : Set E} (hS : Convex ℝ S)
    {a b : ι → E → ℝ} {w z : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 < z i)
    (ha_nonneg : ∀ i, ∀ x ∈ S, 0 ≤ a i x) (ha_conv : ∀ i, ConvexOn ℝ S (a i))
    (hb_pos : ∀ i, ∀ x ∈ S, 0 < b i x) (hb_conc : ∀ i, ConcaveOn ℝ S (b i)) :
    ConcaveOn ℝ S (fun x ↦ -∑ i, w i * quadraticTransformTerm (a i x) (b i x) (z i)) := by
  have hsum : ConvexOn ℝ S (fun x ↦ ∑ i, w i * quadraticTransformTerm (a i x) (b i x) (z i)) := by
    refine ⟨hS, ?_⟩
    intro x hx y hy u v hu hv huv
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (convexOn_quadraticTransformTerm_comp (hz i) (ha_nonneg i) (ha_conv i)
      (hb_pos i) (hb_conc i)).2 hx hy hu hv huv
    simp only [smul_eq_mul] at hi
    nlinarith [hw i]
  exact hsum.neg

/-- Perspective Shannon rate function `b * Real.logb 2 (1 + c * p / b)` for bandwidth `b`,
power `p`, and normalized channel-to-noise ratio `c`. -/
@[expose] noncomputable def perspectiveLogRate (c b p : ℝ) : ℝ :=
  b * Real.logb 2 (1 + c * p / b)

lemma perspectiveLogRate_def (c b p : ℝ) :
    perspectiveLogRate c b p = b * Real.logb 2 (1 + c * p / b) :=
  rfl

@[simp]
lemma perspectiveLogRate_apply (c b p : ℝ) :
    perspectiveLogRate c b p = b * Real.logb 2 (1 + c * p / b) :=
  rfl

private noncomputable def negScaledLog (c u : ℝ) : ℝ :=
  -(Real.log (1 + c * u) / Real.log 2)

private lemma convexOn_negScaledLog {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (negScaledLog c) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy u v hu hv huv
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have h1x : 0 < 1 + c * x := by positivity
  have h1y : 0 < 1 + c * y := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 h1x h1y hu hv huv
  have harg : u * (1 + c * x) + v * (1 + c * y) = 1 + c * (u * x + v * y) := by
    calc
      u * (1 + c * x) + v * (1 + c * y)
          = (u + v) + c * (u * x + v * y) := by ring
      _ = 1 + c * (u * x + v * y) := by rw [huv]
  simp only [negScaledLog, smul_eq_mul] at hlog ⊢
  rw [harg] at hlog
  have hdiv : u * (Real.log (1 + c * x) / Real.log 2) + v * (Real.log (1 + c * y) / Real.log 2) ≤
      Real.log (1 + c * (u * x + v * y)) / Real.log 2 := by
    have hdiv₀ := div_le_div_of_nonneg_right hlog (le_of_lt hlog2)
    linarith [show (u * Real.log (1 + c * x) + v * Real.log (1 + c * y)) / Real.log 2 =
      u * (Real.log (1 + c * x) / Real.log 2) + v * (Real.log (1 + c * y) / Real.log 2) by ring]
  linarith

/-- Joint concavity of `q ↦ perspectiveLogRate c q.1 q.2` on `{(b, p) | 0 < b ∧ 0 ≤ p}` for
`c ≥ 0`, deduced from `TauCeti.convexOn_realPerspective`. -/
theorem concaveOn_perspectiveLogRate {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2} (fun q ↦ perspectiveLogRate c q.1 q.2) := by
  have hpersp := TauCeti.convexOn_realPerspective (convexOn_negScaledLog hc)
  have hcone : Convex ℝ {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2} := by
    refine fun q₁ hq₁ q₂ hq₂ u v hu hv huv ↦ ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hu with rfl | hu'
      · simp only [zero_add] at huv
        rw [huv, zero_smul, one_smul, zero_add]
        exact hq₂.1
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        nlinarith [hq₁.1, hq₂.1]
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      nlinarith [hq₁.2, hq₂.2]
  refine ⟨hcone, ?_⟩
  intro q₁ hq₁ q₂ hq₂ u v hu hv huv
  have hq_comb : u • q₁ + v • q₂ ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 ≤ q.2} :=
    hcone hq₁ hq₂ hu hv huv
  have hp₁ : (q₁.2, q₁.1) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ici (0 : ℝ)} := by
    refine ⟨hq₁.1, ?_⟩
    simp only [Set.mem_Ici, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hq₁.1)) hq₁.2
  have hp₂ : (q₂.2, q₂.1) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Set.Ici (0 : ℝ)} := by
    refine ⟨hq₂.1, ?_⟩
    simp only [Set.mem_Ici, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hq₂.1)) hq₂.2
  have hineq := hpersp.2 hp₁ hp₂ hu hv huv
  have heq_of : ∀ q : ℝ × ℝ, 0 < q.1 →
      TauCeti.realPerspective (negScaledLog c) (q.2, q.1) = -perspectiveLogRate c q.1 q.2 := by
    intro q hq
    rw [TauCeti.realPerspective_of_pos _ hq]
    simp only [negScaledLog, perspectiveLogRate_apply, Real.logb, smul_eq_mul]
    have harg : 1 + c * (q.1⁻¹ * q.2) = 1 + c * q.2 / q.1 := by ring
    rw [harg]
    ring
  have hcomb_pair :
      u • (q₁.2, q₁.1) + v • (q₂.2, q₂.1) = ((u • q₁ + v • q₂).2, (u • q₁ + v • q₂).1) := by
    ext <;> simp [smul_eq_mul]
  rw [hcomb_pair, heq_of _ hq_comb.1, heq_of _ hq₁.1, heq_of _ hq₂.1] at hineq
  simp only [smul_eq_mul] at hineq ⊢
  linarith

/-- Concavity of `x ↦ scale * Real.log (1 + lin x)` for `scale ≥ 0` and linear `lin : E →ₗ[ℝ] ℝ`
on the convex domain `{x | 0 < 1 + lin x}`. -/
theorem concaveOn_log_one_add_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {scale : ℝ} (hscale : 0 ≤ scale) (lin : E →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ {x : E | 0 < 1 + lin x} (fun x ↦ scale * Real.log (1 + lin x)) := by
  have hconv : Convex ℝ {x : E | 0 < 1 + lin x} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    calc
      0 < u * (1 + lin x) + v * (1 + lin y) := by
        rcases eq_or_lt_of_le hu with rfl | hu'
        · simp only [zero_mul, zero_add] at huv ⊢
          rw [huv, one_mul]
          exact hy
        · nlinarith
      _ = (u + v) + (u * lin x + v * lin y) := by ring
      _ = 1 + (u * lin x + v * lin y) := by rw [huv]
  refine ⟨hconv, ?_⟩
  intro x hx y hy u v hu hv huv
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx hy hu hv huv
  simp only [map_add, map_smul, smul_eq_mul] at hlog ⊢
  have harg : u * (1 + lin x) + v * (1 + lin y) = 1 + (u * lin x + v * lin y) := by
    calc
      u * (1 + lin x) + v * (1 + lin y) = (u + v) + (u * lin x + v * lin y) := by ring
      _ = 1 + (u * lin x + v * lin y) := by rw [huv]
  rw [harg] at hlog
  nlinarith

/-! ### Dinkelbach Parametric Equivalence and Monotone Ascent -/

/-- Dinkelbach's parameterized objective `num x - y * den x`. -/
@[expose] def dinkelbachSubproblem {α : Type*} (num den : α → ℝ) (y : ℝ) (x : α) : ℝ :=
  num x - y * den x

lemma dinkelbachSubproblem_def {α : Type*} (num den : α → ℝ) (y : ℝ) (x : α) :
    dinkelbachSubproblem num den y x = num x - y * den x :=
  rfl

@[simp]
lemma dinkelbachSubproblem_apply {α : Type*} (num den : α → ℝ) (y : ℝ) (x : α) :
    dinkelbachSubproblem num den y x = num x - y * den x :=
  rfl

/-- Dinkelbach equivalence for strictly positive denominators: `y ≤ num x / den x` holds if and
only if `0 ≤ num x - y * den x`. -/
theorem div_ge_iff_dinkelbachSubproblem_nonneg {α : Type*} {num den : α → ℝ}
    {y : ℝ} {x : α} (hden : 0 < den x) :
    y ≤ num x / den x ↔ 0 ≤ dinkelbachSubproblem num den y x := by
  rw [dinkelbachSubproblem_apply, le_div_iff₀ hden, sub_nonneg]

/-- Monotone ratio ascent along a Dinkelbach step: if `y₀ = num x₀ / den x₀` with `den x₀ ≠ 0`,
`0 < den x₁`, and `x₁` improves or maintains the Dinkelbach objective at `y₀`, then
`num x₀ / den x₀ ≤ num x₁ / den x₁`. -/
theorem dinkelbach_monotone_step {α : Type*} {num den : α → ℝ} {x₀ x₁ : α}
    (hden₀ : den x₀ ≠ 0) (hden₁ : 0 < den x₁)
    (hstep : dinkelbachSubproblem num den (num x₀ / den x₀) x₀ ≤
      dinkelbachSubproblem num den (num x₀ / den x₀) x₁) :
    num x₀ / den x₀ ≤ num x₁ / den x₁ := by
  have hzero : dinkelbachSubproblem num den (num x₀ / den x₀) x₀ = 0 := by
    rw [dinkelbachSubproblem_apply, div_mul_cancel₀ _ hden₀, sub_self]
  rw [div_ge_iff_dinkelbachSubproblem_nonneg hden₁]
  linarith

end Optimization
