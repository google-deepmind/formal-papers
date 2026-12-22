module

public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

import PaperLib.Analysis.UnivalentFunctions.Nunokawa
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Upper Starlike and Upper Convex Functions of Order $\alpha$ and Type $\lambda$

This module develops the nonnegative-Taylor class $\mathcal{V}$ (`Complex.IsNonnegativeTaylor`),
the upper starlike and upper convex classes of order $\alpha > 1$ (`Complex.IsUpperStarlikeOfOrder`,
`Complex.IsUpperConvexOfOrder`), their $\lambda$-interpolations (`Complex.IsLambdaUpperStarlike`,
`Complex.IsLambdaUpperConvex`) and $\mathcal{V}$-restrictions (`Complex.IsLambdaUpperStarlikePos`,
`Complex.IsLambdaUpperConvexPos`), Alexander's duality between them, a half-plane norm
characterization, sufficient and sharp Murugusundaramoorthy coefficient characterizations,
univalence criteria via bounded derivative perturbation and higher-order Jack's lemma, and exact
sharpness counterexamples.

## Main declarations

- Nonnegative-Taylor class: `Complex.IsNonnegativeTaylor`, `Complex.isNonnegativeTaylor_def`,
  `Complex.isNonnegativeTaylor_iff`, `Complex.IsNonnegativeTaylor.hasSum_ofReal`.
- Upper starlike and upper convex classes: `Complex.IsUpperStarlikeOfOrder`,
  `Complex.IsUpperConvexOfOrder`, `Complex.IsLambdaUpperStarlike`,
  `Complex.IsLambdaUpperConvex`, `Complex.IsLambdaUpperStarlikePos`,
  `Complex.IsLambdaUpperConvexPos`, `Complex.isLambdaUpperStarlike_zero_iff`,
  `Complex.isLambdaUpperConvex_zero_iff`, `Complex.isUpperConvexOfOrder_iff_isUpperStarlikeOfOrder`,
  `Complex.isLambdaUpperConvex_iff_isLambdaUpperStarlike`.
- Half-plane and coefficient characterizations: `Complex.re_div_lt_iff_norm_sub_lt`,
  `Complex.isLambdaUpperStarlike_of_tsum_le`, `Complex.isLambdaUpperConvex_of_tsum_le`,
  `Complex.isLambdaUpperStarlikePos_iff_tsum_le`, `Complex.isLambdaUpperConvexPos_iff_tsum_le`.
- Univalence criteria: `Complex.IsLambdaUpperConvexPos.norm_deriv_sub_one_lt_one`,
  `Complex.IsLambdaUpperConvexPos.isSchlicht`, `Complex.IsUpperConvexOfOrder.re_deriv_pos`,
  `Complex.IsUpperConvexOfOrder.isSchlicht`.
- Sharpness and non-univalence counterexamples:
  `Complex.exists_isLambdaUpperStarlikePos_not_injOn`,
  `Complex.exists_isUpperStarlikeOfOrder_not_injOn`,
  `Complex.exists_isLambdaUpperConvex_not_injOn`,
  `Complex.exists_isNonnegativeTaylor_tsum_le_not_isLambdaUpperStarlikePos`,
  `Complex.exists_isNonnegativeTaylor_tsum_le_not_isLambdaUpperConvexPos`.

## References

* K. Chandrasekran, D. J. Prabhakaran, *Univalent Functions involving Generalized Hypergeometric
  Series*, arXiv:2308.04165 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Nonnegative-Taylor class $\mathcal{V}$ -/

section NonnegativeTaylor

/-- The class $\mathcal{V}$ of normalized analytic functions on `Metric.ball (0 : ℂ) 1` whose
Taylor coefficients `taylorCoeffZero f n` (`2 ≤ n`) are real and nonnegative. -/
def IsNonnegativeTaylor (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    ∀ n : ℕ, 2 ≤ n → 0 ≤ (taylorCoeffZero f n).re ∧ (taylorCoeffZero f n).im = 0

/-- Definitional characterization of `Complex.IsNonnegativeTaylor`. -/
theorem isNonnegativeTaylor_def {f : ℂ → ℂ} :
    IsNonnegativeTaylor f ↔ IsNormalizedAnalytic f ∧
      ∀ n : ℕ, 2 ≤ n → 0 ≤ (taylorCoeffZero f n).re ∧ (taylorCoeffZero f n).im = 0 := Iff.rfl

/-- Definitional characterization of `Complex.IsNonnegativeTaylor`. -/
@[simp, grind =] theorem isNonnegativeTaylor_iff {f : ℂ → ℂ} :
    IsNonnegativeTaylor f ↔ IsNormalizedAnalytic f ∧
      ∀ n : ℕ, 2 ≤ n → 0 ≤ (taylorCoeffZero f n).re ∧ (taylorCoeffZero f n).im = 0 := Iff.rfl

/-- Every function in `Complex.IsNonnegativeTaylor` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsNonnegativeTaylor.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNonnegativeTaylor f) :
    IsNormalizedAnalytic f := hf.1

/-- Every Taylor coefficient of `f ∈ Complex.IsNonnegativeTaylor` has nonnegative real part. -/
theorem IsNonnegativeTaylor.taylorCoeffZero_re_nonneg {f : ℂ → ℂ} (hf : IsNonnegativeTaylor f)
    (n : ℕ) : 0 ≤ (taylorCoeffZero f n).re := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [hf.isNormalizedAnalytic.map_zero, hf.isNormalizedAnalytic.deriv_zero]
  · exact (hf.2 n hn).1

/-- Every Taylor coefficient of `f ∈ Complex.IsNonnegativeTaylor` has zero imaginary part. -/
theorem IsNonnegativeTaylor.taylorCoeffZero_im {f : ℂ → ℂ} (hf : IsNonnegativeTaylor f)
    (n : ℕ) : (taylorCoeffZero f n).im = 0 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [hf.isNormalizedAnalytic.map_zero, hf.isNormalizedAnalytic.deriv_zero]
  · exact (hf.2 n hn).2

/-- Every Taylor coefficient of `f ∈ Complex.IsNonnegativeTaylor` equals its real part coerced to
`ℂ`. -/
theorem IsNonnegativeTaylor.taylorCoeffZero_eq_ofReal {f : ℂ → ℂ} (hf : IsNonnegativeTaylor f)
    (n : ℕ) : taylorCoeffZero f n = ((taylorCoeffZero f n).re : ℂ) :=
  Complex.ext rfl (hf.taylorCoeffZero_im n)

/-- Agreement on `Metric.ball 0 1` preserves `Complex.IsNonnegativeTaylor`. -/
theorem IsNonnegativeTaylor.congr {f₁ f₂ : ℂ → ℂ} (hf : IsNonnegativeTaylor f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsNonnegativeTaylor f₂ := by
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  refine ⟨hf.isNormalizedAnalytic.congr heq, fun n hn ↦ ?_⟩
  rw [taylorCoeffZero_def, ← hev.iteratedDeriv_eq n, ← taylorCoeffZero_def]; exact hf.2 n hn

/-- The identity map belongs to `Complex.IsNonnegativeTaylor`. -/
theorem isNonnegativeTaylor_id : IsNonnegativeTaylor id := by
  refine ⟨isNormalizedAnalytic_id, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hiter : iteratedDeriv (m + 2) (id : ℂ → ℂ) 0 = 0 := by
    rw [show m + 2 = (m + 1) + 1 by omega, iteratedDeriv_succ',
      show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext deriv_id, iteratedDeriv_const]
    simp
  simp [taylorCoeffZero_def, hiter]

/-- Real-coefficient power series expansion of `f ∈ Complex.IsNonnegativeTaylor` on `ball 0 1`. -/
theorem IsNonnegativeTaylor.hasSum_ofReal {f : ℂ → ℂ} (hf : IsNonnegativeTaylor f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((taylorCoeffZero f n).re : ℂ) * z ^ n) (f z) :=
  (hasSum_taylorCoeffZero_mul_pow hf.isNormalizedAnalytic.differentiableOn hz).congr_fun fun n ↦ by
    rw [← hf.taylorCoeffZero_eq_ofReal n]

end NonnegativeTaylor

/-! ### Upper starlike and upper convex classes and Alexander duality -/

section Classes

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

private lemma dslope_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

private lemma deriv_div_dslope_eq_logDerivNormalized {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hd : dslope f 0 z ≠ 0) :
    deriv f z / dslope f 0 z = logDerivNormalized f z := by
  have hmul : HasDerivAt (fun w ↦ w * dslope f 0 w)
      (1 * dslope f 0 z + z * deriv (dslope f 0) z) z :=
    (hasDerivAt_id' z).fun_mul
      (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  rw [show (fun w ↦ w * dslope f 0 w) = f from funext fun w ↦ (hf.eq_mul_dslope w).symm] at hmul
  rw [hmul.deriv, one_mul, logDerivNormalized_def]; field_simp [hd]

private lemma mul_deriv_normalized_and_deriv {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (fun z ↦ z * deriv f z) ∧
      (∀ z : ℂ, dslope (fun w ↦ w * deriv f w) 0 z = deriv f z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv (fun w ↦ w * deriv f w) z = deriv f z + z * deriv (deriv f) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized (fun w ↦ w * deriv f w) z = 1 + z * deriv (deriv f) z / deriv f z := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hf1 := hf.differentiableOn.deriv isOpen_ball
  have hg_at0 : HasDerivAt g (deriv f 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul
      (hf1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hg_norm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_id.mul hf1, by simp [g], hg_at0.deriv.trans hf.deriv_zero⟩
  have hdslope : ∀ z : ℂ, dslope g 0 z = deriv f z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hg_at0.deriv]
    · rw [dslope_of_ne _ hz0, slope_def_field, show g 0 = 0 by simp [g], sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hz0]
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv g z = deriv f z + z * deriv (deriv f) z :=
    fun z hz ↦ by
      simpa using ((hasDerivAt_id' z).fun_mul
        (hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
  exact ⟨hg_norm, hdslope, hderiv, fun z _ ↦ by
    rw [logDerivNormalized_def, show dslope g 0 = deriv f from funext hdslope]⟩

private lemma dslope_id_eq_one : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := funext fun z ↦ by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [dslope_of_ne _ hz, slope_def_field]; simp [div_self hz]

/-- The class $\mathcal{M}(\alpha)$ of upper starlike functions of real order $\alpha$ on
`Metric.ball (0 : ℂ) 1`. -/
def IsUpperStarlikeOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < α

theorem isUpperStarlikeOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < α := Iff.rfl

@[simp, grind =] theorem isUpperStarlikeOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsUpperStarlikeOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < α := Iff.rfl

theorem IsUpperStarlikeOfOrder.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeOfOrder α f) : IsNormalizedAnalytic f := hf.1

theorem IsUpperStarlikeOfOrder.dslope_ne_zero {α : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z ≠ 0 := hf.2.1 z hz

theorem IsUpperStarlikeOfOrder.re_logDerivNormalized_lt {α : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperStarlikeOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (logDerivNormalized f z).re < α := hf.2.2 z hz

theorem IsUpperStarlikeOfOrder.one_lt {α : ℝ} {f : ℂ → ℂ} (hf : IsUpperStarlikeOfOrder α f) :
    1 < α := by
  simpa [logDerivNormalized_zero] using hf.re_logDerivNormalized_lt (mem_ball_self one_pos)

theorem IsUpperStarlikeOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUpperStarlikeOfOrder α f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUpperStarlikeOfOrder α f₂ := by
  have hd := dslope_eqOn_of_eqOn_ball heq; have hd' := deriv_eqOn_of_eqOn_ball hd
  refine ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ by rw [← hd hz]; exact hf.dslope_ne_zero hz,
    fun z hz ↦ ?_⟩
  rw [logDerivNormalized_def, ← hd hz, ← hd' hz]; exact hf.re_logDerivNormalized_lt hz

theorem isUpperStarlikeOfOrder_id {α : ℝ} (hα : 1 < α) : IsUpperStarlikeOfOrder α id :=
  ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [dslope_id_eq_one]; exact one_ne_zero,
    fun _ _ ↦ by rw [logDerivNormalized_def, dslope_id_eq_one, deriv_const]; simpa using hα⟩

theorem not_isUpperStarlikeOfOrder_const (α : ℝ) (c : ℂ) :
    ¬ IsUpperStarlikeOfOrder α (fun _ ↦ c) := fun hf ↦ not_isNormalizedAnalytic_const c hf.1

/-- The class $\mathcal{N}(\alpha)$ of upper convex functions of real order $\alpha$ on
`Metric.ball (0 : ℂ) 1`. -/
def IsUpperConvexOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < α

theorem isUpperConvexOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < α := Iff.rfl

@[simp, grind =] theorem isUpperConvexOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexOfOrder α f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 + z * deriv (deriv f) z / deriv f z).re < α := Iff.rfl

theorem IsUpperConvexOfOrder.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexOfOrder α f) : IsNormalizedAnalytic f := hf.1

theorem IsUpperConvexOfOrder.deriv_ne_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvexOfOrder α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1 z hz

theorem IsUpperConvexOfOrder.re_one_add_mul_deriv_div_lt {α : ℝ} {f : ℂ → ℂ}
    (hf : IsUpperConvexOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z * deriv (deriv f) z / deriv f z).re < α := hf.2.2 z hz

theorem IsUpperConvexOfOrder.one_lt {α : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvexOfOrder α f) :
    1 < α := by simpa using hf.re_one_add_mul_deriv_div_lt (mem_ball_self one_pos)

theorem IsUpperConvexOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsUpperConvexOfOrder α f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUpperConvexOfOrder α f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq; have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ by rw [← hd1 hz]; exact hf.deriv_ne_zero hz,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.re_one_add_mul_deriv_div_lt hz⟩

theorem isUpperConvexOfOrder_id {α : ℝ} (hα : 1 < α) : IsUpperConvexOfOrder α id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero,
    fun _ _ ↦ by rw [hd, deriv_const]; simpa using hα⟩

theorem not_isUpperConvexOfOrder_const (α : ℝ) (c : ℂ) : ¬ IsUpperConvexOfOrder α (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.1

/-- The class $\mathcal{M}(\lambda, \alpha)$ of $\lambda$-upper starlike functions of real order
$\alpha$ on `Metric.ball (0 : ℂ) 1`. -/
def IsLambdaUpperStarlike (lam α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (deriv f z / ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z)).re < α

theorem isLambdaUpperStarlike_def {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlike lam α f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          (1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (deriv f z / ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z)).re < α := Iff.rfl

@[simp, grind =] theorem isLambdaUpperStarlike_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlike lam α f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          (1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (deriv f z / ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z)).re < α := Iff.rfl

theorem IsLambdaUpperStarlike.isNormalizedAnalytic {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperStarlike lam α f) : IsNormalizedAnalytic f := hf.1

theorem IsLambdaUpperStarlike.denom_ne_zero {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperStarlike lam α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z ≠ 0 := hf.2.1 z hz

theorem IsLambdaUpperStarlike.re_div_lt {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperStarlike lam α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (deriv f z / ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z)).re < α := hf.2.2 z hz

theorem IsLambdaUpperStarlike.one_lt {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperStarlike lam α f) : 1 < α := by
  have hlt := hf.re_div_lt (mem_ball_self one_pos)
  rw [hf.isNormalizedAnalytic.dslope_zero, hf.isNormalizedAnalytic.deriv_zero] at hlt
  simpa [mul_one, sub_add_cancel, div_one, one_re] using hlt

theorem IsLambdaUpperStarlike.congr {lam α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsLambdaUpperStarlike lam α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsLambdaUpperStarlike lam α f₂ := by
  have hd := dslope_eqOn_of_eqOn_ball heq; have hf' := deriv_eqOn_of_eqOn_ball heq
  exact ⟨hf.isNormalizedAnalytic.congr heq,
    fun z hz ↦ by rw [← hd hz, ← hf' hz]; exact hf.denom_ne_zero hz,
    fun z hz ↦ by rw [← hd hz, ← hf' hz]; exact hf.re_div_lt hz⟩

theorem isLambdaUpperStarlike_id {lam α : ℝ} (hα : 1 < α) : IsLambdaUpperStarlike lam α id := by
  have hdf : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  refine ⟨isNormalizedAnalytic_id, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp [dslope_id_eq_one, hdf, hα]

theorem not_isLambdaUpperStarlike_const (lam α : ℝ) (c : ℂ) :
    ¬ IsLambdaUpperStarlike lam α (fun _ ↦ c) := fun hf ↦ not_isNormalizedAnalytic_const c hf.1

/-- At `lam = 0`, `Complex.IsLambdaUpperStarlike 0 α` coincides with
`Complex.IsUpperStarlikeOfOrder α`. -/
theorem isLambdaUpperStarlike_zero_iff {α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlike 0 α f ↔ IsUpperStarlikeOfOrder α f := by
  rw [isLambdaUpperStarlike_iff, isUpperStarlikeOfOrder_iff]
  simp only [ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
  refine ⟨fun ⟨hfA, hne, hre⟩ ↦ ⟨hfA, hne, fun z hz ↦ ?_⟩,
    fun ⟨hfA, hne, hre⟩ ↦ ⟨hfA, hne, fun z hz ↦ ?_⟩⟩
  · rw [← deriv_div_dslope_eq_logDerivNormalized hfA hz (hne z hz)]; exact hre z hz
  · rw [deriv_div_dslope_eq_logDerivNormalized hfA hz (hne z hz)]; exact hre z hz

/-- The class $\mathcal{N}(\lambda, \alpha)$ of $\lambda$-upper convex functions of real order
$\alpha$ on `Metric.ball (0 : ℂ) 1`. -/
def IsLambdaUpperConvex (lam α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((deriv f z + z * deriv (deriv f) z) /
        (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re < α

theorem isLambdaUpperConvex_def {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvex lam α f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ((deriv f z + z * deriv (deriv f) z) /
            (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re < α := Iff.rfl

@[simp, grind =] theorem isLambdaUpperConvex_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvex lam α f ↔
      IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ((deriv f z + z * deriv (deriv f) z) /
            (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re < α := Iff.rfl

theorem IsLambdaUpperConvex.isNormalizedAnalytic {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvex lam α f) : IsNormalizedAnalytic f := hf.1

theorem IsLambdaUpperConvex.denom_ne_zero {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvex lam α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0 := hf.2.1 z hz

theorem IsLambdaUpperConvex.re_div_lt {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvex lam α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((deriv f z + z * deriv (deriv f) z) /
      (deriv f z + (lam : ℂ) * z * deriv (deriv f) z)).re < α := hf.2.2 z hz

theorem IsLambdaUpperConvex.one_lt {lam α : ℝ} {f : ℂ → ℂ} (hf : IsLambdaUpperConvex lam α f) :
    1 < α := by
  simpa [hf.isNormalizedAnalytic.deriv_zero] using hf.re_div_lt (mem_ball_self one_pos)

theorem IsLambdaUpperConvex.congr {lam α : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsLambdaUpperConvex lam α f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsLambdaUpperConvex lam α f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq; have hd2 := deriv_eqOn_of_eqOn_ball hd1
  exact ⟨hf.isNormalizedAnalytic.congr heq,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.denom_ne_zero hz,
    fun z hz ↦ by rw [← hd1 hz, ← hd2 hz]; exact hf.re_div_lt hz⟩

theorem isLambdaUpperConvex_id {lam α : ℝ} (hα : 1 < α) : IsLambdaUpperConvex lam α id := by
  have hd : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
  exact ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd, deriv_const]; simp,
    fun _ _ ↦ by rw [hd, deriv_const]; simpa using hα⟩

theorem not_isLambdaUpperConvex_const (lam α : ℝ) (c : ℂ) :
    ¬ IsLambdaUpperConvex lam α (fun _ ↦ c) := fun hf ↦ not_isNormalizedAnalytic_const c hf.1

/-- At `lam = 0`, `Complex.IsLambdaUpperConvex 0 α` coincides with
`Complex.IsUpperConvexOfOrder α`. -/
theorem isLambdaUpperConvex_zero_iff {α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvex 0 α f ↔ IsUpperConvexOfOrder α f := by
  rw [isLambdaUpperConvex_iff, isUpperConvexOfOrder_iff]
  simp only [ofReal_zero, zero_mul, add_zero]
  refine ⟨fun ⟨hfA, hne, hre⟩ ↦ ⟨hfA, hne, fun z hz ↦ ?_⟩,
    fun ⟨hfA, hne, hre⟩ ↦ ⟨hfA, hne, fun z hz ↦ ?_⟩⟩
  · rw [show 1 + z * deriv (deriv f) z / deriv f z =
      (deriv f z + z * deriv (deriv f) z) / deriv f z by field_simp [hne z hz]]
    exact hre z hz
  · rw [show (deriv f z + z * deriv (deriv f) z) / deriv f z =
      1 + z * deriv (deriv f) z / deriv f z by field_simp [hne z hz]]
    exact hre z hz

/-- **Alexander's duality for upper classes.** `f ∈ Complex.IsUpperConvexOfOrder α` if and only if
`f ∈ Complex.IsNormalizedAnalytic` and `z ↦ z * deriv f z` belongs to
`Complex.IsUpperStarlikeOfOrder α`. -/
theorem isUpperConvexOfOrder_iff_isUpperStarlikeOfOrder {α : ℝ} {f : ℂ → ℂ} :
    IsUpperConvexOfOrder α f ↔
      IsNormalizedAnalytic f ∧ IsUpperStarlikeOfOrder α (fun z ↦ z * deriv f z) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hfA, hg⟩ ↦ ?_⟩
  · obtain ⟨hg_norm, hdslope, _, hlog⟩ := mul_deriv_normalized_and_deriv hf.isNormalizedAnalytic
    exact ⟨hf.isNormalizedAnalytic, hg_norm,
      fun z hz ↦ by rw [hdslope z]; exact hf.deriv_ne_zero hz,
      fun z hz ↦ by rw [hlog z hz]; exact hf.re_one_add_mul_deriv_div_lt hz⟩
  · obtain ⟨_, hdslope, _, hlog⟩ := mul_deriv_normalized_and_deriv hfA
    exact ⟨hfA, fun z hz ↦ by rw [← hdslope z]; exact hg.dslope_ne_zero hz,
      fun z hz ↦ by rw [← hlog z hz]; exact hg.re_logDerivNormalized_lt hz⟩

/-- **Alexander's duality for $\lambda$-upper classes.** `f ∈ Complex.IsLambdaUpperConvex lam α` if
and only if `f ∈ Complex.IsNormalizedAnalytic` and `z ↦ z * deriv f z` belongs to
`Complex.IsLambdaUpperStarlike lam α`. -/
theorem isLambdaUpperConvex_iff_isLambdaUpperStarlike {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvex lam α f ↔
      IsNormalizedAnalytic f ∧ IsLambdaUpperStarlike lam α (fun z ↦ z * deriv f z) := by
  have halg : ∀ a b c d : ℂ, (1 - c) * a + c * (a + b * d) = a + c * b * d :=
    fun _ _ _ _ ↦ by ring
  refine ⟨fun hf ↦ ?_, fun ⟨hfA, hg⟩ ↦ ?_⟩
  · obtain ⟨hg_norm, hdslope, hderiv, _⟩ := mul_deriv_normalized_and_deriv hf.isNormalizedAnalytic
    refine ⟨hf.isNormalizedAnalytic, hg_norm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hdslope z, hderiv z hz, halg]; exact hf.denom_ne_zero hz
    · rw [hdslope z, hderiv z hz, halg]; exact hf.re_div_lt hz
  · obtain ⟨_, hdslope, hderiv, _⟩ := mul_deriv_normalized_and_deriv hfA
    refine ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have h := hg.denom_ne_zero hz; rwa [hdslope z, hderiv z hz, halg] at h
    · have h := hg.re_div_lt hz; rwa [hdslope z, hderiv z hz, halg] at h

/-- The subclass $\mathcal{M}^*(\lambda, \alpha) = \mathcal{M}(\lambda, \alpha) \cap \mathcal{V}$
of $\lambda$-upper starlike functions with nonnegative Taylor coefficients. -/
def IsLambdaUpperStarlikePos (lam α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsLambdaUpperStarlike lam α f ∧ IsNonnegativeTaylor f

theorem isLambdaUpperStarlikePos_def {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlikePos lam α f ↔
      IsLambdaUpperStarlike lam α f ∧ IsNonnegativeTaylor f := Iff.rfl

@[simp, grind =] theorem isLambdaUpperStarlikePos_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperStarlikePos lam α f ↔
      IsLambdaUpperStarlike lam α f ∧ IsNonnegativeTaylor f := Iff.rfl

theorem IsLambdaUpperStarlikePos.isLambdaUpperStarlike {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperStarlikePos lam α f) : IsLambdaUpperStarlike lam α f := hf.1

theorem IsLambdaUpperStarlikePos.isNonnegativeTaylor {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperStarlikePos lam α f) : IsNonnegativeTaylor f := hf.2

theorem IsLambdaUpperStarlikePos.isNormalizedAnalytic {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperStarlikePos lam α f) : IsNormalizedAnalytic f := hf.1.isNormalizedAnalytic

theorem IsLambdaUpperStarlikePos.one_lt {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperStarlikePos lam α f) : 1 < α := hf.1.one_lt

theorem IsLambdaUpperStarlikePos.congr {lam α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsLambdaUpperStarlikePos lam α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsLambdaUpperStarlikePos lam α f₂ := ⟨hf.1.congr heq, hf.2.congr heq⟩

theorem isLambdaUpperStarlikePos_id {lam α : ℝ} (hα : 1 < α) :
    IsLambdaUpperStarlikePos lam α id := ⟨isLambdaUpperStarlike_id hα, isNonnegativeTaylor_id⟩

theorem not_isLambdaUpperStarlikePos_const (lam α : ℝ) (c : ℂ) :
    ¬ IsLambdaUpperStarlikePos lam α (fun _ ↦ c) :=
  fun hf ↦ not_isLambdaUpperStarlike_const _ _ c hf.1

/-- The subclass $\mathcal{N}^*(\lambda, \alpha) = \mathcal{N}(\lambda, \alpha) \cap \mathcal{V}$
of $\lambda$-upper convex functions with nonnegative Taylor coefficients. -/
def IsLambdaUpperConvexPos (lam α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsLambdaUpperConvex lam α f ∧ IsNonnegativeTaylor f

theorem isLambdaUpperConvexPos_def {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvexPos lam α f ↔
      IsLambdaUpperConvex lam α f ∧ IsNonnegativeTaylor f := Iff.rfl

@[simp, grind =] theorem isLambdaUpperConvexPos_iff {lam α : ℝ} {f : ℂ → ℂ} :
    IsLambdaUpperConvexPos lam α f ↔
      IsLambdaUpperConvex lam α f ∧ IsNonnegativeTaylor f := Iff.rfl

theorem IsLambdaUpperConvexPos.isLambdaUpperConvex {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvexPos lam α f) : IsLambdaUpperConvex lam α f := hf.1

theorem IsLambdaUpperConvexPos.isNonnegativeTaylor {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvexPos lam α f) : IsNonnegativeTaylor f := hf.2

theorem IsLambdaUpperConvexPos.isNormalizedAnalytic {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvexPos lam α f) : IsNormalizedAnalytic f := hf.1.isNormalizedAnalytic

theorem IsLambdaUpperConvexPos.one_lt {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvexPos lam α f) : 1 < α := hf.1.one_lt

theorem IsLambdaUpperConvexPos.congr {lam α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsLambdaUpperConvexPos lam α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsLambdaUpperConvexPos lam α f₂ := ⟨hf.1.congr heq, hf.2.congr heq⟩

theorem isLambdaUpperConvexPos_id {lam α : ℝ} (hα : 1 < α) : IsLambdaUpperConvexPos lam α id :=
  ⟨isLambdaUpperConvex_id hα, isNonnegativeTaylor_id⟩

theorem not_isLambdaUpperConvexPos_const (lam α : ℝ) (c : ℂ) :
    ¬ IsLambdaUpperConvexPos lam α (fun _ ↦ c) := fun hf ↦ not_isLambdaUpperConvex_const _ _ c hf.1

end Classes

/-! ### Half-plane norm characterization and coefficient criteria -/

section Coefficients

/-- **Half-plane norm characterization.** For `1 < α` and `N D : ℂ`,
`‖N - D‖ < ‖N - (2 * α - 1) * D‖` if and only if `D ≠ 0` and `(N / D).re < α`. -/
theorem re_div_lt_iff_norm_sub_lt {α : ℝ} (hα : 1 < α) {N D : ℂ} :
    ‖N - D‖ < ‖N - ((2 * α - 1 : ℝ) : ℂ) * D‖ ↔ D ≠ 0 ∧ (N / D).re < α := by
  have hsq_lt : ‖N - D‖ < ‖N - ((2 * α - 1 : ℝ) : ℂ) * D‖ ↔
      normSq (N - D) < normSq (N - ((2 * α - 1 : ℝ) : ℂ) * D) := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  have hdiff : normSq (N - ((2 * α - 1 : ℝ) : ℂ) * D) - normSq (N - D) =
      4 * (α - 1) * (α * normSq D - (N.re * D.re + N.im * D.im)) := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero]; ring
  have hlt_eq : normSq (N - D) < normSq (N - ((2 * α - 1 : ℝ) : ℂ) * D) ↔
      N.re * D.re + N.im * D.im < α * normSq D := by
    rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left (by linarith), sub_pos]
  rw [hsq_lt, hlt_eq]
  constructor
  · intro h
    have hD : D ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hns : 0 < D.re * D.re + D.im * D.im := by simpa [normSq_apply] using normSq_pos.mpr hD
    refine ⟨hD, ?_⟩
    rw [div_re, ← add_div, normSq_apply, div_lt_iff₀ hns]; simpa [normSq_apply] using h
  · rintro ⟨hD, hre⟩
    have hns : 0 < D.re * D.re + D.im * D.im := by simpa [normSq_apply] using normSq_pos.mpr hD
    rw [div_re, ← add_div, normSq_apply, div_lt_iff₀ hns] at hre; simpa [normSq_apply] using hre

private lemma hasSum_dslope_sub_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 2) * z ^ (n + 1)) (dslope f 0 z - 1) := by
  have hq := hf.differentiableOn_dslope
  have hcoeff : ∀ n : ℕ, taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := fun n ↦ by
    let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => taylorCoeffZero (dslope f 0) m
    have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) (f w) := by
      intro w hw
      have h1 : HasSum (fun m : ℕ ↦ taylorCoeffZero (dslope f 0) m * w ^ (m + 1)) (f w) := by
        rw [hf.eq_mul_dslope w]
        exact ((hasSum_taylorCoeffZero_mul_pow hq hw).mul_left w).congr_fun fun m ↦ by
          rw [pow_succ]; ring
      exact (hasSum_nat_add_iff' (f := fun k ↦ a k * w ^ k) 1).mp (by simpa [a] using h1)
    exact (taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)).symm
  have hs : HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * z ^ n) (dslope f 0 z) :=
    (hasSum_taylorCoeffZero_mul_pow hq hz).congr_fun fun n ↦ by rw [hcoeff n]
  simpa [Finset.sum_range_one, hf.deriv_zero] using (hasSum_nat_add_iff' 1).mpr hs

private lemma hasSum_deriv_mul_pow {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) * z ^ n) (deriv f z) :=
  (hasSum_taylorCoeffZero_mul_pow (hf.differentiableOn.deriv isOpen_ball) hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
      Nat.cast_mul]
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn]

private lemma hasSum_deriv_sub_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1))
      (deriv f z - 1) := by
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_deriv_mul_pow hf hz)
  rw [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, taylorCoeffZero_one,
    hf.deriv_zero, pow_zero, mul_one] at hs
  exact hs

private lemma taylorCoeffZero_mul_deriv_succ_succ {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (n : ℕ) :
    taylorCoeffZero (fun w ↦ w * deriv f w) (n + 2) =
      ((n + 2 : ℝ) : ℂ) * taylorCoeffZero f (n + 2) := by
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (z * deriv f z) := fun z hz ↦ by
    have hmul : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) * z ^ (m + 1))
        (z * deriv f z) :=
      ((hasSum_deriv_mul_pow hf hz).mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring
    exact (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by simpa [a] using hmul)
  have heq := taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 2)
  rw [heq]; dsimp [a]; push_cast; ring

private lemma isNonnegativeTaylor_mul_deriv {f : ℂ → ℂ} (hf : IsNonnegativeTaylor f) :
    IsNonnegativeTaylor (fun z ↦ z * deriv f z) := by
  refine ⟨(mul_deriv_normalized_and_deriv hf.isNormalizedAnalytic).1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [taylorCoeffZero_mul_deriv_succ_succ hf.isNormalizedAnalytic m,
    hf.taylorCoeffZero_eq_ofReal (m + 2), ← ofReal_mul, ofReal_re, ofReal_im]
  exact ⟨mul_nonneg (by positivity) (hf.taylorCoeffZero_re_nonneg (m + 2)), rfl⟩

private lemma coeff_sub_re_nonneg {lam α : ℝ} (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (n : ℕ) : 0 ≤ (n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam) := by
  have h0 : 0 ≤ 2 - (2 * α - 1) * (1 + lam) := by linarith
  have h1 : 0 ≤ 1 - (2 * α - 1) * lam := by
    have : 1 - (2 * α - 1) * lam = (2 - (2 * α - 1) * (1 + lam)) + 2 * (α - 1) := by ring
    linarith
  rw [show (n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam) =
    (2 - (2 * α - 1) * (1 + lam)) + (n : ℝ) * (1 - (2 * α - 1) * lam) by ring]
  exact add_nonneg h0 (mul_nonneg (Nat.cast_nonneg n) h1)

private lemma coeff_linear_pos {lam α : ℝ} (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) (n : ℕ) :
    0 < (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α := by
  have h1 : 0 < ((n : ℝ) + 1) * (1 - lam) := mul_pos (by positivity) (sub_pos.mpr hlam1)
  have h2 := coeff_sub_re_nonneg hα1 hcond n
  have heq : 2 * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) =
      ((n : ℝ) + 1) * (1 - lam) + ((n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam)) := by
    ring
  linarith

private lemma tsum_norm_mul_pow_lt_of_nonneg {w : ℕ → ℝ} {M : ℝ} (hw : ∀ n : ℕ, 0 ≤ w n)
    (hsum : Summable w) (hle : ∑' n : ℕ, w n ≤ M) (hM : 0 < M) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ∑' n : ℕ, w n * ‖z‖ ^ (n + 1) < M := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hzero : ∀ n : ℕ, w n = 0
  · simpa [hzero] using hM
  · push Not at hzero; obtain ⟨n₀, hn₀⟩ := hzero
    have hpow_lt : ‖z‖ ^ (n₀ + 1) < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero n₀)
    have hlt_i : w n₀ * ‖z‖ ^ (n₀ + 1) < w n₀ :=
      (mul_lt_iff_lt_one_right (lt_of_le_of_ne (hw n₀) (Ne.symm hn₀))).mpr hpow_lt
    exact (hsum.tsum_lt_tsum_of_nonneg
      (fun n ↦ mul_nonneg (hw n) (pow_nonneg (norm_nonneg z) (n + 1)))
      (fun n ↦ mul_le_of_le_one_right (hw n) (pow_le_one₀ (norm_nonneg z) hz1.le))
      hlt_i).trans_le hle

private lemma norm_tsum_ofReal_mul_le {f : ℂ → ℂ} {c b : ℕ → ℝ} {S : ℂ} {z : ℂ}
    (hc : ∀ n : ℕ, 0 ≤ c n) (hsum : Summable (fun n ↦ b n * ‖z‖ ^ (n + 1)))
    (hle : ∀ n : ℕ, c n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) ≤ b n * ‖z‖ ^ (n + 1))
    (hs : HasSum (fun n : ℕ ↦ (c n : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1)) S) :
    ‖S‖ ≤ ∑' n : ℕ, c n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) ∧
      Summable (fun n : ℕ ↦ c n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1)) := by
  have hnrm : (fun n : ℕ ↦ ‖(c n : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1)‖) =
      fun n ↦ c n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) := by
    ext n; rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (hc n), norm_pow]
  have hs_n : Summable (fun n : ℕ ↦ c n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg (hc n) (norm_nonneg _))
      (pow_nonneg (norm_nonneg z) _)) hle hsum
  refine ⟨?_, hs_n⟩
  rw [← hs.tsum_eq]; exact (norm_tsum_le_tsum_norm (by rwa [hnrm])).trans_eq (by rw [hnrm])

/-- **Sufficient coefficient criterion for $\mathcal{M}(\lambda, \alpha)$.** -/
theorem isLambdaUpperStarlike_of_tsum_le {lam α : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (hs : Summable (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖))
    (hle : ∑' n : ℕ,
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ‖taylorCoeffZero f (n + 2)‖ ≤ α - 1) :
    IsLambdaUpperStarlike lam α f := by
  let c : ℕ → ℝ := fun n ↦ (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α
  let w : ℕ → ℝ := fun n ↦ c n * ‖taylorCoeffZero f (n + 2)‖
  let c1 : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * (1 - lam)
  let c2 : ℕ → ℝ := fun n ↦ (n + 2 : ℝ) - (2 * α - 1) * (1 + (n + 1 : ℝ) * lam)
  have hc_pos : ∀ n : ℕ, 0 < c n := coeff_linear_pos hlam1 hα1 hcond
  have hc1_nn : ∀ n : ℕ, 0 ≤ c1 n := fun n ↦ mul_nonneg (by positivity) (sub_pos.mpr hlam1).le
  have hc2_nn : ∀ n : ℕ, 0 ≤ c2 n := coeff_sub_re_nonneg hα1 hcond
  have hsum_2w : Summable (fun n : ℕ ↦ 2 * w n) := hs.mul_left 2
  have htw_le : ∑' n : ℕ, 2 * w n ≤ 2 * (α - 1) := by rw [tsum_mul_left]; linarith
  have _ := hlam0
  have h_sub_le : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv f z - ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z)‖ <
        ‖deriv f z - ((2 * α - 1 : ℝ) : ℂ) *
          ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z)‖ := by
    intro z hz
    have hq := hasSum_dslope_sub_one hf hz; have hd := hasSum_deriv_sub_one hf hz
    let N : ℂ := deriv f z
    let D : ℂ := (1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z
    have hD_sub : HasSum (fun n : ℕ ↦
        ((1 + (n + 1 : ℝ) * lam : ℝ) : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1)) (D - 1) := by
      have hlin := (hq.mul_left (1 - (lam : ℂ))).add (hd.mul_left (lam : ℂ))
      rw [show (1 - (lam : ℂ)) * (dslope f 0 z - 1) + (lam : ℂ) * (deriv f z - 1) = D - 1 by
        dsimp [D]; ring] at hlin
      exact hlin.congr_fun fun n ↦ by push_cast; ring
    have hND_sum : HasSum (fun n : ℕ ↦ (c1 n : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1))
        (N - D) := by
      have hsub := hd.sub hD_sub
      rw [show (deriv f z - 1) - (D - 1) = N - D by dsimp [N]; ring] at hsub
      exact hsub.congr_fun fun n ↦ by dsimp [c1]; push_cast; ring
    have hRem_sum : HasSum (fun n : ℕ ↦ (c2 n : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1))
        (N - ((2 * α - 1 : ℝ) : ℂ) * D + ((2 * (α - 1) : ℝ) : ℂ)) := by
      have hsub := hd.sub (hD_sub.mul_left ((2 * α - 1 : ℝ) : ℂ))
      rw [show (deriv f z - 1) - ((2 * α - 1 : ℝ) : ℂ) * (D - 1) =
        N - ((2 * α - 1 : ℝ) : ℂ) * D + ((2 * (α - 1) : ℝ) : ℂ) by dsimp [N]; push_cast; ring]
        at hsub
      exact hsub.congr_fun fun n ↦ by dsimp [c2]; push_cast; ring
    have hc_add : ∀ n : ℕ, c1 n + c2 n = 2 * c n := fun n ↦ by dsimp [c1, c2, c]; ring
    have hle1 : ∀ n : ℕ, c1 n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) ≤
        2 * w n * ‖z‖ ^ (n + 1) := fun n ↦ by
      calc c1 n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1)
          ≤ (c1 n + c2 n) * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) := by
            gcongr; linarith [hc2_nn n]
        _ = 2 * w n * ‖z‖ ^ (n + 1) := by dsimp [w]; rw [hc_add n]; ring
    have hle2 : ∀ n : ℕ, c2 n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) ≤
        2 * w n * ‖z‖ ^ (n + 1) := fun n ↦ by
      calc c2 n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1)
          ≤ (c1 n + c2 n) * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) := by
            gcongr; linarith [hc1_nn n]
        _ = 2 * w n * ‖z‖ ^ (n + 1) := by dsimp [w]; rw [hc_add n]; ring
    have hw_nn : ∀ n : ℕ, 0 ≤ 2 * w n := fun n ↦
      mul_nonneg zero_le_two (mul_nonneg (hc_pos n).le (norm_nonneg _))
    have hsum_2wz : Summable (fun n : ℕ ↦ 2 * w n * ‖z‖ ^ (n + 1)) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw_nn n) (pow_nonneg (norm_nonneg z) _))
        (fun n ↦ mul_le_of_le_one_right (hw_nn n)
          (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le))
        hsum_2w
    obtain ⟨hn1, hs1⟩ := norm_tsum_ofReal_mul_le hc1_nn hsum_2wz hle1 hND_sum
    obtain ⟨hn2, hs2⟩ := norm_tsum_ofReal_mul_le hc2_nn hsum_2wz hle2 hRem_sum
    have hsum_add : (∑' n : ℕ, c1 n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1)) +
        ∑' n : ℕ, c2 n * ‖taylorCoeffZero f (n + 2)‖ * ‖z‖ ^ (n + 1) =
        ∑' n : ℕ, 2 * w n * ‖z‖ ^ (n + 1) := by
      rw [← hs1.tsum_add hs2]; congr 1 with n; rw [← add_mul, ← add_mul, hc_add n]; ring
    have hstrict := tsum_norm_mul_pow_lt_of_nonneg hw_nn hsum_2w htw_le (by linarith) hz
    have htri := norm_sub_le (N - ((2 * α - 1 : ℝ) : ℂ) * D + ((2 * (α - 1) : ℝ) : ℂ))
      (N - ((2 * α - 1 : ℝ) : ℂ) * D)
    rw [show (N - ((2 * α - 1 : ℝ) : ℂ) * D + ((2 * (α - 1) : ℝ) : ℂ)) -
      (N - ((2 * α - 1 : ℝ) : ℂ) * D) = ((2 * (α - 1) : ℝ) : ℂ) by ring,
      norm_real, Real.norm_of_nonneg (by linarith)] at htri
    linarith
  exact ⟨hf, fun z hz ↦ ((re_div_lt_iff_norm_sub_lt hα1).mp (h_sub_le z hz)).1,
    fun z hz ↦ ((re_div_lt_iff_norm_sub_lt hα1).mp (h_sub_le z hz)).2⟩

/-- **Sufficient coefficient criterion for $\mathcal{N}(\lambda, \alpha)$.** -/
theorem isLambdaUpperConvex_of_tsum_le {lam α : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2)
    (hs : Summable (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero f (n + 2)‖))
    (hle : ∑' n : ℕ,
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        ‖taylorCoeffZero f (n + 2)‖ ≤ α - 1) :
    IsLambdaUpperConvex lam α f := by
  have hnorm_eq : ∀ n : ℕ,
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          ‖taylorCoeffZero (fun w ↦ w * deriv f w) (n + 2)‖ =
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          ‖taylorCoeffZero f (n + 2)‖ := fun n ↦ by
    rw [taylorCoeffZero_mul_deriv_succ_succ hf n, norm_mul, norm_real,
      Real.norm_of_nonneg (by positivity)]; ring
  refine isLambdaUpperConvex_iff_isLambdaUpperStarlike.mpr ⟨hf,
    isLambdaUpperStarlike_of_tsum_le (mul_deriv_normalized_and_deriv hf).1
      hlam0 hlam1 hα1 hcond ?_ ?_⟩
  · simpa only [hnorm_eq] using hs
  · simpa only [hnorm_eq] using hle

private lemma tendsto_sum_range_mul_pow (d : ℕ → ℝ) (N : ℕ) :
    Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, d n * r ^ (n + 1))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, d n)) := by
  induction N with
  | zero => simp
  | succ k ih =>
    simpa [Finset.sum_range_succ] using ih.add
      (tendsto_const_nhds.mul (continuousAt_id.pow (k + 1)).continuousWithinAt.tendsto)

/-- **Sharp Murugusundaramoorthy characterization of $\mathcal{M}^*(\lambda, \alpha)$.** -/
theorem isLambdaUpperStarlikePos_iff_tsum_le {lam α : ℝ} {f : ℂ → ℂ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperStarlikePos lam α f ↔
      IsNonnegativeTaylor f ∧
        Summable (fun n : ℕ ↦
          ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (taylorCoeffZero f (n + 2)).re) ∧
        ∑' n : ℕ,
          ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (taylorCoeffZero f (n + 2)).re ≤
            α - 1 := by
  let c : ℕ → ℝ := fun n ↦ (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α
  have hc_pos : ∀ n : ℕ, 0 < c n := coeff_linear_pos hlam1 hα1 hcond
  constructor
  · rintro ⟨hfM, hfV⟩
    let a : ℕ → ℝ := fun n ↦ (taylorCoeffZero f (n + 2)).re
    have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ hfV.taylorCoeffZero_re_nonneg (n + 2)
    have hterm_nn : ∀ n : ℕ, 0 ≤ c n * a n := fun n ↦ mul_nonneg (hc_pos n).le (ha_nn n)
    have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, c n * a n ≤ α - 1 := fun N ↦ by
      have h_for_r : ∀ r : ℝ, 0 ≤ r → r < 1 →
          ∑ n ∈ Finset.range N, c n * a n * r ^ (n + 1) ≤ α - 1 := fun r hr0 hr1 ↦ by
        have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hr1
        have hq : HasSum (fun n : ℕ ↦ ((a n : ℝ) : ℂ) * (r : ℂ) ^ (n + 1))
            (dslope f 0 (r : ℂ) - 1) :=
          (hasSum_dslope_sub_one hfV.isNormalizedAnalytic hz).congr_fun fun n ↦ by
            rw [hfV.taylorCoeffZero_eq_ofReal (n + 2)]
        have hd : HasSum (fun n : ℕ ↦ (((n + 2 : ℝ) * a n * r ^ (n + 1) : ℝ) : ℂ))
            (deriv f (r : ℂ) - 1) :=
          (hasSum_deriv_sub_one hfV.isNormalizedAnalytic hz).congr_fun fun n ↦ by
            rw [hfV.taylorCoeffZero_eq_ofReal (n + 2)]; push_cast; ring
        let D : ℂ := (1 - (lam : ℂ)) * dslope f 0 (r : ℂ) + (lam : ℂ) * deriv f (r : ℂ)
        have hD_sub : HasSum (fun n : ℕ ↦
            (((1 + (n + 1 : ℝ) * lam) * a n * r ^ (n + 1) : ℝ) : ℂ)) (D - 1) := by
          have hs := (hq.mul_left (1 - (lam : ℂ))).add (hd.mul_left (lam : ℂ))
          rw [show (1 - (lam : ℂ)) * (dslope f 0 (r : ℂ) - 1) + (lam : ℂ) * (deriv f (r : ℂ) - 1) =
            D - 1 by dsimp [D]; ring] at hs
          exact hs.congr_fun fun n ↦ by push_cast; ring
        have hD_re : HasSum (fun n : ℕ ↦ (1 + (n + 1 : ℝ) * lam) * a n * r ^ (n + 1))
            (D.re - 1) := by
          simpa [reCLM_apply, ← ofReal_pow] using reCLM.hasSum hD_sub
        have hD_im : D.im = 0 := by
          have him := imCLM.hasSum hD_sub; simp only [imCLM_apply, ofReal_im] at him
          simpa [imCLM_apply] using him.unique hasSum_zero
        have hd_re : HasSum (fun n : ℕ ↦ (n + 2 : ℝ) * a n * r ^ (n + 1))
            ((deriv f (r : ℂ)).re - 1) := by
          simpa [reCLM_apply, ← ofReal_pow] using reCLM.hasSum hd
        have hd_im : (deriv f (r : ℂ)).im = 0 := by
          have him := imCLM.hasSum hd; simp only [imCLM_apply, ofReal_im] at him
          simpa [imCLM_apply] using him.unique hasSum_zero
        have hD_ge_one : 1 ≤ D.re := by
          have hnn : ∀ n : ℕ, 0 ≤ (1 + (n + 1 : ℝ) * lam) * a n * r ^ (n + 1) := fun n ↦
            mul_nonneg (mul_nonneg (by positivity) (ha_nn n)) (pow_nonneg hr0 (n + 1))
          linarith [hD_re.nonneg hnn]
        have hlt := hfM.re_div_lt hz
        change (deriv f (r : ℂ) / D).re < α at hlt
        have hdiv_eq : (deriv f (r : ℂ) / D).re = (deriv f (r : ℂ)).re / D.re := by
          nth_rw 1 [show D = (D.re : ℂ) from Complex.ext rfl hD_im]
          nth_rw 1 [show deriv f (r : ℂ) = ((deriv f (r : ℂ)).re : ℂ) from Complex.ext rfl hd_im]
          rw [← ofReal_div, ofReal_re]
        rw [hdiv_eq, div_lt_iff₀ (by linarith)] at hlt
        have htsum : HasSum (fun n : ℕ ↦ c n * a n * r ^ (n + 1))
            (((deriv f (r : ℂ)).re - 1) - α * (D.re - 1)) :=
          (hd_re.sub (hD_re.mul_left α)).congr_fun fun n ↦ by dsimp [c]; ring
        have hle_sum := (htsum.summable.sum_le_tsum (Finset.range N) fun n _ ↦
          mul_nonneg (hterm_nn n) (pow_nonneg hr0 (n + 1))).trans_eq htsum.tsum_eq
        linarith
      exact le_of_tendsto (tendsto_sum_range_mul_pow (fun n ↦ c n * a n) N)
        (eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun r hr1 hrlt ↦
          h_for_r r (by linarith [abs_lt.mp (by simpa [Real.dist_eq] using hr1)]) hrlt⟩))
    exact ⟨hfV, summable_of_sum_range_le hterm_nn hfin_le,
      Real.tsum_le_of_sum_range_le hterm_nn hfin_le⟩
  · rintro ⟨hfV, hs, hle⟩
    have hnorm_eq : ∀ n : ℕ, ‖taylorCoeffZero f (n + 2)‖ = (taylorCoeffZero f (n + 2)).re :=
      fun n ↦ by
        nth_rw 1 [hfV.taylorCoeffZero_eq_ofReal (n + 2)]
        rw [norm_real, Real.norm_of_nonneg (hfV.taylorCoeffZero_re_nonneg (n + 2))]
    exact ⟨isLambdaUpperStarlike_of_tsum_le hfV.isNormalizedAnalytic hlam0 hlam1 hα1 hcond
      (by simpa only [hnorm_eq] using hs) (by simpa only [hnorm_eq] using hle), hfV⟩

/-- **Sharp Murugusundaramoorthy characterization of $\mathcal{N}^*(\lambda, \alpha)$.** -/
theorem isLambdaUpperConvexPos_iff_tsum_le {lam α : ℝ} {f : ℂ → ℂ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (hα1 : 1 < α) (hcond : (2 * α - 1) * (1 + lam) ≤ 2) :
    IsLambdaUpperConvexPos lam α f ↔
      IsNonnegativeTaylor f ∧
        Summable (fun n : ℕ ↦
          (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
            (taylorCoeffZero f (n + 2)).re) ∧
        ∑' n : ℕ,
          (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
            (taylorCoeffZero f (n + 2)).re ≤ α - 1 := by
  constructor
  · rintro ⟨hfN, hfV⟩
    obtain ⟨_, hs, hle⟩ := (isLambdaUpperStarlikePos_iff_tsum_le hlam0 hlam1 hα1 hcond).mp
      ⟨(isLambdaUpperConvex_iff_isLambdaUpperStarlike.mp hfN).2, isNonnegativeTaylor_mul_deriv hfV⟩
    have hcoeff_eq : ∀ n : ℕ,
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
            (taylorCoeffZero (fun z ↦ z * deriv f z) (n + 2)).re =
          (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
            (taylorCoeffZero f (n + 2)).re := fun n ↦ by
      rw [taylorCoeffZero_mul_deriv_succ_succ hfV.isNormalizedAnalytic n, re_ofReal_mul]; ring
    exact ⟨hfV, by simpa only [hcoeff_eq] using hs, by simpa only [hcoeff_eq] using hle⟩
  · rintro ⟨hfV, hs, hle⟩
    have hnorm_eq : ∀ n : ℕ, ‖taylorCoeffZero f (n + 2)‖ = (taylorCoeffZero f (n + 2)).re :=
      fun n ↦ by
        nth_rw 1 [hfV.taylorCoeffZero_eq_ofReal (n + 2)]
        rw [norm_real, Real.norm_of_nonneg (hfV.taylorCoeffZero_re_nonneg (n + 2))]
    exact ⟨isLambdaUpperConvex_of_tsum_le hfV.isNormalizedAnalytic hlam0 hlam1 hα1 hcond
      (by simpa only [hnorm_eq] using hs) (by simpa only [hnorm_eq] using hle), hfV⟩

end Coefficients

/-! ### Univalence theorems -/

section Univalence

private lemma coeff_convex_ge {lam α : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) (n : ℕ) :
    α - 1 ≤ (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α := by
  have hmul : (2 + (n + 1 : ℝ) * lam) * (2 * α * (1 + lam)) ≤
      (2 + (n + 1 : ℝ) * lam) * (3 + lam) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hid : 2 * (1 + lam) * ((n + 3 : ℝ) - (2 + (n + 1 : ℝ) * lam) * α) =
      (lam * (1 - lam) + (n : ℝ) * (1 - lam) * (2 + lam)) +
        ((2 + (n + 1 : ℝ) * lam) * (3 + lam) - (2 + (n + 1 : ℝ) * lam) * (2 * α * (1 + lam))) := by
    ring
  have hpoly_nn : 0 ≤ lam * (1 - lam) + (n : ℝ) * (1 - lam) * (2 + lam) :=
    add_nonneg (mul_nonneg hlam0 (sub_pos.mpr hlam1).le)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_pos.mpr hlam1).le) (by linarith))
  have h_prod_nn : 0 ≤ 2 * (1 + lam) * ((n + 3 : ℝ) - (2 + (n + 1 : ℝ) * lam) * α) := by
    linarith [hid, hpoly_nn, hmul]
  have hdiff_nn := nonneg_of_mul_nonneg_right h_prod_nn (by linarith)
  linarith

/-- **Derivative perturbation bound for $\mathcal{N}^*(\lambda, \alpha)$.** -/
theorem IsLambdaUpperConvexPos.norm_deriv_sub_one_lt_one {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvexPos lam α f) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv f z - 1‖ < 1 := by
  obtain ⟨hfV, hs, hle⟩ := (isLambdaUpperConvexPos_iff_tsum_le hlam0 hlam1 hα1 hcond).mp hf
  let a : ℕ → ℝ := fun n ↦ (taylorCoeffZero f (n + 2)).re
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ hfV.taylorCoeffZero_re_nonneg (n + 2)
  have hterm_le : ∀ n : ℕ, (α - 1) * ((n + 2 : ℝ) * a n) ≤
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * a n := fun n ↦ by
    calc (α - 1) * ((n + 2 : ℝ) * a n)
        ≤ ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * ((n + 2 : ℝ) * a n) :=
          mul_le_mul_of_nonneg_right (coeff_convex_ge hlam0 hlam1 hcond n)
            (mul_nonneg (by positivity) (ha_nn n))
      _ = (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * a n := by ring
  have hα_pos : 0 < α - 1 := sub_pos.mpr hα1
  have hs_mul : Summable (fun n : ℕ ↦ (α - 1) * ((n + 2 : ℝ) * a n)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg hα_pos.le (mul_nonneg (by positivity) (ha_nn n)))
      hterm_le hs
  have hs_na : Summable (fun n : ℕ ↦ (n + 2 : ℝ) * a n) := by
    simpa [hα_pos.ne'] using hs_mul.mul_left (α - 1)⁻¹
  have hle_na : ∑' n : ℕ, (n + 2 : ℝ) * a n ≤ 1 := by
    have hle_mul : (α - 1) * ∑' n : ℕ, (n + 2 : ℝ) * a n ≤ α - 1 := by
      rw [← tsum_mul_left]; exact (hs_mul.tsum_le_tsum hterm_le hs).trans hle
    nlinarith
  have hd_sum : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * ((a n : ℝ) : ℂ) * z ^ (n + 1))
      (deriv f z - 1) :=
    (hasSum_deriv_sub_one hfV.isNormalizedAnalytic hz).congr_fun fun n ↦ by
      rw [hfV.taylorCoeffZero_eq_ofReal (n + 2)]
  have hnrm_eq : (fun n : ℕ ↦ ‖((n + 2 : ℕ) : ℂ) * ((a n : ℝ) : ℂ) * z ^ (n + 1)‖) =
      fun n : ℕ ↦ (n + 2 : ℝ) * a n * ‖z‖ ^ (n + 1) := by
    ext n
    have h1 : ‖((n + 2 : ℕ) : ℂ)‖ = (n + 2 : ℝ) := by norm_cast
    have h2 : ‖((a n : ℝ) : ℂ)‖ = a n := by rw [norm_real, Real.norm_of_nonneg (ha_nn n)]
    rw [norm_mul, norm_mul, h1, h2, norm_pow]
  have hs_z : Summable (fun n : ℕ ↦ (n + 2 : ℝ) * a n * ‖z‖ ^ (n + 1)) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (by positivity) (ha_nn n)) (pow_nonneg (norm_nonneg z) _))
      (fun n ↦ mul_le_of_le_one_right (mul_nonneg (by positivity) (ha_nn n))
        (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le))
      hs_na
  have hnorm_le : ‖deriv f z - 1‖ ≤ ∑' n : ℕ, (n + 2 : ℝ) * a n * ‖z‖ ^ (n + 1) := by
    rw [← hd_sum.tsum_eq]
    exact (norm_tsum_le_tsum_norm (by rwa [hnrm_eq])).trans_eq (by rw [hnrm_eq])
  exact hnorm_le.trans_lt (tsum_norm_mul_pow_lt_of_nonneg
    (fun n ↦ mul_nonneg (by positivity) (ha_nn n)) hs_na hle_na zero_lt_one hz)

/-- **Univalence of $\mathcal{N}^*(\lambda, \alpha)$.** -/
theorem IsLambdaUpperConvexPos.isSchlicht {lam α : ℝ} {f : ℂ → ℂ}
    (hf : IsLambdaUpperConvexPos lam α f) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hα1 : 1 < α)
    (hcond : (2 * α - 1) * (1 + lam) ≤ 2) : IsSchlicht f :=
  isSchlicht_of_norm_deriv_sub_one_lt_one hf.isNormalizedAnalytic
    fun _ hz ↦ hf.norm_deriv_sub_one_lt_one hlam0 hlam1 hα1 hcond hz

private lemma exists_holomorphic_log_deriv_on_ball {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv (deriv f) z / deriv f z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (L z) = deriv f z := by
  have hf1 := hf.differentiableOn.deriv isOpen_ball
  obtain ⟨H, hH⟩ := ((hf1.deriv isOpen_ball).div hf1 hne).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ H z - H 0
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt L (deriv (deriv f) z / deriv f z) z :=
    fun z hz ↦ (hH z hz).sub_const (H 0)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun w ↦ deriv f w * Complex.exp (-L w)) 0 z :=
    fun z hz ↦ (((hf1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hL z hz).neg.cexp).congr_deriv (by have := hne z hz; field_simp [this]; ring)
  refine ⟨L, fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt, by simp [L], hL,
    fun z hz ↦ ?_⟩
  have hkz : deriv f z * Complex.exp (-L z) = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self one_pos)).trans (by simp [L, hf.deriv_zero])
  rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

private lemma re_div_one_sub_le_neg_half {w : ℂ} (hw1 : w ≠ 1) (hnorm : 1 ≤ ‖w‖) :
    (w / (1 - w)).re ≤ -(1 / 2 : ℝ) := by
  have hns_pos : 0 < normSq (1 - w) := normSq_pos.mpr (sub_ne_zero.mpr hw1.symm)
  have hns_ge : 1 ≤ normSq w := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hid : 2 * (w.re - normSq w) + normSq (1 - w) = 1 - normSq w := by
    simp only [normSq_apply, sub_re, sub_im, one_re, one_im]; ring
  have hre_eq : (w / (1 - w)).re = (w.re - normSq w) / normSq (1 - w) := by
    rw [div_re, normSq_apply]; simp only [sub_re, sub_im, one_re, one_im, normSq_apply]; ring
  rw [hre_eq, div_le_iff₀ hns_pos]; linarith

/-- **Noshiro–Warschawski positivity for $\mathcal{N}(\alpha)$ ($\alpha \le 3 / 2$).** -/
theorem IsUpperConvexOfOrder.re_deriv_pos {α : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvexOfOrder α f)
    (hα2 : α ≤ 3 / 2) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (deriv f z).re := by
  have hα1 : 1 < α := hf.one_lt
  obtain ⟨L, hL_diff, hL0, hL_deriv, hL_exp⟩ :=
    exists_holomorphic_log_deriv_on_ball hf.isNormalizedAnalytic fun _ hw ↦ hf.deriv_ne_zero hw
  let c : ℝ := 2 * (α - 1)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le : c ≤ 1 := by dsimp [c]; linarith
  let ω : ℂ → ℂ := fun w ↦ 1 - Complex.exp (L w / (c : ℂ))
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub ((hL_diff.div_const (c : ℂ)).cexp)
  have hω0 : ω 0 = 0 := by simp [ω, hL0]
  have hω_lt : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖ω w‖ < 1 := by
    intro z₁ hz₁; by_contra hge; push Not at hge
    set r : ℝ := ‖z₁‖
    have hr1 : r < 1 := mem_ball_zero_iff.mp hz₁
    have hr0 : 0 < r := by
      by_contra hr_le
      have hz₁0 : z₁ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hr_le) (norm_nonneg z₁))
      rw [hz₁0, hω0, norm_zero] at hge; linarith
    obtain ⟨z₂, hz₂_cb, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
      (nonempty_closedBall.mpr hr0.le) (hω_diff.continuousOn.mono (closedBall_subset_ball hr1)).norm
    have hz₂_norm_ge : 1 ≤ ‖ω z₂‖ := hge.trans (hmax (mem_closedBall_zero_iff.mpr le_rfl))
    have hz₂_ball : z₂ ∈ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz₂_cb
    have hz₂_sphere : ‖z₂‖ = r := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hz₂_cb) ?_
      by_contra hlt
      have hconst := Complex.eq_const_of_exists_max (hω_diff.mono (ball_subset_ball hr1.le))
        (mem_ball_zero_iff.mpr (lt_of_not_ge hlt)) (fun w hw ↦ hmax (ball_subset_closedBall hw))
      have h0_eq := hconst (mem_ball_self hr0)
      simp only [hω0, Function.const_apply] at h0_eq
      rw [← h0_eq, norm_zero] at hz₂_norm_ge; linarith
    have hω_zero : ∀ k < 1, iteratedDeriv k ω 0 = 0 := fun k hk ↦ by
      cases k with
      | zero => simpa using hω0
      | succ _ => omega
    have hωz₂_ne : ω z₂ ≠ 0 := norm_pos_iff.mp (by linarith)
    obtain ⟨k, hk_ge, hk_eq⟩ :=
      jacks_lemma_of_order hr0 hr1 le_rfl hω_diff hω_zero hz₂_sphere hmax hωz₂_ne
    have hω_hd : HasDerivAt ω
        (-(deriv (deriv f) z₂ / deriv f z₂ / (c : ℂ)) * Complex.exp (L z₂ / (c : ℂ))) z₂ :=
      (((hL_deriv z₂ hz₂_ball).div_const (c : ℂ)).cexp.const_sub 1).congr_deriv (by ring)
    have hexp_eq : Complex.exp (L z₂ / (c : ℂ)) = 1 - ω z₂ := by simp [ω]
    have h1ω_ne : ω z₂ ≠ 1 := fun h1 ↦ Complex.exp_ne_zero _ (by rw [hexp_eq, h1, sub_self])
    have hmul_eq : z₂ * deriv (deriv f) z₂ / deriv f z₂ =
        -((c * k : ℝ) : ℂ) * (ω z₂ / (1 - ω z₂)) := by
      have hderiv_ω : deriv ω z₂ = -(deriv (deriv f) z₂ / deriv f z₂ / (c : ℂ)) * (1 - ω z₂) := by
        rw [hω_hd.deriv, hexp_eq]
      have hsub_ne : 1 - ω z₂ ≠ 0 := sub_ne_zero.mpr h1ω_ne.symm
      have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc_pos.ne'
      have hdiv_c : z₂ * deriv ω z₂ / (1 - ω z₂) =
          -(z₂ * deriv (deriv f) z₂ / deriv f z₂) / (c : ℂ) := by
        rw [hderiv_ω]; field_simp [hsub_ne, hc_ne]
      calc z₂ * deriv (deriv f) z₂ / deriv f z₂
          = -(c : ℂ) * (z₂ * deriv ω z₂ / (1 - ω z₂)) := by rw [hdiv_c]; field_simp [hc_ne]
        _ = -(c : ℂ) * ((z₂ * deriv ω z₂ / ω z₂) * (ω z₂ / (1 - ω z₂))) := by
            field_simp [hωz₂_ne, hsub_ne]
        _ = -((c * k : ℝ) : ℂ) * (ω z₂ / (1 - ω z₂)) := by
            have hck_eq : -(c : ℂ) * (k : ℂ) = -((c * k : ℝ) : ℂ) := by
              dsimp [c]; push_cast; ring
            rw [hk_eq, ← mul_assoc, hck_eq]
    have hre_ge : α ≤ (1 + z₂ * deriv (deriv f) z₂ / deriv f z₂).re := by
      rw [hmul_eq, add_re, one_re, neg_mul, neg_re, re_ofReal_mul]
      have hwk := re_div_one_sub_le_neg_half h1ω_ne hz₂_norm_ge
      have hck : 1 ≤ k := by exact_mod_cast hk_ge
      have hck_pos : 0 < c * k := mul_pos hc_pos (by linarith)
      have hprod : c * k * (1 / 2 : ℝ) ≤ -(c * k * (ω z₂ / (1 - ω z₂)).re) := by nlinarith
      have hhalf : α - 1 ≤ c * k * (1 / 2 : ℝ) := by dsimp [c]; nlinarith
      linarith
    exact not_lt_of_ge hre_ge (hf.re_one_add_mul_deriv_div_lt hz₂_ball)
  let θ : ℂ → ℝ := fun w ↦ (L w / (c : ℂ)).im
  have hcos_pos : ∀ w ∈ Metric.ball (0 : ℂ) 1, 0 < Real.cos (θ w) := fun w hw ↦ by
    have hnorm : ‖Complex.exp (L w / (c : ℂ)) - 1‖ < 1 := by
      simpa [ω, norm_sub_rev] using hω_lt w hw
    have hexp_re := re_pos_of_norm_sub_one_lt_one hnorm
    rw [Complex.exp_re] at hexp_re
    exact pos_of_mul_pos_right hexp_re (Real.exp_pos _).le
  have hray_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hθ_cont : ContinuousOn (fun t : ℝ ↦ θ ((t : ℂ) * z)) (Set.Icc 0 1) := fun t ht ↦ by
    have hL_at : ContinuousAt θ ((t : ℂ) * z) := Complex.continuous_im.continuousAt.comp
      ((hL_diff.differentiableAt (isOpen_ball.mem_nhds (hray_mem t ht))).continuousAt.div_const _)
    exact (hL_at.comp (f := fun s : ℝ ↦ (s : ℂ) * z)
      (continuous_ofReal.continuousAt.mul continuousAt_const)).continuousWithinAt
  have hθ0 : θ 0 = 0 := by simp [θ, hL0]
  have hθ_lt : θ z < Real.pi / 2 := by
    by_contra hge; push Not at hge
    obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc zero_le_one hθ_cont
      (show Real.pi / 2 ∈ Set.Icc (θ (((0 : ℝ) : ℂ) * z)) (θ (((1 : ℝ) : ℂ) * z)) by
        simpa [hθ0] using ⟨by linarith [Real.pi_pos], hge⟩)
    dsimp only at hθt; have hcp := hcos_pos ((t : ℂ) * z) (hray_mem t ht)
    rw [hθt, Real.cos_pi_div_two] at hcp; exact lt_irrefl 0 hcp
  have hθ_gt : -(Real.pi / 2) < θ z := by
    by_contra hle; push Not at hle
    obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc' zero_le_one hθ_cont
      (show -(Real.pi / 2) ∈ Set.Icc (θ (((1 : ℝ) : ℂ) * z)) (θ (((0 : ℝ) : ℂ) * z)) by
        simpa [hθ0] using ⟨hle, by linarith [Real.pi_pos]⟩)
    dsimp only at hθt; have hcp := hcos_pos ((t : ℂ) * z) (hray_mem t ht)
    rw [hθt, Real.cos_neg, Real.cos_pi_div_two] at hcp; exact lt_irrefl 0 hcp
  have hLim : (L z).im = c * θ z := by
    rw [show L z = (c : ℂ) * (L z / (c : ℂ)) from
      (mul_div_cancel₀ _ (ofReal_ne_zero.mpr hc_pos.ne')).symm, im_ofReal_mul]
  rw [← hL_exp z hz, Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by rw [hLim]; nlinarith [Real.pi_pos], by rw [hLim]; nlinarith [Real.pi_pos]⟩)

/-- **Univalence of $\mathcal{N}(\alpha)$ for $\alpha \le 3 / 2$.** -/
theorem IsUpperConvexOfOrder.isSchlicht {α : ℝ} {f : ℂ → ℂ} (hf : IsUpperConvexOfOrder α f)
    (hα2 : α ≤ 3 / 2) : IsSchlicht f :=
  (isNoshiroWarschawski_iff_deriv_re_pos.mpr
    ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.re_deriv_pos hα2 hz⟩).isSchlicht

end Univalence

/-! ### Sharpness witnesses and counterexamples -/

section Counterexamples

private lemma quad_nonneg_taylor_and_coeff {a : ℝ} (ha : 0 ≤ a) :
    IsNonnegativeTaylor (fun z : ℂ ↦ z + (a : ℂ) * z ^ 2) ∧
      taylorCoeffZero (fun z : ℂ ↦ z + (a : ℂ) * z ^ 2) 2 = (a : ℂ) ∧
      ∀ n : ℕ, taylorCoeffZero (fun z : ℂ ↦ z + (a : ℂ) * z ^ 2) (n + 3) = 0 := by
  let f : ℂ → ℂ := fun z ↦ z + (a : ℂ) * z ^ 2
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_const (a : ℂ)).mul (differentiableOn_id.pow 2))
  have hf_hd : HasDerivAt f 1 0 := by
    simpa [f] using (hasDerivAt_id' (0 : ℂ)).fun_add
      ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (a : ℂ))
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], hf_hd.deriv⟩
  let c : ℕ → ℂ := fun n ↦ if n = 1 then 1 else if n = 2 then (a : ℂ) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := fun z _ ↦ by
    have hs : HasSum (fun n : ℕ ↦ c n * z ^ n) (∑ n ∈ Finset.range 3, c n * z ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
        simp [c, show 3 + k ≠ 1 by omega, show 3 + k ≠ 2 by omega]
    simpa [Finset.sum_range_succ, c, f] using hs
  refine ⟨⟨hf_norm, fun n hn ↦ ?_⟩, ?_, fun n ↦ ?_⟩
  · rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [c, ha]
    · simp [c, show n ≠ 1 by omega, show n ≠ 2 by omega]
  · simpa [c] using taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
  · simpa [c, show n + 3 ≠ 1 by omega, show n + 3 ≠ 2 by omega] using
      taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 3)

private lemma quad_tsum_single {a : ℝ} (g : ℕ → ℝ)
    (h0 : g 0 = (a : ℝ)) (hsupp : ∀ n ≠ 0, g n = 0) : Summable g ∧ ∑' n : ℕ, g n = a :=
  ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ hsupp n (by simpa using hn),
    by rw [tsum_eq_single 0 hsupp, h0]⟩

/-- **Non-univalence of $\mathcal{M}^*(1 / 10, 4 / 3)$.** -/
theorem exists_isLambdaUpperStarlikePos_not_injOn :
    ∃ f : ℂ → ℂ, IsLambdaUpperStarlikePos (1 / 10) (4 / 3) f ∧
      ¬ Set.InjOn f (Metric.ball 0 1) := by
  let f : ℂ → ℂ := fun z ↦ z + ((5 / 8 : ℝ) : ℂ) * z ^ 2
  obtain ⟨hfV, hc2, hc3⟩ := quad_nonneg_taylor_and_coeff (a := 5 / 8) (by norm_num)
  let g : ℕ → ℝ := fun n ↦
    ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 10 : ℝ)) * (4 / 3 : ℝ)) *
      (taylorCoeffZero f (n + 2)).re
  obtain ⟨hs, hsum_eq⟩ := quad_tsum_single (a := 1 / 3) g
    (by dsimp [g, f]; rw [hc2, ofReal_re]; norm_num)
    (fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      dsimp [g, f]; rw [hc3 m, zero_re, mul_zero])
  have hfM : IsLambdaUpperStarlikePos (1 / 10) (4 / 3) f :=
    (isLambdaUpperStarlikePos_iff_tsum_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mpr ⟨hfV, hs, by rw [hsum_eq]; norm_num⟩
  refine ⟨f, hfM, fun hinj ↦ ?_⟩
  have h1 : (-9 / 10 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have h2 : (-7 / 10 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  exact (by norm_num : (-9 / 10 : ℂ) ≠ (-7 / 10 : ℂ)) (hinj h1 h2 (by dsimp [f]; norm_num))

/-- **Non-univalence of $\mathcal{M}(4 / 3)$.** -/
theorem exists_isUpperStarlikeOfOrder_not_injOn :
    ∃ f : ℂ → ℂ, IsUpperStarlikeOfOrder (4 / 3) f ∧ ¬ Set.InjOn f (Metric.ball 0 1) := by
  let f : ℂ → ℂ := fun z ↦ z * (1 - ((3 / 4 : ℝ) : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)
  let q : ℂ → ℂ := fun z ↦ (1 - ((3 / 4 : ℝ) : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ)
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - ((3 / 4 : ℝ) : ℂ) * z ∈ Complex.slitPlane := fun z hz ↦ by
    rw [Complex.mem_slitPlane_iff]; left
    have hre : z.re < 1 := (re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; linarith
  have h1z_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ((3 / 4 : ℝ) : ℂ) * z ≠ 0 :=
    fun z hz ↦ slitPlane_ne_zero (hslit z hz)
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 := fun z hz h0 ↦
    h1z_ne z hz ((cpow_eq_zero_iff _ _).mp h0).1
  have hsub_hd : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ 1 - ((3 / 4 : ℝ) : ℂ) * w)
      (-((3 / 4 : ℝ) : ℂ)) z :=
    fun z ↦ by simpa using ((hasDerivAt_id' z).const_mul ((3 / 4 : ℝ) : ℂ)).const_sub 1
  have hq_hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt q
      (((1 / 2 : ℝ) : ℂ) * (1 - ((3 / 4 : ℝ) : ℂ) * z) ^ (((1 / 2 : ℝ) : ℂ) - 1) *
        (-((3 / 4 : ℝ) : ℂ))) z :=
    fun z hz ↦ (hsub_hd z).cpow_const (c := ((1 / 2 : ℝ) : ℂ)) (hslit z hz)
  have hf_hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f
      (q z + z * (((1 / 2 : ℝ) : ℂ) * (1 - ((3 / 4 : ℝ) : ℂ) * z) ^ (((1 / 2 : ℝ) : ℂ) - 1) *
        (-((3 / 4 : ℝ) : ℂ)))) z :=
    fun z hz ↦ by simpa using (hasDerivAt_id' z).fun_mul (hq_hd z hz)
  have hf_norm : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hf_hd z hz).differentiableAt.differentiableWithinAt,
      by simp [f], by simpa [q] using (hf_hd 0 (mem_ball_self one_pos)).deriv⟩
  have hd_eq : Set.EqOn (dslope f 0) q (Metric.ball 0 1) := fun z _ ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hf_norm.deriv_zero, q]
    · rw [dslope_of_ne _ hz0, slope_def_field, hf_norm.map_zero, sub_zero, sub_zero]
      exact mul_div_cancel_left₀ _ hz0
  have hpow_sub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 - ((3 / 4 : ℝ) : ℂ) * z) ^ (((1 / 2 : ℝ) : ℂ) - 1) =
        q z * (1 - ((3 / 4 : ℝ) : ℂ) * z)⁻¹ := fun z hz ↦ by
    dsimp [q]
    rw [show ((1 / 2 : ℝ) : ℂ) - 1 = ((1 / 2 : ℝ) : ℂ) + (-1 : ℂ) by ring,
      cpow_add _ _ (h1z_ne z hz), cpow_neg_one]
  have hlog_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, (logDerivNormalized f z).re < (4 / 3 : ℝ) := by
    intro z hz
    have hdq := (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
    have hlog_eq : logDerivNormalized f z =
        (1 - (9 / 8 : ℂ) * z) / (1 - (3 / 4 : ℂ) * z) := by
      rw [logDerivNormalized_def, hdq, (hq_hd z hz).deriv, hd_eq hz, hpow_sub z hz]
      have h1ne : 1 - (3 / 4 : ℂ) * z ≠ 0 := by
        simpa [show ((3 / 4 : ℝ) : ℂ) = 3 / 4 by push_cast; rfl] using h1z_ne z hz
      rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl,
        show ((3 / 4 : ℝ) : ℂ) = 3 / 4 by push_cast; rfl]
      have hmul : z * (1 / 2 * (q z * (1 - 3 / 4 * z)⁻¹) * -(3 / 4)) / q z =
          (-(3 / 8 : ℂ) * z) / (1 - 3 / 4 * z) := by
        rw [div_eq_mul_inv,
          show z * (1 / 2 * (q z * (1 - 3 / 4 * z)⁻¹) * -(3 / 4)) * (q z)⁻¹ =
            (-(3 / 8 : ℂ) * z) * (1 - 3 / 4 * z)⁻¹ * (q z * (q z)⁻¹) by ring,
          mul_inv_cancel₀ (hq_ne z hz), mul_one, ← div_eq_mul_inv]
      rw [hmul, one_add_div h1ne]; ring
    rw [hlog_eq]
    refine ((re_div_lt_iff_norm_sub_lt (by norm_num : (1 : ℝ) < 4 / 3)).mp ?_).2
    rw [show (1 - (9 / 8 : ℂ) * z) - (1 - (3 / 4 : ℂ) * z) = -(3 / 8 : ℂ) * z by ring,
      show (1 - (9 / 8 : ℂ) * z) - ((2 * (4 / 3 : ℝ) - 1 : ℝ) : ℂ) *
        (1 - (3 / 4 : ℂ) * z) = -(2 / 3 : ℂ) + (1 / 8 : ℂ) * z by push_cast; ring]
    have h1 : ‖-(3 / 8 : ℂ) * z‖ = 3 / 8 * ‖z‖ := by rw [norm_mul]; norm_num
    have h2 : 2 / 3 - 1 / 8 * ‖z‖ ≤ ‖-(2 / 3 : ℂ) + (1 / 8 : ℂ) * z‖ := by
      have htri := norm_sub_le (-(2 / 3 : ℂ) + (1 / 8 : ℂ) * z) ((1 / 8 : ℂ) * z)
      rw [show -(2 / 3 : ℂ) + (1 / 8 : ℂ) * z - (1 / 8 : ℂ) * z = -(2 / 3 : ℂ) by ring,
        norm_neg, norm_mul, show ‖(2 / 3 : ℂ)‖ = 2 / 3 by norm_num,
        show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num] at htri
      linarith
    linarith [mem_ball_zero_iff.mp hz]
  refine ⟨fun z ↦ z * (1 - (3 / 4 : ℂ) * z) ^ ((1 / 2 : ℝ) : ℂ), ?_, fun hinj ↦ ?_⟩
  · simpa [f] using
      (⟨hf_norm, fun z hz ↦ by rw [hd_eq hz]; exact hq_ne z hz, hlog_lt⟩ :
        IsUpperStarlikeOfOrder (4 / 3) f)
  · have h89 : (8 / 9 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    refine TauCeti.deriv_ne_zero_of_injOn hf_norm.differentiableOn isOpen_ball
      (by simpa [f] using hinj) h89 ?_
    rw [(hf_hd (8 / 9 : ℂ) h89).deriv, hpow_sub _ h89,
      show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl,
      show ((3 / 4 : ℝ) : ℂ) = 3 / 4 by push_cast; rfl]
    calc q (8 / 9) + 8 / 9 * (1 / 2 * (q (8 / 9) * (1 - 3 / 4 * (8 / 9))⁻¹) * -(3 / 4))
        = q (8 / 9) * (1 - (3 / 8 : ℂ) * (8 / 9) * (1 - 3 / 4 * (8 / 9))⁻¹) := by ring
      _ = q (8 / 9) * 0 := by
          congr 1; rw [show (1 - 3 / 4 * (8 / 9 : ℂ)) = (1 / 3 : ℂ) by norm_num]; norm_num
      _ = 0 := mul_zero _

/-- **Non-univalence of $\mathcal{N}(999 / 1000, 4 / 3)$.** -/
theorem exists_isLambdaUpperConvex_not_injOn :
    ∃ f : ℂ → ℂ, IsLambdaUpperConvex (999 / 1000) (4 / 3) f ∧
      ¬ Set.InjOn f (Metric.ball 0 1) := by
  let lam : ℝ := 999 / 1000
  let c : ℂ := (4 / 3 : ℂ) * I
  let a : ℂ := 4 / 5
  let φ : ℂ → ℂ := fun z ↦ c * z / (1 - a * z)
  let f : ℂ → ℂ := fun z ↦ (Complex.exp (φ z) - 1) / c
  have hc_ne : c ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - a * z ≠ 0 := fun z hz ↦
    (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul, show ‖a‖ = 4 / 5 by norm_num [a]]
      exact (mul_lt_of_lt_one_right (by norm_num) (mem_ball_zero_iff.mp hz)).trans
        (by norm_num))).ne_zero
  have hφ_hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt φ (c / (1 - a * z) ^ 2) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ c * w) c z := by simpa using (hasDerivAt_id' z).const_mul c
    have h2 : HasDerivAt (fun w : ℂ ↦ 1 - a * w) (-a) z := by
      simpa using ((hasDerivAt_id' z).const_mul a).const_sub 1
    exact (h1.fun_div h2 (hden_ne z hz)).congr_deriv (by ring)
  have hf_hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt f (Complex.exp (φ z) / (1 - a * z) ^ 2) z := fun z hz ↦
    (((hφ_hd z hz).cexp.sub_const 1).div_const c).congr_deriv (by field_simp [hc_ne])
  have hf_norm : IsNormalizedAnalytic f := isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hf_hd z hz).differentiableAt.differentiableWithinAt,
      by simp [f, φ], by simpa [φ] using (hf_hd 0 (mem_ball_self one_pos)).deriv⟩
  have hf1_eq : Set.EqOn (deriv f) (fun z ↦ Complex.exp (φ z) / (1 - a * z) ^ 2)
      (Metric.ball 0 1) := fun z hz ↦ (hf_hd z hz).deriv
  have hf2_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv f) z = Complex.exp (φ z) * (c + 2 * a * (1 - a * z)) / (1 - a * z) ^ 4 := by
    intro z hz
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 - a * w) ^ 2) (2 * (1 - a * z) * (-a)) z := by
      simpa using (((hasDerivAt_id' z).const_mul a).const_sub 1).fun_pow 2
    have hq : HasDerivAt (fun w ↦ Complex.exp (φ w) / (1 - a * w) ^ 2)
        (Complex.exp (φ z) * (c + 2 * a * (1 - a * z)) / (1 - a * z) ^ 4) z :=
      ((hφ_hd z hz).cexp.fun_div h2 (pow_ne_zero 2 (hden_ne z hz))).congr_deriv (by
        have hdz := hden_ne z hz; field_simp [hdz]; ring)
    exact ((hf1_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq).trans hq.deriv
  have hf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦ by
    rw [hf1_eq hz]; exact div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 (hden_ne z hz))
  let u : ℂ → ℂ := fun z ↦ 1 + (lam : ℂ) * z * deriv (deriv f) z / deriv f z
  have hu_poly : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - a * z) ^ 2 * u z =
      1 + (-2 * (1 - (lam : ℂ)) * a + (lam : ℂ) * c) * z +
        (1 - 2 * (lam : ℂ)) * a ^ 2 * z ^ 2 := fun z hz ↦ by
    dsimp [u]; rw [hf1_eq hz, hf2_eq z hz]
    field_simp [Complex.exp_ne_zero (φ z), hden_ne z hz]; ring
  have hu_lower : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 / 100 : ℝ) < ‖u z‖ := fun z hz ↦ by
    let r₁ : ℂ := (11 / 25 : ℂ) - (2 / 3 : ℂ) * I
    let r₂ : ℂ := -(11 / 25 : ℂ) - (2 / 3 : ℂ) * I
    let rem1 : ℂ := (-2 * (1 - (lam : ℂ)) * a + (lam : ℂ) * c) + (r₁ + r₂)
    let rem2 : ℂ := (1 - 2 * (lam : ℂ)) * a ^ 2 - r₁ * r₂
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hfac : ∀ r : ℂ, ‖r‖ < 4 / 5 → (1 / 5 : ℝ) < ‖1 - r * z‖ := fun r hr ↦ by
      have htri := norm_sub_le (1 - r * z) (-(r * z))
      rw [show (1 - r * z) - (-(r * z)) = 1 by ring, norm_one, norm_neg, norm_mul] at htri
      nlinarith [norm_nonneg r, norm_nonneg z]
    have hr1 : ‖r₁‖ < 4 / 5 := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), ← normSq_eq_norm_sq, normSq_apply]
      dsimp [r₁]; norm_num
    have hr2 : ‖r₂‖ < 4 / 5 := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), ← normSq_eq_norm_sq, normSq_apply]
      dsimp [r₂]; norm_num
    have hmain : (1 / 25 : ℝ) < ‖(1 - r₁ * z) * (1 - r₂ * z)‖ := by
      rw [norm_mul]; nlinarith [hfac r₁ hr1, hfac r₂ hr2]
    have hrem1 : ‖rem1‖ ≤ 1 / 625 + 1 / 750 := by
      rw [show rem1 = (-(1 / 625 : ℂ)) + (-(1 / 750 : ℂ)) * I by
        dsimp [rem1, lam, a, c, r₁, r₂]; push_cast; ring]
      calc ‖-(1 / 625 : ℂ) + -(1 / 750 : ℂ) * I‖
          ≤ ‖-(1 / 625 : ℂ)‖ + ‖-(1 / 750 : ℂ) * I‖ := norm_add_le _ _
        _ = 1 / 625 + 1 / 750 := by rw [norm_mul, norm_I, mul_one, norm_neg, norm_neg]; norm_num
    have hrem2 : ‖rem2‖ = 19 / 28125 := by
      rw [show rem2 = -(19 / 28125 : ℂ) by
        dsimp [rem2, lam, a, r₁, r₂]; push_cast; ring_nf; rw [I_sq]; norm_num,
        norm_neg]; norm_num
    have hrem_lt : ‖rem1 * z + rem2 * z ^ 2‖ < 1 / 200 := by
      calc ‖rem1 * z + rem2 * z ^ 2‖ ≤ ‖rem1 * z‖ + ‖rem2 * z ^ 2‖ := norm_add_le _ _
        _ = ‖rem1‖ * ‖z‖ + ‖rem2‖ * ‖z‖ ^ 2 := by rw [norm_mul, norm_mul, norm_pow]
        _ ≤ ‖rem1‖ * 1 + ‖rem2‖ * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hz1.le (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz1.le) (norm_nonneg _))
        _ < 1 / 200 := by linarith
    have hprod_gt : (7 / 200 : ℝ) < ‖(1 - a * z) ^ 2 * u z‖ := by
      have htri := norm_sub_le ((1 - a * z) ^ 2 * u z) (rem1 * z + rem2 * z ^ 2)
      rw [show (1 - a * z) ^ 2 * u z - (rem1 * z + rem2 * z ^ 2) = (1 - r₁ * z) * (1 - r₂ * z) by
        rw [hu_poly z hz]; dsimp [rem1, rem2]; ring] at htri
      linarith
    have hden_ub : ‖(1 - a * z) ^ 2‖ < 81 / 25 := by
      have h1 : ‖1 - a * z‖ < 9 / 5 := by
        calc ‖1 - a * z‖ ≤ ‖(1 : ℂ)‖ + ‖a * z‖ := norm_sub_le _ _
          _ = 1 + (4 / 5) * ‖z‖ := by rw [norm_one, norm_mul, show ‖a‖ = 4 / 5 by norm_num [a]]
          _ < 9 / 5 := by linarith
      rw [norm_pow]; nlinarith [norm_nonneg (1 - a * z)]
    rw [norm_mul] at hprod_gt; nlinarith [norm_nonneg (u z), norm_nonneg ((1 - a * z) ^ 2)]
  have hu_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, u z ≠ 0 :=
    fun z hz ↦ norm_pos_iff.mp (lt_trans (by norm_num) (hu_lower z hz))
  have hf_conv : IsLambdaUpperConvex (999 / 1000) (4 / 3) f := by
    refine ⟨hf_norm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have hmul : deriv f z + (lam : ℂ) * z * deriv (deriv f) z = deriv f z * u z := by
        dsimp [u]; field_simp [hf_ne z hz]
      change deriv f z + (lam : ℂ) * z * deriv (deriv f) z ≠ 0
      rw [hmul]; exact mul_ne_zero (hf_ne z hz) (hu_ne z hz)
    · have hratio : (deriv f z + z * deriv (deriv f) z) /
          (deriv f z + ((999 / 1000 : ℝ) : ℂ) * z * deriv (deriv f) z) =
          ((1000 / 999 : ℝ) : ℂ) - ((1 / 999 : ℝ) : ℂ) * (u z)⁻¹ := by
        have hfz := hf_ne z hz; have huz := hu_ne z hz
        set v : ℂ := z * deriv (deriv f) z / deriv f z
        have huv : u z = 1 + (lam : ℂ) * v := by dsimp [u, v]; ring
        have hnum : (deriv f z + z * deriv (deriv f) z) / deriv f z = 1 + v := by
          dsimp [v]; field_simp [hfz]
        have hden : (deriv f z + ((999 / 1000 : ℝ) : ℂ) * z * deriv (deriv f) z) / deriv f z =
            u z := by
          rw [huv]; dsimp [v, lam]; field_simp [hfz]
        have hq_div : (deriv f z + z * deriv (deriv f) z) /
            (deriv f z + ((999 / 1000 : ℝ) : ℂ) * z * deriv (deriv f) z) = (1 + v) / u z := by
          rw [← hnum, ← hden, div_div_div_cancel_right₀ hfz]
        have hlin : 1 + v = ((1000 / 999 : ℝ) : ℂ) * u z - ((1 / 999 : ℝ) : ℂ) := by
          rw [huv]; dsimp [lam]; push_cast; ring
        rw [hq_div, hlin, sub_div, mul_div_cancel_right₀ _ huz,
          div_eq_mul_inv ((1 / 999 : ℝ) : ℂ) (u z)]
      rw [hratio, sub_re, ofReal_re, re_ofReal_mul]
      have hinv : ‖(u z)⁻¹‖ < 100 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr (hu_ne z hz)) (by norm_num)]
        linarith [hu_lower z hz]
      linarith [(abs_lt.mp ((abs_re_le_norm (u z)⁻¹).trans_lt hinv)).1]
  refine ⟨f, hf_conv, fun hinj ↦ ?_⟩
  let x : ℝ := 30 * Real.pi / (20 + 24 * Real.pi)
  have hx_pos : 0 < x := div_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [Real.pi_pos])
  have hx_lt : x < 1 := by
    rw [div_lt_one (by linarith [Real.pi_pos])]; linarith [Real.pi_lt_d2]
  have hz₁_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx_pos.le]; exact hx_lt
  have hφ_z₁ : φ (x : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by
    have hden_x : (20 + 24 * Real.pi : ℝ) ≠ 0 := by linarith [Real.pi_pos]
    have h1ax : 1 - (4 / 5 : ℝ) * x = 20 / (20 + 24 * Real.pi) := by
      dsimp [x]; field_simp [hden_x]; ring
    have hnum_x : (4 / 3 : ℝ) * x / (1 - (4 / 5 : ℝ) * x) = 2 * Real.pi := by
      rw [h1ax]; dsimp [x]; field_simp [hden_x]; ring
    calc φ (x : ℂ) = (((4 / 3 : ℝ) * x / (1 - (4 / 5 : ℝ) * x) : ℝ) : ℂ) * I := by
          dsimp [φ, c, a]; push_cast; ring
      _ = ((2 * Real.pi : ℝ) : ℂ) * I := by rw [hnum_x]
  have hf_z₁ : f (x : ℂ) = 0 := by
    dsimp [f]; rw [hφ_z₁, ofReal_mul, ofReal_ofNat, Complex.exp_two_pi_mul_I, sub_self, zero_div]
  exact ofReal_ne_zero.mpr hx_pos.ne'
    (hinj hz₁_mem (mem_ball_self one_pos) (hf_z₁.trans hf_norm.map_zero.symm))

/-- **Sharpness of `(2 * α - 1) * (1 + lam) ≤ 2` for $\mathcal{M}^*(\lambda, \alpha)$.** -/
theorem exists_isNonnegativeTaylor_tsum_le_not_isLambdaUpperStarlikePos :
    ∃ f : ℂ → ℂ, IsNonnegativeTaylor f ∧
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) ∧
      (∑' n : ℕ,
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) ≤ (4 / 3 : ℝ) - 1 ∧
      ¬ IsLambdaUpperStarlikePos (1 / 4) (4 / 3) f := by
  let f : ℂ → ℂ := fun z ↦ z + ((9 / 10 : ℝ) : ℂ) * z ^ 2
  obtain ⟨hfV, hc2, hc3⟩ := quad_nonneg_taylor_and_coeff (a := 9 / 10) (by norm_num)
  let g : ℕ → ℝ := fun n ↦
    ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
      (taylorCoeffZero f (n + 2)).re
  obtain ⟨hs, hsum_eq⟩ := quad_tsum_single (a := 3 / 10) g
    (by dsimp [g, f]; rw [hc2, ofReal_re]; norm_num)
    (fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      dsimp [g, f]; rw [hc3 m, zero_re, mul_zero])
  refine ⟨f, hfV, hs, by rw [hsum_eq]; norm_num, fun hfM ↦ ?_⟩
  have hlt := hfM.1.re_div_lt
    (by rw [mem_ball_zero_iff]; norm_num : (-9 / 10 : ℂ) ∈ Metric.ball 0 1)
  have hds : dslope f 0 (-9 / 10 : ℂ) = 19 / 100 := by
    rw [dslope_of_ne _ (by norm_num), slope_def_field]; dsimp [f]; norm_num
  have hdf : deriv f (-9 / 10 : ℂ) = -62 / 100 := by
    have hd := (hasDerivAt_id' (-9 / 10 : ℂ)).fun_add
      ((hasDerivAt_pow 2 (-9 / 10 : ℂ)).const_mul ((9 / 10 : ℝ) : ℂ))
    rw [hd.deriv]; norm_num
  rw [hds, hdf] at hlt; norm_num at hlt

/-- **Sharpness of `(2 * α - 1) * (1 + lam) ≤ 2` for $\mathcal{N}^*(\lambda, \alpha)$.** -/
theorem exists_isNonnegativeTaylor_tsum_le_not_isLambdaUpperConvexPos :
    ∃ f : ℂ → ℂ, IsNonnegativeTaylor f ∧
      Summable (fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) ∧
      (∑' n : ℕ,
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) ≤ (4 / 3 : ℝ) - 1 ∧
      ¬ IsLambdaUpperConvexPos (1 / 4) (4 / 3) f := by
  let f : ℂ → ℂ := fun z ↦ z + ((9 / 20 : ℝ) : ℂ) * z ^ 2
  obtain ⟨hfV, hc2, hc3⟩ := quad_nonneg_taylor_and_coeff (a := 9 / 20) (by norm_num)
  let g : ℕ → ℝ := fun n ↦
    (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
      (taylorCoeffZero f (n + 2)).re
  obtain ⟨hs, hsum_eq⟩ := quad_tsum_single (a := 3 / 10) g
    (by dsimp [g, f]; rw [hc2, ofReal_re]; norm_num)
    (fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      dsimp [g, f]; rw [hc3 m, zero_re, mul_zero])
  refine ⟨f, hfV, hs, by rw [hsum_eq]; norm_num, fun hfN ↦ ?_⟩
  have hlt := hfN.1.re_div_lt
    (by rw [mem_ball_zero_iff]; norm_num : (-9 / 10 : ℂ) ∈ Metric.ball 0 1)
  have hdf1 : deriv f = fun z : ℂ ↦ 1 + (9 / 10 : ℂ) * z := funext fun z ↦ by
    have hd := (hasDerivAt_id' z).fun_add ((hasDerivAt_pow 2 z).const_mul ((9 / 20 : ℝ) : ℂ))
    rw [hd.deriv]; push_cast; ring
  have hdf2 : deriv (deriv f) (-9 / 10 : ℂ) = 9 / 10 := by
    rw [hdf1]
    exact (by simpa using ((hasDerivAt_id' (-9 / 10 : ℂ)).const_mul (9 / 10 : ℂ)).const_add 1 :
      HasDerivAt _ _ _).deriv
  have hdf_pt : deriv f (-9 / 10 : ℂ) = 19 / 100 := by rw [hdf1]; norm_num
  rw [hdf2, hdf_pt] at hlt; norm_num at hlt

end Counterexamples

end Complex
