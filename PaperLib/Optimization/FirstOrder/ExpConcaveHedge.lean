module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponentially Concave Functions and the Hedge Algorithm

This module develops the theory of $\alpha$-exponentially concave loss functions on real vector
spaces and inner product spaces, together with the multiplicative-weights (Hedge) algorithm and
its constant $O(\log N / \eta)$ regret guarantee:

1. **Exponential concavity (`Optimization.IsExpConcaveOn`)**: a function $f : E \to \mathbb{R}$ is
   $\alpha$-exponentially concave on $D \subseteq E$ if $\alpha > 0$ and
   $x \mapsto \exp(-\alpha f(x))$ is concave on $D$. Includes unfolding/simplification API,
   domain convexity and restriction, parameter monotonicity
   (`Optimization.IsExpConcaveOn.mono_param`) via concavity of $t \mapsto t^{\beta / \alpha}$
   on $[0, \infty)$, and $(2 C)^{-1}$-exponential concavity of squared Euclidean distance
   $x \mapsto \|x - y\|^2$ on sublevel balls $\{x : \|x - y\|^2 \le C\}$ in any real inner
   product space (`Optimization.isExpConcaveOn_norm_sq_sub`), alongside a sharpness witness
   showing boundedness cannot be omitted (`Optimization.not_isExpConcaveOn_sq_univ`).
2. **Hedge algorithm and constant regret (`Optimization.hedgeWeights`, `Optimization.hedgePred`)**:
   multiplicative-weights probability distributions over a finite nonempty expert set $\iota$,
   positivity, simplex normalization, closed-form exponential-weights (softmax) representation
   (`Optimization.hedgeWeights_eq_softmax`), convex expert prediction aggregation, and the
   telescoping potential-function regret bound
   $\sum_{t < T} f_t(\hat{x}_t) \le \sum_{t < T} f_t(x_{t, i}) + \log |\iota| / \eta$
   (`Optimization.hedge_expConcave_regret`) proved under standard Lean axioms.

## Main declarations

- **Exponential concavity**:
  `Optimization.IsExpConcaveOn`, `Optimization.isExpConcaveOn_def`,
  `Optimization.isExpConcaveOn_iff`, `Optimization.IsExpConcaveOn.pos`,
  `Optimization.IsExpConcaveOn.concaveOn_exp`, `Optimization.IsExpConcaveOn.convex`,
  `Optimization.IsExpConcaveOn.subset`, `Optimization.IsExpConcaveOn.mono_param`,
  `Optimization.isExpConcaveOn_norm_sq_sub`, `Optimization.isExpConcaveOn_sq_Icc`,
  `Optimization.not_isExpConcaveOn_sq_univ`.
- **Hedge weights, predictions, and regret**:
  `Optimization.hedgeWeights`, `Optimization.hedgeWeights_zero`,
  `Optimization.hedgeWeights_succ`, `Optimization.hedgeWeights_pos`,
  `Optimization.hedgeWeights_nonneg`, `Optimization.sum_hedgeWeights`,
  `Optimization.hedgeWeights_eq_softmax`, `Optimization.hedgePred`,
  `Optimization.hedgePred_def`, `Optimization.hedgePred_apply`,
  `Optimization.hedge_expConcave_regret`.

## References

* Anastasios Vlachos, Anastasios Tsiamis, Aren Karapetyan, Efe C. Balta, John Lygeros, *Online
  Residual Learning from Offline Experts for Pedestrian Tracking*, arXiv:2409.04069 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped InnerProductSpace

namespace Optimization

/-! ### Exponentially Concave Functions -/

/-- A real-valued function `f` on a real module `E` is `α`-exponentially concave on `D` if
`0 < α` and `x ↦ Real.exp (-α * f x)` is concave on `D`. -/
def IsExpConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (D : Set E) (f : E → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ConcaveOn ℝ D (fun x ↦ Real.exp (-α * f x))

/-- Unapplied definitional equality for `Optimization.IsExpConcaveOn`. -/
theorem isExpConcaveOn_def {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    (IsExpConcaveOn : Set E → (E → ℝ) → ℝ → Prop) =
      fun D f α ↦ 0 < α ∧ ConcaveOn ℝ D (fun x ↦ Real.exp (-α * f x)) := by
  funext D f α
  unfold IsExpConcaveOn
  rfl

/-- Characterization of `Optimization.IsExpConcaveOn` in terms of positivity of `α` and
concavity of `x ↦ Real.exp (-α * f x)`. -/
@[simp]
theorem isExpConcaveOn_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} {α : ℝ} :
    IsExpConcaveOn D f α ↔ 0 < α ∧ ConcaveOn ℝ D (fun x ↦ Real.exp (-α * f x)) := by
  unfold IsExpConcaveOn
  rfl

/-- The exp-concavity parameter `α` is strictly positive. -/
theorem IsExpConcaveOn.pos {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} {α : ℝ} (h : IsExpConcaveOn D f α) : 0 < α :=
  h.1

/-- If `f` is `α`-exponentially concave on `D`, then `x ↦ Real.exp (-α * f x)` is concave on `D`. -/
theorem IsExpConcaveOn.concaveOn_exp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} {α : ℝ} (h : IsExpConcaveOn D f α) :
    ConcaveOn ℝ D (fun x ↦ Real.exp (-α * f x)) :=
  h.2

/-- The domain of an exponentially concave function is convex. -/
theorem IsExpConcaveOn.convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} {α : ℝ} (h : IsExpConcaveOn D f α) :
    Convex ℝ D :=
  h.2.1

/-- Restriction of exponential concavity to a convex subset `D' ⊆ D`. -/
theorem IsExpConcaveOn.subset {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D D' : Set E} {f : E → ℝ} {α : ℝ} (h : IsExpConcaveOn D f α)
    (hsub : D' ⊆ D) (hconv : Convex ℝ D') :
    IsExpConcaveOn D' f α :=
  ⟨h.pos, h.concaveOn_exp.subset hsub hconv⟩

/-- Monotonicity in the exp-concavity parameter: if `f` is `α`-exponentially concave on `D` and
`0 < β ≤ α`, then `f` is also `β`-exponentially concave on `D`. -/
theorem IsExpConcaveOn.mono_param {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {f : E → ℝ} {α β : ℝ} (hα : IsExpConcaveOn D f α)
    (hβ0 : 0 < β) (hβα : β ≤ α) :
    IsExpConcaveOn D f β := by
  refine ⟨hβ0, hα.convex, ?_⟩
  have hp0 : 0 ≤ β / α := div_nonneg hβ0.le hα.pos.le
  have hp1 : β / α ≤ 1 := (div_le_one hα.pos).mpr hβα
  have hrpow : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (β / α)) :=
    Real.concaveOn_rpow hp0 hp1
  have hexp_rpow (x : E) : Real.exp (-β * f x) = (Real.exp (-α * f x)) ^ (β / α) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hα.pos.ne']
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  dsimp only
  simp only [smul_eq_mul, hexp_rpow]
  have h1 : 0 ≤ Real.exp (-α * f x₁) := Real.exp_nonneg _
  have h2 : 0 ≤ Real.exp (-α * f x₂) := Real.exp_nonneg _
  have hcomb : 0 ≤ a * Real.exp (-α * f x₁) + b * Real.exp (-α * f x₂) := by positivity
  have hconc := hα.concaveOn_exp.2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hconc
  calc a * (Real.exp (-α * f x₁)) ^ (β / α) + b * (Real.exp (-α * f x₂)) ^ (β / α)
      ≤ (a * Real.exp (-α * f x₁) + b * Real.exp (-α * f x₂)) ^ (β / α) := by
        simpa only [smul_eq_mul] using hrpow.2 h1 h2 ha hb hab
    _ ≤ (Real.exp (-α * f (a • x₁ + b • x₂))) ^ (β / α) :=
        Real.rpow_le_rpow hcomb hconc hp0

private lemma convex_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) (C : ℝ) : Convex ℝ {x : E | ‖x - y‖ ^ 2 ≤ C} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hC : 0 ≤ C := le_trans (sq_nonneg _) hx₁
  have h1 : ‖x₁ - y‖ ≤ Real.sqrt C := Real.le_sqrt_of_sq_le hx₁
  have h2 : ‖x₂ - y‖ ≤ Real.sqrt C := Real.le_sqrt_of_sq_le hx₂
  have hsplit : (a • x₁ + b • x₂) - y = a • (x₁ - y) + b • (x₂ - y) := by
    calc (a • x₁ + b • x₂) - y
        = (a • x₁ + b • x₂) - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hnorm : ‖(a • x₁ + b • x₂) - y‖ ≤ Real.sqrt C := by
    calc ‖(a • x₁ + b • x₂) - y‖
        = ‖a • (x₁ - y) + b • (x₂ - y)‖ := by rw [hsplit]
      _ ≤ ‖a • (x₁ - y)‖ + ‖b • (x₂ - y)‖ := norm_add_le _ _
      _ = a * ‖x₁ - y‖ + b * ‖x₂ - y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * Real.sqrt C + b * Real.sqrt C := by gcongr
      _ = Real.sqrt C := by
          calc a * Real.sqrt C + b * Real.sqrt C
              = (a + b) * Real.sqrt C := by ring
            _ = Real.sqrt C := by rw [hab, one_mul]
  calc ‖(a • x₁ + b • x₂) - y‖ ^ 2
      ≤ (Real.sqrt C) ^ 2 := by gcongr
    _ = C := Real.sq_sqrt hC

private lemma norm_line_sub_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ y : E) (s : ℝ) :
    ‖((1 - s) • x₁ + s • x₂) - y‖ ^ 2 =
      ‖x₁ - y‖ ^ 2 + 2 * inner ℝ (x₁ - y) (x₂ - x₁) * s + ‖x₂ - x₁‖ ^ 2 * s ^ 2 := by
  have hvec : ((1 - s) • x₁ + s • x₂) - y = (x₁ - y) + s • (x₂ - x₁) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [hvec, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma concaveOn_exp_quadratic_Icc {A B K C : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hBK : B ^ 2 ≤ A * K)
    (hq_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, A + 2 * B * s + K * s ^ 2 ≤ C) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun s : ℝ ↦ Real.exp (-((2 * C)⁻¹) * (A + 2 * B * s + K * s ^ 2))) := by
  set α₀ : ℝ := (2 * C)⁻¹
  set q : ℝ → ℝ := fun s ↦ A + 2 * B * s + K * s ^ 2
  set q' : ℝ → ℝ := fun s ↦ 2 * B + 2 * K * s
  set φ : ℝ → ℝ := fun s ↦ Real.exp (-α₀ * q s)
  set φ' : ℝ → ℝ := fun s ↦ Real.exp (-α₀ * q s) * (-α₀ * q' s)
  set φ'' : ℝ → ℝ := fun s ↦ Real.exp (-α₀ * q s) * α₀ * (α₀ * (q' s) ^ 2 - 2 * K)
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (q' s) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ A + 2 * B * x) (2 * B) s := by
      simpa using ((hasDerivAt_id' s).const_mul (2 * B)).const_add A
    have h2 : HasDerivAt (fun x : ℝ ↦ K * x ^ 2) (2 * K * s) s := by
      have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
        simpa [sq, two_mul] using (hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)
      convert hp.const_mul K using 1
      ring
    convert h1.add h2 using 1
  have hq'_deriv : ∀ s : ℝ, HasDerivAt q' (2 * K) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * B + 2 * K * x) (2 * K) s := by
      simpa using ((hasDerivAt_id' s).const_mul (2 * K)).const_add (2 * B)
    convert h1 using 1
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ ↦ -α₀ * q x) (-α₀ * q' s) s :=
      (hq_deriv s).const_mul (-α₀)
    simpa [φ, φ'] using hlin.exp
  have hφ'_deriv : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := by
    intro s
    have h2 : HasDerivAt (fun x : ℝ ↦ -α₀ * q' x) (-α₀ * (2 * K)) s :=
      (hq'_deriv s).const_mul (-α₀)
    convert (hφ_deriv s).mul h2 using 1
    dsimp [φ', φ'']
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0 : ℝ) 1)
    (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt)
    (fun s _ ↦ (hφ'_deriv s).hasDerivWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hα₀_pos : 0 < α₀ := by positivity
  have hquad_bound : (q' s) ^ 2 ≤ 4 * K * q s := by
    have h1 : (q' s) ^ 2 = 4 * B ^ 2 + 8 * B * K * s + 4 * K ^ 2 * s ^ 2 := by
      dsimp [q']
      ring
    have h2 : 4 * B ^ 2 ≤ 4 * A * K := by linarith
    have h3 : 4 * K * q s = 4 * A * K + 8 * B * K * s + 4 * K ^ 2 * s ^ 2 := by
      dsimp [q]
      ring
    linarith
  have hq_C : 4 * K * q s ≤ 4 * K * C := by
    have h4K : 0 ≤ 4 * K := by positivity
    exact mul_le_mul_of_nonneg_left (hq_le s hs_icc) h4K
  have h_bracket : α₀ * (q' s) ^ 2 - 2 * K ≤ 0 := by
    have hmul : α₀ * (q' s) ^ 2 ≤ α₀ * (4 * K * C) :=
      mul_le_mul_of_nonneg_left (hquad_bound.trans hq_C) hα₀_pos.le
    have hcancel : α₀ * (4 * K * C) = 2 * K := by
      dsimp [α₀]
      field_simp [hC.ne']
      ring
    linarith
  dsimp [φ'']
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.exp_nonneg _) hα₀_pos.le) h_bracket

/-- On any real inner product space `E`, the squared-distance loss `x ↦ ‖x - y‖ ^ 2` is
`α`-exponentially concave on `{x : E | ‖x - y‖ ^ 2 ≤ C}` for every `0 < α ≤ (2 * C)⁻¹`. -/
theorem isExpConcaveOn_norm_sq_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) {C α : ℝ} (hC : 0 < C) (hα0 : 0 < α) (hαC : α ≤ (2 * C)⁻¹) :
    IsExpConcaveOn {x : E | ‖x - y‖ ^ 2 ≤ C} (fun x ↦ ‖x - y‖ ^ 2) α := by
  suffices htop : IsExpConcaveOn {x : E | ‖x - y‖ ^ 2 ≤ C} (fun x ↦ ‖x - y‖ ^ 2) ((2 * C)⁻¹) from
    htop.mono_param hα0 hαC
  have hD : Convex ℝ {x : E | ‖x - y‖ ^ 2 ≤ C} := convex_norm_sq_sub_le y C
  refine ⟨by positivity, hD, ?_⟩
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hBK : (inner ℝ (x₁ - y) (x₂ - x₁)) ^ 2 ≤ ‖x₁ - y‖ ^ 2 * ‖x₂ - x₁‖ ^ 2 := by
    have hcs : |inner ℝ (x₁ - y) (x₂ - x₁)| ≤ ‖x₁ - y‖ * ‖x₂ - x₁‖ :=
      abs_real_inner_le_norm (x₁ - y) (x₂ - x₁)
    calc (inner ℝ (x₁ - y) (x₂ - x₁)) ^ 2
        = |inner ℝ (x₁ - y) (x₂ - x₁)| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x₁ - y‖ * ‖x₂ - x₁‖) ^ 2 := by gcongr
      _ = ‖x₁ - y‖ ^ 2 * ‖x₂ - x₁‖ ^ 2 := by ring
  have hq_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖x₁ - y‖ ^ 2 + 2 * inner ℝ (x₁ - y) (x₂ - x₁) * s + ‖x₂ - x₁‖ ^ 2 * s ^ 2 ≤ C := by
    intro s hs
    rw [← norm_line_sub_sq_eq x₁ x₂ y s]
    have hmem : (1 - s) • x₁ + s • x₂ ∈ {x : E | ‖x - y‖ ^ 2 ≤ C} :=
      hD hx₁ hx₂ (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    exact hmem
  have hconc := concaveOn_exp_quadratic_Icc hC (sq_nonneg ‖x₂ - x₁‖) hBK hq_le
  have hstep := hconc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have h0 : ((1 - (0 : ℝ)) • x₁ + (0 : ℝ) • x₂) = x₁ := by simp
  have h1 : ((1 - (1 : ℝ)) • x₁ + (1 : ℝ) • x₂) = x₂ := by simp
  have ht : ((1 - (a * 0 + b * 1)) • x₁ + (a * 0 + b * 1) • x₂) = a • x₁ + b • x₂ := by
    have h1b : 1 - b = a := by linarith
    simp [h1b]
  have heq0 : Real.exp (-((2 * C)⁻¹) * (‖x₁ - y‖ ^ 2 +
      2 * inner ℝ (x₁ - y) (x₂ - x₁) * 0 + ‖x₂ - x₁‖ ^ 2 * 0 ^ 2)) =
      Real.exp (-((2 * C)⁻¹) * ‖x₁ - y‖ ^ 2) := by
    rw [← norm_line_sub_sq_eq x₁ x₂ y 0, h0]
  have heq1 : Real.exp (-((2 * C)⁻¹) * (‖x₁ - y‖ ^ 2 +
      2 * inner ℝ (x₁ - y) (x₂ - x₁) * 1 + ‖x₂ - x₁‖ ^ 2 * 1 ^ 2)) =
      Real.exp (-((2 * C)⁻¹) * ‖x₂ - y‖ ^ 2) := by
    rw [← norm_line_sub_sq_eq x₁ x₂ y 1, h1]
  have heqt : Real.exp (-((2 * C)⁻¹) * (‖x₁ - y‖ ^ 2 +
      2 * inner ℝ (x₁ - y) (x₂ - x₁) * (a * 0 + b * 1) +
      ‖x₂ - x₁‖ ^ 2 * (a * 0 + b * 1) ^ 2)) =
      Real.exp (-((2 * C)⁻¹) * ‖(a • x₁ + b • x₂) - y‖ ^ 2) := by
    rw [← norm_line_sub_sq_eq x₁ x₂ y (a * 0 + b * 1), ht]
  simpa only [smul_eq_mul, heq0, heq1, heqt] using hstep

/-- One-dimensional specialization: `x ↦ x ^ 2` is `(2 * R ^ 2)⁻¹`-exponentially concave on
`[-R, R]` for every `0 < R`. -/
theorem isExpConcaveOn_sq_Icc {R : ℝ} (hR : 0 < R) :
    IsExpConcaveOn (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ 2) ((2 * R ^ 2)⁻¹) := by
  have h := isExpConcaveOn_norm_sq_sub (0 : ℝ) (sq_pos_of_pos hR) (by positivity) le_rfl
  have hsub := h.subset (D' := Set.Icc (-R) R) ?_ (convex_Icc (-R) R)
  · simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using hsub
  · intro x hx
    change ‖x - 0‖ ^ 2 ≤ R ^ 2
    rw [sub_zero, Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hx.2]

/-- Sharpness witness: on the unbounded domain `Set.univ : Set ℝ`, the quadratic `x ↦ x ^ 2` is
not `α`-exponentially concave for any `α : ℝ`. -/
theorem not_isExpConcaveOn_sq_univ (α : ℝ) :
    ¬ IsExpConcaveOn (Set.univ : Set ℝ) (fun x : ℝ ↦ x ^ 2) α := by
  rintro ⟨hα, hconc⟩
  set r : ℝ := (Real.sqrt α)⁻¹
  have hr : 0 < r := by positivity
  have hαr : α * r ^ 2 = 1 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt hα.le]
    field_simp [hα.ne']
  have hmid := hconc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * r))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : Real.exp (-α * (0 : ℝ) ^ 2) = 1 := by simp
  have h1 : Real.exp (-α * ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * r)) ^ 2) = Real.exp (-1) := by
    congr 1
    calc -α * ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * r)) ^ 2
        = -(α * r ^ 2) := by ring
      _ = -1 := by rw [hαr]
  have h2 : Real.exp (-α * (2 * r) ^ 2) = Real.exp (-4) := by
    congr 1
    calc -α * (2 * r) ^ 2
        = -4 * (α * r ^ 2) := by ring
      _ = -4 := by rw [hαr]; ring
  simp only [smul_eq_mul, h0, h1, h2] at hmid
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ < 2⁻¹ := inv_strictAnti₀ (by positivity) hexp1
      _ = 1 / 2 := by norm_num
  have hexp_neg4 : 0 < Real.exp (-4) := Real.exp_pos _
  linarith

/-! ### Multiplicative-Weights (Hedge) Algorithm and Regret Bound -/

/-- Multiplicative-weights (Hedge) probability distribution over a finite expert set `ι` at
round `t` for loss sequence `loss : ℕ → ι → ℝ` and learning rate `η : ℝ`. -/
noncomputable def hedgeWeights {ι : Type*} [Fintype ι] (loss : ℕ → ι → ℝ) (η : ℝ) :
    ℕ → ι → ℝ
  | 0 => fun _ ↦ 1 / (Fintype.card ι : ℝ)
  | t + 1 => fun i ↦
      (hedgeWeights loss η t i * Real.exp (-η * loss t i)) /
        ∑ j : ι, hedgeWeights loss η t j * Real.exp (-η * loss t j)

/-- Initial uniform weights of `Optimization.hedgeWeights` at round `0`. -/
@[simp]
theorem hedgeWeights_zero {ι : Type*} [Fintype ι] (loss : ℕ → ι → ℝ) (η : ℝ) (i : ι) :
    hedgeWeights loss η 0 i = 1 / (Fintype.card ι : ℝ) := by
  unfold hedgeWeights
  rfl

/-- Multiplicative update step of `Optimization.hedgeWeights` from round `t` to `t + 1`. -/
theorem hedgeWeights_succ {ι : Type*} [Fintype ι] (loss : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) (i : ι) :
    hedgeWeights loss η (t + 1) i =
      (hedgeWeights loss η t i * Real.exp (-η * loss t i)) /
        ∑ j : ι, hedgeWeights loss η t j * Real.exp (-η * loss t j) := by
  cases t <;> unfold hedgeWeights <;> rfl

/-- Every Hedge weight is strictly positive when `ι` is nonempty. -/
theorem hedgeWeights_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (loss : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) (i : ι) :
    0 < hedgeWeights loss η t i := by
  induction t generalizing i with
  | zero =>
    rw [hedgeWeights_zero]
    positivity
  | succ t ih =>
    rw [hedgeWeights_succ]
    refine div_pos (mul_pos (ih i) (Real.exp_pos _)) ?_
    exact Finset.sum_pos (fun j _ ↦ mul_pos (ih j) (Real.exp_pos _)) Finset.univ_nonempty

/-- Every Hedge weight is nonnegative when `ι` is nonempty. -/
theorem hedgeWeights_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (loss : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) (i : ι) :
    0 ≤ hedgeWeights loss η t i :=
  (hedgeWeights_pos loss η t i).le

/-- The Hedge weights at each round `t` sum to `1` over a nonempty finite expert set `ι`. -/
theorem sum_hedgeWeights {ι : Type*} [Fintype ι] [Nonempty ι]
    (loss : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) :
    ∑ i : ι, hedgeWeights loss η t i = 1 := by
  cases t with
  | zero =>
    simp only [hedgeWeights_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard]
  | succ t =>
    simp only [hedgeWeights_succ, ← Finset.sum_div]
    have hden : 0 < ∑ j : ι, hedgeWeights loss η t j * Real.exp (-η * loss t j) :=
      Finset.sum_pos
        (fun j _ ↦ mul_pos (hedgeWeights_pos loss η t j) (Real.exp_pos _))
        Finset.univ_nonempty
    exact div_self hden.ne'

/-- Closed-form exponential-weights (softmax) representation of `Optimization.hedgeWeights`:
at every round `t`, each expert's weight is proportional to
`Real.exp (-η * ∑ s ∈ Finset.range t, loss s i)`. -/
theorem hedgeWeights_eq_softmax {ι : Type*} [Fintype ι] [Nonempty ι]
    (loss : ℕ → ι → ℝ) (η : ℝ) (t : ℕ) (i : ι) :
    hedgeWeights loss η t i =
      Real.exp (-η * ∑ s ∈ Finset.range t, loss s i) /
        ∑ j : ι, Real.exp (-η * ∑ s ∈ Finset.range t, loss s j) := by
  induction t generalizing i with
  | zero =>
    simp only [hedgeWeights_zero, Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  | succ t ih =>
    rw [hedgeWeights_succ]
    set Z : ℝ := ∑ j : ι, Real.exp (-η * ∑ s ∈ Finset.range t, loss s j)
    have hZ : 0 < Z :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hterm : ∀ j : ι,
        hedgeWeights loss η t j * Real.exp (-η * loss t j) =
          Real.exp (-η * ∑ s ∈ Finset.range (t + 1), loss s j) / Z := by
      intro j
      rw [ih j, div_mul_eq_mul_div, ← Real.exp_add, Finset.sum_range_succ, mul_add]
    rw [hterm i]
    simp_rw [hterm]
    rw [← Finset.sum_div, div_div_div_cancel_right₀ hZ.ne']

/-- Convex combination of expert predictions weighted by `Optimization.hedgeWeights` at
round `t`. -/
noncomputable def hedgePred {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (loss : ℕ → ι → ℝ) (η : ℝ) (expertPred : ℕ → ι → E) (t : ℕ) : E :=
  ∑ i : ι, hedgeWeights loss η t i • expertPred t i

/-- Unapplied definitional equality for `Optimization.hedgePred`. -/
theorem hedgePred_def {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] :
    (hedgePred : (ℕ → ι → ℝ) → ℝ → (ℕ → ι → E) → ℕ → E) =
      fun loss η expertPred t ↦ ∑ i : ι, hedgeWeights loss η t i • expertPred t i := by
  funext loss η expertPred t
  unfold hedgePred
  rfl

/-- Evaluation of `Optimization.hedgePred` at round `t`. -/
@[simp]
theorem hedgePred_apply {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (loss : ℕ → ι → ℝ) (η : ℝ) (expertPred : ℕ → ι → E) (t : ℕ) :
    hedgePred loss η expertPred t = ∑ i : ι, hedgeWeights loss η t i • expertPred t i := by
  unfold hedgePred
  rfl

/-- Constant regret bound for the Hedge algorithm against `η`-exponentially concave loss
functions: over any horizon `T`, the cumulative loss of the Hedge convex combination of expert
predictions exceeds the cumulative loss of any fixed expert `i` by at most
`Real.log (Fintype.card ι) / η`. -/
theorem hedge_expConcave_regret {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    [Nonempty ι] {D : Set E} {f : ℕ → E → ℝ} {expertPred : ℕ → ι → E} {η : ℝ}
    (hη : 0 < η) (T : ℕ) (hmem : ∀ t < T, ∀ i : ι, expertPred t i ∈ D)
    (hexp : ∀ t < T, IsExpConcaveOn D (f t) η) (i : ι) :
    ∑ t ∈ Finset.range T, f t (hedgePred (fun s j ↦ f s (expertPred s j)) η expertPred t) ≤
      ∑ t ∈ Finset.range T, f t (expertPred t i) + Real.log (Fintype.card ι) / η := by
  let loss : ℕ → ι → ℝ := fun s j ↦ f s (expertPred s j)
  let Φ : ℕ → ℝ := fun t ↦ ∑ j : ι, Real.exp (-η * ∑ s ∈ Finset.range t, loss s j)
  have hΦ_pos : ∀ t : ℕ, 0 < Φ t := fun t ↦
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hΦ_zero : Φ 0 = (Fintype.card ι : ℝ) := by
    simp [Φ]
  have hstep : ∀ t < T,
      Real.log (Φ (t + 1)) - Real.log (Φ t) ≤
        -η * f t (hedgePred loss η expertPred t) := by
    intro t ht
    have hjensen :
        ∑ j : ι, hedgeWeights loss η t j * Real.exp (-η * f t (expertPred t j)) ≤
          Real.exp (-η * f t (hedgePred loss η expertPred t)) := by
      simpa only [smul_eq_mul, hedgePred_apply] using
        (hexp t ht).concaveOn_exp.le_map_sum
          (fun j _ ↦ hedgeWeights_nonneg loss η t j)
          (sum_hedgeWeights loss η t)
          (fun j _ ↦ hmem t ht j)
    have hratio :
        ∑ j : ι, hedgeWeights loss η t j * Real.exp (-η * f t (expertPred t j)) =
          Φ (t + 1) / Φ t := by
      have hterm : ∀ j : ι,
          hedgeWeights loss η t j * Real.exp (-η * f t (expertPred t j)) =
            Real.exp (-η * ∑ s ∈ Finset.range (t + 1), loss s j) / Φ t := by
        intro j
        rw [hedgeWeights_eq_softmax loss η t j]
        dsimp [Φ, loss]
        rw [div_mul_eq_mul_div, ← Real.exp_add, Finset.sum_range_succ, mul_add]
      simp_rw [hterm]
      rw [← Finset.sum_div]
    rw [hratio] at hjensen
    have hlog := Real.log_le_log (div_pos (hΦ_pos (t + 1)) (hΦ_pos t)) hjensen
    rwa [Real.log_div (hΦ_pos (t + 1)).ne' (hΦ_pos t).ne', Real.log_exp] at hlog
  have hsum_steps :
      Real.log (Φ T) - Real.log (Φ 0) ≤
        -η * ∑ t ∈ Finset.range T, f t (hedgePred loss η expertPred t) := by
    calc Real.log (Φ T) - Real.log (Φ 0)
        = ∑ t ∈ Finset.range T, (Real.log (Φ (t + 1)) - Real.log (Φ t)) :=
          (Finset.sum_range_sub (fun t ↦ Real.log (Φ t)) T).symm
      _ ≤ ∑ t ∈ Finset.range T, (-η * f t (hedgePred loss η expertPred t)) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
      _ = -η * ∑ t ∈ Finset.range T, f t (hedgePred loss η expertPred t) := by
          rw [← Finset.mul_sum]
  have hlower :
      -η * ∑ s ∈ Finset.range T, f s (expertPred s i) ≤ Real.log (Φ T) := by
    have hle : Real.exp (-η * ∑ s ∈ Finset.range T, loss s i) ≤ Φ T :=
      Finset.single_le_sum
        (f := fun j ↦ Real.exp (-η * ∑ s ∈ Finset.range T, loss s j))
        (fun j _ ↦ Real.exp_nonneg _) (Finset.mem_univ i)
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at hlog
  have hcombined :
      η * ∑ t ∈ Finset.range T, f t (hedgePred loss η expertPred t) ≤
        η * ∑ s ∈ Finset.range T, f s (expertPred s i) + Real.log (Fintype.card ι) := by
    rw [hΦ_zero] at hsum_steps
    linarith
  calc ∑ t ∈ Finset.range T, f t (hedgePred loss η expertPred t)
      = (η * ∑ t ∈ Finset.range T, f t (hedgePred loss η expertPred t)) / η := by
        field_simp [hη.ne']
    _ ≤ (η * ∑ s ∈ Finset.range T, f s (expertPred s i) + Real.log (Fintype.card ι)) / η :=
        div_le_div_of_nonneg_right hcombined hη.le
    _ = ∑ t ∈ Finset.range T, f t (expertPred t i) + Real.log (Fintype.card ι) / η := by
        rw [add_div]
        congr 1
        field_simp [hη.ne']

end Optimization

end
