module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Bivariate Erdélyi–Kober Fractional Operators

Develops the bivariate Erdélyi–Kober fractional integral and fractional derivative parameterized
by scaling exponents $(p_1, p_2) \in \mathbb{R}^2$ (with reciprocal-scale notation
$p_i = \gamma_i^{-1}$, where $p_i = 0$ is an invariant variable and $p_i = -1$ handles right-sided
spatial scaling), together with the associated bivariate Euler scaling operators:

- `PaperLib.MeasureTheory.ekIntegralExp`, `PaperLib.MeasureTheory.ekIntegral`,
  `PaperLib.MeasureTheory.EKIntegrableExp`, `PaperLib.MeasureTheory.EKIntegrable`, and their
  algebraic, order, and congruence API;
- unit-interval reduction via $r = \theta^{-1}$ on $(1, \infty) \to (0, 1)$, exact Beta
  evaluations on constants and bivariate power monomials, and a non-integrability witness;
- bivariate Euler scaling operators `PaperLib.MeasureTheory.eulerStepOp` and
  `PaperLib.MeasureTheory.eulerProdOp`, their $C^k$-regularity, inner/outer recurrences, and
  commutation;
- `PaperLib.MeasureTheory.ekDerivExp` and `PaperLib.MeasureTheory.ekDeriv`, with exact Gamma-ratio
  evaluations on constants and bivariate power monomials.

## Main declarations

- `PaperLib.MeasureTheory.ekIntegralExp`, `PaperLib.MeasureTheory.ekIntegral`,
  `PaperLib.MeasureTheory.EKIntegrableExp`, `PaperLib.MeasureTheory.EKIntegrable`
- `PaperLib.MeasureTheory.ekIntegrableExp_iff_integrableOn_Ioo_unit`,
  `PaperLib.MeasureTheory.ekIntegralExp_eq_integral_Ioo_unit`
- `PaperLib.MeasureTheory.ekIntegrableExp_const_iff`, `PaperLib.MeasureTheory.ekIntegralExp_const`,
  `PaperLib.MeasureTheory.ekIntegrableExp_rpow_mul_rpow_iff`,
  `PaperLib.MeasureTheory.ekIntegralExp_rpow_mul_rpow`,
  `PaperLib.MeasureTheory.not_ekIntegrableExp_fst`
- `PaperLib.MeasureTheory.eulerStepOp`, `PaperLib.MeasureTheory.eulerProdOp`,
  `PaperLib.MeasureTheory.eulerProdOp_succ_inner`, `PaperLib.MeasureTheory.contDiffAt_eulerStepOp`,
  `PaperLib.MeasureTheory.contDiffAt_eulerProdOp`, `PaperLib.MeasureTheory.eulerStepOp_comm`,
  `PaperLib.MeasureTheory.eulerStepOp_eulerProdOp_comm`
- `PaperLib.MeasureTheory.ekDerivExp`, `PaperLib.MeasureTheory.ekDeriv`,
  `PaperLib.MeasureTheory.ekDerivExp_const`, `PaperLib.MeasureTheory.ekDerivExp_one_sub_const_one`,
  `PaperLib.MeasureTheory.ekDerivExp_rpow_mul_rpow`,
  `PaperLib.MeasureTheory.ekDerivExp_ekIntegralExp_rpow_mul_rpow`

## References

* Rohollah Bakhshandeh-Chamazkoti, Mohsen Alipour, *Lie symmetries reduction and spectral
  methods on the fractional two-dimensional heat equation*, arXiv:2204.08028 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter _root_.MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace PaperLib.MeasureTheory

/-! ### Bivariate Erdélyi–Kober Fractional Integral -/

section IntegralDefs

/-- Bivariate Erdélyi–Kober fractional integral parameterized by scaling exponents $(p_1, p_2)$:
$(I_{\tau, \alpha}^{p_1, p_2} \omega)(z_1, z_2) = \omega(z_1, z_2)$ when $\alpha = 0$, and
$\Gamma(\alpha)^{-1} \int_1^\infty (\theta - 1)^{\alpha - 1} \theta^{-(\tau + \alpha)}
\omega(z_1 \theta^{p_1}, z_2 \theta^{p_2})\,\mathrm{d}\theta$ when $\alpha \ne 0$. -/
noncomputable def ekIntegralExp (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ := by
  classical
  exact if α = 0 then ω z₁ z₂ else
    (Real.Gamma α)⁻¹ *
      ∫ θ in Ioi (1 : ℝ),
        (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂)

/-- Definitional unfolding of `PaperLib.MeasureTheory.ekIntegralExp`. -/
lemma ekIntegralExp_def (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekIntegralExp τ α p₁ p₂ ω z₁ z₂ = by
      classical
      exact if α = 0 then ω z₁ z₂ else
        (Real.Gamma α)⁻¹ *
          ∫ θ in Ioi (1 : ℝ),
            (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂) := by rfl

/-- Bivariate Erdélyi–Kober fractional integral in reciprocal-scaling parameterization
$(\gamma_1, \gamma_2)$, defined by $p_i = \gamma_i^{-1}$ (with $\gamma_i = 0$ giving $p_i = 0$). -/
noncomputable def ekIntegral (τ α γ₁ γ₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  ekIntegralExp τ α γ₁⁻¹ γ₂⁻¹ ω z₁ z₂

/-- Definitional unfolding of `PaperLib.MeasureTheory.ekIntegral`. -/
lemma ekIntegral_def (τ α γ₁ γ₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekIntegral τ α γ₁ γ₂ ω z₁ z₂ = ekIntegralExp τ α γ₁⁻¹ γ₂⁻¹ ω z₁ z₂ := by rfl

/-- Integrability predicate for `PaperLib.MeasureTheory.ekIntegralExp`: holds at $\alpha = 0$, and
requires $\alpha > 0$ with Lebesgue integrability of the Erdélyi–Kober integrand on $(1, \infty)$
else. -/
def EKIntegrableExp (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : Prop :=
  α = 0 ∨ (0 < α ∧ IntegrableOn
    (fun θ : ℝ ↦ (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂))
    (Ioi (1 : ℝ)))

/-- Unfolding equivalence for `PaperLib.MeasureTheory.EKIntegrableExp`. -/
@[simp, grind =] theorem ekIntegrableExp_iff {τ α p₁ p₂ : ℝ} {ω : ℝ → ℝ → ℝ} {z₁ z₂ : ℝ} :
    EKIntegrableExp τ α p₁ p₂ ω z₁ z₂ ↔
      α = 0 ∨ (0 < α ∧ IntegrableOn
        (fun θ : ℝ ↦ (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂))
        (Ioi (1 : ℝ))) := by rfl

/-- Integrability predicate for `PaperLib.MeasureTheory.ekIntegral` in reciprocal-scaling form. -/
def EKIntegrable (τ α γ₁ γ₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : Prop :=
  EKIntegrableExp τ α γ₁⁻¹ γ₂⁻¹ ω z₁ z₂

/-- Unfolding equivalence for `PaperLib.MeasureTheory.EKIntegrable`. -/
@[simp, grind =] theorem ekIntegrable_iff {τ α γ₁ γ₂ : ℝ} {ω : ℝ → ℝ → ℝ} {z₁ z₂ : ℝ} :
    EKIntegrable τ α γ₁ γ₂ ω z₁ z₂ ↔ EKIntegrableExp τ α γ₁⁻¹ γ₂⁻¹ ω z₁ z₂ := by rfl

@[simp, grind =] theorem ekIntegralExp_zero (τ p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekIntegralExp τ 0 p₁ p₂ ω z₁ z₂ = ω z₁ z₂ := by
  classical
  simp [ekIntegralExp_def]

/-- Integral representation of `PaperLib.MeasureTheory.ekIntegralExp` for $\alpha \ne 0$. -/
theorem ekIntegralExp_of_ne_zero {τ α p₁ p₂ : ℝ} (hα : α ≠ 0) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekIntegralExp τ α p₁ p₂ ω z₁ z₂ =
      (Real.Gamma α)⁻¹ *
        ∫ θ in Ioi (1 : ℝ),
          (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂) := by
  classical
  simp [ekIntegralExp_def, hα]

/-- Integral representation of `PaperLib.MeasureTheory.ekIntegralExp` for $\alpha > 0$. -/
theorem ekIntegralExp_of_pos {τ α p₁ p₂ : ℝ} (hα : 0 < α) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekIntegralExp τ α p₁ p₂ ω z₁ z₂ =
      (Real.Gamma α)⁻¹ *
        ∫ θ in Ioi (1 : ℝ),
          (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂) :=
  ekIntegralExp_of_ne_zero hα.ne' ω z₁ z₂

/-- Every function is Erdélyi–Kober integrable at order $\alpha = 0$. -/
theorem ekIntegrableExp_zero (τ p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    EKIntegrableExp τ 0 p₁ p₂ ω z₁ z₂ := Or.inl rfl

/-- The zero function is Erdélyi–Kober integrable for every $\alpha \ge 0$. -/
theorem ekIntegrableExp_zero_fun {τ α p₁ p₂ z₁ z₂ : ℝ} (hα : 0 ≤ α) :
    EKIntegrableExp τ α p₁ p₂ (0 : ℝ → ℝ → ℝ) z₁ z₂ := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · exact Or.inl rfl
  · exact Or.inr ⟨hpos, by simp⟩

/-- `EKIntegrableExp` is closed under negation. -/
theorem EKIntegrableExp.neg {τ α p₁ p₂ z₁ z₂ : ℝ} {ω : ℝ → ℝ → ℝ}
    (hω : EKIntegrableExp τ α p₁ p₂ ω z₁ z₂) : EKIntegrableExp τ α p₁ p₂ (-ω) z₁ z₂ := by
  rcases hω with rfl | ⟨hα, hint⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hα, by simpa [Pi.neg_apply, mul_neg] using hint.neg⟩

/-- `EKIntegrableExp` is closed under scalar multiplication. -/
theorem EKIntegrableExp.smul {τ α p₁ p₂ z₁ z₂ : ℝ} {ω : ℝ → ℝ → ℝ} (c : ℝ)
    (hω : EKIntegrableExp τ α p₁ p₂ ω z₁ z₂) : EKIntegrableExp τ α p₁ p₂ (c • ω) z₁ z₂ := by
  rcases hω with rfl | ⟨hα, hint⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨hα, IntegrableOn.congr_fun (hint.const_mul c) (fun θ _ ↦ ?_) measurableSet_Ioi⟩
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `EKIntegrableExp` is closed under addition. -/
theorem EKIntegrableExp.add {τ α p₁ p₂ z₁ z₂ : ℝ} {ω₁ ω₂ : ℝ → ℝ → ℝ}
    (h₁ : EKIntegrableExp τ α p₁ p₂ ω₁ z₁ z₂) (h₂ : EKIntegrableExp τ α p₁ p₂ ω₂ z₁ z₂) :
    EKIntegrableExp τ α p₁ p₂ (ω₁ + ω₂) z₁ z₂ := by
  rcases h₁ with rfl | ⟨hα, hint₁⟩
  · exact Or.inl rfl
  · rcases h₂ with h0 | ⟨_, hint₂⟩
    · exact absurd h0 hα.ne'
    · exact Or.inr ⟨hα, IntegrableOn.congr_fun (hint₁.add hint₂)
        (fun _ _ ↦ by simp only [Pi.add_apply, mul_add]) measurableSet_Ioi⟩

/-- `EKIntegrableExp` is closed under subtraction. -/
theorem EKIntegrableExp.sub {τ α p₁ p₂ z₁ z₂ : ℝ} {ω₁ ω₂ : ℝ → ℝ → ℝ}
    (h₁ : EKIntegrableExp τ α p₁ p₂ ω₁ z₁ z₂) (h₂ : EKIntegrableExp τ α p₁ p₂ ω₂ z₁ z₂) :
    EKIntegrableExp τ α p₁ p₂ (ω₁ - ω₂) z₁ z₂ := by
  rcases h₁ with rfl | ⟨hα, hint₁⟩
  · exact Or.inl rfl
  · rcases h₂ with h0 | ⟨_, hint₂⟩
    · exact absurd h0 hα.ne'
    · exact Or.inr ⟨hα, IntegrableOn.congr_fun (hint₁.sub hint₂)
        (fun _ _ ↦ by simp only [Pi.sub_apply, mul_sub]) measurableSet_Ioi⟩

@[simp, grind =] theorem ekIntegralExp_zero_fun (τ α p₁ p₂ z₁ z₂ : ℝ) :
    ekIntegralExp τ α p₁ p₂ (0 : ℝ → ℝ → ℝ) z₁ z₂ = 0 := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [ekIntegralExp_of_ne_zero hα]; simp

@[simp, grind =] theorem ekIntegralExp_neg (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekIntegralExp τ α p₁ p₂ (-ω) z₁ z₂ = -ekIntegralExp τ α p₁ p₂ ω z₁ z₂ := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [ekIntegralExp_of_ne_zero hα, ekIntegralExp_of_ne_zero hα]
    simp_rw [Pi.neg_apply, mul_neg, integral_neg, mul_neg]

@[simp, grind =] theorem ekIntegralExp_const_smul (τ α p₁ p₂ c : ℝ) (ω : ℝ → ℝ → ℝ)
    (z₁ z₂ : ℝ) : ekIntegralExp τ α p₁ p₂ (c • ω) z₁ z₂ = c * ekIntegralExp τ α p₁ p₂ ω z₁ z₂ := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [ekIntegralExp_of_ne_zero hα, ekIntegralExp_of_ne_zero hα]
    have hfun : (fun θ : ℝ ↦
          (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * (c • ω) (z₁ * θ ^ p₁) (z₂ * θ ^ p₂)) =
        fun θ : ℝ ↦
          c * ((θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂)) := by
      ext θ; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, integral_const_mul]; ring

/-- Additivity of `PaperLib.MeasureTheory.ekIntegralExp` under `EKIntegrableExp`. -/
theorem ekIntegralExp_add {τ α p₁ p₂ z₁ z₂ : ℝ} {ω₁ ω₂ : ℝ → ℝ → ℝ}
    (h₁ : EKIntegrableExp τ α p₁ p₂ ω₁ z₁ z₂) (h₂ : EKIntegrableExp τ α p₁ p₂ ω₂ z₁ z₂) :
    ekIntegralExp τ α p₁ p₂ (ω₁ + ω₂) z₁ z₂ =
      ekIntegralExp τ α p₁ p₂ ω₁ z₁ z₂ + ekIntegralExp τ α p₁ p₂ ω₂ z₁ z₂ := by
  rcases h₁ with rfl | ⟨hα, hint₁⟩
  · simp
  · rcases h₂ with h0 | ⟨_, hint₂⟩
    · exact absurd h0 hα.ne'
    · rw [ekIntegralExp_of_pos hα, ekIntegralExp_of_pos hα, ekIntegralExp_of_pos hα]
      simp_rw [Pi.add_apply, mul_add]
      rw [integral_add hint₁ hint₂, mul_add]

/-- Subtractivity of `PaperLib.MeasureTheory.ekIntegralExp` under `EKIntegrableExp`. -/
theorem ekIntegralExp_sub {τ α p₁ p₂ z₁ z₂ : ℝ} {ω₁ ω₂ : ℝ → ℝ → ℝ}
    (h₁ : EKIntegrableExp τ α p₁ p₂ ω₁ z₁ z₂) (h₂ : EKIntegrableExp τ α p₁ p₂ ω₂ z₁ z₂) :
    ekIntegralExp τ α p₁ p₂ (ω₁ - ω₂) z₁ z₂ =
      ekIntegralExp τ α p₁ p₂ ω₁ z₁ z₂ - ekIntegralExp τ α p₁ p₂ ω₂ z₁ z₂ := by
  rcases h₁ with rfl | ⟨hα, hint₁⟩
  · simp
  · rcases h₂ with h0 | ⟨_, hint₂⟩
    · exact absurd h0 hα.ne'
    · rw [ekIntegralExp_of_pos hα, ekIntegralExp_of_pos hα, ekIntegralExp_of_pos hα]
      simp_rw [Pi.sub_apply, mul_sub]
      rw [integral_sub hint₁ hint₂, mul_sub]

/-- Nonnegativity of `PaperLib.MeasureTheory.ekIntegralExp` for $\alpha \ge 0$ and nonnegative
profiles along the scaling ray $\theta \ge 1$. -/
theorem ekIntegralExp_nonneg {τ α p₁ p₂ z₁ z₂ : ℝ} {ω : ℝ → ℝ → ℝ} (hα : 0 ≤ α)
    (hω : ∀ θ ∈ Ici (1 : ℝ), 0 ≤ ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂)) :
    0 ≤ ekIntegralExp τ α p₁ p₂ ω z₁ z₂ := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simpa using hω 1 self_mem_Ici
  · rw [ekIntegralExp_of_pos hpos]
    refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hpos).le)
      (setIntegral_nonneg measurableSet_Ioi fun θ hθ ↦ mul_nonneg ?_ (hω θ hθ.le))
    exact mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hθ) _).le
      (Real.rpow_pos_of_pos (zero_lt_one.trans hθ) _).le

/-- Monotonicity of `PaperLib.MeasureTheory.ekIntegralExp` for $\alpha \ge 0$ under
`EKIntegrableExp`. -/
theorem ekIntegralExp_mono_on {τ α p₁ p₂ z₁ z₂ : ℝ} {ω₁ ω₂ : ℝ → ℝ → ℝ} (hα : 0 ≤ α)
    (h₁ : EKIntegrableExp τ α p₁ p₂ ω₁ z₁ z₂) (h₂ : EKIntegrableExp τ α p₁ p₂ ω₂ z₁ z₂)
    (h : ∀ θ ∈ Ici (1 : ℝ),
      ω₁ (z₁ * θ ^ p₁) (z₂ * θ ^ p₂) ≤ ω₂ (z₁ * θ ^ p₁) (z₂ * θ ^ p₂)) :
    ekIntegralExp τ α p₁ p₂ ω₁ z₁ z₂ ≤ ekIntegralExp τ α p₁ p₂ ω₂ z₁ z₂ := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simpa using h 1 self_mem_Ici
  · rcases h₁ with h0 | ⟨_, hint₁⟩
    · exact absurd h0 hpos.ne'
    · rcases h₂ with h0 | ⟨_, hint₂⟩
      · exact absurd h0 hpos.ne'
      · rw [ekIntegralExp_of_pos hpos, ekIntegralExp_of_pos hpos]
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint₁ hint₂ measurableSet_Ioi fun θ hθ ↦
            mul_le_mul_of_nonneg_left (h θ hθ.le) ?_)
          (inv_nonneg.mpr (Real.Gamma_pos_of_pos hpos).le)
        exact mul_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hθ) _).le
          (Real.rpow_pos_of_pos (zero_lt_one.trans hθ) _).le

/-- Congruence of `PaperLib.MeasureTheory.ekIntegralExp` for profiles agreeing along
$\theta \ge 1$. -/
theorem ekIntegralExp_congr {τ α p₁ p₂ z₁ z₂ : ℝ} {ω₁ ω₂ : ℝ → ℝ → ℝ}
    (h : ∀ θ ∈ Ici (1 : ℝ),
      ω₁ (z₁ * θ ^ p₁) (z₂ * θ ^ p₂) = ω₂ (z₁ * θ ^ p₁) (z₂ * θ ^ p₂)) :
    ekIntegralExp τ α p₁ p₂ ω₁ z₁ z₂ = ekIntegralExp τ α p₁ p₂ ω₂ z₁ z₂ := by
  by_cases hα : α = 0
  · subst hα; simpa using h 1 self_mem_Ici
  · rw [ekIntegralExp_of_ne_zero hα, ekIntegralExp_of_ne_zero hα]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ by rw [h θ hθ.le]

end IntegralDefs

/-! ### Unit-Interval Reduction and Beta Evaluations -/

section UnitIntervalAndBeta

private lemma inv_image_Ioi_one : (fun θ : ℝ ↦ θ⁻¹) '' Ioi (1 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext r; constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨inv_pos.mpr (zero_lt_one.trans hθ), inv_lt_one_iff₀.mpr (Or.inr hθ)⟩
  · rintro ⟨hr0, hr1⟩
    exact ⟨r⁻¹, (one_lt_inv₀ hr0).mpr hr1, inv_inv r⟩

private lemma hasDerivWithinAt_inv_Ioi_one {θ : ℝ} (hθ : θ ∈ Ioi (1 : ℝ)) :
    HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(θ ^ 2)⁻¹) (Ioi (1 : ℝ)) θ :=
  (hasDerivAt_inv (zero_lt_one.trans hθ).ne').hasDerivWithinAt

private lemma antitoneOn_inv_Ioi_one : AntitoneOn (fun θ : ℝ ↦ θ⁻¹) (Ioi (1 : ℝ)) :=
  fun _ hθ₁ _ _ hle ↦ inv_anti₀ (zero_lt_one.trans hθ₁) hle

private lemma ek_inv_change_of_vars_pointwise (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Ioi (1 : ℝ)) :
    (-(-(θ ^ 2)⁻¹)) •
        ((1 - θ⁻¹) ^ (α - 1) * (θ⁻¹) ^ (τ - 1) *
          ω (z₁ * (θ⁻¹) ^ (-p₁)) (z₂ * (θ⁻¹) ^ (-p₂))) =
      (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ
  have h1sub : (1 : ℝ) - θ⁻¹ = (θ - 1) / θ := by field_simp [hθ0.ne']
  have hinv_neg : ∀ p : ℝ, (θ⁻¹) ^ (-p) = θ ^ p := fun p ↦ by
    rw [Real.rpow_neg (inv_nonneg.mpr hθ0.le), Real.inv_rpow hθ0.le, inv_inv]
  have hsq : (θ ^ 2)⁻¹ = θ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hθ0.le, Real.rpow_natCast]
  rw [neg_neg, smul_eq_mul, hinv_neg p₁, hinv_neg p₂, h1sub, Real.div_rpow hθ1.le hθ0.le,
    div_eq_mul_inv, ← Real.rpow_neg hθ0.le, Real.inv_rpow hθ0.le, ← Real.rpow_neg hθ0.le, hsq]
  have hpow : θ ^ (-2 : ℝ) * (θ ^ (-(α - 1)) * θ ^ (-(τ - 1))) = θ ^ (-(τ + α)) := by
    rw [← Real.rpow_add hθ0, ← Real.rpow_add hθ0]; congr 1; ring
  calc θ ^ (-2 : ℝ) * ((θ - 1) ^ (α - 1) * θ ^ (-(α - 1)) * θ ^ (-(τ - 1)) *
        ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂))
      = (θ - 1) ^ (α - 1) * (θ ^ (-2 : ℝ) * (θ ^ (-(α - 1)) * θ ^ (-(τ - 1)))) *
          ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂) := by ring
    _ = (θ - 1) ^ (α - 1) * θ ^ (-(τ + α)) * ω (z₁ * θ ^ p₁) (z₂ * θ ^ p₂) := by rw [hpow]

/-- **Unit-interval integrability reduction**: for $\alpha > 0$, `EKIntegrableExp` on $(1, \infty)$
is equivalent to integrability of $(1 - r)^{\alpha - 1} r^{\tau - 1} \omega(z_1 r^{-p_1},
z_2 r^{-p_2})$ on $(0, 1)$. -/
theorem ekIntegrableExp_iff_integrableOn_Ioo_unit {τ α p₁ p₂ : ℝ} (hα : 0 < α)
    (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    EKIntegrableExp τ α p₁ p₂ ω z₁ z₂ ↔
      IntegrableOn
        (fun r : ℝ ↦ (1 - r) ^ (α - 1) * r ^ (τ - 1) * ω (z₁ * r ^ (-p₁)) (z₂ * r ^ (-p₂)))
        (Ioo (0 : ℝ) 1) := by
  rw [ekIntegrableExp_iff]; simp only [hα.ne', hα, false_or, true_and]
  have hcov := integrableOn_image_iff_integrableOn_deriv_smul_of_antitoneOn measurableSet_Ioi
    (fun _ hθ ↦ hasDerivWithinAt_inv_Ioi_one hθ) antitoneOn_inv_Ioi_one
    (fun r : ℝ ↦ (1 - r) ^ (α - 1) * r ^ (τ - 1) * ω (z₁ * r ^ (-p₁)) (z₂ * r ^ (-p₂)))
  rw [inv_image_Ioi_one] at hcov
  rw [hcov]
  exact integrableOn_congr_fun
    (fun θ hθ ↦ (ek_inv_change_of_vars_pointwise τ α p₁ p₂ ω z₁ z₂ hθ).symm) measurableSet_Ioi

/-- **Unit-interval integral reduction**: for $\alpha > 0$, the substitution $r = \theta^{-1}$
transforms `PaperLib.MeasureTheory.ekIntegralExp` into an integral over $(0, 1)$:
$(I_{\tau, \alpha}^{p_1, p_2} \omega)(z_1, z_2) =
\Gamma(\alpha)^{-1} \int_0^1 (1 - r)^{\alpha - 1} r^{\tau - 1}
\omega(z_1 r^{-p_1}, z_2 r^{-p_2})\,\mathrm{d}r$. -/
theorem ekIntegralExp_eq_integral_Ioo_unit {τ α p₁ p₂ : ℝ} (hα : 0 < α)
    (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekIntegralExp τ α p₁ p₂ ω z₁ z₂ =
      (Real.Gamma α)⁻¹ *
        ∫ r in Ioo (0 : ℝ) 1,
          (1 - r) ^ (α - 1) * r ^ (τ - 1) * ω (z₁ * r ^ (-p₁)) (z₂ * r ^ (-p₂)) := by
  rw [ekIntegralExp_of_pos hα]; congr 1
  have hcov := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi
    (fun _ hθ ↦ hasDerivWithinAt_inv_Ioi_one hθ) antitoneOn_inv_Ioi_one
    (fun r : ℝ ↦ (1 - r) ^ (α - 1) * r ^ (τ - 1) * ω (z₁ * r ^ (-p₁)) (z₂ * r ^ (-p₂)))
  rw [inv_image_Ioi_one] at hcov
  rw [hcov]
  exact setIntegral_congr_fun measurableSet_Ioi
    fun θ hθ ↦ (ek_inv_change_of_vars_pointwise τ α p₁ p₂ ω z₁ z₂ hθ).symm

private lemma integrableOn_mul_const_iff {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    {c : ℝ} (hc : c ≠ 0) : IntegrableOn (fun r ↦ f r * c) s ↔ IntegrableOn f s :=
  ⟨fun h ↦ IntegrableOn.congr_fun (h.mul_const c⁻¹)
      (fun _ _ ↦ by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]) hs,
    fun h ↦ h.mul_const c⟩

/-- Sharp integrability criterion for nonzero constant profiles: for $\alpha > 0$ and $c \ne 0$,
`EKIntegrableExp τ α p₁ p₂ (fun _ _ ↦ c) z₁ z₂ ↔ 0 < τ`. -/
theorem ekIntegrableExp_const_iff {τ α p₁ p₂ c z₁ z₂ : ℝ} (hα : 0 < α) (hc : c ≠ 0) :
    EKIntegrableExp τ α p₁ p₂ (fun _ _ ↦ c) z₁ z₂ ↔ 0 < τ := by
  rw [ekIntegrableExp_iff_integrableOn_Ioo_unit hα,
    integrableOn_mul_const_iff measurableSet_Ioo hc,
    integrableOn_congr_fun (g := fun r : ℝ ↦ r ^ (τ - 1) * (1 - r) ^ (α - 1))
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioo,
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  exact ⟨And.left, fun hτ ↦ ⟨hτ, hα⟩⟩

/-- Constant functions are Erdélyi–Kober integrable for $\alpha > 0$ and $\tau > 0$. -/
theorem ekIntegrableExp_const {τ α p₁ p₂ c z₁ z₂ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    EKIntegrableExp τ α p₁ p₂ (fun _ _ ↦ c) z₁ z₂ := by
  by_cases hc : c = 0
  · subst hc; exact ekIntegrableExp_zero_fun hα.le
  · exact (ekIntegrableExp_const_iff hα hc).mpr hτ

/-- **Beta evaluation on constant profiles**: for $\alpha > 0$ and $\tau > 0$,
$(I_{\tau, \alpha}^{p_1, p_2} c)(z_1, z_2) = \frac{\Gamma(\tau)}{\Gamma(\tau + \alpha)} c$. -/
theorem ekIntegralExp_const {τ α p₁ p₂ c z₁ z₂ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    ekIntegralExp τ α p₁ p₂ (fun _ _ ↦ c) z₁ z₂ = Real.Gamma τ / Real.Gamma (τ + α) * c := by
  rw [ekIntegralExp_eq_integral_Ioo_unit hα, integral_mul_const,
    setIntegral_congr_fun measurableSet_Ioo (g := fun r : ℝ ↦ r ^ (τ - 1) * (1 - r) ^ (α - 1))
      (fun _ _ ↦ mul_comm _ _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hτ hα, beta]
  field_simp [(Real.Gamma_pos_of_pos hα).ne']

private lemma rpow_mul_rpow_unit_integrand {τ α p₁ p₂ a b z₁ z₂ r : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hr : 0 < r) :
    (1 - r) ^ (α - 1) * r ^ (τ - 1) * ((z₁ * r ^ (-p₁)) ^ a * (z₂ * r ^ (-p₂)) ^ b) =
      r ^ (τ - (a * p₁ + b * p₂) - 1) * (1 - r) ^ (α - 1) * (z₁ ^ a * z₂ ^ b) := by
  rw [Real.mul_rpow hz₁.le (Real.rpow_pos_of_pos hr _).le,
    Real.mul_rpow hz₂.le (Real.rpow_pos_of_pos hr _).le,
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
  have hpow : r ^ (τ - 1) * (r ^ (-p₁ * a) * r ^ (-p₂ * b)) =
      r ^ (τ - (a * p₁ + b * p₂) - 1) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  calc (1 - r) ^ (α - 1) * r ^ (τ - 1) * (z₁ ^ a * r ^ (-p₁ * a) * (z₂ ^ b * r ^ (-p₂ * b)))
      = (r ^ (τ - 1) * (r ^ (-p₁ * a) * r ^ (-p₂ * b))) * (1 - r) ^ (α - 1) *
          (z₁ ^ a * z₂ ^ b) := by ring
    _ = r ^ (τ - (a * p₁ + b * p₂) - 1) * (1 - r) ^ (α - 1) * (z₁ ^ a * z₂ ^ b) := by rw [hpow]

/-- Sharp integrability criterion for bivariate real power monomials on the positive quadrant:
for $\alpha > 0$, $z_1 > 0$, $z_2 > 0$, the profile $(w_1, w_2) \mapsto w_1^a w_2^b$ is
Erdélyi–Kober integrable if and only if $\tau - (a p_1 + b p_2) > 0$. -/
theorem ekIntegrableExp_rpow_mul_rpow_iff {τ α p₁ p₂ a b z₁ z₂ : ℝ}
    (hα : 0 < α) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    EKIntegrableExp τ α p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ ↔
      0 < τ - (a * p₁ + b * p₂) := by
  have hc : z₁ ^ a * z₂ ^ b ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hz₁ a).ne' (Real.rpow_pos_of_pos hz₂ b).ne'
  have hcongr :
      IntegrableOn
          (fun r : ℝ ↦
            (1 - r) ^ (α - 1) * r ^ (τ - 1) * ((z₁ * r ^ (-p₁)) ^ a * (z₂ * r ^ (-p₂)) ^ b))
          (Ioo (0 : ℝ) 1) ↔
        IntegrableOn
          (fun r : ℝ ↦
            r ^ (τ - (a * p₁ + b * p₂) - 1) * (1 - r) ^ (α - 1) * (z₁ ^ a * z₂ ^ b))
          (Ioo (0 : ℝ) 1) :=
    integrableOn_congr_fun (fun r hr ↦ rpow_mul_rpow_unit_integrand hz₁ hz₂ hr.1) measurableSet_Ioo
  rw [ekIntegrableExp_iff_integrableOn_Ioo_unit hα, hcongr,
    integrableOn_mul_const_iff measurableSet_Ioo hc,
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff]
  exact ⟨And.left, fun hσ ↦ ⟨hσ, hα⟩⟩

/-- Bivariate power monomials are Erdélyi–Kober integrable on the positive quadrant whenever
$\alpha > 0$ and $\tau - (a p_1 + b p_2) > 0$. -/
theorem ekIntegrableExp_rpow_mul_rpow {τ α p₁ p₂ a b z₁ z₂ : ℝ}
    (hα : 0 < α) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hσ : 0 < τ - (a * p₁ + b * p₂)) :
    EKIntegrableExp τ α p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ :=
  (ekIntegrableExp_rpow_mul_rpow_iff hα hz₁ hz₂).mpr hσ

/-- **Beta evaluation on bivariate power monomials**: for $\alpha > 0$, $z_1 > 0$, $z_2 > 0$, and
$\sigma = \tau - (a p_1 + b p_2) > 0$,
$(I_{\tau, \alpha}^{p_1, p_2}(w_1^a w_2^b))(z_1, z_2) =
\frac{\Gamma(\sigma)}{\Gamma(\sigma + \alpha)} z_1^a z_2^b$. -/
theorem ekIntegralExp_rpow_mul_rpow {τ α p₁ p₂ a b z₁ z₂ : ℝ}
    (hα : 0 < α) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hσ : 0 < τ - (a * p₁ + b * p₂)) :
    ekIntegralExp τ α p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ =
      Real.Gamma (τ - (a * p₁ + b * p₂)) / Real.Gamma (τ - (a * p₁ + b * p₂) + α) *
        (z₁ ^ a * z₂ ^ b) := by
  rw [ekIntegralExp_eq_integral_Ioo_unit hα,
    setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ rpow_mul_rpow_unit_integrand hz₁ hz₂ hr.1),
    integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow hσ hα, beta]
  field_simp [(Real.Gamma_pos_of_pos hα).ne']

/-- Negative non-tautology witness: for $\alpha > 0$ and $z_1 \ne 0$, the linear coordinate
$(w_1, w_2) \mapsto w_1$ fails `EKIntegrableExp 1 α 1 0`. -/
theorem not_ekIntegrableExp_fst {α z₁ z₂ : ℝ} (hα : 0 < α) (hz₁ : z₁ ≠ 0) :
    ¬ EKIntegrableExp 1 α 1 0 (fun w₁ _ ↦ w₁) z₁ z₂ := by
  rw [ekIntegrableExp_iff_integrableOn_Ioo_unit hα]
  intro h
  have hbeta :
      IntegrableOn (fun r : ℝ ↦ r ^ ((0 : ℝ) - 1) * (1 - r) ^ (α - 1)) (Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.congr_fun (h.mul_const z₁⁻¹) (fun r hr ↦ ?_) measurableSet_Ioo
    rw [sub_self, Real.rpow_zero, mul_one, zero_sub, Real.rpow_neg_one]
    field_simp [hz₁, hr.1.ne']
  exact (lt_irrefl (0 : ℝ)) ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hbeta).1)

end UnitIntervalAndBeta

/-! ### Euler Scaling Operators and Erdélyi–Kober Fractional Derivative -/

section EulerAndDeriv

/-- Single bivariate Euler scaling operator
$(L_c^{p_1, p_2} F)(z_1, z_2) = c F(z_1, z_2) - p_1 z_1 \partial_1 F(z_1, z_2) -
p_2 z_2 \partial_2 F(z_1, z_2)$. -/
noncomputable def eulerStepOp (c p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  c * F z₁ z₂ - p₁ * z₁ * deriv (fun w ↦ F w z₂) z₁ - p₂ * z₂ * deriv (fun w ↦ F z₁ w) z₂

/-- Definitional unfolding of `PaperLib.MeasureTheory.eulerStepOp`. -/
lemma eulerStepOp_def (c p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerStepOp c p₁ p₂ F z₁ z₂ =
      c * F z₁ z₂ - p₁ * z₁ * deriv (fun w ↦ F w z₂) z₁ -
        p₂ * z₂ * deriv (fun w ↦ F z₁ w) z₂ := by rfl

/-- Iterated product of $n$ bivariate Euler scaling operators
$P_{n, \tau}^{p_1, p_2} = \prod_{j=0}^{n-1} L_{\tau + j}^{p_1, p_2}$. -/
noncomputable def eulerProdOp : ℕ → ℝ → ℝ → ℝ → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, _, _, _, F => F
  | k + 1, τ, p₁, p₂, F => eulerStepOp (τ + k) p₁ p₂ (eulerProdOp k τ p₁ p₂ F)

@[simp, grind =] theorem eulerProdOp_zero (τ p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerProdOp 0 τ p₁ p₂ F z₁ z₂ = F z₁ z₂ := by rfl

@[simp, grind =] theorem eulerProdOp_succ (n : ℕ) (τ p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerProdOp (n + 1) τ p₁ p₂ F z₁ z₂ =
      eulerStepOp (τ + n) p₁ p₂ (eulerProdOp n τ p₁ p₂ F) z₁ z₂ := by rfl

/-- Order-`1` specialization of `PaperLib.MeasureTheory.eulerProdOp`. -/
@[grind =] theorem eulerProdOp_one (τ p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerProdOp 1 τ p₁ p₂ F z₁ z₂ = eulerStepOp τ p₁ p₂ F z₁ z₂ := by
  change eulerStepOp (τ + (0 : ℕ)) p₁ p₂ F z₁ z₂ = _; simp

/-- Inner-factor recurrence for `PaperLib.MeasureTheory.eulerProdOp`:
$P_{n+1, \tau}^{p_1, p_2} F = P_{n, \tau + 1}^{p_1, p_2}(L_\tau^{p_1, p_2} F)$. -/
theorem eulerProdOp_succ_inner (n : ℕ) (τ p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerProdOp (n + 1) τ p₁ p₂ F z₁ z₂ =
      eulerProdOp n (τ + 1) p₁ p₂ (eulerStepOp τ p₁ p₂ F) z₁ z₂ := by
  induction n generalizing z₁ z₂ with
  | zero => exact eulerProdOp_one τ p₁ p₂ F z₁ z₂
  | succ k ih =>
    have hfn : eulerProdOp (k + 1) τ p₁ p₂ F =
        eulerProdOp k (τ + 1) p₁ p₂ (eulerStepOp τ p₁ p₂ F) := by ext w₁ w₂; exact ih w₁ w₂
    rw [eulerProdOp_succ, hfn, eulerProdOp_succ]; congr 1; push_cast; ring

@[simp] theorem eulerStepOp_const (c p₁ p₂ k z₁ z₂ : ℝ) :
    eulerStepOp c p₁ p₂ (fun _ _ ↦ k) z₁ z₂ = c * k := by simp [eulerStepOp_def]

@[simp, grind =] theorem eulerStepOp_zero_fun (c p₁ p₂ z₁ z₂ : ℝ) :
    eulerStepOp c p₁ p₂ (0 : ℝ → ℝ → ℝ) z₁ z₂ = 0 := by simp [eulerStepOp_def]

@[simp, grind =] theorem eulerStepOp_neg (c p₁ p₂ : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerStepOp c p₁ p₂ (-F) z₁ z₂ = -eulerStepOp c p₁ p₂ F z₁ z₂ := by
  simp only [eulerStepOp_def, Pi.neg_apply]
  rw [show (fun w ↦ -F w z₂) = -(fun w ↦ F w z₂) from rfl,
    show (fun w ↦ -F z₁ w) = -(fun w ↦ F z₁ w) from rfl, deriv.neg, deriv.neg]; ring

@[simp, grind =] theorem eulerStepOp_const_smul (c p₁ p₂ k : ℝ) (F : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    eulerStepOp c p₁ p₂ (k • F) z₁ z₂ = k * eulerStepOp c p₁ p₂ F z₁ z₂ := by
  simp only [eulerStepOp_def, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]; ring

/-- Local congruence of `PaperLib.MeasureTheory.eulerStepOp` along coordinate slices through
$(z_1, z_2)$. -/
theorem eulerStepOp_congr_nhds {c p₁ p₂ z₁ z₂ : ℝ} {F₁ F₂ : ℝ → ℝ → ℝ}
    (h1 : (fun w ↦ F₁ w z₂) =ᶠ[𝓝 z₁] fun w ↦ F₂ w z₂)
    (h2 : (fun w ↦ F₁ z₁ w) =ᶠ[𝓝 z₂] fun w ↦ F₂ z₁ w) :
    eulerStepOp c p₁ p₂ F₁ z₁ z₂ = eulerStepOp c p₁ p₂ F₂ z₁ z₂ := by
  simp only [eulerStepOp_def, h1.self_of_nhds, h1.deriv_eq, h2.deriv_eq]

/-- Evaluation of `PaperLib.MeasureTheory.eulerProdOp` on a constant profile gives the rising
factorial $\prod_{j=0}^{n-1} (\tau + j)$ times the constant. -/
theorem eulerProdOp_const (n : ℕ) (τ p₁ p₂ k z₁ z₂ : ℝ) :
    eulerProdOp n τ p₁ p₂ (fun _ _ ↦ k) z₁ z₂ = (∏ j ∈ Finset.range n, (τ + j)) * k := by
  induction n generalizing z₁ z₂ with
  | zero => simp
  | succ m ih =>
    have hfn : eulerProdOp m τ p₁ p₂ (fun _ _ ↦ k) =
        fun _ _ ↦ (∏ j ∈ Finset.range m, (τ + j)) * k := by ext w₁ w₂; exact ih w₁ w₂
    rw [eulerProdOp_succ, hfn, eulerStepOp_const, Finset.prod_range_succ]; ring

@[simp, grind =] theorem eulerProdOp_const_smul (n : ℕ) (τ p₁ p₂ k : ℝ) (F : ℝ → ℝ → ℝ)
    (z₁ z₂ : ℝ) : eulerProdOp n τ p₁ p₂ (k • F) z₁ z₂ = k * eulerProdOp n τ p₁ p₂ F z₁ z₂ := by
  induction n generalizing z₁ z₂ with
  | zero => simp
  | succ m ih =>
    have hfn : eulerProdOp m τ p₁ p₂ (k • F) = k • eulerProdOp m τ p₁ p₂ F := by
      ext w₁ w₂; exact ih w₁ w₂
    rw [eulerProdOp_succ, hfn, eulerStepOp_const_smul, eulerProdOp_succ]

/-- Congruence of `PaperLib.MeasureTheory.eulerProdOp` on the open positive quadrant
$(0, \infty)^2$. -/
theorem eulerProdOp_congr_Ioi {n : ℕ} {τ p₁ p₂ z₁ z₂ : ℝ} {F₁ F₂ : ℝ → ℝ → ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (h : ∀ w₁ > 0, ∀ w₂ > 0, F₁ w₁ w₂ = F₂ w₁ w₂) :
    eulerProdOp n τ p₁ p₂ F₁ z₁ z₂ = eulerProdOp n τ p₁ p₂ F₂ z₁ z₂ := by
  induction n generalizing z₁ z₂ with
  | zero => exact h z₁ hz₁ z₂ hz₂
  | succ m ih =>
    rw [eulerProdOp_succ, eulerProdOp_succ]
    refine eulerStepOp_congr_nhds ?_ ?_
    · filter_upwards [Ioi_mem_nhds hz₁] with w hw using ih hw hz₂
    · filter_upwards [Ioi_mem_nhds hz₂] with w hw using ih hz₁ hw

private lemma hasDerivAt_fst_of_hasFDerivAt {F : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {z₁ z₂ : ℝ}
    (hF : HasFDerivAt (Function.uncurry F) L (z₁, z₂)) :
    HasDerivAt (fun w ↦ F w z₂) (L (1, 0)) z₁ := by
  have h1 : HasDerivAt (fun w : ℝ ↦ (w, z₂)) (1, 0) z₁ :=
    (hasDerivAt_id z₁).prodMk (hasDerivAt_const z₁ z₂)
  exact hF.comp_hasDerivAt z₁ h1

private lemma hasDerivAt_snd_of_hasFDerivAt {F : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {z₁ z₂ : ℝ}
    (hF : HasFDerivAt (Function.uncurry F) L (z₁, z₂)) :
    HasDerivAt (fun w ↦ F z₁ w) (L (0, 1)) z₂ := by
  have h2 : HasDerivAt (fun w : ℝ ↦ (z₁, w)) (0, 1) z₂ :=
    (hasDerivAt_const z₂ z₁).prodMk (hasDerivAt_id z₂)
  exact hF.comp_hasDerivAt z₂ h2

private lemma eulerStepOp_eventuallyEq_fderiv {c p₁ p₂ z₁ z₂ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContDiffAt ℝ 1 (Function.uncurry F) (z₁, z₂)) :
    Function.uncurry (eulerStepOp c p₁ p₂ F) =ᶠ[𝓝 (z₁, z₂)]
      fun q : ℝ × ℝ ↦
        c * Function.uncurry F q - p₁ * q.1 * fderiv ℝ (Function.uncurry F) q (1, 0) -
          p₂ * q.2 * fderiv ℝ (Function.uncurry F) q (0, 1) := by
  filter_upwards [hF.eventually (by simp)] with ⟨w₁, w₂⟩ hq
  have hd := hq.differentiableAt one_ne_zero |>.hasFDerivAt
  simp only [Function.uncurry_apply_pair, eulerStepOp_def,
    (hasDerivAt_fst_of_hasFDerivAt hd).deriv, (hasDerivAt_snd_of_hasFDerivAt hd).deriv]

/-- Applying `PaperLib.MeasureTheory.eulerStepOp` to a $C^{n+1}$ bivariate function yields a $C^n$
bivariate function. -/
theorem contDiffAt_eulerStepOp {n : ℕ} {c p₁ p₂ z₁ z₂ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry F) (z₁, z₂)) :
    ContDiffAt ℝ n (Function.uncurry (eulerStepOp c p₁ p₂ F)) (z₁, z₂) := by
  have hF1 : ContDiffAt ℝ 1 (Function.uncurry F) (z₁, z₂) :=
    hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
  have hdf : ContDiffAt ℝ n (fderiv ℝ (Function.uncurry F)) (z₁, z₂) :=
    hF.fderiv_right (by norm_cast)
  refine (((contDiffAt_const.mul (hF.of_le (by exact_mod_cast Nat.le_succ n))).sub
      ((contDiffAt_const.mul contDiffAt_fst).mul (hdf.clm_apply contDiffAt_const))).sub
    ((contDiffAt_const.mul contDiffAt_snd).mul
      (hdf.clm_apply contDiffAt_const))).congr_of_eventuallyEq
    (eulerStepOp_eventuallyEq_fderiv hF1)

/-- Applying `PaperLib.MeasureTheory.eulerProdOp` of order $k$ to a $C^{n + k}$ bivariate function
yields a $C^n$ bivariate function. -/
theorem contDiffAt_eulerProdOp {k n : ℕ} {τ p₁ p₂ z₁ z₂ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContDiffAt ℝ (n + k : ℕ) (Function.uncurry F) (z₁, z₂)) :
    ContDiffAt ℝ n (Function.uncurry (eulerProdOp k τ p₁ p₂ F)) (z₁, z₂) := by
  induction k generalizing n with
  | zero => exact hF
  | succ m ih =>
    exact contDiffAt_eulerStepOp (ih (by convert hF using 2; ring))

private lemma eulerStepOp_comp_eq_expand {c₁ c₂ p₁ p₂ z₁ z₂ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (z₁, z₂)) :
    let D₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry F) q (1, 0)
    let D₂ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (Function.uncurry F) q (0, 1)
    eulerStepOp c₁ p₁ p₂ (eulerStepOp c₂ p₁ p₂ F) z₁ z₂ =
      c₁ * c₂ * F z₁ z₂ - (c₁ + c₂) * (p₁ * z₁ * D₁ (z₁, z₂) + p₂ * z₂ * D₂ (z₁, z₂)) +
        p₁ ^ 2 * z₁ * D₁ (z₁, z₂) + p₁ ^ 2 * z₁ ^ 2 * deriv (fun w ↦ D₁ (w, z₂)) z₁ +
        p₁ * p₂ * z₁ * z₂ * (deriv (fun w ↦ D₂ (w, z₂)) z₁ + deriv (fun w ↦ D₁ (z₁, w)) z₂) +
        p₂ ^ 2 * z₂ * D₂ (z₁, z₂) + p₂ ^ 2 * z₂ ^ 2 * deriv (fun w ↦ D₂ (z₁, w)) z₂ := by
  intro D₁ D₂
  have hF1 : ContDiffAt ℝ 1 (Function.uncurry F) (z₁, z₂) := hF.of_le (by norm_num)
  have hdiffF := (hF1.differentiableAt one_ne_zero).hasFDerivAt
  have hdf1 : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry F)) (z₁, z₂) :=
    hF.fderiv_right (by norm_num)
  have hD1 : DifferentiableAt ℝ D₁ (z₁, z₂) :=
    (hdf1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hD2 : DifferentiableAt ℝ D₂ (z₁, z₂) :=
    (hdf1.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have hev := eulerStepOp_eventuallyEq_fderiv (c := c₂) (p₁ := p₁) (p₂ := p₂) hF1
  have hslice1 : (fun w ↦ eulerStepOp c₂ p₁ p₂ F w z₂) =ᶠ[𝓝 z₁]
      fun w ↦ c₂ * F w z₂ - p₁ * w * D₁ (w, z₂) - p₂ * z₂ * D₂ (w, z₂) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hev
  have hslice2 : (fun w ↦ eulerStepOp c₂ p₁ p₂ F z₁ w) =ᶠ[𝓝 z₂]
      fun w ↦ c₂ * F z₁ w - p₁ * z₁ * D₁ (z₁, w) - p₂ * w * D₂ (z₁, w) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hev
  have hFw1 := hasDerivAt_fst_of_hasFDerivAt hdiffF
  have hFw2 := hasDerivAt_snd_of_hasFDerivAt hdiffF
  have hD1w1 :=
    (hasDerivAt_fst_of_hasFDerivAt (F := fun a b ↦ D₁ (a, b)) hD1.hasFDerivAt).differentiableAt
  have hD2w1 :=
    (hasDerivAt_fst_of_hasFDerivAt (F := fun a b ↦ D₂ (a, b)) hD2.hasFDerivAt).differentiableAt
  have hD1w2 :=
    (hasDerivAt_snd_of_hasFDerivAt (F := fun a b ↦ D₁ (a, b)) hD1.hasFDerivAt).differentiableAt
  have hD2w2 :=
    (hasDerivAt_snd_of_hasFDerivAt (F := fun a b ↦ D₂ (a, b)) hD2.hasFDerivAt).differentiableAt
  have hd_s1 :
      HasDerivAt (fun w ↦ c₂ * F w z₂ - p₁ * w * D₁ (w, z₂) - p₂ * z₂ * D₂ (w, z₂))
        (c₂ * D₁ (z₁, z₂) - (p₁ * D₁ (z₁, z₂) + p₁ * z₁ * deriv (fun w ↦ D₁ (w, z₂)) z₁) -
          p₂ * z₂ * deriv (fun w ↦ D₂ (w, z₂)) z₁) z₁ :=
    ((hFw1.const_mul c₂).sub
      ((((hasDerivAt_id' z₁).const_mul p₁).congr_deriv (mul_one p₁)).mul
        hD1w1.hasDerivAt |>.congr_deriv (by ring))).sub
      (hD2w1.hasDerivAt.const_mul (p₂ * z₂))
  have hd_s2 :
      HasDerivAt (fun w ↦ c₂ * F z₁ w - p₁ * z₁ * D₁ (z₁, w) - p₂ * w * D₂ (z₁, w))
        (c₂ * D₂ (z₁, z₂) - p₁ * z₁ * deriv (fun w ↦ D₁ (z₁, w)) z₂ -
          (p₂ * D₂ (z₁, z₂) + p₂ * z₂ * deriv (fun w ↦ D₂ (z₁, w)) z₂)) z₂ :=
    ((hFw2.const_mul c₂).sub (hD1w2.hasDerivAt.const_mul (p₁ * z₁))).sub
      ((((hasDerivAt_id' z₂).const_mul p₂).congr_deriv (mul_one p₂)).mul
        hD2w2.hasDerivAt |>.congr_deriv (by ring))
  rw [eulerStepOp_def, hslice1.deriv_eq, hslice2.deriv_eq, hd_s1.deriv, hd_s2.deriv,
    eulerStepOp_def, hFw1.deriv, hFw2.deriv]; ring

/-- **Commutation of bivariate Euler scaling operators**: for any $F$ that is $C^2$ at
$(z_1, z_2)$, $L_{c_1}^{p_1, p_2}(L_{c_2}^{p_1, p_2} F)(z_1, z_2) =
L_{c_2}^{p_1, p_2}(L_{c_1}^{p_1, p_2} F)(z_1, z_2)$. -/
theorem eulerStepOp_comm {c₁ c₂ p₁ p₂ z₁ z₂ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (z₁, z₂)) :
    eulerStepOp c₁ p₁ p₂ (eulerStepOp c₂ p₁ p₂ F) z₁ z₂ =
      eulerStepOp c₂ p₁ p₂ (eulerStepOp c₁ p₁ p₂ F) z₁ z₂ := by
  rw [eulerStepOp_comp_eq_expand hF, eulerStepOp_comp_eq_expand hF]; ring

/-- Commutation of a single Euler scaling operator with `PaperLib.MeasureTheory.eulerProdOp` of
order $n$ on functions that are $C^{n+1}$ at $(z_1, z_2)$. -/
theorem eulerStepOp_eulerProdOp_comm {n : ℕ} {c τ p₁ p₂ z₁ z₂ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry F) (z₁, z₂)) :
    eulerStepOp c p₁ p₂ (eulerProdOp n τ p₁ p₂ F) z₁ z₂ =
      eulerProdOp n τ p₁ p₂ (eulerStepOp c p₁ p₂ F) z₁ z₂ := by
  induction n generalizing z₁ z₂ with
  | zero => rfl
  | succ m ih =>
    have hFm2 : ContDiffAt ℝ 2 (Function.uncurry (eulerProdOp m τ p₁ p₂ F)) (z₁, z₂) :=
      contDiffAt_eulerProdOp (by convert hF using 2; ring)
    change eulerStepOp c p₁ p₂ (eulerStepOp (τ + m) p₁ p₂ (eulerProdOp m τ p₁ p₂ F)) z₁ z₂ = _
    rw [eulerStepOp_comm hFm2, eulerProdOp_succ]
    have hF_ev : ∀ᶠ q in 𝓝 (z₁, z₂), ContDiffAt ℝ (m + 1 : ℕ) (Function.uncurry F) q := by
      filter_upwards [hF.eventually (by simp)] with q hq
      exact hq.of_le (by exact_mod_cast Nat.le_succ (m + 1))
    refine eulerStepOp_congr_nhds ?_ ?_
    · filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hF_ev] with w hw
      exact ih hw
    · filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hF_ev] with w hw
      exact ih hw

/-- Action of `PaperLib.MeasureTheory.eulerStepOp` on a bivariate real power monomial on
$(0, \infty)^2$. -/
theorem eulerStepOp_rpow_mul_rpow {c p₁ p₂ a b z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    eulerStepOp c p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ =
      (c - (a * p₁ + b * p₂)) * (z₁ ^ a * z₂ ^ b) := by
  have hd1 : HasDerivAt (fun w ↦ w ^ a * z₂ ^ b) (a * z₁ ^ (a - 1) * z₂ ^ b) z₁ :=
    (Real.hasDerivAt_rpow_const (Or.inl hz₁.ne')).mul_const (z₂ ^ b)
  have hd2 : HasDerivAt (fun w ↦ z₁ ^ a * w ^ b) (z₁ ^ a * (b * z₂ ^ (b - 1))) z₂ :=
    (Real.hasDerivAt_rpow_const (Or.inl hz₂.ne')).const_mul (z₁ ^ a)
  have hrpow : ∀ {z s : ℝ}, 0 < z → z * z ^ (s - 1) = z ^ s := fun {z s} hz ↦ by
    calc z * z ^ (s - 1) = z ^ (1 : ℝ) * z ^ (s - 1) := by rw [Real.rpow_one]
      _ = z ^ s := by rw [← Real.rpow_add hz, add_sub_cancel]
  rw [eulerStepOp_def, hd1.deriv, hd2.deriv]
  calc c * (z₁ ^ a * z₂ ^ b) - p₁ * z₁ * (a * z₁ ^ (a - 1) * z₂ ^ b) -
        p₂ * z₂ * (z₁ ^ a * (b * z₂ ^ (b - 1)))
      = c * (z₁ ^ a * z₂ ^ b) - a * p₁ * ((z₁ * z₁ ^ (a - 1)) * z₂ ^ b) -
          b * p₂ * (z₁ ^ a * (z₂ * z₂ ^ (b - 1))) := by ring
    _ = (c - (a * p₁ + b * p₂)) * (z₁ ^ a * z₂ ^ b) := by rw [hrpow hz₁, hrpow hz₂]; ring

/-- Action of `PaperLib.MeasureTheory.eulerProdOp` on a bivariate real power monomial on
$(0, \infty)^2$. -/
theorem eulerProdOp_rpow_mul_rpow {n : ℕ} {τ p₁ p₂ a b z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    eulerProdOp n τ p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ =
      (∏ j ∈ Finset.range n, (τ + j - (a * p₁ + b * p₂))) * (z₁ ^ a * z₂ ^ b) := by
  induction n generalizing z₁ z₂ with
  | zero => simp
  | succ m ih =>
    rw [eulerProdOp_succ]
    have hcongr :
        eulerStepOp (τ + m) p₁ p₂ (eulerProdOp m τ p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b)) z₁ z₂ =
          eulerStepOp (τ + m) p₁ p₂
            ((∏ j ∈ Finset.range m, (τ + j - (a * p₁ + b * p₂))) •
              fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ := by
      refine eulerStepOp_congr_nhds ?_ ?_
      · filter_upwards [Ioi_mem_nhds hz₁] with w hw
        simpa [Pi.smul_apply, smul_eq_mul] using ih hw hz₂
      · filter_upwards [Ioi_mem_nhds hz₂] with w hw
        simpa [Pi.smul_apply, smul_eq_mul] using ih hz₁ hw
    rw [hcongr, eulerStepOp_const_smul, eulerStepOp_rpow_mul_rpow hz₁ hz₂, Finset.prod_range_succ]
    ring

/-- Bivariate Erdélyi–Kober fractional derivative of ceiling $n \in \mathbb{N}$ and order $\alpha$
parameterized by scaling exponents $(p_1, p_2)$:
$(D_{\tau, \alpha}^{n; p_1, p_2} \omega)(z_1, z_2) =
P_{n, \tau}^{p_1, p_2}(I_{\tau + \alpha, n - \alpha}^{p_1, p_2} \omega)(z_1, z_2)$. -/
noncomputable def ekDerivExp (n : ℕ) (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  eulerProdOp n τ p₁ p₂ (ekIntegralExp (τ + α) ((n : ℝ) - α) p₁ p₂ ω) z₁ z₂

/-- Definitional unfolding of `PaperLib.MeasureTheory.ekDerivExp`. -/
lemma ekDerivExp_def (n : ℕ) (τ α p₁ p₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekDerivExp n τ α p₁ p₂ ω z₁ z₂ =
      eulerProdOp n τ p₁ p₂ (ekIntegralExp (τ + α) ((n : ℝ) - α) p₁ p₂ ω) z₁ z₂ := by rfl

/-- Bivariate Erdélyi–Kober fractional derivative in reciprocal-scaling parameterization
$(\gamma_1, \gamma_2)$, defined by $p_i = \gamma_i^{-1}$. -/
noncomputable def ekDeriv (n : ℕ) (τ α γ₁ γ₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) : ℝ :=
  ekDerivExp n τ α γ₁⁻¹ γ₂⁻¹ ω z₁ z₂

/-- Definitional unfolding of `PaperLib.MeasureTheory.ekDeriv`. -/
lemma ekDeriv_def (n : ℕ) (τ α γ₁ γ₂ : ℝ) (ω : ℝ → ℝ → ℝ) (z₁ z₂ : ℝ) :
    ekDeriv n τ α γ₁ γ₂ ω z₁ z₂ = ekDerivExp n τ α γ₁⁻¹ γ₂⁻¹ ω z₁ z₂ := by rfl

private lemma prod_add_eq_gamma_div {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (σ + j)) = Real.Gamma (σ + n) / Real.Gamma σ := by
  have hG : Real.Gamma (σ + n) = (∏ j ∈ Finset.range n, (σ + j)) * Real.Gamma σ := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : σ + m ≠ 0), ih,
        Finset.prod_range_succ]; ring
  rw [hG, mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hσ).ne']

/-- **Exact Gamma-ratio evaluation of `PaperLib.MeasureTheory.ekDerivExp` on constant profiles**:
for $n \in \mathbb{N}$, $\alpha \le n$, $\tau > 0$, and $\tau + \alpha > 0$,
$(D_{\tau, \alpha}^{n; p_1, p_2} c)(z_1, z_2) = \frac{\Gamma(\tau + \alpha)}{\Gamma(\tau)} c$. -/
theorem ekDerivExp_const {n : ℕ} {τ α p₁ p₂ c z₁ z₂ : ℝ}
    (hα : α ≤ n) (hτ : 0 < τ) (hτα : 0 < τ + α) :
    ekDerivExp n τ α p₁ p₂ (fun _ _ ↦ c) z₁ z₂ = Real.Gamma (τ + α) / Real.Gamma τ * c := by
  rw [ekDerivExp_def]
  have hGτ : Real.Gamma τ ≠ 0 := (Real.Gamma_pos_of_pos hτ).ne'
  have hGτn : Real.Gamma (τ + n) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rcases eq_or_lt_of_le hα with rfl | hlt
  · rw [show ekIntegralExp (τ + n) ((n : ℝ) - n) p₁ p₂ (fun _ _ ↦ c) = fun _ _ ↦ c from
        funext fun _ ↦ funext fun _ ↦ by simp,
      eulerProdOp_const, prod_add_eq_gamma_div hτ n]
  · have hfn : ekIntegralExp (τ + α) ((n : ℝ) - α) p₁ p₂ (fun _ _ ↦ c) =
        fun _ _ ↦ Real.Gamma (τ + α) / Real.Gamma (τ + n) * c := by
      ext _ _
      rw [ekIntegralExp_const (sub_pos.mpr hlt) hτα, show τ + α + ((n : ℝ) - α) = τ + n by ring]
    rw [hfn, eulerProdOp_const, prod_add_eq_gamma_div hτ n]
    field_simp [hGτ, hGτn]

/-- Positive witness at $n = 1$, $\tau = 1 - \alpha$, $0 < \alpha < 1$:
$(D_{1 - \alpha, \alpha}^{1; p_1, p_2} 1)(z_1, z_2) = \Gamma(1 - \alpha)^{-1}$. -/
theorem ekDerivExp_one_sub_const_one {α p₁ p₂ z₁ z₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ekDerivExp 1 (1 - α) α p₁ p₂ (fun _ _ ↦ 1) z₁ z₂ = (Real.Gamma (1 - α))⁻¹ := by
  have h := ekDerivExp_const (n := 1) (τ := 1 - α) (α := α) (p₁ := p₁) (p₂ := p₂) (c := 1)
    (z₁ := z₁) (z₂ := z₂) (by simpa using hα1.le) (sub_pos.mpr hα1) (by linarith)
  simpa [sub_add_cancel, Real.Gamma_one, one_div] using h

/-- **Exact Gamma-ratio evaluation of `PaperLib.MeasureTheory.ekDerivExp` on bivariate power
monomials**: for $n \in \mathbb{N}$, $\alpha \le n$, $z_1 > 0$, $z_2 > 0$,
$\sigma = \tau - (a p_1 + b p_2) > 0$, and $\sigma + \alpha > 0$,
$(D_{\tau, \alpha}^{n; p_1, p_2}(w_1^a w_2^b))(z_1, z_2) =
\frac{\Gamma(\sigma + \alpha)}{\Gamma(\sigma)} z_1^a z_2^b$. -/
theorem ekDerivExp_rpow_mul_rpow {n : ℕ} {τ α p₁ p₂ a b z₁ z₂ : ℝ}
    (hα : α ≤ n) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hσ : 0 < τ - (a * p₁ + b * p₂)) (hσα : 0 < τ + α - (a * p₁ + b * p₂)) :
    ekDerivExp n τ α p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ =
      Real.Gamma (τ + α - (a * p₁ + b * p₂)) / Real.Gamma (τ - (a * p₁ + b * p₂)) *
        (z₁ ^ a * z₂ ^ b) := by
  rw [ekDerivExp_def]
  set σ : ℝ := τ - (a * p₁ + b * p₂)
  have hGσ : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ).ne'
  have hGσn : Real.Gamma (σ + n) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hprod_eq : (∏ j ∈ Finset.range n, (τ + j - (a * p₁ + b * p₂))) =
      Real.Gamma (σ + n) / Real.Gamma σ := by
    have hterm : (∏ j ∈ Finset.range n, (τ + j - (a * p₁ + b * p₂))) =
        ∏ j ∈ Finset.range n, (σ + j) :=
      Finset.prod_congr rfl fun j _ ↦ by dsimp only [σ]; ring
    rw [hterm, prod_add_eq_gamma_div hσ n]
  rcases eq_or_lt_of_le hα with rfl | hlt
  · rw [show ekIntegralExp (τ + n) ((n : ℝ) - n) p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) =
        fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b from funext fun _ ↦ funext fun _ ↦ by simp,
      eulerProdOp_rpow_mul_rpow hz₁ hz₂, hprod_eq,
      show τ + (n : ℝ) - (a * p₁ + b * p₂) = σ + n by dsimp only [σ]; ring]
  · have hcongr :
        eulerProdOp n τ p₁ p₂
            (ekIntegralExp (τ + α) ((n : ℝ) - α) p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b)) z₁ z₂ =
          eulerProdOp n τ p₁ p₂
            ((Real.Gamma (σ + α) / Real.Gamma (σ + n)) • fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ := by
      refine eulerProdOp_congr_Ioi hz₁ hz₂ fun w₁ hw₁ w₂ hw₂ ↦ ?_
      rw [ekIntegralExp_rpow_mul_rpow (sub_pos.mpr hlt) hw₁ hw₂ hσα]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show τ + α - (a * p₁ + b * p₂) = σ + α by dsimp only [σ]; ring,
        show σ + α + ((n : ℝ) - α) = σ + n by ring]
    rw [hcongr, eulerProdOp_const_smul, eulerProdOp_rpow_mul_rpow hz₁ hz₂, hprod_eq,
      show τ + α - (a * p₁ + b * p₂) = σ + α by dsimp only [σ]; ring]
    field_simp [hGσ, hGσn]

/-- Left-inversion of `PaperLib.MeasureTheory.ekIntegralExp` by
`PaperLib.MeasureTheory.ekDerivExp` on bivariate power monomials in the positive quadrant. -/
theorem ekDerivExp_ekIntegralExp_rpow_mul_rpow {n : ℕ} {τ α p₁ p₂ a b z₁ z₂ : ℝ}
    (hα0 : 0 < α) (hαn : α ≤ n) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (hσ : 0 < τ - (a * p₁ + b * p₂)) :
    ekDerivExp n τ α p₁ p₂
        (ekIntegralExp τ α p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b)) z₁ z₂ =
      z₁ ^ a * z₂ ^ b := by
  set σ : ℝ := τ - (a * p₁ + b * p₂)
  have hσα : 0 < τ + α - (a * p₁ + b * p₂) := by linarith
  have hcongr :
      ekDerivExp n τ α p₁ p₂ (ekIntegralExp τ α p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b)) z₁ z₂ =
        ekDerivExp n τ α p₁ p₂
          ((Real.Gamma σ / Real.Gamma (σ + α)) • fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) z₁ z₂ := by
    rw [ekDerivExp_def, ekDerivExp_def]
    refine eulerProdOp_congr_Ioi hz₁ hz₂ fun w₁ hw₁ w₂ hw₂ ↦ ekIntegralExp_congr fun θ hθ ↦ ?_
    have hθ0 : 0 < θ := zero_lt_one.trans_le hθ
    simpa [Pi.smul_apply, smul_eq_mul, σ] using
      ekIntegralExp_rpow_mul_rpow hα0 (mul_pos hw₁ (Real.rpow_pos_of_pos hθ0 _))
        (mul_pos hw₂ (Real.rpow_pos_of_pos hθ0 _)) hσ
  have hsmul :
      ekIntegralExp (τ + α) ((n : ℝ) - α) p₁ p₂
          ((Real.Gamma σ / Real.Gamma (σ + α)) • fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) =
        (Real.Gamma σ / Real.Gamma (σ + α)) •
          ekIntegralExp (τ + α) ((n : ℝ) - α) p₁ p₂ (fun w₁ w₂ ↦ w₁ ^ a * w₂ ^ b) :=
    funext fun _ ↦ funext fun _ ↦ ekIntegralExp_const_smul _ _ _ _ _ _ _ _
  rw [hcongr, ekDerivExp_def, hsmul, eulerProdOp_const_smul, ← ekDerivExp_def,
    ekDerivExp_rpow_mul_rpow hαn hz₁ hz₂ hσ hσα,
    show τ + α - (a * p₁ + b * p₂) = σ + α by dsimp only [σ]; ring,
    show τ - (a * p₁ + b * p₂) = σ from rfl]
  field_simp [(Real.Gamma_pos_of_pos hσ).ne', (Real.Gamma_pos_of_pos (by linarith : 0 < σ + α)).ne']

end EulerAndDeriv

end PaperLib.MeasureTheory
