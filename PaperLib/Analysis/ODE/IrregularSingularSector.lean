module

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import PaperLib.Analysis.SectorialCalculus.Sector
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Superlinear Perturbations, Stokes Cones, and Sectorial Volterra Operators

Analytic and geometric infrastructure (following Wasow, *Asymptotic Expansions for Ordinary
Differential Equations*, Chapter IV, §12) for nonlinear second-order complex ordinary differential
equations with a rank-one irregular singularity at $z = \infty$:
$$
  w''(z) - \lambda^2 w(z) = F\bigl(z^{-1}, w(z), w'(z)\bigr),
  \qquad \lambda \in \mathbb{C} \setminus \{0\}.
$$
This module develops the algebra of admissible superlinear perturbations, truncated formal
inverse-power solutions and their termwise complex derivatives, the three-branch Stokes-straddling
sector enlargement, ray-invariant half-plane-truncated cones, and bounded holomorphic sectorial
Volterra integral operators along dual boundary rays.

## Main declarations

- `ODE.IsSuperlinearIrregularRHS`, `ODE.isSuperlinearIrregularRHS_zero`,
  `ODE.IsSuperlinearIrregularRHS.add`, `ODE.IsSuperlinearIrregularRHS.neg`,
  `ODE.IsSuperlinearIrregularRHS.sub`, `ODE.IsSuperlinearIrregularRHS.const_mul`,
  `ODE.isSuperlinearIrregularRHS_u_pow`, `ODE.isSuperlinearIrregularRHS_u_pow_mul_w0`,
  `ODE.isSuperlinearIrregularRHS_u_pow_mul_w1`, `ODE.isSuperlinearIrregularRHS_w0_pow`,
  `ODE.isSuperlinearIrregularRHS_w1_pow`, `ODE.isSuperlinearIrregularRHS_w0_mul_w1`,
  `ODE.not_isSuperlinearIrregularRHS_const_one`, `ODE.not_isSuperlinearIrregularRHS_w0`:
  admissible superlinear irregular-singular perturbations, algebraic/monomial closure
  constructors, and non-tautology witnesses.
- `ODE.irregularPartialSum`, `ODE.irregularPartialSumDeriv`, `ODE.irregularPartialSumDeriv2`,
  `ODE.formalIrregularDerivCoeff`, `ODE.hasDerivAt_irregularPartialSum`,
  `ODE.hasDerivAt_irregularPartialSumDeriv`, `ODE.IsFormalIrregularSol`:
  truncated formal inverse-power series, termwise complex derivatives, and the formal solution
  predicate at $z = \infty$.
- `ODE.closedTruncatedSector`, `ODE.irregularCone`, `ODE.openIrregularCone`,
  `ODE.exists_stokes_enlargement`, `ODE.isOpen_openIrregularCone`,
  `ODE.isClosed_irregularCone`, `ODE.closure_openIrregularCone_eq_irregularCone`,
  `ODE.add_ray_mem_openIrregularCone`, `ODE.closedTruncatedSector_subset_openIrregularCone`:
  rotated closed truncated sectors, three-branch Stokes-straddling enlargement, and ray-invariant
  half-plane-truncated cones.
- `ODE.sectorVolterraOp`, `ODE.norm_sectorVolterraOp_le`,
  `ODE.norm_sectorVolterraOp_weighted_le`, `ODE.hasDerivAt_sectorVolterraOp`,
  `ODE.eq_sectorVolterraOp_of_hasDerivAt_of_bdd`:
  holomorphic sectorial Volterra operators, weighted inverse-power norm bounds, first-order ODE
  differentiation under the integral sign, and bounded uniqueness on open truncated cones.

## References

* Joshua Holroyd, Nalini Joshi, *On the Perturbed Second Painlevé Equation*, arXiv:2209.01523
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Metric Set
open scoped Topology BigOperators Nat

namespace ODE

/-! ### 1. Superlinear Perturbations and Formal Inverse-Power Solutions -/

section SuperlinearAndFormal

/-- Admissible superlinear irregular-singular perturbation $F : \mathbb{C}^3 \to \mathbb{C}$ near
$(0, 0, 0)$: preserves holomorphy under composition on open sets inside a polydisc of radius
$\rho_0 > 0$, satisfies $\|F(u, 0, 0)\| \le C_F \|u\|$ for $\|u\| \le \rho_0 / 2$, and satisfies a
superlinear local Lipschitz bound in $(w_0, w_1)$ on the closed polydisc of radius
$\rho_0 / 2$. -/
def IsSuperlinearIrregularRHS (F : ℂ × ℂ × ℂ → ℂ) : Prop :=
  ∃ ρ₀ > (0 : ℝ), ∃ C_F ≥ (0 : ℝ),
    (∀ U : Set ℂ, IsOpen U → ∀ u w₀ w₁ : ℂ → ℂ,
      DifferentiableOn ℂ u U → DifferentiableOn ℂ w₀ U → DifferentiableOn ℂ w₁ U →
      (∀ z ∈ U, ‖u z‖ < ρ₀ ∧ ‖w₀ z‖ < ρ₀ ∧ ‖w₁ z‖ < ρ₀) →
      DifferentiableOn ℂ (fun z ↦ F (u z, w₀ z, w₁ z)) U) ∧
    (∀ u : ℂ, ‖u‖ ≤ ρ₀ / 2 → ‖F (u, 0, 0)‖ ≤ C_F * ‖u‖) ∧
    (∀ u w₀ y₀ w₁ y₁ : ℂ,
      ‖u‖ ≤ ρ₀ / 2 → ‖w₀‖ ≤ ρ₀ / 2 → ‖y₀‖ ≤ ρ₀ / 2 →
      ‖w₁‖ ≤ ρ₀ / 2 → ‖y₁‖ ≤ ρ₀ / 2 →
      ‖F (u, w₀, w₁) - F (u, y₀, y₁)‖ ≤
        C_F * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) * (‖w₀ - y₀‖ + ‖w₁ - y₁‖))

/-- Definitional expansion of `IsSuperlinearIrregularRHS`. -/
lemma isSuperlinearIrregularRHS_def (F : ℂ × ℂ × ℂ → ℂ) :
    IsSuperlinearIrregularRHS F =
      (∃ ρ₀ > (0 : ℝ), ∃ C_F ≥ (0 : ℝ),
        (∀ U : Set ℂ, IsOpen U → ∀ u w₀ w₁ : ℂ → ℂ,
          DifferentiableOn ℂ u U → DifferentiableOn ℂ w₀ U → DifferentiableOn ℂ w₁ U →
          (∀ z ∈ U, ‖u z‖ < ρ₀ ∧ ‖w₀ z‖ < ρ₀ ∧ ‖w₁ z‖ < ρ₀) →
          DifferentiableOn ℂ (fun z ↦ F (u z, w₀ z, w₁ z)) U) ∧
        (∀ u : ℂ, ‖u‖ ≤ ρ₀ / 2 → ‖F (u, 0, 0)‖ ≤ C_F * ‖u‖) ∧
        (∀ u w₀ y₀ w₁ y₁ : ℂ,
          ‖u‖ ≤ ρ₀ / 2 → ‖w₀‖ ≤ ρ₀ / 2 → ‖y₀‖ ≤ ρ₀ / 2 →
          ‖w₁‖ ≤ ρ₀ / 2 → ‖y₁‖ ≤ ρ₀ / 2 →
          ‖F (u, w₀, w₁) - F (u, y₀, y₁)‖ ≤
            C_F * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) *
              (‖w₀ - y₀‖ + ‖w₁ - y₁‖))) := by rfl

/-- Characterization of `IsSuperlinearIrregularRHS`. -/
@[simp, grind =]
lemma isSuperlinearIrregularRHS_iff {F : ℂ × ℂ × ℂ → ℂ} :
    IsSuperlinearIrregularRHS F ↔
      ∃ ρ₀ > (0 : ℝ), ∃ C_F ≥ (0 : ℝ),
        (∀ U : Set ℂ, IsOpen U → ∀ u w₀ w₁ : ℂ → ℂ,
          DifferentiableOn ℂ u U → DifferentiableOn ℂ w₀ U → DifferentiableOn ℂ w₁ U →
          (∀ z ∈ U, ‖u z‖ < ρ₀ ∧ ‖w₀ z‖ < ρ₀ ∧ ‖w₁ z‖ < ρ₀) →
          DifferentiableOn ℂ (fun z ↦ F (u z, w₀ z, w₁ z)) U) ∧
        (∀ u : ℂ, ‖u‖ ≤ ρ₀ / 2 → ‖F (u, 0, 0)‖ ≤ C_F * ‖u‖) ∧
        (∀ u w₀ y₀ w₁ y₁ : ℂ,
          ‖u‖ ≤ ρ₀ / 2 → ‖w₀‖ ≤ ρ₀ / 2 → ‖y₀‖ ≤ ρ₀ / 2 →
          ‖w₁‖ ≤ ρ₀ / 2 → ‖y₁‖ ≤ ρ₀ / 2 →
          ‖F (u, w₀, w₁) - F (u, y₀, y₁)‖ ≤
            C_F * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) *
              (‖w₀ - y₀‖ + ‖w₁ - y₁‖)) := by rfl

/-- Every admissible superlinear irregular-singular perturbation vanishes at $(0, 0, 0)$. -/
theorem IsSuperlinearIrregularRHS.eval_zero {F : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSuperlinearIrregularRHS F) : F (0, 0, 0) = 0 := by
  rcases hF with ⟨ρ₀, hρ₀, C_F, _, _, h0, _⟩
  have hb := h0 0 (by rw [norm_zero]; positivity)
  rw [norm_zero, mul_zero, norm_le_zero_iff] at hb
  exact hb

/-- Pointwise growth bound on the closed polydisc of radius $\rho_0 / 2$ for an admissible
superlinear perturbation. -/
theorem IsSuperlinearIrregularRHS.norm_le {F : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSuperlinearIrregularRHS F) :
    ∃ ρ₀ > (0 : ℝ), ∃ C_F ≥ (0 : ℝ), ∀ u w₀ w₁ : ℂ,
      ‖u‖ ≤ ρ₀ / 2 → ‖w₀‖ ≤ ρ₀ / 2 → ‖w₁‖ ≤ ρ₀ / 2 →
      ‖F (u, w₀, w₁)‖ ≤ C_F * ‖u‖ + C_F * (‖u‖ + ‖w₀‖ + ‖w₁‖) * (‖w₀‖ + ‖w₁‖) := by
  rcases hF with ⟨ρ₀, hρ₀, C_F, hCF, _, h0, hlip⟩
  refine ⟨ρ₀, hρ₀, C_F, hCF, fun u w₀ w₁ hu hw₀ hw₁ ↦ ?_⟩
  have hz : ‖(0 : ℂ)‖ ≤ ρ₀ / 2 := by rw [norm_zero]; positivity
  have hl := hlip u w₀ 0 w₁ 0 hu hw₀ hz hw₁ hz
  simp only [norm_zero, max_eq_left (norm_nonneg _), sub_zero] at hl
  calc ‖F (u, w₀, w₁)‖
      ≤ ‖F (u, 0, 0)‖ + ‖F (u, w₀, w₁) - F (u, 0, 0)‖ := norm_le_insert' _ _
    _ ≤ C_F * ‖u‖ + C_F * (‖u‖ + ‖w₀‖ + ‖w₁‖) * (‖w₀‖ + ‖w₁‖) := add_le_add (h0 u hu) hl

/-- The identically zero map is an admissible superlinear irregular-singular perturbation. -/
theorem isSuperlinearIrregularRHS_zero :
    IsSuperlinearIrregularRHS (fun _ : ℂ × ℂ × ℂ ↦ (0 : ℂ)) :=
  ⟨1, zero_lt_one, 0, le_rfl, fun _ _ _ _ _ _ _ _ _ ↦ differentiableOn_const 0,
    fun _ _ ↦ by simp, fun _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Pointwise sum of two admissible superlinear irregular-singular perturbations. -/
theorem IsSuperlinearIrregularRHS.add {F G : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSuperlinearIrregularRHS F) (hG : IsSuperlinearIrregularRHS G) :
    IsSuperlinearIrregularRHS (fun p ↦ F p + G p) := by
  rcases hF with ⟨ρ₁, hρ₁, C₁, hC₁, hd₁, hb₁, hl₁⟩
  rcases hG with ⟨ρ₂, hρ₂, C₂, hC₂, hd₂, hb₂, hl₂⟩
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, C₁ + C₂, add_nonneg hC₁ hC₂, ?_, ?_, ?_⟩
  · intro U hU u w₀ w₁ hu hw₀ hw₁ hlt
    exact (hd₁ U hU u w₀ w₁ hu hw₀ hw₁ fun z hz ↦
        ⟨(hlt z hz).1.trans_le (min_le_left _ _),
         (hlt z hz).2.1.trans_le (min_le_left _ _),
         (hlt z hz).2.2.trans_le (min_le_left _ _)⟩).add
      (hd₂ U hU u w₀ w₁ hu hw₀ hw₁ fun z hz ↦
        ⟨(hlt z hz).1.trans_le (min_le_right _ _),
         (hlt z hz).2.1.trans_le (min_le_right _ _),
         (hlt z hz).2.2.trans_le (min_le_right _ _)⟩)
  · intro u hu
    have h1 : ‖u‖ ≤ ρ₁ / 2 := hu.trans (by linarith [min_le_left ρ₁ ρ₂])
    have h2 : ‖u‖ ≤ ρ₂ / 2 := hu.trans (by linarith [min_le_right ρ₁ ρ₂])
    calc ‖F (u, 0, 0) + G (u, 0, 0)‖ ≤ ‖F (u, 0, 0)‖ + ‖G (u, 0, 0)‖ := norm_add_le _ _
      _ ≤ C₁ * ‖u‖ + C₂ * ‖u‖ := add_le_add (hb₁ u h1) (hb₂ u h2)
      _ = (C₁ + C₂) * ‖u‖ := by ring
  · intro u w₀ y₀ w₁ y₁ hu hw₀ hy₀ hw₁ hy₁
    have le₁ : min ρ₁ ρ₂ / 2 ≤ ρ₁ / 2 := by linarith [min_le_left ρ₁ ρ₂]
    have le₂ : min ρ₁ ρ₂ / 2 ≤ ρ₂ / 2 := by linarith [min_le_right ρ₁ ρ₂]
    calc ‖(F (u, w₀, w₁) + G (u, w₀, w₁)) - (F (u, y₀, y₁) + G (u, y₀, y₁))‖
        = ‖(F (u, w₀, w₁) - F (u, y₀, y₁)) + (G (u, w₀, w₁) - G (u, y₀, y₁))‖ := by ring_nf
      _ ≤ ‖F (u, w₀, w₁) - F (u, y₀, y₁)‖ + ‖G (u, w₀, w₁) - G (u, y₀, y₁)‖ := norm_add_le _ _
      _ ≤ C₁ * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) * (‖w₀ - y₀‖ + ‖w₁ - y₁‖) +
          C₂ * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) * (‖w₀ - y₀‖ + ‖w₁ - y₁‖) :=
        add_le_add
          (hl₁ u w₀ y₀ w₁ y₁ (hu.trans le₁) (hw₀.trans le₁) (hy₀.trans le₁)
            (hw₁.trans le₁) (hy₁.trans le₁))
          (hl₂ u w₀ y₀ w₁ y₁ (hu.trans le₂) (hw₀.trans le₂) (hy₀.trans le₂)
            (hw₁.trans le₂) (hy₁.trans le₂))
      _ = (C₁ + C₂) * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) * (‖w₀ - y₀‖ + ‖w₁ - y₁‖) := by ring

/-- Pointwise negation of an admissible superlinear irregular-singular perturbation. -/
theorem IsSuperlinearIrregularRHS.neg {F : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSuperlinearIrregularRHS F) :
    IsSuperlinearIrregularRHS (fun p ↦ -F p) := by
  rcases hF with ⟨ρ₀, hρ₀, C_F, hCF, hd, hb, hl⟩
  refine ⟨ρ₀, hρ₀, C_F, hCF,
    fun U hU u w₀ w₁ hu hw₀ hw₁ hlt ↦ (hd U hU u w₀ w₁ hu hw₀ hw₁ hlt).neg,
    fun u hu ↦ by simpa only [norm_neg] using hb u hu,
    fun u w₀ y₀ w₁ y₁ hu hw₀ hy₀ hw₁ hy₁ ↦ ?_⟩
  rw [show -F (u, w₀, w₁) - -F (u, y₀, y₁) = -(F (u, w₀, w₁) - F (u, y₀, y₁)) by ring, norm_neg]
  exact hl u w₀ y₀ w₁ y₁ hu hw₀ hy₀ hw₁ hy₁

/-- Pointwise difference of two admissible superlinear irregular-singular perturbations. -/
theorem IsSuperlinearIrregularRHS.sub {F G : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSuperlinearIrregularRHS F) (hG : IsSuperlinearIrregularRHS G) :
    IsSuperlinearIrregularRHS (fun p ↦ F p - G p) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- Scalar multiplication of an admissible superlinear irregular-singular perturbation. -/
theorem IsSuperlinearIrregularRHS.const_mul (c : ℂ) {F : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSuperlinearIrregularRHS F) :
    IsSuperlinearIrregularRHS (fun p ↦ c * F p) := by
  rcases hF with ⟨ρ₀, hρ₀, C_F, hCF, hd, hb, hl⟩
  refine ⟨ρ₀, hρ₀, ‖c‖ * C_F, mul_nonneg (norm_nonneg c) hCF,
    fun U hU u w₀ w₁ hu hw₀ hw₁ hlt ↦
      (differentiableOn_const c).mul (hd U hU u w₀ w₁ hu hw₀ hw₁ hlt),
    fun u hu ↦ ?_, fun u w₀ y₀ w₁ y₁ hu hw₀ hy₀ hw₁ hy₁ ↦ ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg c)
  · rw [← mul_sub, norm_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    simpa only [mul_assoc] using hl u w₀ y₀ w₁ y₁ hu hw₀ hy₀ hw₁ hy₁

private lemma norm_pow_le_norm_of_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖u ^ k‖ ≤ ‖u‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_succ, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg u) (pow_le_one₀ (norm_nonneg u) hu)

private lemma norm_pow_sub_pow_le_max {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    ‖a ^ k - b ^ k‖ ≤ (k : ℝ) * max ‖a‖ ‖b‖ * ‖a - b‖ := by
  let M : ℝ := max ‖a‖ ‖b‖
  have hM0 : 0 ≤ M := le_trans (norm_nonneg a) (le_max_left _ _)
  have hM1 : M ≤ 1 := max_le ha hb
  have hfact : a ^ k - b ^ k = (∑ i ∈ range k, a ^ i * b ^ (k - 1 - i)) * (a - b) :=
    (geom_sum₂_mul a b k).symm
  rw [hfact, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∑ i ∈ range k, a ^ i * b ^ (k - 1 - i)‖
      ≤ ∑ i ∈ range k, ‖a ^ i * b ^ (k - 1 - i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range k, M := by
        refine sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k - 1 := Nat.le_sub_one_of_lt (mem_range.mp hi)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖a‖ ^ i * ‖b‖ ^ (k - 1 - i)
            ≤ M ^ i * M ^ (k - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) i)
                (pow_le_pow_left₀ (norm_nonneg b) (le_max_right _ _) _)
                (pow_nonneg (norm_nonneg b) _) (pow_nonneg hM0 i)
          _ = M ^ (k - 1) := by rw [← pow_add, Nat.add_sub_of_le hik]
          _ = M ^ (k - 2) * M := by
              rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
          _ ≤ 1 * M := mul_le_mul_of_nonneg_right (pow_le_one₀ hM0 hM1) hM0
          _ = M := one_mul M
    _ = (k : ℝ) * M := by simp

/-- Monomial $(u, w_0, w_1) \mapsto u^k$ ($k \ge 1$) is an admissible superlinear perturbation. -/
theorem isSuperlinearIrregularRHS_u_pow {k : ℕ} (hk : 1 ≤ k) :
    IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ p.1 ^ k) := by
  refine ⟨2, by norm_num, 1, zero_le_one,
    fun _ _ u _ _ hu _ _ _ ↦ hu.pow k,
    fun u hu ↦ ?_, fun u w₀ y₀ w₁ y₁ _ _ _ _ _ ↦ ?_⟩
  · rw [one_mul]
    exact norm_pow_le_norm_of_le_one (by linarith) hk
  · rw [sub_self, norm_zero]
    positivity

/-- Monomial $(u, w_0, w_1) \mapsto u^k w_0$ ($k \ge 1$) is an admissible superlinear
perturbation. -/
theorem isSuperlinearIrregularRHS_u_pow_mul_w0 {k : ℕ} (hk : 1 ≤ k) :
    IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ p.1 ^ k * p.2.1) := by
  refine ⟨2, by norm_num, 1, zero_le_one,
    fun _ _ u w₀ _ hu hw₀ _ _ ↦ (hu.pow k).mul hw₀,
    fun u _ ↦ by simp only [mul_zero, norm_zero]; positivity,
    fun u w₀ y₀ w₁ y₁ hu _ _ _ _ ↦ ?_⟩
  rw [← mul_sub, norm_mul, one_mul]
  have h1 : ‖u ^ k‖ ≤ ‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖ :=
    (norm_pow_le_norm_of_le_one (by linarith) hk).trans
      (by linarith [le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖y₀‖),
                    le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖y₁‖)])
  exact mul_le_mul h1 (by linarith [norm_nonneg (w₁ - y₁)]) (norm_nonneg _)
    (by linarith [norm_nonneg u, le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖y₀‖),
                  le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖y₁‖)])

/-- Monomial $(u, w_0, w_1) \mapsto u^k w_1$ ($k \ge 1$) is an admissible superlinear
perturbation. -/
theorem isSuperlinearIrregularRHS_u_pow_mul_w1 {k : ℕ} (hk : 1 ≤ k) :
    IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ p.1 ^ k * p.2.2) := by
  refine ⟨2, by norm_num, 1, zero_le_one,
    fun _ _ u _ w₁ hu _ hw₁ _ ↦ (hu.pow k).mul hw₁,
    fun u _ ↦ by simp only [mul_zero, norm_zero]; positivity,
    fun u w₀ y₀ w₁ y₁ hu _ _ _ _ ↦ ?_⟩
  rw [← mul_sub, norm_mul, one_mul]
  have h1 : ‖u ^ k‖ ≤ ‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖ :=
    (norm_pow_le_norm_of_le_one (by linarith) hk).trans
      (by linarith [le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖y₀‖),
                    le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖y₁‖)])
  exact mul_le_mul h1 (by linarith [norm_nonneg (w₀ - y₀)]) (norm_nonneg _)
    (by linarith [norm_nonneg u, le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖y₀‖),
                  le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖y₁‖)])

/-- Monomial $(u, w_0, w_1) \mapsto w_0^k$ ($k \ge 2$) is an admissible superlinear
perturbation. -/
theorem isSuperlinearIrregularRHS_w0_pow {k : ℕ} (hk : 2 ≤ k) :
    IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ p.2.1 ^ k) := by
  refine ⟨2, by norm_num, k, Nat.cast_nonneg k,
    fun _ _ _ w₀ _ _ hw₀ _ _ ↦ hw₀.pow k,
    fun u _ ↦ by dsimp only; rw [zero_pow (by omega), norm_zero]; positivity,
    fun u w₀ y₀ w₁ y₁ _ hw₀ hy₀ _ _ ↦ ?_⟩
  refine (norm_pow_sub_pow_le_max (by linarith) (by linarith) hk).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
  exact mul_le_mul
    (by linarith [norm_nonneg u, le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖y₁‖)])
    (by linarith [norm_nonneg (w₁ - y₁)])
    (norm_nonneg _)
    (by linarith [norm_nonneg u, le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖y₀‖),
                  le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖y₁‖)])

/-- Monomial $(u, w_0, w_1) \mapsto w_1^k$ ($k \ge 2$) is an admissible superlinear
perturbation. -/
theorem isSuperlinearIrregularRHS_w1_pow {k : ℕ} (hk : 2 ≤ k) :
    IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ p.2.2 ^ k) := by
  refine ⟨2, by norm_num, k, Nat.cast_nonneg k,
    fun _ _ _ _ w₁ _ _ hw₁ _ ↦ hw₁.pow k,
    fun u _ ↦ by dsimp only; rw [zero_pow (by omega), norm_zero]; positivity,
    fun u w₀ y₀ w₁ y₁ _ _ _ hw₁ hy₁ ↦ ?_⟩
  refine (norm_pow_sub_pow_le_max (by linarith) (by linarith) hk).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
  exact mul_le_mul
    (by linarith [norm_nonneg u, le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖y₀‖)])
    (by linarith [norm_nonneg (w₀ - y₀)])
    (norm_nonneg _)
    (by linarith [norm_nonneg u, le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖y₀‖),
                  le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖y₁‖)])

/-- Bilinear monomial $(u, w_0, w_1) \mapsto w_0 w_1$ is an admissible superlinear
perturbation. -/
theorem isSuperlinearIrregularRHS_w0_mul_w1 :
    IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ p.2.1 * p.2.2) := by
  refine ⟨2, by norm_num, 1, zero_le_one,
    fun _ _ _ w₀ w₁ _ hw₀ hw₁ _ ↦ hw₀.mul hw₁,
    fun u _ ↦ by simp only [mul_zero, norm_zero]; positivity,
    fun u w₀ y₀ w₁ y₁ _ _ _ _ _ ↦ ?_⟩
  rw [one_mul, show w₀ * w₁ - y₀ * y₁ = (w₀ - y₀) * w₁ + y₀ * (w₁ - y₁) by ring]
  have hw₁_le : ‖w₁‖ ≤ ‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖ := by
    linarith [norm_nonneg u, le_trans (norm_nonneg w₀) (le_max_left ‖w₀‖ ‖y₀‖),
              le_max_left ‖w₁‖ ‖y₁‖]
  have hy₀_le : ‖y₀‖ ≤ ‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖ := by
    linarith [norm_nonneg u, le_max_right ‖w₀‖ ‖y₀‖,
              le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖y₁‖)]
  calc ‖(w₀ - y₀) * w₁ + y₀ * (w₁ - y₁)‖
      ≤ ‖(w₀ - y₀) * w₁‖ + ‖y₀ * (w₁ - y₁)‖ := norm_add_le _ _
    _ = ‖w₁‖ * ‖w₀ - y₀‖ + ‖y₀‖ * ‖w₁ - y₁‖ := by rw [norm_mul, norm_mul, mul_comm ‖w₀ - y₀‖]
    _ ≤ (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) * ‖w₀ - y₀‖ +
        (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) * ‖w₁ - y₁‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hw₁_le (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hy₀_le (norm_nonneg _))
    _ = (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) * (‖w₀ - y₀‖ + ‖w₁ - y₁‖) := by ring

/-- The nonzero constant function $1$ is not an admissible superlinear perturbation. -/
theorem not_isSuperlinearIrregularRHS_const_one :
    ¬ IsSuperlinearIrregularRHS (fun _ : ℂ × ℂ × ℂ ↦ (1 : ℂ)) :=
  fun h ↦ one_ne_zero h.eval_zero

/-- The linear coordinate projection $(u, w_0, w_1) \mapsto w_0$ is not an admissible superlinear
perturbation. -/
theorem not_isSuperlinearIrregularRHS_w0 :
    ¬ IsSuperlinearIrregularRHS (fun p : ℂ × ℂ × ℂ ↦ p.2.1) := by
  rintro ⟨ρ₀, hρ₀, C_F, hCF, _, _, hl⟩
  let r : ℝ := min (ρ₀ / 2) (1 / (2 * (C_F + 1)))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_ρ : r ≤ ρ₀ / 2 := min_le_left _ _
  have hr_C : r ≤ 1 / (2 * (C_F + 1)) := min_le_right _ _
  have hz : ‖(0 : ℂ)‖ ≤ ρ₀ / 2 := by rw [norm_zero]; positivity
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hb := hl 0 (r : ℂ) 0 0 0 hz (hr_norm.symm ▸ hr_ρ) hz hz hz
  simp only [sub_zero, norm_zero, hr_norm, max_eq_left hr_pos.le, zero_add, add_zero] at hb
  have hCF_r : C_F * r < 1 := by
    have h1 : (C_F + 1) * r ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hr_C (by positivity)).trans_eq (by field_simp)
    linarith
  have hr_lt : C_F * (r + max (0 : ℝ) 0) * r < 1 * r := by
    rw [max_self, add_zero]
    exact mul_lt_mul_of_pos_right hCF_r hr_pos
  linarith

/-- Truncated formal inverse-power partial sum $S_N(a; z) = \sum_{n=1}^{N-1} a_n (z^n)^{-1}$. -/
noncomputable def irregularPartialSum (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Ico 1 N, a n * (z ^ n)⁻¹

/-- Unapplied formula for `irregularPartialSum`. -/
lemma irregularPartialSum_def (a : ℕ → ℂ) (N : ℕ) :
    irregularPartialSum a N = fun z ↦ ∑ n ∈ Ico 1 N, a n * (z ^ n)⁻¹ := by rfl

/-- Pointwise formula for `irregularPartialSum`. -/
@[grind =]
lemma irregularPartialSum_apply (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    irregularPartialSum a N z = ∑ n ∈ Ico 1 N, a n * (z ^ n)⁻¹ := by rfl

@[simp]
lemma irregularPartialSum_zero (a : ℕ → ℂ) (z : ℂ) : irregularPartialSum a 0 z = 0 := by
  simp [irregularPartialSum]

@[simp]
lemma irregularPartialSum_one (a : ℕ → ℂ) (z : ℂ) : irregularPartialSum a 1 z = 0 := by
  simp [irregularPartialSum]

/-- First formal derivative $S_N^{(1)}(a; z) = -\sum_{n=1}^{N-1} n a_n (z^{n+1})^{-1}$. -/
noncomputable def irregularPartialSumDeriv (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  -∑ n ∈ Ico 1 N, (n : ℂ) * a n * (z ^ (n + 1))⁻¹

/-- Unapplied formula for `irregularPartialSumDeriv`. -/
lemma irregularPartialSumDeriv_def (a : ℕ → ℂ) (N : ℕ) :
    irregularPartialSumDeriv a N =
      fun z ↦ -∑ n ∈ Ico 1 N, (n : ℂ) * a n * (z ^ (n + 1))⁻¹ := by rfl

/-- Pointwise formula for `irregularPartialSumDeriv`. -/
@[grind =]
lemma irregularPartialSumDeriv_apply (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    irregularPartialSumDeriv a N z = -∑ n ∈ Ico 1 N, (n : ℂ) * a n * (z ^ (n + 1))⁻¹ := by rfl

@[simp]
lemma irregularPartialSumDeriv_zero (a : ℕ → ℂ) (z : ℂ) :
    irregularPartialSumDeriv a 0 z = 0 := by simp [irregularPartialSumDeriv]

@[simp]
lemma irregularPartialSumDeriv_one (a : ℕ → ℂ) (z : ℂ) :
    irregularPartialSumDeriv a 1 z = 0 := by simp [irregularPartialSumDeriv]

/-- Second formal derivative
$S_N^{(2)}(a; z) = \sum_{n=1}^{N-1} n(n + 1) a_n (z^{n+2})^{-1}$. -/
noncomputable def irregularPartialSumDeriv2 (a : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Ico 1 N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * (z ^ (n + 2))⁻¹

/-- Unapplied formula for `irregularPartialSumDeriv2`. -/
lemma irregularPartialSumDeriv2_def (a : ℕ → ℂ) (N : ℕ) :
    irregularPartialSumDeriv2 a N =
      fun z ↦ ∑ n ∈ Ico 1 N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * (z ^ (n + 2))⁻¹ := by rfl

/-- Pointwise formula for `irregularPartialSumDeriv2`. -/
@[grind =]
lemma irregularPartialSumDeriv2_apply (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    irregularPartialSumDeriv2 a N z =
      ∑ n ∈ Ico 1 N, (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * (z ^ (n + 2))⁻¹ := by rfl

@[simp]
lemma irregularPartialSumDeriv2_zero (a : ℕ → ℂ) (z : ℂ) :
    irregularPartialSumDeriv2 a 0 z = 0 := by simp [irregularPartialSumDeriv2]

@[simp]
lemma irregularPartialSumDeriv2_one (a : ℕ → ℂ) (z : ℂ) :
    irregularPartialSumDeriv2 a 1 z = 0 := by simp [irregularPartialSumDeriv2]

/-- Formal derivative coefficient sequence: $a'_0 = 0$ and $a'_{n+1} = -n a_n$. -/
def formalIrregularDerivCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => -(n : ℂ) * a n

@[simp]
lemma formalIrregularDerivCoeff_zero (a : ℕ → ℂ) :
    formalIrregularDerivCoeff a 0 = 0 := by rfl

@[simp]
lemma formalIrregularDerivCoeff_succ (a : ℕ → ℂ) (n : ℕ) :
    formalIrregularDerivCoeff a (n + 1) = -(n : ℂ) * a n := by rfl

/-- Rewriting `irregularPartialSum` as a `range N` sum when $a_0 = 0$. -/
lemma irregularPartialSum_eq_sum_range {a : ℕ → ℂ} (ha : a 0 = 0) (N : ℕ) (z : ℂ) :
    irregularPartialSum a N z = ∑ n ∈ range N, (z ^ n)⁻¹ • a n := by
  rcases N with _ | m
  · simp
  · rw [irregularPartialSum_apply, ← Nat.Ico_zero_eq_range,
      sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), ha, smul_zero, zero_add]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_mul, mul_comm]

/-- Rewriting `irregularPartialSumDeriv` via `formalIrregularDerivCoeff` over `range (N + 1)`. -/
lemma irregularPartialSumDeriv_eq_sum_range (a : ℕ → ℂ) (N : ℕ) (z : ℂ) :
    irregularPartialSumDeriv a N z =
      ∑ k ∈ range (N + 1), (z ^ k)⁻¹ • formalIrregularDerivCoeff a k := by
  rcases N with _ | m
  · simp
  · rw [sum_range_succ', formalIrregularDerivCoeff_zero, smul_zero, add_zero,
      sum_range_succ', formalIrregularDerivCoeff_succ, Nat.cast_zero, neg_zero, zero_mul,
      smul_zero, add_zero, irregularPartialSumDeriv_apply, ← sum_neg_distrib]
    have hIco : Finset.Ico 1 (m + 1) = (range m).map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hk⟩ ↦ ⟨by omega, by omega⟩⟩
    rw [hIco, sum_map]
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [formalIrregularDerivCoeff_succ, smul_eq_mul]
    ring

private lemma hasDerivAt_inv_pow {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    HasDerivAt (fun w : ℂ ↦ (w ^ m)⁻¹) (-(m : ℂ) * (z ^ (m + 1))⁻¹) z := by
  rcases m with _ | k
  · simpa using hasDerivAt_const z (1 : ℂ)
  · refine ((hasDerivAt_pow (k + 1) z).inv (pow_ne_zero (k + 1) hz)).congr_deriv ?_
    have h1 : z ^ (k + 1 + 1) = z * z ^ (k + 1) := by ring
    have h2 : (z ^ (k + 1)) ^ 2 = z ^ (k + 1) * z ^ (k + 1) := by ring
    rw [h1, h2]
    field_simp [hz]
    rw [show k + 1 - 1 = k by omega]
    ring

/-- Complex derivative of `irregularPartialSum a N` at any nonzero point $z \in \mathbb{C}$. -/
theorem hasDerivAt_irregularPartialSum {z : ℂ} (hz : z ≠ 0) (a : ℕ → ℂ) (N : ℕ) :
    HasDerivAt (irregularPartialSum a N) (irregularPartialSumDeriv a N z) z := by
  rw [irregularPartialSum_def, irregularPartialSumDeriv_apply, ← sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_inv_pow hz n).const_mul (a n)).congr_deriv ?_
  refine sum_congr rfl fun n _ ↦ by ring

/-- Complex derivative of `irregularPartialSumDeriv a N` at any nonzero point
$z \in \mathbb{C}$. -/
theorem hasDerivAt_irregularPartialSumDeriv {z : ℂ} (hz : z ≠ 0) (a : ℕ → ℂ) (N : ℕ) :
    HasDerivAt (irregularPartialSumDeriv a N) (irregularPartialSumDeriv2 a N z) z := by
  rw [irregularPartialSumDeriv_def, irregularPartialSumDeriv2_apply]
  refine ((HasDerivAt.fun_sum fun n _ ↦
    (hasDerivAt_inv_pow hz (n + 1)).const_mul ((n : ℂ) * a n)).neg).congr_deriv ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun n _ ↦ by ring

/-- Formal irregular-singular solution predicate for
$w''(z) - \lambda^2 w(z) = F(z^{-1}, w(z), w'(z))$ at $z = \infty$. -/
def IsFormalIrregularSol (lam : ℂ) (F : ℂ × ℂ × ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  a 0 = 0 ∧ ∀ N : ℕ, 1 ≤ N → ∃ R > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ z : ℂ, R ≤ ‖z‖ →
    ‖irregularPartialSumDeriv2 a N z - lam ^ 2 * irregularPartialSum a N z -
      F (z⁻¹, irregularPartialSum a N z, irregularPartialSumDeriv a N z)‖ ≤
      K * (‖z‖ ^ N)⁻¹

/-- Definitional expansion of `IsFormalIrregularSol`. -/
lemma isFormalIrregularSol_def (lam : ℂ) (F : ℂ × ℂ × ℂ → ℂ) (a : ℕ → ℂ) :
    IsFormalIrregularSol lam F a =
      (a 0 = 0 ∧ ∀ N : ℕ, 1 ≤ N → ∃ R > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ z : ℂ, R ≤ ‖z‖ →
        ‖irregularPartialSumDeriv2 a N z - lam ^ 2 * irregularPartialSum a N z -
          F (z⁻¹, irregularPartialSum a N z, irregularPartialSumDeriv a N z)‖ ≤
          K * (‖z‖ ^ N)⁻¹) := by rfl

/-- Characterization of `IsFormalIrregularSol`. -/
@[simp, grind =]
lemma isFormalIrregularSol_iff {lam : ℂ} {F : ℂ × ℂ × ℂ → ℂ} {a : ℕ → ℂ} :
    IsFormalIrregularSol lam F a ↔
      a 0 = 0 ∧ ∀ N : ℕ, 1 ≤ N → ∃ R > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ z : ℂ, R ≤ ‖z‖ →
        ‖irregularPartialSumDeriv2 a N z - lam ^ 2 * irregularPartialSum a N z -
          F (z⁻¹, irregularPartialSum a N z, irregularPartialSumDeriv a N z)‖ ≤
          K * (‖z‖ ^ N)⁻¹ := by rfl

end SuperlinearAndFormal

/-! ### 2. Stokes-Straddling Sector Enlargement and Half-Plane-Truncated Cones -/

section SectorCones

/-- Closed truncated sector of bisecting angle $\theta_0$, half-opening $\delta$, and radius $R$:
$\{z \in \mathbb{C} : R \le \|z\| \text{ and }
z e^{-i\theta_0} \in \overline{\Sigma}_\delta\}$. -/
def closedTruncatedSector (θ₀ δ R : ℝ) : Set ℂ :=
  {z : ℂ | R ≤ ‖z‖ ∧ z * Complex.exp (-(θ₀ : ℂ) * Complex.I) ∈ Complex.closedSector δ}

/-- Explicit carrier formula for `closedTruncatedSector`. -/
lemma closedTruncatedSector_def (θ₀ δ R : ℝ) :
    closedTruncatedSector θ₀ δ R =
      {z : ℂ | R ≤ ‖z‖ ∧
        z * Complex.exp (-(θ₀ : ℂ) * Complex.I) ∈ Complex.closedSector δ} := by rfl

/-- Membership characterization for `closedTruncatedSector`. -/
@[simp, grind =]
lemma mem_closedTruncatedSector_iff {θ₀ δ R : ℝ} {z : ℂ} :
    z ∈ closedTruncatedSector θ₀ δ R ↔
      R ≤ ‖z‖ ∧ z * Complex.exp (-(θ₀ : ℂ) * Complex.I) ∈ Complex.closedSector δ := by rfl

/-- Closed half-plane-truncated cone of bisecting angle $\varphi_m$, half-opening $\eta$, and
abscissa $M$. -/
def irregularCone (φ_m η M : ℝ) : Set ℂ :=
  {z : ℂ | |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| ≤
      Real.tan η * (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re ∧
    M ≤ (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re}

/-- Explicit carrier formula for `irregularCone`. -/
lemma irregularCone_def (φ_m η M : ℝ) :
    irregularCone φ_m η M =
      {z : ℂ | |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| ≤
          Real.tan η * (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re ∧
        M ≤ (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re} := by rfl

/-- Membership characterization for `irregularCone`. -/
@[simp, grind =]
lemma mem_irregularCone_iff {φ_m η M : ℝ} {z : ℂ} :
    z ∈ irregularCone φ_m η M ↔
      |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| ≤
          Real.tan η * (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re ∧
        M ≤ (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re := by rfl

/-- Open half-plane-truncated cone of bisecting angle $\varphi_m$, half-opening $\eta$, and
abscissa $M$. -/
def openIrregularCone (φ_m η M : ℝ) : Set ℂ :=
  {z : ℂ | |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| <
      Real.tan η * (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re ∧
    M < (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re}

/-- Explicit carrier formula for `openIrregularCone`. -/
lemma openIrregularCone_def (φ_m η M : ℝ) :
    openIrregularCone φ_m η M =
      {z : ℂ | |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| <
          Real.tan η * (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re ∧
        M < (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re} := by rfl

/-- Membership characterization for `openIrregularCone`. -/
@[simp, grind =]
lemma mem_openIrregularCone_iff {φ_m η M : ℝ} {z : ℂ} :
    z ∈ openIrregularCone φ_m η M ↔
      |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| <
          Real.tan η * (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re ∧
        M < (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re := by rfl

/-- Three-branch Stokes-straddling enlargement: any closed sector $[\theta_0 - \delta,
\theta_0 + \delta]$ of opening $2\delta < \pi$ ($0 \le \delta < \pi / 2$) is strictly contained in
an interval $(\varphi_1, \varphi_2)$ of length $< \pi$ straddling a single integer multiple
$k\pi$, so $\sin\varphi_1$ and $\sin\varphi_2$ have strictly opposite signs. -/
theorem exists_stokes_enlargement (θ₀ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / 2) :
    ∃ φ₁ φ₂ : ℝ, ∃ k : ℤ,
      φ₁ < θ₀ - δ ∧ θ₀ + δ < φ₂ ∧ 0 < φ₂ - φ₁ ∧ φ₂ - φ₁ < Real.pi ∧
      ((k : ℝ) - 1) * Real.pi < φ₁ ∧ φ₁ < (k : ℝ) * Real.pi ∧
      (k : ℝ) * Real.pi < φ₂ ∧ φ₂ < ((k : ℝ) + 1) * Real.pi ∧
      Real.sin φ₁ * Real.sin φ₂ < 0 ∧
      ∃ ψ_pos ∈ ({φ₁, φ₂} : Set ℝ), ∃ ψ_neg ∈ ({φ₁, φ₂} : Set ℝ),
        Real.sin ψ_pos < 0 ∧ 0 < Real.sin ψ_neg := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let δ' : ℝ := (δ + Real.pi / 2) / 2
  have hδ'_gt : δ < δ' := by dsimp [δ']; linarith
  have hδ'_lt : δ' < Real.pi / 2 := by dsimp [δ']; linarith
  let α₁ : ℝ := θ₀ - δ'
  let α₂ : ℝ := θ₀ + δ'
  let k : ℤ := ⌊α₂ / Real.pi⌋
  have hk_le : (k : ℝ) * Real.pi ≤ α₂ :=
    (le_div_iff₀ hpi).mp (Int.floor_le (α₂ / Real.pi))
  have hk_lt : α₂ < ((k : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (α₂ / Real.pi))
  have hα_diff : α₂ - α₁ = 2 * δ' := by dsimp [α₁, α₂]; ring
  have hα₁_gt : ((k : ℝ) - 1) * Real.pi < α₁ := by linarith
  obtain ⟨φ₁, φ₂, hφ₁_le, hα₂_le, hdiff_lt, h1, h2, h3, h4⟩ :
      ∃ φ₁ φ₂ : ℝ, φ₁ ≤ α₁ ∧ α₂ ≤ φ₂ ∧ φ₂ - φ₁ < Real.pi ∧
        ((k : ℝ) - 1) * Real.pi < φ₁ ∧ φ₁ < (k : ℝ) * Real.pi ∧
        (k : ℝ) * Real.pi < φ₂ ∧ φ₂ < ((k : ℝ) + 1) * Real.pi := by
    rcases eq_or_lt_of_le hk_le with h_eq | h_gt
    · refine ⟨α₁, (k : ℝ) * Real.pi + (Real.pi - (α₂ - α₁)) / 2,
        le_rfl, by linarith, by linarith, hα₁_gt, by linarith, by linarith, by linarith⟩
    · rcases lt_or_ge α₁ ((k : ℝ) * Real.pi) with h_straddle | h_above
      · exact ⟨α₁, α₂, le_rfl, le_rfl, by linarith, hα₁_gt, h_straddle, h_gt, hk_lt⟩
      · refine ⟨(k : ℝ) * Real.pi - (((k : ℝ) + 1) * Real.pi - α₂) / 2, α₂,
          by linarith, le_rfl, by linarith, by linarith, by linarith, h_gt, hk_lt⟩
  have hsin_prod : Real.sin φ₁ * Real.sin φ₂ < 0 := by
    let u₁ : ℝ := (k : ℝ) * Real.pi - φ₁
    let u₂ : ℝ := φ₂ - (k : ℝ) * Real.pi
    have hu₁ : 0 < Real.sin u₁ := Real.sin_pos_of_pos_of_lt_pi (by dsimp [u₁]; linarith)
      (by dsimp [u₁]; linarith)
    have hu₂ : 0 < Real.sin u₂ := Real.sin_pos_of_pos_of_lt_pi (by dsimp [u₂]; linarith)
      (by dsimp [u₂]; linarith)
    have hφ₁_eq : φ₁ = -u₁ + (k : ℝ) * Real.pi := by dsimp [u₁]; ring
    have hφ₂_eq : φ₂ = u₂ + (k : ℝ) * Real.pi := by dsimp [u₂]; ring
    rw [hφ₁_eq, hφ₂_eq, Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_neg]
    have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
      norm_num
    calc ((-1 : ℝ) ^ k * -Real.sin u₁) * ((-1 : ℝ) ^ k * Real.sin u₂)
        = -(Real.sin u₁ * Real.sin u₂) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by ring
      _ = -(Real.sin u₁ * Real.sin u₂) := by rw [hsq, mul_one]
      _ < 0 := neg_lt_zero.mpr (mul_pos hu₁ hu₂)
  refine ⟨φ₁, φ₂, k, by linarith, by linarith, by linarith, hdiff_lt,
    h1, h2, h3, h4, hsin_prod, ?_⟩
  rcases lt_or_ge (Real.sin φ₁) 0 with hneg₁ | hpos₁
  · have hpos₂ : 0 < Real.sin φ₂ := by nlinarith
    exact ⟨φ₁, by simp, φ₂, by simp, hneg₁, hpos₂⟩
  · have hneg₂ : Real.sin φ₂ < 0 := by nlinarith
    have hpos₁' : 0 < Real.sin φ₁ := by nlinarith
    exact ⟨φ₂, by simp, φ₁, by simp, hneg₂, hpos₁'⟩

/-- Every open irregular cone `openIrregularCone φ_m η M` is an open subset of $\mathbb{C}$. -/
theorem isOpen_openIrregularCone (φ_m η M : ℝ) : IsOpen (openIrregularCone φ_m η M) := by
  have hrot : Continuous (fun z : ℂ ↦ z * Complex.exp (-(φ_m : ℂ) * Complex.I)) :=
    continuous_id.mul continuous_const
  exact (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hrot))
    (continuous_const.mul (Complex.continuous_re.comp hrot))).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hrot))

/-- Every closed irregular cone `irregularCone φ_m η M` is a closed subset of $\mathbb{C}$. -/
theorem isClosed_irregularCone (φ_m η M : ℝ) : IsClosed (irregularCone φ_m η M) := by
  have hrot : Continuous (fun z : ℂ ↦ z * Complex.exp (-(φ_m : ℂ) * Complex.I)) :=
    continuous_id.mul continuous_const
  exact (isClosed_le (continuous_abs.comp (Complex.continuous_im.comp hrot))
    (continuous_const.mul (Complex.continuous_re.comp hrot))).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hrot))

/-- Inclusion of `openIrregularCone` into `irregularCone`. -/
lemma openIrregularCone_subset_irregularCone (φ_m η M : ℝ) :
    openIrregularCone φ_m η M ⊆ irregularCone φ_m η M :=
  fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩

/-- For $0 < \eta < \pi / 2$, the closure of `openIrregularCone φ_m η M` equals
`irregularCone φ_m η M`. -/
theorem closure_openIrregularCone_eq_irregularCone (φ_m : ℝ) {η : ℝ}
    (hη0 : 0 < η) (hη : η < Real.pi / 2) (M : ℝ) :
    closure (openIrregularCone φ_m η M) = irregularCone φ_m η M := by
  have htan : 0 < Real.tan η := Real.tan_pos_of_pos_of_lt_pi_div_two hη0 hη
  refine Subset.antisymm
    (closure_minimal (openIrregularCone_subset_irregularCone φ_m η M)
      (isClosed_irregularCone φ_m η M)) fun z hz ↦ ?_
  let seq : ℕ → ℂ := fun n ↦
    z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.exp ((φ_m : ℂ) * Complex.I)
  have htend : Tendsto seq atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have h' : Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat
      exact h'
    simpa [seq] using tendsto_const_nhds.add (h0.mul_const _)
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hmul : seq n * Complex.exp (-(φ_m : ℂ) * Complex.I) =
      z * Complex.exp (-(φ_m : ℂ) * Complex.I) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    dsimp only [seq]
    rw [add_mul, mul_assoc, ← Complex.exp_add]
    simp
  rw [mem_openIrregularCone_iff, hmul]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  exact ⟨hz.1.trans_lt (by nlinarith), by linarith [hz.2]⟩

/-- Lower and upper comparison between $\|z\|$ and $\mathrm{Re}(z e^{-i\varphi_m})$ on
`irregularCone φ_m η M`. -/
theorem norm_cos_le_re_of_mem_irregularCone {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    (hM : 0 < M) {z : ℂ} (hz : z ∈ irregularCone φ_m η M) :
    ‖z‖ * Real.cos η ≤ (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re ∧
      (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re ≤ ‖z‖ := by
  let ζ : ℂ := z * Complex.exp (-(φ_m : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = ‖z‖ := by
    dsimp [ζ]; rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hη⟩
  have hre_pos : 0 < ζ.re := hM.trans_le hz.2
  refine ⟨?_, hζ_norm ▸ Complex.re_le_norm ζ⟩
  have hsq : (‖z‖ * Real.cos η) ^ 2 ≤ ζ.re ^ 2 := by
    have hnorm_sq : ‖z‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
      rw [← hζ_norm, Complex.sq_norm, Complex.normSq_apply]; ring
    have him_sq : ζ.im ^ 2 ≤ (Real.tan η * ζ.re) ^ 2 := by
      rw [← sq_abs ζ.im]
      exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
    have htrig : (1 + Real.tan η ^ 2) * Real.cos η ^ 2 = 1 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hcos.ne']
      exact Real.cos_sq_add_sin_sq η
    calc (‖z‖ * Real.cos η) ^ 2 = (ζ.re ^ 2 + ζ.im ^ 2) * Real.cos η ^ 2 := by
          rw [mul_pow, hnorm_sq]
      _ ≤ (ζ.re ^ 2 + (Real.tan η * ζ.re) ^ 2) * Real.cos η ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = ζ.re ^ 2 * ((1 + Real.tan η ^ 2) * Real.cos η ^ 2) := by ring
      _ = ζ.re ^ 2 := by rw [htrig, mul_one]
  nlinarith [norm_nonneg z]

/-- Every point of `irregularCone φ_m η M` satisfies $M \le \|z\|$. -/
lemma norm_ge_of_mem_irregularCone {φ_m η M : ℝ} {z : ℂ} (hz : z ∈ irregularCone φ_m η M) :
    M ≤ ‖z‖ := by
  have hζ_norm : ‖z * Complex.exp (-(φ_m : ℂ) * Complex.I)‖ = ‖z‖ := by
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hz.2.trans ((Complex.re_le_norm _).trans_eq hζ_norm)

/-- Every point of `irregularCone φ_m η M` with $0 < M$ is nonzero. -/
lemma ne_zero_of_mem_irregularCone {φ_m η M : ℝ} (hM : 0 < M) {z : ℂ}
    (hz : z ∈ irregularCone φ_m η M) : z ≠ 0 :=
  norm_pos_iff.mp (hM.trans_le (norm_ge_of_mem_irregularCone hz))

private lemma ray_rot_re_im (φ_m η : ℝ) {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    {s : ℝ} (hs : 0 ≤ s) :
    (((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
        Complex.exp (-(φ_m : ℂ) * Complex.I)).re = s * Real.cos η ∧
      |(((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
          Complex.exp (-(φ_m : ℂ) * Complex.I)).im| = s * |Real.sin η| := by
  have hexp : Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp (-(φ_m : ℂ) * Complex.I) =
      Complex.exp (((ψ - φ_m : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [mul_assoc, hexp, Complex.exp_mul_I]
  have hcases : ψ = φ_m - η ∨ ψ = φ_m + η := by simpa using hψ
  rcases hcases with rfl | rfl
  · have hsub : φ_m - η - φ_m = -η := by ring
    rw [hsub, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_mul, neg_zero]
    exact ⟨trivial, by rw [abs_mul, abs_neg, abs_of_nonneg hs]⟩
  · have hsub : φ_m + η - φ_m = η := by ring
    rw [hsub, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_mul]
    exact ⟨trivial, by rw [abs_mul, abs_of_nonneg hs]⟩

/-- Boundary-ray translation invariance of `irregularCone φ_m η M` along
$\psi \in \{\varphi_m - \eta, \varphi_m + \eta\}$ for $s \ge 0$. -/
theorem add_ray_mem_irregularCone {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ)) {s : ℝ} (hs : 0 ≤ s)
    {z : ℂ} (hz : z ∈ irregularCone φ_m η M) :
    z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∈ irregularCone φ_m η M := by
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hη⟩
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith)
  obtain ⟨hre, him⟩ := ray_rot_re_im φ_m η hψ hs
  rw [abs_of_pos hsin] at him
  have htan_mul : s * Real.sin η = Real.tan η * (s * Real.cos η) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
  rw [mem_irregularCone_iff, add_mul, Complex.add_re, Complex.add_im, hre]
  refine ⟨?_, by linarith [hz.2, mul_nonneg hs hcos.le]⟩
  calc |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im +
          ((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp (-(φ_m : ℂ) * Complex.I)).im|
      ≤ |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| + s * Real.sin η :=
        him ▸ abs_add_le _ _
    _ ≤ Real.tan η * (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re +
          Real.tan η * (s * Real.cos η) := add_le_add hz.1 htan_mul.le
    _ = Real.tan η * ((z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re + s * Real.cos η) := by ring

/-- Boundary-ray translation invariance of `openIrregularCone φ_m η M` along
$\psi \in \{\varphi_m - \eta, \varphi_m + \eta\}$ for $s \ge 0$. -/
theorem add_ray_mem_openIrregularCone {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ)) {s : ℝ} (hs : 0 ≤ s)
    {z : ℂ} (hz : z ∈ openIrregularCone φ_m η M) :
    z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) ∈ openIrregularCone φ_m η M := by
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hη⟩
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith)
  obtain ⟨hre, him⟩ := ray_rot_re_im φ_m η hψ hs
  rw [abs_of_pos hsin] at him
  have htan_mul : s * Real.sin η = Real.tan η * (s * Real.cos η) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne']
  rw [mem_openIrregularCone_iff, add_mul, Complex.add_re, Complex.add_im, hre]
  refine ⟨?_, by linarith [hz.2, mul_nonneg hs hcos.le]⟩
  calc |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im +
          ((s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp (-(φ_m : ℂ) * Complex.I)).im|
      ≤ |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| + s * Real.sin η :=
        him ▸ abs_add_le _ _
    _ < Real.tan η * (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re +
          Real.tan η * (s * Real.cos η) := add_lt_add_of_lt_of_le hz.1 htan_mul.le
    _ = Real.tan η * ((z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re + s * Real.cos η) := by ring

/-- Lower modulus bound along boundary-ray translates in `irregularCone φ_m η M`. -/
theorem norm_add_ray_ge_of_mem_irregularCone {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    (hM : 0 < M) {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ)) {s : ℝ} (hs : 0 ≤ s)
    {z : ℂ} (hz : z ∈ irregularCone φ_m η M) :
    ‖z‖ * Real.cos η ≤ ‖z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ := by
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hη⟩
  obtain ⟨hre, _⟩ := ray_rot_re_im φ_m η hψ hs
  have hnorm_rot : ‖(z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
      Complex.exp (-(φ_m : ℂ) * Complex.I)‖ =
      ‖z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ := by
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  calc ‖z‖ * Real.cos η
      ≤ (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re :=
        (norm_cos_le_re_of_mem_irregularCone hη0 hη hM hz).1
    _ ≤ (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re + s * Real.cos η :=
        le_add_of_nonneg_right (mul_nonneg hs hcos.le)
    _ = ((z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) *
          Complex.exp (-(φ_m : ℂ) * Complex.I)).re := by rw [add_mul, Complex.add_re, hre]
    _ ≤ ‖z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ :=
        hnorm_rot ▸ Complex.re_le_norm _

/-- Every closed truncated sector $\overline{\Sigma}(\theta_0, \delta, R)$ of sufficiently large
radius $R$ lies inside the enlarged open cone `openIrregularCone φ_m η M`. -/
theorem closedTruncatedSector_subset_openIrregularCone {θ₀ δ φ₁ φ₂ M : ℝ}
    (hδ0 : 0 ≤ δ) (hφ₁ : φ₁ < θ₀ - δ) (hφ₂ : θ₀ + δ < φ₂) (hdiff : φ₂ - φ₁ < Real.pi)
    (hM : 0 < M) :
    let φ_m := (φ₁ + φ₂) / 2
    let η := (φ₂ - φ₁) / 2
    let η₀ := |θ₀ - φ_m| + δ
    ∀ {R : ℝ}, M / Real.cos η₀ < R →
      closedTruncatedSector θ₀ δ R ⊆ openIrregularCone φ_m η M := by
  intro φ_m η η₀ R hR z hz
  have hη₀_lt : η₀ < η := by
    dsimp [η₀, φ_m, η]
    have hlt : |θ₀ - (φ₁ + φ₂) / 2| < (φ₂ - φ₁) / 2 - δ := by
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    linarith
  have hη_lt : η < Real.pi / 2 := by dsimp [η]; linarith
  have hη₀_nonneg : 0 ≤ η₀ := add_nonneg (abs_nonneg _) hδ0
  have hcos₀ : 0 < Real.cos η₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hη₀_lt.trans hη_lt⟩
  have hR_pos : 0 < R := (div_pos hM hcos₀).trans hR
  have hz_pos : 0 < ‖z‖ := hR_pos.trans_le hz.1
  let w : ℂ := z * Complex.exp (-(θ₀ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = ‖z‖ := by
    dsimp [w]; rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (hw_norm ▸ hz_pos)
  have hw_arg : |w.arg| ≤ δ := (Complex.mem_closedSector_iff.mp hz.2).resolve_left hw_ne
  let β : ℝ := w.arg + (θ₀ - φ_m)
  have hβ_le : |β| ≤ η₀ := (abs_add_le w.arg (θ₀ - φ_m)).trans (by dsimp [η₀]; linarith)
  have hβ_lt_pi2 : |β| < Real.pi / 2 := hβ_le.trans_lt (hη₀_lt.trans hη_lt)
  have hrot_eq : z * Complex.exp (-(φ_m : ℂ) * Complex.I) =
      (‖z‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
    have hw_polar : (‖z‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
      rw [← hw_norm]; exact Complex.norm_mul_exp_arg_mul_I w
    calc z * Complex.exp (-(φ_m : ℂ) * Complex.I)
        = w * Complex.exp (((θ₀ - φ_m : ℝ) : ℂ) * Complex.I) := by
            dsimp [w]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      _ = ((‖z‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I)) *
            Complex.exp (((θ₀ - φ_m : ℝ) : ℂ) * Complex.I) := by rw [hw_polar]
      _ = (‖z‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
            rw [mul_assoc, ← Complex.exp_add]; congr 2; dsimp [β]; push_cast; ring
  have hre : (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re = ‖z‖ * Real.cos β := by
    rw [hrot_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
  have him : |(z * Complex.exp (-(φ_m : ℂ) * Complex.I)).im| = ‖z‖ * Real.sin |β| := by
    rw [hrot_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, zero_mul, abs_mul,
      abs_of_pos hz_pos]
    congr 1
    rcases le_or_gt 0 β with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [abs_of_nonneg h0, Real.pi_pos]))]
    · rw [abs_of_neg h0, ← abs_neg (Real.sin β), ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_of_neg h0, Real.pi_pos]))]
  have hcos_β_ge : Real.cos η₀ ≤ Real.cos β := by
    rw [← Real.cos_abs β]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg β)
      (by linarith [Real.pi_pos]) hβ_le
  have hcos_β_pos : 0 < Real.cos β := hcos₀.trans_le hcos_β_ge
  have hre_gt : M < (z * Complex.exp (-(φ_m : ℂ) * Complex.I)).re := by
    rw [hre]
    calc M < R * Real.cos η₀ := (div_lt_iff₀ hcos₀).mp hR
      _ ≤ ‖z‖ * Real.cos β := mul_le_mul hz.1 hcos_β_ge hcos₀.le hz_pos.le
  have htan_lt : Real.tan |β| < Real.tan η :=
    Real.strictMonoOn_tan ⟨by linarith [abs_nonneg β, Real.pi_pos], hβ_lt_pi2⟩
      ⟨by linarith [Real.pi_pos], hη_lt⟩ (hβ_le.trans_lt hη₀_lt)
  rw [mem_openIrregularCone_iff]
  refine ⟨?_, hre_gt⟩
  rw [him, hre]
  have htan_β : ‖z‖ * Real.sin |β| = Real.tan |β| * (‖z‖ * Real.cos β) := by
    rw [Real.tan_eq_sin_div_cos, Real.cos_abs]
    field_simp [hcos_β_pos.ne']
  rw [htan_β]
  exact mul_lt_mul_of_pos_right htan_lt (mul_pos hz_pos hcos_β_pos)

end SectorCones

/-! ### 3. Holomorphic Sectorial Volterra Operators -/

section SectorVolterra

/-- Sectorial Volterra integral operator along the ray $s \mapsto z + s e^{i\psi}$ on
$[0, \infty)$:
$$
  (\mathcal{I}_{\mu, \psi} g)(z)
  = \int_{s \in (0, \infty)} \bigl(-e^{i\psi} e^{-\mu s e^{i\psi}}\bigr) g(z + s e^{i\psi}) \, ds.
$$
When $\nu = \mathrm{Re}(\mu e^{i\psi}) > 0$, this produces the unique bounded holomorphic solution
of $r'(z) = \mu r(z) + g(z)$ on an open truncated cone. -/
noncomputable def sectorVolterraOp (μ : ℂ) (ψ : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ),
    (-Complex.exp ((ψ : ℂ) * Complex.I) *
      Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
      g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))

/-- Unapplied formula for `sectorVolterraOp`. -/
lemma sectorVolterraOp_def (μ : ℂ) (ψ : ℝ) (g : ℂ → ℂ) :
    sectorVolterraOp μ ψ g = fun z ↦
      ∫ s in Set.Ioi (0 : ℝ),
        (-Complex.exp ((ψ : ℂ) * Complex.I) *
          Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
          g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by rfl

/-- Pointwise formula for `sectorVolterraOp`. -/
@[grind =]
lemma sectorVolterraOp_apply (μ : ℂ) (ψ : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    sectorVolterraOp μ ψ g z =
      ∫ s in Set.Ioi (0 : ℝ),
        (-Complex.exp ((ψ : ℂ) * Complex.I) *
          Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
          g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by rfl

private lemma norm_volterraKernel (μ : ℂ) (ψ s : ℝ) :
    ‖-Complex.exp ((ψ : ℂ) * Complex.I) *
        Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖ =
      Real.exp (-((μ * Complex.exp ((ψ : ℂ) * Complex.I)).re * s)) := by
  rw [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
  congr 1
  have hrew : -μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) =
      -((μ * Complex.exp ((ψ : ℂ) * Complex.I)) * (s : ℂ)) := by ring
  rw [hrew, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

private lemma integrableOn_exp_neg_mul_Ioi {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(ν * s))) (Set.Ioi (0 : ℝ)) ∧
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(ν * s))) = ν⁻¹ := by
  have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp ((-ν) * s)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0
  have h2 : (∫ s in Set.Ioi (0 : ℝ), Real.exp ((-ν) * s)) = ν⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hν) 0, mul_zero, Real.exp_zero]
    ring
  simp only [neg_mul] at h1 h2
  exact ⟨h1, h2⟩

private lemma sectorVolterraOp_integrable {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    {μ : ℂ} {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hν : 0 < (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (openIrregularCone φ_m η M))
    {B : ℝ} (hgb : ∀ w ∈ openIrregularCone φ_m η M, ‖g w‖ ≤ B)
    {z : ℂ} (hz : z ∈ openIrregularCone φ_m η M) :
    IntegrableOn
      (fun s : ℝ ↦ (-Complex.exp ((ψ : ℂ) * Complex.I) *
        Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
        g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)))
      (Set.Ioi (0 : ℝ)) := by
  let ν : ℝ := (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re
  have hcont_ray : ContinuousOn (fun s : ℝ ↦ z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
      (Set.Ioi (0 : ℝ)) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hmaps : MapsTo (fun s : ℝ ↦ z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
      (Set.Ioi (0 : ℝ)) (openIrregularCone φ_m η M) := fun s hs ↦
    add_ray_mem_openIrregularCone hη0 hη hψ hs.out.le hz
  have hcont_g : ContinuousOn
      (fun s : ℝ ↦ g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) (Set.Ioi (0 : ℝ)) :=
    hg.continuousOn.comp hcont_ray hmaps
  have hcont_ker : ContinuousOn
      (fun s : ℝ ↦ -Complex.exp ((ψ : ℂ) * Complex.I) *
        Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) (Set.Ioi (0 : ℝ)) := by
    apply Continuous.continuousOn
    fun_prop
  have haes : AEStronglyMeasurable
      (fun s : ℝ ↦ (-Complex.exp ((ψ : ℂ) * Complex.I) *
        Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
        g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hcont_ker.mul hcont_g).aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun s : ℝ ↦ B * Real.exp (-(ν * s))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi hν).1.const_mul B
  refine hdom.mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, norm_volterraKernel]
  calc Real.exp (-(ν * s)) * ‖g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖
      ≤ Real.exp (-(ν * s)) * B :=
        mul_le_mul_of_nonneg_left (hgb _ (add_ray_mem_openIrregularCone hη0 hη hψ hs.out.le hz))
          (Real.exp_pos _).le
    _ = B * Real.exp (-(ν * s)) := mul_comm _ _

/-- Pointwise congruence of `sectorVolterraOp` on `openIrregularCone`. -/
theorem sectorVolterraOp_congr {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    {μ : ℂ} {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    {g₁ g₂ : ℂ → ℂ} (hcongr : ∀ w ∈ openIrregularCone φ_m η M, g₁ w = g₂ w)
    {z : ℂ} (hz : z ∈ openIrregularCone φ_m η M) :
    sectorVolterraOp μ ψ g₁ z = sectorVolterraOp μ ψ g₂ z := by
  rw [sectorVolterraOp_apply, sectorVolterraOp_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [hcongr _ (add_ray_mem_openIrregularCone hη0 hη hψ hs.out.le hz)]

/-- Linearity of `sectorVolterraOp` under pointwise subtraction of bounded holomorphic inputs on
`openIrregularCone`. -/
theorem sectorVolterraOp_sub {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    {μ : ℂ} {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hν : 0 < (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    {g₁ g₂ : ℂ → ℂ} (hg₁ : DifferentiableOn ℂ g₁ (openIrregularCone φ_m η M))
    (hg₂ : DifferentiableOn ℂ g₂ (openIrregularCone φ_m η M))
    {B₁ B₂ : ℝ} (hgb₁ : ∀ w ∈ openIrregularCone φ_m η M, ‖g₁ w‖ ≤ B₁)
    (hgb₂ : ∀ w ∈ openIrregularCone φ_m η M, ‖g₂ w‖ ≤ B₂)
    {z : ℂ} (hz : z ∈ openIrregularCone φ_m η M) :
    sectorVolterraOp μ ψ g₁ z - sectorVolterraOp μ ψ g₂ z =
      sectorVolterraOp μ ψ (fun w ↦ g₁ w - g₂ w) z := by
  have hi₁ := sectorVolterraOp_integrable hη0 hη hψ hν hg₁ hgb₁ hz
  have hi₂ := sectorVolterraOp_integrable hη0 hη hψ hν hg₂ hgb₂ hz
  simp only [sectorVolterraOp_apply, ← integral_sub hi₁ hi₂, mul_sub]

/-- Uniform norm bound for the sectorial Volterra operator on `openIrregularCone`. -/
theorem norm_sectorVolterraOp_le {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    {μ : ℂ} {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hν : 0 < (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (openIrregularCone φ_m η M))
    {B : ℝ} (hgb : ∀ w ∈ openIrregularCone φ_m η M, ‖g w‖ ≤ B)
    {z : ℂ} (hz : z ∈ openIrregularCone φ_m η M) :
    ‖sectorVolterraOp μ ψ g z‖ ≤ (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re⁻¹ * B := by
  let ν : ℝ := (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re
  have hdom : IntegrableOn (fun s : ℝ ↦ B * Real.exp (-(ν * s))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi hν).1.const_mul B
  have hle : ∀ᵐ (s : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))),
      ‖(-Complex.exp ((ψ : ℂ) * Complex.I) *
          Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
          g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖ ≤ B * Real.exp (-(ν * s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, norm_volterraKernel, mul_comm B]
    exact mul_le_mul_of_nonneg_left
      (hgb _ (add_ray_mem_openIrregularCone hη0 hη hψ hs.out.le hz)) (Real.exp_pos _).le
  rw [sectorVolterraOp_apply]
  calc ‖∫ s in Set.Ioi (0 : ℝ),
          (-Complex.exp ((ψ : ℂ) * Complex.I) *
              Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
              g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖
      ≤ ∫ s in Set.Ioi (0 : ℝ),
          ‖(-Complex.exp ((ψ : ℂ) * Complex.I) *
              Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
              g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), B * Real.exp (-(ν * s)) :=
        integral_mono_ae (sectorVolterraOp_integrable hη0 hη hψ hν hg hgb hz).norm hdom hle
    _ = B * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(ν * s)) := integral_const_mul _ _
    _ = ν⁻¹ * B := by rw [(integrableOn_exp_neg_mul_Ioi hν).2, mul_comm]

/-- Weighted inverse-power decay preservation for the sectorial Volterra operator on
`openIrregularCone`. -/
theorem norm_sectorVolterraOp_weighted_le {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    (hM : 0 < M) {μ : ℂ} {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hν : 0 < (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (openIrregularCone φ_m η M))
    {B : ℝ} (hgb : ∀ w ∈ openIrregularCone φ_m η M, ‖g w‖ ≤ B)
    (N : ℕ) {B_N : ℝ} (hBN : 0 ≤ B_N)
    (hgN : ∀ w ∈ openIrregularCone φ_m η M, ‖g w‖ ≤ B_N * (‖w‖ ^ N)⁻¹)
    {z : ℂ} (hz : z ∈ openIrregularCone φ_m η M) :
    ‖sectorVolterraOp μ ψ g z‖ ≤
      (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re⁻¹ * (Real.cos η ^ N)⁻¹ *
        B_N * (‖z‖ ^ N)⁻¹ := by
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hη⟩
  have hz_pos : 0 < ‖z‖ :=
    hM.trans_le (norm_ge_of_mem_irregularCone (openIrregularCone_subset_irregularCone _ _ _ hz))
  let B' : ℝ := (Real.cos η ^ N)⁻¹ * B_N * (‖z‖ ^ N)⁻¹
  have hB' : 0 ≤ B' := by positivity
  let ν : ℝ := (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re
  have hdom : IntegrableOn (fun s : ℝ ↦ B' * Real.exp (-(ν * s))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_mul_Ioi hν).1.const_mul B'
  have hle : ∀ᵐ (s : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))),
      ‖(-Complex.exp ((ψ : ℂ) * Complex.I) *
          Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
          g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖ ≤ B' * Real.exp (-(ν * s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hmem := add_ray_mem_openIrregularCone hη0 hη hψ hs.out.le hz
    have hnorm_ge : ‖z‖ * Real.cos η ≤ ‖z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ :=
      norm_add_ray_ge_of_mem_irregularCone hη0 hη hM hψ hs.out.le
        (openIrregularCone_subset_irregularCone _ _ _ hz)
    have hpow_le : (‖z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ N)⁻¹ ≤
        (Real.cos η ^ N)⁻¹ * (‖z‖ ^ N)⁻¹ := by
      have hpow_ge : (‖z‖ * Real.cos η) ^ N ≤
          ‖z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ N :=
        pow_le_pow_left₀ (mul_nonneg hz_pos.le hcos.le) hnorm_ge N
      calc (‖z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ N)⁻¹
          ≤ ((‖z‖ * Real.cos η) ^ N)⁻¹ := inv_anti₀ (pow_pos (mul_pos hz_pos hcos) N) hpow_ge
        _ = (Real.cos η ^ N)⁻¹ * (‖z‖ ^ N)⁻¹ := by rw [mul_pow, mul_inv, mul_comm]
    rw [norm_mul, norm_volterraKernel]
    calc Real.exp (-(ν * s)) * ‖g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖
        ≤ Real.exp (-(ν * s)) *
            (B_N * (‖z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ N)⁻¹) :=
          mul_le_mul_of_nonneg_left (hgN _ hmem) (Real.exp_pos _).le
      _ ≤ Real.exp (-(ν * s)) * (B_N * ((Real.cos η ^ N)⁻¹ * (‖z‖ ^ N)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hBN) (Real.exp_pos _).le
      _ = B' * Real.exp (-(ν * s)) := by dsimp [B']; ring
  rw [sectorVolterraOp_apply]
  calc ‖∫ s in Set.Ioi (0 : ℝ),
          (-Complex.exp ((ψ : ℂ) * Complex.I) *
              Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
              g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖
      ≤ ∫ s in Set.Ioi (0 : ℝ),
          ‖(-Complex.exp ((ψ : ℂ) * Complex.I) *
              Complex.exp (-μ * (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) *
              g (z + (s : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), B' * Real.exp (-(ν * s)) :=
        integral_mono_ae (sectorVolterraOp_integrable hη0 hη hψ hν hg hgb hz).norm hdom hle
    _ = B' * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(ν * s)) := integral_const_mul _ _
    _ = ν⁻¹ * (Real.cos η ^ N)⁻¹ * B_N * (‖z‖ ^ N)⁻¹ := by
        rw [(integrableOn_exp_neg_mul_Ioi hν).2]; dsimp [B']; ring

/-- Holomorphy and first-order ODE identity for the sectorial Volterra operator on
`openIrregularCone`: for every $z$ in the open cone,
$(\mathcal{I}_{\mu, \psi} g)'(z) = \mu (\mathcal{I}_{\mu, \psi} g)(z) + g(z)$. -/
theorem hasDerivAt_sectorVolterraOp {φ_m η M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    {μ : ℂ} {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hν : 0 < (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (openIrregularCone φ_m η M))
    {B : ℝ} (hgb : ∀ w ∈ openIrregularCone φ_m η M, ‖g w‖ ≤ B)
    {z₀ : ℂ} (hz₀ : z₀ ∈ openIrregularCone φ_m η M) :
    HasDerivAt (sectorVolterraOp μ ψ g) (μ * sectorVolterraOp μ ψ g z₀ + g z₀) z₀ := by
  let Ω := openIrregularCone φ_m η M
  have hΩ : IsOpen Ω := isOpen_openIrregularCone φ_m η M
  let ν : ℝ := (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re
  let eψ : ℂ := Complex.exp ((ψ : ℂ) * Complex.I)
  obtain ⟨r2, hr2_pos, hr2_ball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let ρ : ℝ := r2 / 3
  have hρ_pos : 0 < ρ := by positivity
  have hball2ρ : Metric.ball z₀ (2 * ρ) ⊆ Ω := fun w hw ↦
    hr2_ball (by rw [Metric.mem_ball] at hw ⊢; dsimp only [ρ] at hw; linarith)
  have hshift_sub : ∀ z ∈ Metric.ball z₀ ρ, ∀ s : ℝ, 0 ≤ s →
      Metric.closedBall (z + (s : ℂ) * eψ) ρ ⊆ Ω := by
    intro z hz s hs w hw
    have hdist_z0 : dist (w - (s : ℂ) * eψ) z₀ < 2 * ρ := by
      rw [Metric.mem_ball] at hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      rw [dist_eq_norm] at hz ⊢
      calc ‖w - (s : ℂ) * eψ - z₀‖
          = ‖(w - (z + (s : ℂ) * eψ)) + (z - z₀)‖ := by ring_nf
        _ ≤ ‖w - (z + (s : ℂ) * eψ)‖ + ‖z - z₀‖ := norm_add_le _ _
        _ < ρ + ρ := add_lt_add_of_le_of_lt hw hz
        _ = 2 * ρ := by ring
    have hw0 : w - (s : ℂ) * eψ ∈ Ω := hball2ρ hdist_z0
    have hmem := add_ray_mem_openIrregularCone hη0 hη hψ hs hw0
    change (w - (s : ℂ) * eψ) + (s : ℂ) * eψ ∈ Ω at hmem
    rwa [sub_add_cancel] at hmem
  have hderiv_bound : ∀ z ∈ Metric.ball z₀ ρ, ∀ s : ℝ, 0 ≤ s →
      ‖deriv g (z + (s : ℂ) * eψ)‖ ≤ B / ρ := by
    intro z hz s hs
    have hcl : Metric.closedBall (z + (s : ℂ) * eψ) ρ ⊆ Ω := hshift_sub z hz s hs
    have hdiff_cl : DiffContOnCl ℂ g (Metric.ball (z + (s : ℂ) * eψ) ρ) :=
      hg.diffContOnCl_ball hcl
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hdiff_cl fun w hw ↦ ?_
    exact hgb w (hcl (Metric.sphere_subset_closedBall hw))
  let F : ℂ → ℝ → ℂ := fun z s ↦
    (-eψ * Complex.exp (-μ * (s : ℂ) * eψ)) * g (z + (s : ℂ) * eψ)
  let F' : ℂ → ℝ → ℂ := fun z s ↦
    (-eψ * Complex.exp (-μ * (s : ℂ) * eψ)) * deriv g (z + (s : ℂ) * eψ)
  let bound : ℝ → ℝ := fun s ↦ (B / ρ) * Real.exp (-(ν * s))
  let μ_meas : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) μ_meas := by
    filter_upwards [Metric.ball_mem_nhds z₀ hρ_pos] with z hz
    have hz_mem : z ∈ Ω := hball2ρ (by rw [Metric.mem_ball] at hz ⊢; linarith)
    exact (sectorVolterraOp_integrable hη0 hη hψ hν hg hgb hz_mem).aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ_meas :=
    sectorVolterraOp_integrable hη0 hη hψ hν hg hgb hz₀
  have hg_deriv : DifferentiableOn ℂ (deriv g) Ω := hg.deriv hΩ
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ_meas := by
    have hcont_ray : ContinuousOn (fun s : ℝ ↦ z₀ + (s : ℂ) * eψ) (Set.Ioi (0 : ℝ)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hmaps : MapsTo (fun s : ℝ ↦ z₀ + (s : ℂ) * eψ) (Set.Ioi (0 : ℝ)) Ω :=
      fun s hs ↦ add_ray_mem_openIrregularCone hη0 hη hψ hs.out.le hz₀
    have hcont_g' : ContinuousOn (fun s : ℝ ↦ deriv g (z₀ + (s : ℂ) * eψ)) (Set.Ioi (0 : ℝ)) :=
      hg_deriv.continuousOn.comp hcont_ray hmaps
    have hcont_ker : ContinuousOn
        (fun s : ℝ ↦ -eψ * Complex.exp (-μ * (s : ℂ) * eψ)) (Set.Ioi (0 : ℝ)) := by
      apply Continuous.continuousOn
      fun_prop
    exact (hcont_ker.mul hcont_g').aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ s ∂μ_meas, ∀ z ∈ Metric.ball z₀ ρ, ‖F' z s‖ ≤ bound s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    dsimp only [F', bound]
    rw [norm_mul, norm_volterraKernel]
    calc Real.exp (-(ν * s)) * ‖deriv g (z + (s : ℂ) * eψ)‖
        ≤ Real.exp (-(ν * s)) * (B / ρ) :=
          mul_le_mul_of_nonneg_left (hderiv_bound z hz s hs.out.le) (Real.exp_pos _).le
      _ = (B / ρ) * Real.exp (-(ν * s)) := mul_comm _ _
  have h_bound_int : Integrable bound μ_meas :=
    (integrableOn_exp_neg_mul_Ioi hν).1.const_mul (B / ρ)
  have h_diff : ∀ᵐ s ∂μ_meas, ∀ z ∈ Metric.ball z₀ ρ, HasDerivAt (fun w ↦ F w s) (F' z s) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs z hz
    have hz_mem : z ∈ Ω := hball2ρ (by rw [Metric.mem_ball] at hz ⊢; linarith)
    have hshift_mem : z + (s : ℂ) * eψ ∈ Ω :=
      add_ray_mem_openIrregularCone hη0 hη hψ hs.out.le hz_mem
    have hg_at : HasDerivAt g (deriv g (z + (s : ℂ) * eψ)) (z + (s : ℂ) * eψ) :=
      (hg.differentiableAt (hΩ.mem_nhds hshift_mem)).hasDerivAt
    have hcomp : HasDerivAt (fun w : ℂ ↦ g (w + (s : ℂ) * eψ))
        (deriv g (z + (s : ℂ) * eψ)) z := by
      simpa [Function.comp_def, mul_one] using
        hg_at.comp z ((hasDerivAt_id z).add_const ((s : ℂ) * eψ))
    exact hcomp.const_mul (-eψ * Complex.exp (-μ * (s : ℂ) * eψ))
  obtain ⟨hF'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hρ_pos) hF_meas hF_int hF'_meas h_bound h_bound_int h_diff
  let h : ℝ → ℂ := fun s ↦ Complex.exp (-μ * (s : ℂ) * eψ) * g (z₀ + (s : ℂ) * eψ)
  let h' : ℝ → ℂ := fun s ↦ μ * F z₀ s - F' z₀ s
  have hh_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt h (h' s) s := by
    intro s hs
    have hshift_mem : z₀ + (s : ℂ) * eψ ∈ Ω := add_ray_mem_openIrregularCone hη0 hη hψ hs hz₀
    have hg_at : HasDerivAt g (deriv g (z₀ + (s : ℂ) * eψ)) (z₀ + (s : ℂ) * eψ) :=
      (hg.differentiableAt (hΩ.mem_nhds hshift_mem)).hasDerivAt
    have hray : HasDerivAt (fun t : ℝ ↦ z₀ + (t : ℂ) * eψ) eψ s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
        Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const eψ).const_add z₀
    have hgs : HasDerivAt (fun t : ℝ ↦ g (z₀ + (t : ℂ) * eψ))
        (eψ * deriv g (z₀ + (s : ℂ) * eψ)) s := by
      simpa [Function.comp_def] using hg_at.scomp s hray
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ) * eψ))
        ((-μ * eψ) * Complex.exp (-μ * (s : ℂ) * eψ)) s := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -μ * (t : ℂ) * eψ) (-μ * eψ) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
          Complex.ofRealCLM.hasDerivAt
        simpa using ((h1.const_mul (-μ)).mul_const eψ)
      simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).scomp s hlin
    refine (hexp.mul hgs).congr_deriv ?_
    dsimp only [h', F, F']
    ring
  have hh'_int : IntegrableOn h' (Set.Ioi (0 : ℝ)) :=
    (hF_int.const_mul μ).sub hF'_int
  have hh_tendsto : Tendsto h atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun s : ℝ ↦ B * Real.exp (-(ν * s)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have hmem : z₀ + (s : ℂ) * eψ ∈ Ω := add_ray_mem_openIrregularCone hη0 hη hψ hs hz₀
      dsimp only [h]
      rw [norm_mul, show ‖Complex.exp (-μ * (s : ℂ) * eψ)‖ = Real.exp (-(ν * s)) by
        have h1 := norm_volterraKernel μ ψ s
        rwa [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul] at h1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgb _ hmem) (Real.exp_pos _).le
    · have h0 : Tendsto (fun s : ℝ ↦ Real.exp (-(ν * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hν tendsto_id))
      simpa only [mul_zero] using h0.const_mul B
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hh_deriv hh'_int hh_tendsto
  have hh0 : h 0 = g z₀ := by
    dsimp only [h]
    simp
  have hint_eq : (∫ s in Set.Ioi (0 : ℝ), h' s) =
      μ * sectorVolterraOp μ ψ g z₀ - ∫ s in Set.Ioi (0 : ℝ), F' z₀ s := by
    dsimp only [h', sectorVolterraOp, F]
    rw [integral_sub (hF_int.const_mul μ) hF'_int, integral_const_mul]
  rw [hh0, zero_sub, hint_eq] at hftc
  have hderiv_val : (∫ s in Set.Ioi (0 : ℝ), F' z₀ s) = μ * sectorVolterraOp μ ψ g z₀ + g z₀ := by
    linear_combination -hftc
  change HasDerivAt (sectorVolterraOp μ ψ g) (∫ s in Set.Ioi (0 : ℝ), F' z₀ s) z₀ at hderiv_int
  exact hderiv_val ▸ hderiv_int

/-- Bounded uniqueness on `openIrregularCone`: any bounded holomorphic solution of
$r'(z) = \mu r(z) + g(z)$ coincides with $\mathcal{I}_{\mu, \psi} g$. -/
theorem eq_sectorVolterraOp_of_hasDerivAt_of_bdd {φ_m η M : ℝ}
    (hη0 : 0 < η) (hη : η < Real.pi / 2)
    {μ : ℂ} {ψ : ℝ} (hψ : ψ ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hν : 0 < (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re)
    {g r : ℂ → ℂ} (hg : DifferentiableOn ℂ g (openIrregularCone φ_m η M))
    {B : ℝ} (hgb : ∀ w ∈ openIrregularCone φ_m η M, ‖g w‖ ≤ B)
    {B_r : ℝ} (hrb : ∀ w ∈ openIrregularCone φ_m η M, ‖r w‖ ≤ B_r)
    (hode : ∀ w ∈ openIrregularCone φ_m η M, HasDerivAt r (μ * r w + g w) w)
    {z : ℂ} (hz : z ∈ openIrregularCone φ_m η M) :
    r z = sectorVolterraOp μ ψ g z := by
  let Ω := openIrregularCone φ_m η M
  let ν : ℝ := (μ * Complex.exp ((ψ : ℂ) * Complex.I)).re
  let eψ : ℂ := Complex.exp ((ψ : ℂ) * Complex.I)
  let q : ℝ → ℂ := fun s ↦ Complex.exp (-μ * (s : ℂ) * eψ) * r (z + (s : ℂ) * eψ)
  let q' : ℝ → ℂ := fun s ↦ -((-eψ * Complex.exp (-μ * (s : ℂ) * eψ)) * g (z + (s : ℂ) * eψ))
  have hq_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt q (q' s) s := by
    intro s hs
    have hmem : z + (s : ℂ) * eψ ∈ Ω := add_ray_mem_openIrregularCone hη0 hη hψ hs hz
    have hray : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * eψ) eψ s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
        Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const eψ).const_add z
    have hrs : HasDerivAt (fun t : ℝ ↦ r (z + (t : ℂ) * eψ))
        (eψ * (μ * r (z + (s : ℂ) * eψ) + g (z + (s : ℂ) * eψ))) s := by
      simpa [Function.comp_def] using (hode _ hmem).scomp s hray
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-μ * (t : ℂ) * eψ))
        ((-μ * eψ) * Complex.exp (-μ * (s : ℂ) * eψ)) s := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -μ * (t : ℂ) * eψ) (-μ * eψ) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
          Complex.ofRealCLM.hasDerivAt
        simpa using ((h1.const_mul (-μ)).mul_const eψ)
      simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).scomp s hlin
    refine (hexp.mul hrs).congr_deriv ?_
    dsimp only [q']
    ring
  have hq'_int : IntegrableOn q' (Set.Ioi (0 : ℝ)) :=
    (sectorVolterraOp_integrable hη0 hη hψ hν hg hgb hz).neg
  have hq_tendsto : Tendsto q atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun s : ℝ ↦ B_r * Real.exp (-(ν * s)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have hmem : z + (s : ℂ) * eψ ∈ Ω := add_ray_mem_openIrregularCone hη0 hη hψ hs hz
      dsimp only [q]
      rw [norm_mul, show ‖Complex.exp (-μ * (s : ℂ) * eψ)‖ = Real.exp (-(ν * s)) by
        have h1 := norm_volterraKernel μ ψ s
        rwa [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, one_mul] at h1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hrb _ hmem) (Real.exp_pos _).le
    · have h0 : Tendsto (fun s : ℝ ↦ Real.exp (-(ν * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hν tendsto_id))
      simpa only [mul_zero] using h0.const_mul B_r
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hq_deriv hq'_int hq_tendsto
  have hq0 : q 0 = r z := by
    dsimp only [q]
    simp
  rw [hq0, zero_sub] at hftc
  have hneg : (∫ s in Set.Ioi (0 : ℝ), q' s) = -sectorVolterraOp μ ψ g z := by
    dsimp only [q', sectorVolterraOp, eψ]
    exact integral_neg _
  rw [hneg] at hftc
  exact neg_inj.mp hftc.symm

end SectorVolterra

end ODE
