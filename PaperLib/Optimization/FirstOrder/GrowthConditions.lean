/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Finite-Sum Interpolation and Gradient Growth Conditions

Interpolation and gradient growth conditions for uniform finite-sum objectives
`F(x) = n⁻¹ ∑_{i < n} f_i(x)` with component gradients `g_i : E → E` and aggregate gradient
`∇F(x) = n⁻¹ • ∑_{i < n} g_i(x)` on normed spaces and real inner product spaces.

These conditions—introduced and analyzed by Polyak and Tsypkin (1973), Schmidt and Le Roux
(2013), Vaswani, Bach, and Schmidt (2019), and Mishkin (2020)—characterize how component
gradient norms relate to the aggregate gradient norm and suboptimality gap in over-parameterized
and noisy stochastic optimization:

* `Optimization.IsInterpolatingFiniteSum`: component-wise stationarity at every stationary
  point of the aggregate gradient (`∇F(x⋆) = 0 → ∀ i, g_i(x⋆) = 0`).
* `Optimization.HasStrongGrowth`: the strong growth condition (SGC)
  `n⁻¹ ∑_i ‖g_i(x)‖² ≤ ρ ‖∇F(x)‖²` with `1 ≤ ρ`.
* `Optimization.HasWeakGrowth`: the weak growth condition (WGC)
  `n⁻¹ ∑_i ‖g_i(x)‖² ≤ 2 α L (F(x) - f⋆)` with `0 ≤ α`.
* `Optimization.HasNoisyStrongGrowth`, `Optimization.HasNoisyWeakGrowth`: additive-noise
  relaxations `(ρ, σ)` and `(α, L, f⋆, σ)` with residual variance bound `+ σ²`.
* `Optimization.norm_finiteSumGrad_sq_le`, `Optimization.HasStrongGrowth.hasWeakGrowth`,
  `Optimization.HasNoisyStrongGrowth.hasNoisyWeakGrowth`,
  `Optimization.HasWeakGrowth.le_of_isPolyakLojasiewicz`,
  `Optimization.HasStrongGrowth.le_of_isPolyakLojasiewicz`,
  `Optimization.exists_nontrivial_growth_conditions_witness`: Jensen lower bound on aggregate
  gradients, SGC-to-WGC implication under aggregate `L`-smoothness, `μ / L ≤ α` lower bound
  under the Polyak–Łojasiewicz condition, and a sharp concrete quadratic witness on `Fin 2 → ℝ`.

## References

* Chen Fan, Christos Thrampoulidis, Mark Schmidt, *Fast Convergence of Random Reshuffling under
  Over-Parameterization and the Polyak-\L ojasiewicz Condition*, arXiv:2304.00459 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Optimization

/-! ### Private algebraic helpers -/

private lemma avg_norm_sq_eq_zero_of_nonpos {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (hn : 0 < n) {v : Fin n → E} (hle : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ 0) :
    ∀ i : Fin n, v i = 0 := by
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hn)
  have hsum_nonpos : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hinv_pos
  have hsum_eq : ∑ i : Fin n, ‖v i‖ ^ 2 = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg _).1
    hsum_eq
  intro i
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (hall i (Finset.mem_univ i)))

private lemma norm_sum_sq_le_card_mul_sum_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (v : Fin n → E) :
    ‖∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hpair : ∀ i j : Fin n, 2 * ⟪v i, v j⟫ ≤ ‖v i‖ ^ 2 + ‖v j‖ ^ 2 := by
    intro i j
    have hnn : 0 ≤ ‖v i - v j‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hnn
    linarith
  have hdouble :
      2 * ‖∑ i : Fin n, v i‖ ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (‖v i‖ ^ 2 + ‖v j‖ ^ 2) := by
    calc 2 * ‖∑ i : Fin n, v i‖ ^ 2
        = 2 * ⟪∑ i : Fin n, v i, ∑ j : Fin n, v j⟫ := by rw [real_inner_self_eq_norm_sq]
      _ = 2 * ∑ i : Fin n, ∑ j : Fin n, ⟪v i, v j⟫ := by
          rw [sum_inner]
          refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          exact inner_sum _ _ _
      _ = ∑ i : Fin n, ∑ j : Fin n, 2 * ⟪v i, v j⟫ := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (‖v i‖ ^ 2 + ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
  have hrhs :
      ∑ i : Fin n, ∑ j : Fin n, (‖v i‖ ^ 2 + ‖v j‖ ^ 2) =
        2 * ((n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  linarith

/-! ### Finite-sum interpolation -/

section Interpolation

/-- **Finite-sum interpolation:** every stationary point `xStar` of the uniform aggregate
gradient `TauCeti.finiteSumGrad g` simultaneously annihilates every component gradient `g i`. -/
@[expose] def IsInterpolatingFiniteSum {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (g : Fin n → E → E) : Prop :=
  ∀ xStar : E, TauCeti.finiteSumGrad g xStar = 0 → ∀ i : Fin n, g i xStar = 0

/-- Defining formula for `Optimization.IsInterpolatingFiniteSum`. -/
theorem isInterpolatingFiniteSum_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    (g : Fin n → E → E) :
    IsInterpolatingFiniteSum g =
      (∀ xStar : E, TauCeti.finiteSumGrad g xStar = 0 → ∀ i : Fin n, g i xStar = 0) :=
  rfl

/-- Unfolding equivalence for `Optimization.IsInterpolatingFiniteSum`. -/
@[simp, grind =]
theorem isInterpolatingFiniteSum_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E] {n : ℕ}
    {g : Fin n → E → E} :
    IsInterpolatingFiniteSum g ↔
      ∀ xStar : E, TauCeti.finiteSumGrad g xStar = 0 → ∀ i : Fin n, g i xStar = 0 :=
  Iff.rfl

/-- Under `IsInterpolatingFiniteSum g`, every component gradient vanishes at any aggregate
stationary point `xStar`. -/
theorem IsInterpolatingFiniteSum.grad_eq_zero {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} {g : Fin n → E → E} (h : IsInterpolatingFiniteSum g) {xStar : E}
    (hx : TauCeti.finiteSumGrad g xStar = 0) (i : Fin n) : g i xStar = 0 :=
  h xStar hx i

/-- If every component `(f i, g i)` is `L i`-smooth and every aggregate stationary point `xStar`
globally minimizes each component `f i`, then `g` is interpolating. -/
theorem IsInterpolatingFiniteSum.of_isMinOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {L : Fin n → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hmin : ∀ xStar : E, TauCeti.finiteSumGrad g xStar = 0 →
      ∀ i : Fin n, IsMinOn (f i) Set.univ xStar) :
    IsInterpolatingFiniteSum g :=
  fun xStar hxStar i ↦ (hsmooth i).grad_eq_zero_of_isMin (hmin xStar hxStar i)

end Interpolation

/-! ### Strong growth condition (SGC) -/

section StrongGrowth

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- **Strong growth condition (SGC):** `1 ≤ ρ` and at every point `x : E`, the mean squared
component gradient norm is bounded by `ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2`. -/
@[expose] def HasStrongGrowth {n : ℕ} (ρ : ℝ) (g : Fin n → E → E) : Prop :=
  1 ≤ ρ ∧ ∀ x : E,
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2

/-- Defining formula for `Optimization.HasStrongGrowth`. -/
theorem hasStrongGrowth_def {n : ℕ} (ρ : ℝ) (g : Fin n → E → E) :
    HasStrongGrowth ρ g =
      (1 ≤ ρ ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2) :=
  rfl

/-- Unfolding equivalence for `Optimization.HasStrongGrowth`. -/
@[simp, grind =]
theorem hasStrongGrowth_iff {n : ℕ} {ρ : ℝ} {g : Fin n → E → E} :
    HasStrongGrowth ρ g ↔
      1 ≤ ρ ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 :=
  Iff.rfl

namespace HasStrongGrowth

/-- The strong growth constant `ρ` satisfies `1 ≤ ρ`. -/
theorem one_le {n : ℕ} {ρ : ℝ} {g : Fin n → E → E} (h : HasStrongGrowth ρ g) : 1 ≤ ρ :=
  h.1

/-- The strong growth constant `ρ` is nonnegative. -/
theorem nonneg {n : ℕ} {ρ : ℝ} {g : Fin n → E → E} (h : HasStrongGrowth ρ g) : 0 ≤ ρ :=
  zero_le_one.trans h.one_le

/-- Pointwise mean-squared gradient bound under the strong growth condition. -/
theorem bound {n : ℕ} {ρ : ℝ} {g : Fin n → E → E} (h : HasStrongGrowth ρ g) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 :=
  h.2 x

/-- Monotonicity of `HasStrongGrowth` in the growth constant `ρ ≤ ρ'`. -/
theorem mono {n : ℕ} {ρ ρ' : ℝ} {g : Fin n → E → E} (h : HasStrongGrowth ρ g) (hρ : ρ ≤ ρ') :
    HasStrongGrowth ρ' g :=
  ⟨h.one_le.trans hρ, fun x ↦
    (h.bound x).trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))⟩

/-- For `0 < n`, the strong growth condition implies finite-sum interpolation. -/
theorem isInterpolatingFiniteSum {n : ℕ} (hn : 0 < n) {ρ : ℝ} {g : Fin n → E → E}
    (h : HasStrongGrowth ρ g) : IsInterpolatingFiniteSum g := by
  intro xStar hx
  have hle := h.bound xStar
  rw [hx, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
  exact avg_norm_sq_eq_zero_of_nonpos hn hle

end HasStrongGrowth

end StrongGrowth

/-! ### Weak growth condition (WGC) -/

section WeakGrowth

variable {E : Type*} [NormedAddCommGroup E]

/-- **Weak growth condition (WGC):** `0 ≤ α` and at every point `x : E`, the mean squared
component gradient norm is bounded by `2 * α * L * (TauCeti.finiteSumObj f x - fStar)`. -/
@[expose] def HasWeakGrowth {n : ℕ} (α L fStar : ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) :
    Prop :=
  0 ≤ α ∧ ∀ x : E,
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ 2 * α * L * (TauCeti.finiteSumObj f x - fStar)

/-- Defining formula for `Optimization.HasWeakGrowth`. -/
theorem hasWeakGrowth_def {n : ℕ} (α L fStar : ℝ) (f : Fin n → E → ℝ) (g : Fin n → E → E) :
    HasWeakGrowth α L fStar f g =
      (0 ≤ α ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ 2 * α * L * (TauCeti.finiteSumObj f x - fStar)) :=
  rfl

/-- Unfolding equivalence for `Optimization.HasWeakGrowth`. -/
@[simp, grind =]
theorem hasWeakGrowth_iff {n : ℕ} {α L fStar : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E} :
    HasWeakGrowth α L fStar f g ↔
      0 ≤ α ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ 2 * α * L * (TauCeti.finiteSumObj f x - fStar) :=
  Iff.rfl

namespace HasWeakGrowth

/-- The weak growth constant `α` is nonnegative. -/
theorem nonneg {n : ℕ} {α L fStar : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (h : HasWeakGrowth α L fStar f g) : 0 ≤ α :=
  h.1

/-- Pointwise mean-squared gradient bound under the weak growth condition. -/
theorem bound {n : ℕ} {α L fStar : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (h : HasWeakGrowth α L fStar f g) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ 2 * α * L * (TauCeti.finiteSumObj f x - fStar) :=
  h.2 x

/-- Monotonicity of `HasWeakGrowth` in `α ≤ α'` when `0 ≤ L` and
`fStar ≤ TauCeti.finiteSumObj f x`. -/
theorem mono {n : ℕ} {α α' L fStar : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (h : HasWeakGrowth α L fStar f g) (hα : α ≤ α') (hL : 0 ≤ L)
    (hlow : ∀ x : E, fStar ≤ TauCeti.finiteSumObj f x) :
    HasWeakGrowth α' L fStar f g := by
  refine ⟨h.nonneg.trans hα, fun x ↦ (h.bound x).trans ?_⟩
  have hsub : 0 ≤ TauCeti.finiteSumObj f x - fStar := sub_nonneg.2 (hlow x)
  have hcoef : 2 * α * L ≤ 2 * α' * L := by nlinarith
  exact mul_le_mul_of_nonneg_right hcoef hsub

/-- Under `HasWeakGrowth α L fStar f g` with `0 < n` and `0 ≤ L`, every point `xStar` satisfying
`TauCeti.finiteSumObj f xStar ≤ fStar` annihilates every component gradient `g i`. -/
theorem grad_eq_zero {n : ℕ} (hn : 0 < n) {α L fStar : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (h : HasWeakGrowth α L fStar f g) (hL : 0 ≤ L) {xStar : E}
    (hx : TauCeti.finiteSumObj f xStar ≤ fStar) (i : Fin n) :
    g i xStar = 0 := by
  have hle := h.bound xStar
  have hcoef : 0 ≤ 2 * α * L := mul_nonneg (mul_nonneg zero_le_two h.nonneg) hL
  have hrhs : 2 * α * L * (TauCeti.finiteSumObj f xStar - fStar) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoef (sub_nonpos.2 hx)
  exact avg_norm_sq_eq_zero_of_nonpos hn (hle.trans hrhs) i

/-- If `0 < n`, `0 ≤ L`, and every aggregate stationary point `xStar` achieves
`TauCeti.finiteSumObj f xStar ≤ fStar`, then `HasWeakGrowth α L fStar f g` implies
`IsInterpolatingFiniteSum g`. -/
theorem isInterpolatingFiniteSum [Module ℝ E] {n : ℕ} (hn : 0 < n) {α L fStar : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (h : HasWeakGrowth α L fStar f g) (hL : 0 ≤ L)
    (hopt : ∀ xStar : E, TauCeti.finiteSumGrad g xStar = 0 → TauCeti.finiteSumObj f xStar ≤ fStar) :
    IsInterpolatingFiniteSum g :=
  fun xStar hx i ↦ h.grad_eq_zero hn hL (hopt xStar hx) i

end HasWeakGrowth

end WeakGrowth

/-! ### Noisy strong and weak growth conditions -/

section NoisyStrongGrowth

variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E]

/-- **Noisy strong growth condition:** `0 ≤ ρ`, `0 ≤ σ`, and at every point `x : E`,
`n⁻¹ ∑ i, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 + σ ^ 2`. -/
@[expose] def HasNoisyStrongGrowth {n : ℕ} (ρ σ : ℝ) (g : Fin n → E → E) : Prop :=
  0 ≤ ρ ∧ 0 ≤ σ ∧ ∀ x : E,
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 + σ ^ 2

/-- Defining formula for `Optimization.HasNoisyStrongGrowth`. -/
theorem hasNoisyStrongGrowth_def {n : ℕ} (ρ σ : ℝ) (g : Fin n → E → E) :
    HasNoisyStrongGrowth ρ σ g =
      (0 ≤ ρ ∧ 0 ≤ σ ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 + σ ^ 2) :=
  rfl

/-- Unfolding equivalence for `Optimization.HasNoisyStrongGrowth`. -/
@[simp, grind =]
theorem hasNoisyStrongGrowth_iff {n : ℕ} {ρ σ : ℝ} {g : Fin n → E → E} :
    HasNoisyStrongGrowth ρ σ g ↔
      0 ≤ ρ ∧ 0 ≤ σ ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 + σ ^ 2 :=
  Iff.rfl

/-- The multiplicative factor `ρ` in `HasNoisyStrongGrowth` is nonnegative. -/
theorem HasNoisyStrongGrowth.rho_nonneg {n : ℕ} {ρ σ : ℝ} {g : Fin n → E → E}
    (h : HasNoisyStrongGrowth ρ σ g) : 0 ≤ ρ :=
  h.1

/-- The additive noise level `σ` in `HasNoisyStrongGrowth` is nonnegative. -/
theorem HasNoisyStrongGrowth.sigma_nonneg {n : ℕ} {ρ σ : ℝ} {g : Fin n → E → E}
    (h : HasNoisyStrongGrowth ρ σ g) : 0 ≤ σ :=
  h.2.1

/-- Pointwise mean-squared gradient bound under `HasNoisyStrongGrowth`. -/
theorem HasNoisyStrongGrowth.bound {n : ℕ} {ρ σ : ℝ} {g : Fin n → E → E}
    (h : HasNoisyStrongGrowth ρ σ g) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 + σ ^ 2 :=
  h.2.2 x

/-- The noiseless strong growth condition embeds into `HasNoisyStrongGrowth` with `σ = 0`. -/
theorem HasStrongGrowth.hasNoisyStrongGrowth {n : ℕ} {ρ : ℝ} {g : Fin n → E → E}
    (h : HasStrongGrowth ρ g) : HasNoisyStrongGrowth ρ 0 g :=
  ⟨h.nonneg, le_rfl, fun x ↦ by simpa using h.bound x⟩

/-- Zero-noise specialization of `HasNoisyStrongGrowth`. -/
theorem hasNoisyStrongGrowth_zero_iff {n : ℕ} {ρ : ℝ} {g : Fin n → E → E} :
    HasNoisyStrongGrowth ρ 0 g ↔
      0 ≤ ρ ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := by
  simp

end NoisyStrongGrowth

section NoisyWeakGrowth

variable {E : Type*} [NormedAddCommGroup E]

/-- **Noisy weak growth condition:** `0 ≤ α`, `0 ≤ σ`, and at every point `x : E`,
`n⁻¹ ∑ i, ‖g i x‖ ^ 2 ≤ 2 * α * L * (TauCeti.finiteSumObj f x - fStar) + σ ^ 2`. -/
@[expose] def HasNoisyWeakGrowth {n : ℕ} (α L fStar σ : ℝ) (f : Fin n → E → ℝ)
    (g : Fin n → E → E) : Prop :=
  0 ≤ α ∧ 0 ≤ σ ∧ ∀ x : E,
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤
      2 * α * L * (TauCeti.finiteSumObj f x - fStar) + σ ^ 2

/-- Defining formula for `Optimization.HasNoisyWeakGrowth`. -/
theorem hasNoisyWeakGrowth_def {n : ℕ} (α L fStar σ : ℝ) (f : Fin n → E → ℝ)
    (g : Fin n → E → E) :
    HasNoisyWeakGrowth α L fStar σ f g =
      (0 ≤ α ∧ 0 ≤ σ ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤
          2 * α * L * (TauCeti.finiteSumObj f x - fStar) + σ ^ 2) :=
  rfl

/-- Unfolding equivalence for `Optimization.HasNoisyWeakGrowth`. -/
@[simp, grind =]
theorem hasNoisyWeakGrowth_iff {n : ℕ} {α L fStar σ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} :
    HasNoisyWeakGrowth α L fStar σ f g ↔
      0 ≤ α ∧ 0 ≤ σ ∧ ∀ x : E,
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤
          2 * α * L * (TauCeti.finiteSumObj f x - fStar) + σ ^ 2 :=
  Iff.rfl

/-- The multiplicative factor `α` in `HasNoisyWeakGrowth` is nonnegative. -/
theorem HasNoisyWeakGrowth.alpha_nonneg {n : ℕ} {α L fStar σ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (h : HasNoisyWeakGrowth α L fStar σ f g) : 0 ≤ α :=
  h.1

/-- The additive noise level `σ` in `HasNoisyWeakGrowth` is nonnegative. -/
theorem HasNoisyWeakGrowth.sigma_nonneg {n : ℕ} {α L fStar σ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (h : HasNoisyWeakGrowth α L fStar σ f g) : 0 ≤ σ :=
  h.2.1

/-- Pointwise mean-squared gradient bound under `HasNoisyWeakGrowth`. -/
theorem HasNoisyWeakGrowth.bound {n : ℕ} {α L fStar σ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (h : HasNoisyWeakGrowth α L fStar σ f g) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤
      2 * α * L * (TauCeti.finiteSumObj f x - fStar) + σ ^ 2 :=
  h.2.2 x

/-- The noiseless weak growth condition embeds into `HasNoisyWeakGrowth` with `σ = 0`. -/
theorem HasWeakGrowth.hasNoisyWeakGrowth {n : ℕ} {α L fStar : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (h : HasWeakGrowth α L fStar f g) :
    HasNoisyWeakGrowth α L fStar 0 f g :=
  ⟨h.nonneg, le_rfl, fun x ↦ by simpa using h.bound x⟩

/-- Zero-noise specialization of `HasNoisyWeakGrowth`. -/
theorem hasNoisyWeakGrowth_zero_iff {n : ℕ} {α L fStar : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} :
    HasNoisyWeakGrowth α L fStar 0 f g ↔ HasWeakGrowth α L fStar f g := by
  simp

end NoisyWeakGrowth

/-! ### Structural hierarchy and Polyak–Łojasiewicz lower bounds -/

section Hierarchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Jensen inequality for finite-sum gradients:** for `0 < n` on a real inner product space,
`‖TauCeti.finiteSumGrad g x‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2`. -/
theorem norm_finiteSumGrad_sq_le {n : ℕ} (hn : 0 < n) (g : Fin n → E → E) (x : E) :
    ‖TauCeti.finiteSumGrad g x‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  rw [TauCeti.finiteSumGrad_def, norm_smul, Real.norm_of_nonneg hinv_nn, mul_pow]
  calc ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, g i x‖ ^ 2
      ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖g i x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_sum_sq_le_card_mul_sum_norm_sq _) (sq_nonneg _)
    _ = ((n : ℝ)⁻¹ * (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2) := by ring
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 := by rw [inv_mul_cancel₀ hn0, one_mul]

/-- **SGC implies WGC:** if the aggregate objective `TauCeti.finiteSumObj f` has `L`-Lipschitz
gradient `TauCeti.finiteSumGrad g` and attains its global minimum at `xStar`, then any strong
growth condition with constant `ρ` implies the weak growth condition with `α = ρ` and
`fStar = TauCeti.finiteSumObj f xStar`. -/
theorem HasStrongGrowth.hasWeakGrowth {n : ℕ} {ρ L : ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hsgc : HasStrongGrowth ρ g) :
    HasWeakGrowth ρ L (TauCeti.finiteSumObj f xStar) f g := by
  refine ⟨hsgc.nonneg, fun x ↦ ?_⟩
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2
      ≤ ρ * ‖TauCeti.finiteSumGrad g x‖ ^ 2 := hsgc.bound x
    _ ≤ ρ * (2 * L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar)) :=
        mul_le_mul_of_nonneg_left
          (hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x) hsgc.nonneg
    _ = 2 * ρ * L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) := by ring

/-- **Noisy SGC implies noisy WGC** under aggregate `L`-smoothness at a global minimizer `xStar`. -/
theorem HasNoisyStrongGrowth.hasNoisyWeakGrowth {n : ℕ} {ρ L σ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hnsgc : HasNoisyStrongGrowth ρ σ g) :
    HasNoisyWeakGrowth ρ L (TauCeti.finiteSumObj f xStar) σ f g := by
  refine ⟨hnsgc.rho_nonneg, hnsgc.sigma_nonneg, fun x ↦ ?_⟩
  have h1 := hnsgc.bound x
  have h2 := mul_le_mul_of_nonneg_left
    (hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x) hnsgc.rho_nonneg
  linarith

/-- **Condition-number lower bound under Polyak–Łojasiewicz:** if `0 < n`, `0 < L`, the aggregate
objective satisfies `TauCeti.IsPolyakLojasiewicz μ fStar`, `HasWeakGrowth α L fStar f g` holds,
and there exists at least one non-optimal point `x` with `fStar < TauCeti.finiteSumObj f x`,
then `μ / L ≤ α`. -/
theorem HasWeakGrowth.le_of_isPolyakLojasiewicz {n : ℕ} (hn : 0 < n) {α μ L fStar : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hL : 0 < L)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hwgc : HasWeakGrowth α L fStar f g)
    (hne : ∃ x : E, fStar < TauCeti.finiteSumObj f x) :
    μ / L ≤ α := by
  obtain ⟨x, hx⟩ := hne
  have hgap : 0 < TauCeti.finiteSumObj f x - fStar := sub_pos.2 hx
  have hchain :
      2 * μ * (TauCeti.finiteSumObj f x - fStar) ≤
        2 * α * L * (TauCeti.finiteSumObj f x - fStar) :=
    calc 2 * μ * (TauCeti.finiteSumObj f x - fStar)
        ≤ ‖TauCeti.finiteSumGrad g x‖ ^ 2 := hpl.two_mul_sub_le_norm_sq x
      _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 := norm_finiteSumGrad_sq_le hn g x
      _ ≤ 2 * α * L * (TauCeti.finiteSumObj f x - fStar) := hwgc.bound x
  have hmul : μ ≤ α * L := by
    nlinarith
  exact (div_le_iff₀ hL).2 hmul

/-- **Condition-number lower bound for SGC under Polyak–Łojasiewicz:** under aggregate
`L`-smoothness (`0 < L`), global minimality at `xStar`, and the Polyak–Łojasiewicz condition,
any strong growth constant `ρ` satisfies `μ / L ≤ ρ` whenever `f` is non-constant. -/
theorem HasStrongGrowth.le_of_isPolyakLojasiewicz {n : ℕ} (hn : 0 < n) {ρ μ L : ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E} {xStar : E} (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (TauCeti.finiteSumObj f xStar)
      (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g))
    (hsgc : HasStrongGrowth ρ g)
    (hne : ∃ x : E, TauCeti.finiteSumObj f xStar < TauCeti.finiteSumObj f x) :
    μ / L ≤ ρ :=
  (hsgc.hasWeakGrowth hsmooth hmin).le_of_isPolyakLojasiewicz hn hL hpl hne

end Hierarchy

/-! ### Concrete non-trivial witness -/

section Witness

/-- **Concrete sharp quadratic witness on `Fin 2 → ℝ`:** with `f 0 x = 2 * x ^ 2`, `f 1 x = 0`,
`g 0 x = 4 * x`, `g 1 x = 0`, and `xStar = 0`, the aggregate objective `F(x) = x ^ 2` is
`L`-smooth with `L = 2` and Polyak–Łojasiewicz with `μ = 2`, while `(f, g)` satisfies strong
growth with `ρ = 2`, weak growth with `α = 2`, and finite-sum interpolation jointly. -/
theorem exists_nontrivial_growth_conditions_witness :
    ∃ (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ) (xStar : ℝ),
      TauCeti.HasLipschitzGrad 2 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar ∧
      TauCeti.IsPolyakLojasiewicz 2 (TauCeti.finiteSumObj f xStar)
        (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) ∧
      HasStrongGrowth 2 g ∧
      HasWeakGrowth 2 2 (TauCeti.finiteSumObj f xStar) f g ∧
      IsInterpolatingFiniteSum g := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 2 * x ^ 2 else 0
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 4 * x else 0
  have hf_obj : ∀ x : ℝ, TauCeti.finiteSumObj f x = x ^ 2 := fun x ↦ by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f]
    norm_num
    ring
  have hg_grad : ∀ x : ℝ, TauCeti.finiteSumGrad g x = 2 * x := fun x ↦ by
    simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g, smul_eq_mul]
    norm_num
    ring
  have hsmooth : TauCeti.HasLipschitzGrad 2 (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd : HasDerivAt (TauCeti.finiteSumObj f) (2 * x) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
          have hmul : HasDerivAt (id * id) (2 * x) x := by
            simpa [two_mul] using (hasDerivAt_id x).mul (hasDerivAt_id x)
          exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
            simp [sq])
        exact hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall hf_obj)
      refine hd.hasFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp [hg_grad]
    · rw [hg_grad, hg_grad, Real.norm_eq_abs, Real.norm_eq_abs,
        show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
  have hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ (0 : ℝ) := fun x _ ↦ by
    change TauCeti.finiteSumObj f 0 ≤ TauCeti.finiteSumObj f x
    rw [hf_obj, hf_obj]
    norm_num
    positivity
  have hpl :
      TauCeti.IsPolyakLojasiewicz 2 (TauCeti.finiteSumObj f 0)
        (TauCeti.finiteSumObj f) (TauCeti.finiteSumGrad g) := by
    refine ⟨by norm_num, fun x ↦ ⟨?_, ?_⟩⟩
    · rw [hf_obj, hf_obj]
      norm_num
      positivity
    · rw [hf_obj, hf_obj, hg_grad, Real.norm_eq_abs, sq_abs]
      ring_nf
      exact le_rfl
  have hsgc : HasStrongGrowth 2 g := by
    refine ⟨by norm_num, fun x ↦ ?_⟩
    simp only [Fin.sum_univ_two, g, hg_grad, Real.norm_eq_abs, sq_abs]
    norm_num
    ring_nf
    exact le_rfl
  exact ⟨f, g, 0, hsmooth, hmin, hpl, hsgc, hsgc.hasWeakGrowth hsmooth hmin,
    hsgc.isInterpolatingFiniteSum (by norm_num)⟩

end Witness

end Optimization

end
