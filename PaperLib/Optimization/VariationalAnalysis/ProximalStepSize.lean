/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

/-!
# Strongly Convex Proximal Optimality and Step-Size Monotonicity

First-order quadratic optimality characterizations for the proximal operator of a proper, lower
semicontinuous, $\gamma$-strongly convex potential ($\gamma \ge 0$) on a real Hilbert space,
Beck's two-sided step-size monotonicity inequalities for proximal-gradient and pure proximal steps,
explicit quadratic evaluation formulas, and `[Nontrivial]` non-vacuity and sharpness witnesses.

## Main declarations

- Strongly convex proximal optimality: `toReal_add_le_toReal_of_eq_proximalOp`,
  `toReal_proximalOp_add_le_toReal`, `eq_proximalOp_iff_forall_toReal_add_le`,
  `eq_proximalOp_iff_forall_le_ereal`.
- Two-sided step-size monotonicity (Beck Theorem 10.9): `norm_sub_proximalOp_sub_smul_le`,
  `norm_sub_proximalOp_sub_smul_div_le`, `norm_sub_proximalOp_le`, `norm_sub_proximalOp_div_le`.
- Quadratic formula and `[Nontrivial]` witnesses: `proximalOp_half_mul_norm_sq`,
  `exists_nontrivial_strict_proximal_stepSize_mono`,
  `exists_nontrivial_not_toReal_proximalOp_add_le_zero`,
  `exists_nontrivial_not_toReal_proximalOp_add_le`,
  `exists_nontrivial_not_proximal_stepSize_mono`.

## References

* Jiaming Liang, Renato D. C. Monteiro, *A unified analysis of a class of proximal bundle
  methods for solving hybrid convex composite optimization problems*, arXiv:2110.01084 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Strongly convex proximal optimality -/

section StronglyConvexProximal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {γ : ℝ} {τ : ℝ≥0}
  (hφ : IsProperPotential φ) (hstr : IsStronglyConvexWith γ φ) (hγ : 0 ≤ γ)
  (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ)
include hφ hstr hγ hlsc hτ

/-- **Strongly convex proximal optimality inequality**: if $p = \mathrm{prox}_{\tau \varphi}(x)$
for a proper, lower semicontinuous, $\gamma$-strongly convex potential ($\gamma \ge 0$, $\tau > 0$)
and $\varphi(y) \neq +\infty$, then
$\mathrm{re}(\varphi(p)) + \tau^{-1} \langle x - p, y - p \rangle + \frac{\gamma}{2}\|y - p\|^2
\le \mathrm{re}(\varphi(y))$. -/
theorem toReal_add_le_toReal_of_eq_proximalOp {x p y : H} (hp : p = proximalOp φ τ x)
    (hy : φ y ≠ ⊤) :
    (φ p).toReal + (τ : ℝ)⁻¹ * ⟪x - p, y - p⟫_ℝ + (γ / 2) * ‖y - p‖ ^ 2 ≤ (φ y).toReal := by
  have hsub := (eq_proximalOp_iff_mem_subdifferential hφ (hstr.convex_epigraph hγ) hlsc hτ).mp hp
  have hineq := hstr.toReal_add_inner_add_sq_le hsub hy
  rwa [real_inner_smul_right, real_inner_comm] at hineq

/-- Strongly convex proximal optimality inequality specialized at $p = \mathrm{prox}_{\tau
\varphi}(x)$. -/
theorem toReal_proximalOp_add_le_toReal (x : H) {y : H} (hy : φ y ≠ ⊤) :
    (φ (proximalOp φ τ x)).toReal +
        (τ : ℝ)⁻¹ * ⟪x - proximalOp φ τ x, y - proximalOp φ τ x⟫_ℝ +
        (γ / 2) * ‖y - proximalOp φ τ x‖ ^ 2 ≤ (φ y).toReal :=
  toReal_add_le_toReal_of_eq_proximalOp hφ hstr hγ hlsc hτ rfl hy

/-- **Full real-valued characterization of the proximal operator** for a proper, lower
semicontinuous, $\gamma$-strongly convex potential ($\gamma \ge 0$, $\tau > 0$). -/
theorem eq_proximalOp_iff_forall_toReal_add_le {x p : H} :
    p = proximalOp φ τ x ↔
      φ p ≠ ⊤ ∧ ∀ y : H, φ y ≠ ⊤ →
        (φ p).toReal + (τ : ℝ)⁻¹ * ⟪x - p, y - p⟫_ℝ + (γ / 2) * ‖y - p‖ ^ 2 ≤ (φ y).toReal := by
  have hconv := hstr.convex_epigraph hγ
  refine ⟨fun hp ↦ ⟨hp ▸ apply_proximalOp_ne_top hφ hconv hlsc hτ x, fun y hy ↦
      toReal_add_le_toReal_of_eq_proximalOp hφ hstr hγ hlsc hτ hp hy⟩,
    fun ⟨hp_top, hfor⟩ ↦ ?_⟩
  rw [eq_proximalOp_iff_mem_subdifferential hφ hconv hlsc hτ,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hφ.ne_bot hp_top]
  intro y hy
  rw [innerₗ_apply_apply, real_inner_smul_right, real_inner_comm]
  have hquad : 0 ≤ (γ / 2) * ‖y - p‖ ^ 2 := by positivity
  linarith [hfor y hy]

/-- **Extended-real characterization of the proximal operator** for a proper, lower
semicontinuous, $\gamma$-strongly convex potential ($\gamma \ge 0$, $\tau > 0$). -/
theorem eq_proximalOp_iff_forall_le_ereal {x p : H} :
    p = proximalOp φ τ x ↔
      φ p ≠ ⊤ ∧ ∀ y : H,
        φ p + (((τ : ℝ)⁻¹ * ⟪x - p, y - p⟫_ℝ + (γ / 2) * ‖y - p‖ ^ 2 : ℝ) : EReal) ≤ φ y := by
  rw [eq_proximalOp_iff_forall_toReal_add_le hφ hstr hγ hlsc hτ]
  refine and_congr_right fun hp_top ↦ ⟨fun h y ↦ ?_, fun h y hy ↦ ?_⟩
  · rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
    · rw [hy_top]; exact le_top
    · rw [← EReal.coe_toReal hp_top (hφ.ne_bot p), ← EReal.coe_toReal hy_top (hφ.ne_bot y),
        ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_assoc]
      exact h y hy_top
  · have hle := h y
    rw [← EReal.coe_toReal hp_top (hφ.ne_bot p), ← EReal.coe_toReal hy (hφ.ne_bot y),
      ← EReal.coe_add, EReal.coe_le_coe_iff, ← add_assoc] at hle
    exact hle

end StronglyConvexProximal

/-! ### Two-sided proximal-gradient step-size monotonicity -/

section StepSizeMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal} {τ₁ τ₂ : ℝ≥0}

private lemma inv_mul_norm_sub_mul_norm_sub_nonpos
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x d : H) :
    let r₁ := x - proximalOp φ τ₁ (x - (τ₁ : ℝ) • d)
    let r₂ := x - proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)
    ((τ₂ : ℝ)⁻¹ * ‖r₂‖ - (τ₁ : ℝ)⁻¹ * ‖r₁‖) * (‖r₂‖ - ‖r₁‖) ≤ 0 := by
  intro r₁ r₂
  have h1_pos : (0 : ℝ) < τ₁ := NNReal.coe_pos.2 hτ₁
  have h2_pos : (0 : ℝ) < τ₂ := NNReal.coe_pos.2 hτ₂
  set p₁ := proximalOp φ τ₁ (x - (τ₁ : ℝ) • d)
  set p₂ := proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)
  have hsub₁ := smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₁ (x - (τ₁ : ℝ) • d)
  have hsub₂ := smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₂ (x - (τ₂ : ℝ) • d)
  have hg₁ : (τ₁ : ℝ)⁻¹ • r₁ - d ∈ TauCeti.subdifferential (innerₗ H) φ p₁ := by
    have heq : (τ₁ : ℝ)⁻¹ • ((x - (τ₁ : ℝ) • d) - p₁) = (τ₁ : ℝ)⁻¹ • r₁ - d := by
      rw [show (x - (τ₁ : ℝ) • d) - p₁ = r₁ - (τ₁ : ℝ) • d by dsimp only [r₁]; abel,
        smul_sub, smul_smul, inv_mul_cancel₀ h1_pos.ne', one_smul]
    rwa [← heq]
  have hg₂ : (τ₂ : ℝ)⁻¹ • r₂ - d ∈ TauCeti.subdifferential (innerₗ H) φ p₂ := by
    have heq : (τ₂ : ℝ)⁻¹ • ((x - (τ₂ : ℝ) • d) - p₂) = (τ₂ : ℝ)⁻¹ • r₂ - d := by
      rw [show (x - (τ₂ : ℝ) • d) - p₂ = r₂ - (τ₂ : ℝ) • d by dsimp only [r₂]; abel,
        smul_sub, smul_smul, inv_mul_cancel₀ h2_pos.ne', one_smul]
    rwa [← heq]
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hg₁ hg₂
  rw [innerₗ_apply_apply, innerₗ_apply_apply] at hmono
  have hdiff : ⟪p₂ - p₁, (τ₂ : ℝ)⁻¹ • r₂ - d⟫_ℝ - ⟪p₂ - p₁, (τ₁ : ℝ)⁻¹ • r₁ - d⟫_ℝ =
      ((τ₁ : ℝ)⁻¹ + (τ₂ : ℝ)⁻¹) * ⟪r₁, r₂⟫_ℝ - (τ₁ : ℝ)⁻¹ * ‖r₁‖ ^ 2 - (τ₂ : ℝ)⁻¹ * ‖r₂‖ ^ 2 := by
    have hp_eq : p₂ - p₁ = r₁ - r₂ := by dsimp only [r₁, r₂, p₁, p₂]; abel
    have hg_eq : ((τ₂ : ℝ)⁻¹ • r₂ - d) - ((τ₁ : ℝ)⁻¹ • r₁ - d) =
        (τ₂ : ℝ)⁻¹ • r₂ - (τ₁ : ℝ)⁻¹ • r₁ := by abel
    rw [← inner_sub_right, hp_eq, hg_eq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm r₂ r₁]
    ring
  have hcs : ((τ₁ : ℝ)⁻¹ + (τ₂ : ℝ)⁻¹) * ⟪r₁, r₂⟫_ℝ ≤
      ((τ₁ : ℝ)⁻¹ + (τ₂ : ℝ)⁻¹) * (‖r₁‖ * ‖r₂‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm r₁ r₂) (by positivity)
  nlinarith

/-- **Beck step-size monotonicity (step-norm direction)**: for proper, convex, lower
semicontinuous $\varphi$ and $0 < \tau_1 \le \tau_2$,
$\|x - \mathrm{prox}_{\tau_1 \varphi}(x - \tau_1 d)\| \le
\|x - \mathrm{prox}_{\tau_2 \varphi}(x - \tau_2 d)\|$. -/
theorem norm_sub_proximalOp_sub_smul_le
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (x d : H) :
    ‖x - proximalOp φ τ₁ (x - (τ₁ : ℝ) • d)‖ ≤ ‖x - proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)‖ := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
  have hprod := inv_mul_norm_sub_mul_norm_sub_nonpos hφ hconv hlsc hτ₁ hτ₂ x d
  by_contra! hgt
  have h1_pos : (0 : ℝ) < (τ₁ : ℝ)⁻¹ := inv_pos.2 (NNReal.coe_pos.2 hτ₁)
  have hinv_le : (τ₂ : ℝ)⁻¹ ≤ (τ₁ : ℝ)⁻¹ :=
    inv_anti₀ (NNReal.coe_pos.2 hτ₁) (NNReal.coe_le_coe.2 hτ)
  have hle1 : (τ₂ : ℝ)⁻¹ * ‖x - proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)‖ ≤
      (τ₁ : ℝ)⁻¹ * ‖x - proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)‖ :=
    mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  have hlt2 : (τ₁ : ℝ)⁻¹ * ‖x - proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)‖ <
      (τ₁ : ℝ)⁻¹ * ‖x - proximalOp φ τ₁ (x - (τ₁ : ℝ) • d)‖ :=
    mul_lt_mul_of_pos_left hgt h1_pos
  nlinarith

/-- **Beck step-size monotonicity (scaled residual direction)**: for proper, convex, lower
semicontinuous $\varphi$ and $0 < \tau_1 \le \tau_2$,
$\frac{1}{\tau_2}\|x - \mathrm{prox}_{\tau_2 \varphi}(x - \tau_2 d)\| \le
\frac{1}{\tau_1}\|x - \mathrm{prox}_{\tau_1 \varphi}(x - \tau_1 d)\|$. -/
theorem norm_sub_proximalOp_sub_smul_div_le
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (x d : H) :
    ‖x - proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)‖ / (τ₂ : ℝ) ≤
      ‖x - proximalOp φ τ₁ (x - (τ₁ : ℝ) • d)‖ / (τ₁ : ℝ) := by
  have hτ₂ : 0 < τ₂ := hτ₁.trans_le hτ
  have hprod := inv_mul_norm_sub_mul_norm_sub_nonpos hφ hconv hlsc hτ₁ hτ₂ x d
  have hle := norm_sub_proximalOp_sub_smul_le hφ hconv hlsc hτ₁ hτ x d
  rw [div_eq_inv_mul, div_eq_inv_mul]
  rcases lt_or_eq_of_le hle with hlt | heq
  · nlinarith
  · rw [← heq]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (NNReal.coe_pos.2 hτ₁) (NNReal.coe_le_coe.2 hτ))
      (norm_nonneg _)

/-- **Pure proximal step-size monotonicity (step-norm direction)**: for proper, convex, lower
semicontinuous $\varphi$ and $0 < \tau_1 \le \tau_2$,
$\|x - \mathrm{prox}_{\tau_1 \varphi}(x)\| \le \|x - \mathrm{prox}_{\tau_2 \varphi}(x)\|$. -/
theorem norm_sub_proximalOp_le
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (x : H) :
    ‖x - proximalOp φ τ₁ x‖ ≤ ‖x - proximalOp φ τ₂ x‖ := by
  simpa using norm_sub_proximalOp_sub_smul_le hφ hconv hlsc hτ₁ hτ x 0

/-- **Pure proximal step-size monotonicity (scaled residual direction)**: for proper, convex, lower
semicontinuous $\varphi$ and $0 < \tau_1 \le \tau_2$,
$\frac{1}{\tau_2}\|x - \mathrm{prox}_{\tau_2 \varphi}(x)\| \le
\frac{1}{\tau_1}\|x - \mathrm{prox}_{\tau_1 \varphi}(x)\|$. -/
theorem norm_sub_proximalOp_div_le
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (x : H) :
    ‖x - proximalOp φ τ₂ x‖ / (τ₂ : ℝ) ≤ ‖x - proximalOp φ τ₁ x‖ / (τ₁ : ℝ) := by
  simpa using norm_sub_proximalOp_sub_smul_div_le hφ hconv hlsc hτ₁ hτ x 0

end StepSizeMonotonicity

/-! ### Quadratic formula, non-vacuity, and sharpness witnesses -/

section Witnesses

private lemma isProperPotential_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H] (c : ℝ) :
    IsProperPotential (fun z : H ↦ (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma lsc_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H] (c : ℝ) :
    LowerSemicontinuous (fun z : H ↦ (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous

private lemma mem_subdifferential_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) (p : H) :
    c • p ∈ TauCeti.subdifferential (innerₗ H)
      (fun z : H ↦ (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) p := by
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z : H ↦ (c / 2) * ‖z‖ ^ 2)]
  intro y
  rw [innerₗ_apply_apply, real_inner_smul_right]
  have hid : (c / 2) * ‖y‖ ^ 2 - ((c / 2) * ‖p‖ ^ 2 + c * ⟪y - p, p⟫_ℝ) =
      (c / 2) * ‖y - p‖ ^ 2 := by
    rw [norm_sub_sq_real y p, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  linarith [show 0 ≤ (c / 2) * ‖y - p‖ ^ 2 by positivity]

private lemma proximalOp_half_mul_norm_sq_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 ≤ c) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    proximalOp (fun z : H ↦ (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) τ x =
      (1 + (τ : ℝ) * c)⁻¹ • x := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hden : (0 : ℝ) < 1 + (τ : ℝ) * c := by positivity
  set p : H := (1 + (τ : ℝ) * c)⁻¹ • x
  have heq : (τ : ℝ)⁻¹ • (x - p) = c • p := by
    dsimp only [p]
    rw [show x - (1 + (τ : ℝ) * c)⁻¹ • x = (1 - (1 + (τ : ℝ) * c)⁻¹) • x by module,
      smul_smul, smul_smul]
    congr 1
    field_simp [hτ_pos.ne', hden.ne']
    ring
  have hsub : (τ : ℝ)⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ H)
        (fun z : H ↦ (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) p :=
    heq ▸ mem_subdifferential_half_mul_norm_sq hc p
  have hmem := mem_moreauYosidaResolvent_of_mem_subdifferential hτ hsub
  have hsubsing := subsingleton_moreauYosidaResolvent
    (φ := fun z : H ↦ (((c / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) hτ
    (fun _ ↦ EReal.coe_ne_bot _)
    ((isStronglyConvexWith_half_mul_norm_sq (H := H) c).convex_epigraph hc)
    ⟨0, EReal.coe_ne_top _⟩ x
  refine proximalOp_eq_of_moreauYosidaResolvent_eq_singleton ?_
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ hsubsing hy hmem, fun h ↦ h ▸ hmem⟩

/-- Closed-form proximal operator of the quadratic potential $z \mapsto \frac{1}{2}\|z\|^2$:
$\mathrm{prox}_{\tau (\frac{1}{2}\|\cdot\|^2)}(x) = (1 + \tau)^{-1} x$ for $\tau > 0$. -/
theorem proximalOp_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    proximalOp (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) τ x =
      (1 + (τ : ℝ))⁻¹ • x := by
  simpa using proximalOp_half_mul_norm_sq_of_nonneg (H := H) zero_le_one hτ x

private lemma norm_sub_proximalOp_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    ‖x - proximalOp (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) τ x‖ =
      (1 - (1 + (τ : ℝ))⁻¹) * ‖x‖ := by
  have hnonneg : 0 ≤ 1 - (1 + (τ : ℝ))⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith [NNReal.coe_nonneg τ]))
  rw [proximalOp_half_mul_norm_sq hτ x,
    show x - (1 + (τ : ℝ))⁻¹ • x = (1 - (1 + (τ : ℝ))⁻¹) • x by module,
    norm_smul, Real.norm_of_nonneg hnonneg]

private lemma norm_sub_proximalOp_half_mul_norm_sq_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    ‖x - proximalOp (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) τ x‖ / (τ : ℝ) =
      (1 + (τ : ℝ))⁻¹ * ‖x‖ := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hden : (0 : ℝ) < 1 + (τ : ℝ) := by positivity
  rw [norm_sub_proximalOp_half_mul_norm_sq hτ x]
  field_simp [hτ_pos.ne', hden.ne']
  ring

/-- **Non-vacuity and strict step-size monotonicity witness**: on any nontrivial real inner product
space, $\varphi(z) = \frac{1}{2}\|z\|^2$ is proper, $1$-strongly convex, and lower semicontinuous,
and exhibits strict inequalities in both directions of Beck's step-size monotonicity whenever
$0 < \tau_1 < \tau_2$. -/
theorem exists_nontrivial_strict_proximal_stepSize_mono (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    let φ : H → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
    IsProperPotential φ ∧ IsStronglyConvexWith 1 φ ∧ LowerSemicontinuous φ ∧
      ∀ {τ₁ τ₂ : ℝ≥0}, 0 < τ₁ → τ₁ < τ₂ → ∃ x : H,
        ‖x - proximalOp φ τ₁ x‖ < ‖x - proximalOp φ τ₂ x‖ ∧
        ‖x - proximalOp φ τ₂ x‖ / (τ₂ : ℝ) < ‖x - proximalOp φ τ₁ x‖ / (τ₁ : ℝ) := by
  refine ⟨isProperPotential_half_mul_norm_sq 1, isStronglyConvexWith_half_mul_norm_sq 1,
    lsc_half_mul_norm_sq 1, fun {τ₁ τ₂} hτ₁ hτ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hτ₂ : 0 < τ₂ := hτ₁.trans hτ
  have h1_pos : (0 : ℝ) < 1 + (τ₁ : ℝ) := by positivity
  have hlt_add : 1 + (τ₁ : ℝ) < 1 + (τ₂ : ℝ) := by linarith [NNReal.coe_lt_coe.2 hτ]
  have hinv_lt : (1 + (τ₂ : ℝ))⁻¹ < (1 + (τ₁ : ℝ))⁻¹ := inv_strictAnti₀ h1_pos hlt_add
  refine ⟨x, ?_, ?_⟩
  · rw [norm_sub_proximalOp_half_mul_norm_sq hτ₁ x, norm_sub_proximalOp_half_mul_norm_sq hτ₂ x]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_left hinv_lt 1) hx_pos
  · rw [norm_sub_proximalOp_half_mul_norm_sq_div hτ₁ x,
      norm_sub_proximalOp_half_mul_norm_sq_div hτ₂ x]
    exact mul_lt_mul_of_pos_right hinv_lt hx_pos

/-- **Sharpness witness at $\gamma = 0$ ($\varphi \equiv 0$)**: on any nontrivial real inner
product space, the identically zero potential is proper, $0$-strongly convex, and lower
semicontinuous, yet the strongly convex proximal optimality inequality fails for every $\gamma' > 0$
and $\tau > 0$. -/
theorem exists_nontrivial_not_toReal_proximalOp_add_le_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    let φ : H → EReal := fun _ ↦ (0 : EReal)
    IsProperPotential φ ∧ IsStronglyConvexWith 0 φ ∧ LowerSemicontinuous φ ∧
      ∀ {τ : ℝ≥0} {γ' : ℝ}, 0 < τ → 0 < γ' → ∃ x y : H, φ y ≠ ⊤ ∧
        (φ y).toReal < (φ (proximalOp φ τ x)).toReal +
          (τ : ℝ)⁻¹ * ⟪x - proximalOp φ τ x, y - proximalOp φ τ x⟫_ℝ +
          (γ' / 2) * ‖y - proximalOp φ τ x‖ ^ 2 := by
  have hφ_eq : (fun _ : H ↦ (0 : EReal)) =
      fun z : H ↦ ((((0 : ℝ) / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z; simp
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    hφ_eq ▸ isStronglyConvexWith_half_mul_norm_sq 0, continuous_const.lowerSemicontinuous,
    fun {τ γ'} hτ hγ' ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hp0 : proximalOp (fun _ : H ↦ (0 : EReal)) τ 0 = 0 := by
    simpa [hφ_eq] using proximalOp_half_mul_norm_sq_of_nonneg (H := H) le_rfl hτ 0
  refine ⟨0, y, EReal.coe_ne_top _, ?_⟩
  rw [hp0, sub_zero, sub_zero, inner_zero_left, mul_zero, add_zero, EReal.toReal_zero, zero_add]
  positivity

/-- **Sharpness of the strong-convexity modulus $\gamma \ge 0$**: on any nontrivial real inner
product space, for any $0 \le \gamma < \gamma'$ and $\tau > 0$, there exists a proper,
$\gamma$-strongly convex, lower semicontinuous potential whose proximal operator violates the
strongly convex proximal optimality inequality with parameter $\gamma'$. -/
theorem exists_nontrivial_not_toReal_proximalOp_add_le (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {τ : ℝ≥0} {γ γ' : ℝ}
    (hτ : 0 < τ) (hγ : 0 ≤ γ) (hlt : γ < γ') :
    ∃ φ : H → EReal, IsProperPotential φ ∧ IsStronglyConvexWith γ φ ∧ LowerSemicontinuous φ ∧
      ∃ x y : H, φ y ≠ ⊤ ∧
        (φ y).toReal < (φ (proximalOp φ τ x)).toReal +
          (τ : ℝ)⁻¹ * ⟪x - proximalOp φ τ x, y - proximalOp φ τ x⟫_ℝ +
          (γ' / 2) * ‖y - proximalOp φ τ x‖ ^ 2 := by
  let φ : H → EReal := fun z ↦ (((γ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
  refine ⟨φ, isProperPotential_half_mul_norm_sq γ, isStronglyConvexWith_half_mul_norm_sq γ,
    lsc_half_mul_norm_sq γ, ?_⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hp0 : proximalOp φ τ 0 = 0 := by
    simpa [φ] using proximalOp_half_mul_norm_sq_of_nonneg (H := H) hγ hτ 0
  refine ⟨0, y, EReal.coe_ne_top _, ?_⟩
  rw [hp0, sub_zero, sub_zero, inner_zero_left, mul_zero, add_zero]
  simp only [φ, EReal.toReal_coe, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
  nlinarith [sq_pos_of_pos hy_pos]

/-- **Sharpness of the step-size ordering $\tau_1 \le \tau_2$ in Beck's monotonicity**: on any
nontrivial real inner product space, when $0 < \tau_2 < \tau_1$, both inequalities of Beck's
proximal-gradient step-size monotonicity fail for $\varphi(z) = \frac{1}{2}\|z\|^2$. -/
theorem exists_nontrivial_not_proximal_stepSize_mono (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {τ₁ τ₂ : ℝ≥0} (hτ₂ : 0 < τ₂) (hτ : τ₂ < τ₁) :
    ∃ φ : H → EReal, IsProperPotential φ ∧ Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} ∧
      LowerSemicontinuous φ ∧ ∃ x d : H,
        ¬ (‖x - proximalOp φ τ₁ (x - (τ₁ : ℝ) • d)‖ ≤
          ‖x - proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)‖) ∧
        ¬ (‖x - proximalOp φ τ₂ (x - (τ₂ : ℝ) • d)‖ / (τ₂ : ℝ) ≤
          ‖x - proximalOp φ τ₁ (x - (τ₁ : ℝ) • d)‖ / (τ₁ : ℝ)) := by
  let φ : H → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  have h_strict := exists_nontrivial_strict_proximal_stepSize_mono H
  obtain ⟨x, hx1, hx2⟩ := h_strict.2.2.2 hτ₂ hτ
  refine ⟨φ, h_strict.1, h_strict.2.1.convex_epigraph zero_le_one, h_strict.2.2.1, x, 0, ?_, ?_⟩
  · simpa [φ] using not_le_of_gt hx1
  · simpa [φ] using not_le_of_gt hx2

end Witnesses

end VariationalAnalysis
