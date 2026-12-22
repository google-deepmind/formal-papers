/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AsymptoticFunction
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Strongly Convex Composite Optimization, Relative Gâteaux Calculus, and Proximal Criticality

Hilbert-space composite optimization theory for minimizing $G(u) + \psi(u)$ over the effective
domain of a proper, lower semicontinuous, $\alpha$-strongly convex extended-real regularizer $\psi$
paired with a real-valued functional $G$ admitting relative Gâteaux gradients on a convex superset
$U_1 \supseteq \mathrm{dom}(\psi)$, built on `VariationalAnalysis.effectiveDomain`,
`VariationalAnalysis.IsProperPotential`, `VariationalAnalysis.proximalOp`,
`VariationalAnalysis.charIndicator`, and `TauCeti.subdifferential`:

1. **Effective domains, shifted potentials, and strong convexity**:
   `VariationalAnalysis.mem_effectiveDomain_iff_ne_top`, `VariationalAnalysis.shiftedPotential`
   ($\psi_\alpha(u) = \psi(u) - \frac{\alpha}{2}\|u\|^2$),
   `VariationalAnalysis.IsStronglyConvexPotential`, quadratic-plus-convex-plus-indicator
   constructors (`isStronglyConvexPotential_quad_add_indicator`,
   `isStronglyConvexPotential_quad_add_charIndicator`), and the Hilbert-space subdifferential shift
   identity $w \in \partial \psi(u) \iff w - \alpha u \in \partial \psi_\alpha(u)$
   (`mem_subdifferential_iff_sub_smul_mem_shiftedPotential`).
2. **Relative Gâteaux differentiability and dominated expectation interchange**:
   `HasRelGateauxDerivAt`, `HasRelGateauxGradAt`, `DifferentiableRelGateauxAt`,
   `DifferentiableRelGateauxOn`, `relGateauxGrad`, uniqueness under dense radial span
   (`HasRelGateauxGradAt.unique_of_dense`, `relGateauxGrad_eq_of_dense`), Fréchet bridges, linear
   and empirical-average calculus, and Leibniz/dominated Bochner expectation interchange
   (`hasRelGateauxGradAt_integral`).
3. **Composite optimality and proximal criticality measures**: `compositeObj`, first-order necessary
   optimality for local and global minimizers
   (`neg_mem_subdifferential_of_isLocalMinOn_compositeObj`,
   `neg_mem_subdifferential_of_isMinOn_compositeObj`), five-way proximal fixed-point equivalence
   across step sizes $\gamma > 0$, $\gamma = 1$, and $\gamma = \alpha^{-1}$
   (`composite_critical_tfae`), `compositeCriticality`, exact zero-locus stationarity
   (`compositeCriticality_eq_zero_iff`), $1$-Lipschitz gradient perturbation stability
   (`abs_compositeCriticality_sub_le`), Lipschitz/continuity transfer in $u$
   (`lipschitzOnWith_compositeCriticality`, `continuousOn_compositeCriticality`), and the rescaled
   $\alpha^{-1}$-Lipschitz proximal bound (`dist_proximalOp_shiftedPotential_inv_alpha_le`).
4. **`[Nontrivial]` separation witnesses**: positive and negative witnesses on nontrivial normed and
   Hilbert spaces for `IsStronglyConvexPotential`, `DifferentiableRelGateauxAt`, and
   `compositeCriticality`.

## Main declarations

- `VariationalAnalysis.mem_effectiveDomain_iff_ne_top`, `VariationalAnalysis.shiftedPotential`,
  `VariationalAnalysis.IsStronglyConvexPotential`,
  `VariationalAnalysis.isStronglyConvexPotential_quad_add_indicator`,
  `VariationalAnalysis.isStronglyConvexPotential_quad_add_charIndicator`,
  `VariationalAnalysis.mem_subdifferential_iff_sub_smul_mem_shiftedPotential`.
- `VariationalAnalysis.HasRelGateauxDerivAt`, `VariationalAnalysis.HasRelGateauxGradAt`,
  `VariationalAnalysis.DifferentiableRelGateauxAt`,
  `VariationalAnalysis.DifferentiableRelGateauxOn`, `VariationalAnalysis.relGateauxGrad`,
  `VariationalAnalysis.HasRelGateauxGradAt.unique_of_dense`,
  `VariationalAnalysis.relGateauxGrad_eq_of_dense`,
  `VariationalAnalysis.hasRelGateauxGradAt_fin_avg`,
  `VariationalAnalysis.hasRelGateauxGradAt_integral`.
- `VariationalAnalysis.compositeObj`,
  `VariationalAnalysis.neg_mem_subdifferential_of_isLocalMinOn_compositeObj`,
  `VariationalAnalysis.neg_mem_subdifferential_of_isMinOn_compositeObj`,
  `VariationalAnalysis.proximalOp_shiftedPotential_mem_effectiveDomain`,
  `VariationalAnalysis.neg_mem_subdifferential_iff_forall_eq_proximalOp_shiftedPotential`,
  `VariationalAnalysis.neg_mem_subdifferential_iff_exists_eq_proximalOp_shiftedPotential`,
  `VariationalAnalysis.neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_one`,
  `VariationalAnalysis.neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_inv_alpha`,
  `VariationalAnalysis.composite_critical_tfae`.
- `VariationalAnalysis.compositeCriticality`,
  `VariationalAnalysis.compositeCriticality_eq_zero_iff`,
  `VariationalAnalysis.abs_compositeCriticality_sub_le`,
  `VariationalAnalysis.lipschitzOnWith_compositeCriticality`,
  `VariationalAnalysis.continuousOn_compositeCriticality`,
  `VariationalAnalysis.dist_proximalOp_shiftedPotential_inv_alpha_le`.

## References

* Olena Melnikov, Johannes Milz, *Convergence Rates for Ensemble-Based Solutions to Optimal
  Control of Uncertain Dynamical Systems*, arXiv:2407.18182 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Effective domain bridges, shifted potentials, and strong convexity -/

section EffectiveDomainBridges

/-- Membership in `VariationalAnalysis.effectiveDomain ψ` expressed via `ψ u ≠ ⊤`. -/
theorem mem_effectiveDomain_iff_ne_top {U : Type*} {ψ : U → EReal} {u : U} :
    u ∈ effectiveDomain ψ ↔ ψ u ≠ ⊤ := mem_effectiveDomain_iff.trans lt_top_iff_ne_top

/-- The identically $+\infty$ functional has empty effective domain. -/
@[simp] theorem effectiveDomain_top {U : Type*} :
    effectiveDomain (fun _ : U ↦ (⊤ : EReal)) = ∅ := by ext u; simp

/-- The effective domain of a characteristic indicator $\delta_S$ equals $S$. -/
@[simp] theorem effectiveDomain_charIndicator {U : Type*} (S : Set U) :
    effectiveDomain (charIndicator S) = S := by
  rw [effectiveDomain_eq_setOf_ne_top, setOf_charIndicator_ne_top]

/-- Every proper extended-real potential has nonempty effective domain. -/
theorem IsProperPotential.nonempty_effectiveDomain {U : Type*} {ψ : U → EReal}
    (hψ : IsProperPotential ψ) : (effectiveDomain ψ).Nonempty :=
  let ⟨u₀, hu₀⟩ := hψ.exists_ne_top; ⟨u₀, mem_effectiveDomain_iff_ne_top.mpr hu₀⟩

/-- Any point admitting a subgradient belongs to the effective domain of $\psi$. -/
theorem mem_effectiveDomain_of_mem_subdifferential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {ψ : E → EReal} {u : E} {w : F}
    (hw : w ∈ TauCeti.subdifferential B ψ u) : u ∈ effectiveDomain ψ :=
  mem_effectiveDomain_iff_ne_top.mpr (TauCeti.ne_top_of_mem_subdifferential B hw)

end EffectiveDomainBridges

section ShiftedPotential

variable {U : Type*} [SeminormedAddCommGroup U]

/-- For $\psi : U \to \overline{\mathbb{R}}$ and $\alpha \in \mathbb{R}$ on a seminormed group $U$,
the *quadratically shifted potential* is $\psi_\alpha(u) := \psi(u) - \frac{\alpha}{2}\|u\|^2$. -/
noncomputable def shiftedPotential (ψ : U → EReal) (α : ℝ) (u : U) : EReal :=
  ψ u - ((α / 2 * ‖u‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `shiftedPotential`. -/
theorem shiftedPotential_def (ψ : U → EReal) (α : ℝ) :
    shiftedPotential ψ α = fun u ↦ ψ u - ((α / 2 * ‖u‖ ^ 2 : ℝ) : EReal) := rfl

/-- Pointwise evaluation formula for `shiftedPotential`. -/
@[simp, grind =] theorem shiftedPotential_apply (ψ : U → EReal) (α : ℝ) (u : U) :
    shiftedPotential ψ α u = ψ u - ((α / 2 * ‖u‖ ^ 2 : ℝ) : EReal) := rfl

/-- Adding back the quadratic term recovers $\psi(u)$ without finiteness guards. -/
theorem shiftedPotential_add_quad (ψ : U → EReal) (α : ℝ) (u : U) :
    shiftedPotential ψ α u + ((α / 2 * ‖u‖ ^ 2 : ℝ) : EReal) = ψ u := EReal.sub_add_cancel

/-- Reconstruction identity $\psi(u) = \psi_\alpha(u) + \frac{\alpha}{2}\|u\|^2$. -/
theorem eq_shiftedPotential_add_quad (ψ : U → EReal) (α : ℝ) (u : U) :
    ψ u = shiftedPotential ψ α u + ((α / 2 * ‖u‖ ^ 2 : ℝ) : EReal) := EReal.sub_add_cancel.symm

/-- Shifting by $\alpha = 0$ leaves $\psi$ unchanged. -/
@[simp] theorem shiftedPotential_zero (ψ : U → EReal) : shiftedPotential ψ 0 = ψ := by ext u; simp

/-- Iterated quadratic shifts add their parameters: $(\psi_\alpha)_\beta = \psi_{\alpha + \beta}$.
-/
theorem shiftedPotential_shiftedPotential (ψ : U → EReal) (α β : ℝ) :
    shiftedPotential (shiftedPotential ψ α) β = shiftedPotential ψ (α + β) := by
  ext u; simp only [shiftedPotential_apply]
  induction ψ u with
  | bot => simp [sub_eq_add_neg]
  | top => rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_sub_coe]
  | coe r => simp only [← EReal.coe_sub, EReal.coe_eq_coe_iff]; ring

/-- $\psi_\alpha(u) = -\infty$ if and only if $\psi(u) = -\infty$. -/
theorem shiftedPotential_eq_bot_iff {ψ : U → EReal} {α : ℝ} {u : U} :
    shiftedPotential ψ α u = ⊥ ↔ ψ u = ⊥ := by
  rw [shiftedPotential_apply]
  induction ψ u with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_sub]
    exact iff_of_false (EReal.coe_ne_bot _) (EReal.coe_ne_bot _)
  | top => rw [EReal.top_sub_coe]

/-- $\psi_\alpha(u) \neq -\infty$ if and only if $\psi(u) \neq -\infty$. -/
theorem shiftedPotential_ne_bot_iff {ψ : U → EReal} {α : ℝ} {u : U} :
    shiftedPotential ψ α u ≠ ⊥ ↔ ψ u ≠ ⊥ := shiftedPotential_eq_bot_iff.not

/-- $\psi_\alpha(u) = +\infty$ if and only if $\psi(u) = +\infty$. -/
theorem shiftedPotential_eq_top_iff {ψ : U → EReal} {α : ℝ} {u : U} :
    shiftedPotential ψ α u = ⊤ ↔ ψ u = ⊤ := by
  rw [shiftedPotential_apply]
  induction ψ u with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_sub]
    exact iff_of_false (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  | top => rw [EReal.top_sub_coe]

/-- $\psi_\alpha(u) \neq +\infty$ if and only if $\psi(u) \neq +\infty$. -/
theorem shiftedPotential_ne_top_iff {ψ : U → EReal} {α : ℝ} {u : U} :
    shiftedPotential ψ α u ≠ ⊤ ↔ ψ u ≠ ⊤ := shiftedPotential_eq_top_iff.not

/-- Real-value evaluation of $\psi_\alpha(u)$ when $\psi(u)$ is finite. -/
theorem toReal_shiftedPotential {ψ : U → EReal} {α : ℝ} {u : U} (hb : ψ u ≠ ⊥) (ht : ψ u ≠ ⊤) :
    (shiftedPotential ψ α u).toReal = (ψ u).toReal - α / 2 * ‖u‖ ^ 2 := by
  rw [shiftedPotential_apply]; conv_lhs => rw [← EReal.coe_toReal ht hb]
  rw [← EReal.coe_sub, EReal.toReal_coe]

/-- Shifting by a quadratic term preserves the effective domain:
$\mathrm{dom}(\psi_\alpha) = \mathrm{dom}(\psi)$. -/
@[simp] theorem effectiveDomain_shiftedPotential (ψ : U → EReal) (α : ℝ) :
    effectiveDomain (shiftedPotential ψ α) = effectiveDomain ψ :=
  Set.ext fun _ ↦ by simp only [mem_effectiveDomain_iff_ne_top, shiftedPotential_ne_top_iff]

/-- Properness is invariant under quadratic shifting: $\psi_\alpha$ is proper iff $\psi$ is. -/
theorem isProperPotential_shiftedPotential_iff {ψ : U → EReal} {α : ℝ} :
    IsProperPotential (shiftedPotential ψ α) ↔ IsProperPotential ψ := by
  simp only [isProperPotential_iff, shiftedPotential_ne_bot_iff, shiftedPotential_ne_top_iff]

private lemma lowerSemicontinuous_shiftedPotential_of_lsc {ψ : U → EReal} (α : ℝ)
    (hψ : LowerSemicontinuous ψ) : LowerSemicontinuous (shiftedPotential ψ α) := by
  have hcont : Continuous (fun u : U ↦ ((-(α / 2 * ‖u‖ ^ 2) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)
  have heq : shiftedPotential ψ α = fun u ↦ ψ u + ((-(α / 2 * ‖u‖ ^ 2) : ℝ) : EReal) := by
    ext u; rw [shiftedPotential_apply, sub_eq_add_neg, EReal.coe_neg]
  rw [heq]
  exact hψ.add' hcont.lowerSemicontinuous fun u ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

/-- Lower semicontinuity is invariant under quadratic shifting: $\psi_\alpha$ is lower
semicontinuous if and only if $\psi$ is lower semicontinuous. -/
theorem lowerSemicontinuous_shiftedPotential_iff {ψ : U → EReal} {α : ℝ} :
    LowerSemicontinuous (shiftedPotential ψ α) ↔ LowerSemicontinuous ψ := by
  refine ⟨fun h ↦ ?_, lowerSemicontinuous_shiftedPotential_of_lsc α⟩
  have h' := lowerSemicontinuous_shiftedPotential_of_lsc (-α) h
  rwa [shiftedPotential_shiftedPotential, add_neg_cancel, shiftedPotential_zero] at h'

/-- Pointwise simplification of the shifted potential of
$u \mapsto (\frac{\alpha}{2}\|u\|^2 + f(u)) + \delta_S(u)$ to $f(u) + \delta_S(u)$. -/
theorem shiftedPotential_quad_add_indicator (S : Set U) (f : U → ℝ) (α : ℝ) (u : U) :
    shiftedPotential (fun z ↦ ((α / 2 * ‖z‖ ^ 2 + f z : ℝ) : EReal) + charIndicator S z) α u =
      (f u : EReal) + charIndicator S u := by
  rw [shiftedPotential_apply]
  by_cases hu : u ∈ S
  · rw [charIndicator_of_mem hu, add_zero, add_zero, ← EReal.coe_sub]; congr 1; ring
  · rw [charIndicator_of_notMem hu, EReal.coe_add_top, EReal.coe_add_top, EReal.top_sub_coe]

/-- The effective domain of $u \mapsto (\frac{\alpha}{2}\|u\|^2 + f(u)) + \delta_S(u)$ equals $S$.
-/
theorem effectiveDomain_quad_add_indicator (S : Set U) (f : U → ℝ) (α : ℝ) :
    effectiveDomain
      (fun z ↦ ((α / 2 * ‖z‖ ^ 2 + f z : ℝ) : EReal) + charIndicator S z) = S := by
  ext u; rw [mem_effectiveDomain_iff_ne_top]
  by_cases hu : u ∈ S
  · rw [charIndicator_of_mem hu, add_zero]
    exact ⟨fun _ ↦ hu, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [charIndicator_of_notMem hu, EReal.coe_add_top]; simp [hu]

/-- Properness characterization for $u \mapsto (\frac{\alpha}{2}\|u\|^2 + f(u)) + \delta_S(u)$. -/
theorem isProperPotential_quad_add_indicator_iff (S : Set U) (f : U → ℝ) (α : ℝ) :
    IsProperPotential (fun z ↦ ((α / 2 * ‖z‖ ^ 2 + f z : ℝ) : EReal) + charIndicator S z) ↔
      S.Nonempty := by
  rw [isProperPotential_iff]
  have hbot : ∀ z : U,
      ((α / 2 * ‖z‖ ^ 2 + f z : ℝ) : EReal) + charIndicator S z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, charIndicator_ne_bot S z⟩
  have hdom : (∃ z₀ : U, ((α / 2 * ‖z₀‖ ^ 2 + f z₀ : ℝ) : EReal) + charIndicator S z₀ ≠ ⊤) ↔
      S.Nonempty := by
    nth_rw 2 [← effectiveDomain_quad_add_indicator S f α]
    rw [Set.nonempty_def]
    simp only [mem_effectiveDomain_iff_ne_top]
  exact ⟨fun h ↦ hdom.mp h.2, fun h ↦ ⟨hbot, hdom.mpr h⟩⟩

/-- Lower semicontinuity of $u \mapsto (\frac{\alpha}{2}\|u\|^2 + f(u)) + \delta_S(u)$ when $S$ is
closed and $f$ is continuous on $S$. -/
theorem lowerSemicontinuous_quad_add_indicator {S : Set U} {f : U → ℝ} (α : ℝ)
    (hS : IsClosed S) (hf : ContinuousOn f S) :
    LowerSemicontinuous
      (fun z ↦ ((α / 2 * ‖z‖ ^ 2 + f z : ℝ) : EReal) + charIndicator S z) := by
  rw [← lowerSemicontinuous_shiftedPotential_iff (α := α)]
  have heq : shiftedPotential
      (fun z ↦ ((α / 2 * ‖z‖ ^ 2 + f z : ℝ) : EReal) + charIndicator S z) α =
        fun u ↦ (f u : EReal) + charIndicator S u :=
    funext (shiftedPotential_quad_add_indicator S f α)
  rw [heq, lowerSemicontinuous_iff_isClosed_preimage]; intro y
  induction y with
  | bot => convert isClosed_empty using 1; ext u; by_cases hu : u ∈ S <;> simp [hu]
  | top => convert isClosed_univ using 1; ext u; simp
  | coe r =>
    have hset : (fun u ↦ (f u : EReal) + charIndicator S u) ⁻¹' Iic (r : EReal) =
        S ∩ f ⁻¹' Iic r := by ext u; by_cases hu : u ∈ S <;> simp [hu]
    rw [hset]; exact hf.preimage_isClosed_of_isClosed hS isClosed_Iic

end ShiftedPotential

section StronglyConvexPotential

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]

/-- An extended-real functional $\psi : U \to \overline{\mathbb{R}}$ on a real seminormed space $U$
is a *strongly convex potential with parameter $\alpha$* if $\alpha > 0$, $\psi$ never takes the
value $-\infty$, and the quadratically shifted potential $\psi_\alpha(u) = \psi(u) -
\frac{\alpha}{2}\|u\|^2$ has convex real epigraph in $U \times \mathbb{R}$. -/
def IsStronglyConvexPotential (ψ : U → EReal) (α : ℝ) : Prop :=
  0 < α ∧ (∀ u, ψ u ≠ ⊥) ∧ Convex ℝ {q : U × ℝ | shiftedPotential ψ α q.1 ≤ q.2}

/-- Definitional unfolding of `IsStronglyConvexPotential`. -/
theorem isStronglyConvexPotential_def (ψ : U → EReal) (α : ℝ) :
    IsStronglyConvexPotential ψ α =
      (0 < α ∧ (∀ u, ψ u ≠ ⊥) ∧ Convex ℝ {q : U × ℝ | shiftedPotential ψ α q.1 ≤ q.2}) := rfl

/-- Characterization of `IsStronglyConvexPotential` in simp-normal form. -/
@[simp, grind =] theorem isStronglyConvexPotential_iff {ψ : U → EReal} {α : ℝ} :
    IsStronglyConvexPotential ψ α ↔
      0 < α ∧ (∀ u, ψ u ≠ ⊥) ∧
        Convex ℝ {q : U × ℝ | ψ q.1 - ((α / 2 * ‖q.1‖ ^ 2 : ℝ) : EReal) ≤ q.2} := Iff.rfl

/-- Strong convexity parameter positivity $\alpha > 0$. -/
theorem IsStronglyConvexPotential.alpha_pos {ψ : U → EReal} {α : ℝ}
    (h : IsStronglyConvexPotential ψ α) : 0 < α := h.1

/-- A strongly convex potential never takes the value $-\infty$. -/
theorem IsStronglyConvexPotential.ne_bot {ψ : U → EReal} {α : ℝ}
    (h : IsStronglyConvexPotential ψ α) (u : U) : ψ u ≠ ⊥ := h.2.1 u

/-- The shifted potential $\psi_\alpha$ of a strongly convex potential never takes $-\infty$. -/
theorem IsStronglyConvexPotential.shiftedPotential_ne_bot {ψ : U → EReal} {α : ℝ}
    (h : IsStronglyConvexPotential ψ α) (u : U) : shiftedPotential ψ α u ≠ ⊥ :=
  shiftedPotential_ne_bot_iff.mpr (h.ne_bot u)

/-- Convexity of the real epigraph of $\psi_\alpha$. -/
theorem IsStronglyConvexPotential.convex_epigraph_shiftedPotential {ψ : U → EReal} {α : ℝ}
    (h : IsStronglyConvexPotential ψ α) :
    Convex ℝ {q : U × ℝ | shiftedPotential ψ α q.1 ≤ q.2} := h.2.2

private lemma norm_comb_sq_le (u₁ u₂ : U) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • u₁ + b • u₂‖ ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
  have htri : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
      a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by
    linear_combination (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) * hab.symm
  nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖), mul_nonneg ha hb]

private lemma convex_epigraph_shiftedPotential_of_le {ψ : U → EReal} {μ α : ℝ} (hμα : μ ≤ α)
    (hbot : ∀ u, ψ u ≠ ⊥) (hconv : Convex ℝ {q : U × ℝ | shiftedPotential ψ α q.1 ≤ q.2}) :
    Convex ℝ {q : U × ℝ | shiftedPotential ψ μ q.1 ≤ q.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, shiftedPotential_apply] at hp hq ⊢
  set δ : ℝ := α - μ; have hδ : 0 ≤ δ := sub_nonneg.mpr hμα
  have hshift (z : U) (r : ℝ) (hz : ψ z - ((μ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) ≤ r) :
      shiftedPotential ψ α z ≤ ((r - δ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
    rw [shiftedPotential_apply]
    induction hψz : ψ z with
    | bot => exact absurd hψz (hbot z)
    | top =>
      rw [hψz, EReal.top_sub_coe] at hz; exact absurd (top_le_iff.mp hz) (EReal.coe_ne_top _)
    | coe s =>
      rw [hψz, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; dsimp only [δ]; linarith
  have hcomb := hconv (x := (p.1, p.2 - δ / 2 * ‖p.1‖ ^ 2))
    (y := (q.1, q.2 - δ / 2 * ‖q.1‖ ^ 2)) (hshift p.1 p.2 hp) (hshift q.1 q.2 hq) ha hb hab
  simp only [Set.mem_ofPred_eq, shiftedPotential_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hcomb ⊢
  have hqnorm := mul_le_mul_of_nonneg_left (norm_comb_sq_le p.1 q.1 ha hb hab)
    (show 0 ≤ δ / 2 by positivity)
  induction hψm : ψ (a • p.1 + b • q.1) with
  | bot => exact absurd hψm (hbot _)
  | top =>
    rw [hψm, EReal.top_sub_coe] at hcomb; exact absurd (top_le_iff.mp hcomb) (EReal.coe_ne_top _)
  | coe s =>
    rw [hψm, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hcomb
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; dsimp only [δ] at hcomb hqnorm; linarith

/-- Monotonicity of strong convexity in the parameter: if $0 < \mu \le \alpha$ and $\psi$ is
$\alpha$-strongly convex, then $\psi$ is $\mu$-strongly convex. -/
theorem IsStronglyConvexPotential.mono {ψ : U → EReal} {μ α : ℝ} (hμ : 0 < μ) (hμα : μ ≤ α)
    (h : IsStronglyConvexPotential ψ α) : IsStronglyConvexPotential ψ μ :=
  ⟨hμ, h.ne_bot, convex_epigraph_shiftedPotential_of_le hμα h.ne_bot
    h.convex_epigraph_shiftedPotential⟩

/-- Every strongly convex extended-real potential has convex real epigraph. -/
theorem IsStronglyConvexPotential.convex_epigraph {ψ : U → EReal} {α : ℝ}
    (h : IsStronglyConvexPotential ψ α) : Convex ℝ {q : U × ℝ | ψ q.1 ≤ q.2} := by
  simpa only [shiftedPotential_zero] using
    convex_epigraph_shiftedPotential_of_le h.alpha_pos.le h.ne_bot
      h.convex_epigraph_shiftedPotential

/-- Every strongly convex extended-real potential has convex effective domain. -/
theorem IsStronglyConvexPotential.convex_effectiveDomain {ψ : U → EReal} {α : ℝ}
    (h : IsStronglyConvexPotential ψ α) : Convex ℝ (effectiveDomain ψ) :=
  effectiveDomain_eq_setOf_ne_top ψ ▸ TauCeti.convex_setOf_ne_top h.convex_epigraph

/-- **Quadratic-plus-convex-plus-indicator strong convexity constructor**: if $\alpha > 0$ and
$f : U \to \mathbb{R}$ is convex on a convex set $S \subseteq U$, then
$u \mapsto (\frac{\alpha}{2}\|u\|^2 + f(u)) + \delta_S(u)$ is a strongly convex potential with
parameter $\alpha$. -/
theorem isStronglyConvexPotential_quad_add_indicator {S : Set U} {f : U → ℝ} {α : ℝ}
    (hα : 0 < α) (hf : ConvexOn ℝ S f) :
    IsStronglyConvexPotential
      (fun u ↦ ((α / 2 * ‖u‖ ^ 2 + f u : ℝ) : EReal) + charIndicator S u) α := by
  classical
  refine ⟨hα, fun u ↦ EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, charIndicator_ne_bot S u⟩, ?_⟩
  have hconv_ite := (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := S) (u := f)).mp hf
  convert hconv_ite using 1; ext ⟨u, r⟩
  change shiftedPotential (fun z ↦ ((α / 2 * ‖z‖ ^ 2 + f z : ℝ) : EReal) + charIndicator S z)
    α u ≤ r ↔ _
  rw [shiftedPotential_quad_add_indicator]
  by_cases hu : u ∈ S <;> simp [hu]

/-- **Quadratic-plus-indicator strong convexity constructor** ($f = 0$ specialization): if
$\alpha > 0$ and $S \subseteq U$ is convex, then $u \mapsto \frac{\alpha}{2}\|u\|^2 + \delta_S(u)$
is a strongly convex potential with parameter $\alpha$. -/
theorem isStronglyConvexPotential_quad_add_charIndicator {S : Set U} {α : ℝ}
    (hα : 0 < α) (hS : Convex ℝ S) :
    IsStronglyConvexPotential (fun u ↦ ((α / 2 * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator S u) α := by
  simpa only [add_zero] using
    isStronglyConvexPotential_quad_add_indicator hα (convexOn_const (0 : ℝ) hS)

end StronglyConvexPotential

section SubdifferentialShift

variable {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- **Exact Hilbert-space subdifferential shift identity**: for any $\alpha$-strongly convex
potential $\psi : U \to \overline{\mathbb{R}}$ on a real inner product space $U$ and all
$u, w \in U$, $w \in \partial \psi(u) \iff w - \alpha u \in \partial \psi_\alpha(u)$. -/
theorem mem_subdifferential_iff_sub_smul_mem_shiftedPotential {ψ : U → EReal} {α : ℝ}
    (hψ : IsStronglyConvexPotential ψ α) (u w : U) :
    w ∈ TauCeti.subdifferential (innerₗ U) ψ u ↔
      w - α • u ∈ TauCeti.subdifferential (innerₗ U) (shiftedPotential ψ α) u := by
  rcases eq_or_ne (ψ u) ⊤ with hu_top | hu_top
  · have hsh_top : shiftedPotential ψ α u = ⊤ := shiftedPotential_eq_top_iff.mpr hu_top
    rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ U) hu_top,
      TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ U) hsh_top]
    simp
  have hsh_top : shiftedPotential ψ α u ≠ ⊤ := shiftedPotential_ne_top_iff.mpr hu_top
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ U) hψ.ne_bot hu_top,
    TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ U)
      hψ.shiftedPotential_ne_bot hsh_top]
  refine ⟨fun hw v hv_sh ↦ ?_, fun hw v hv ↦ ?_⟩
  · have hv : ψ v ≠ ⊤ := shiftedPotential_ne_top_iff.mp hv_sh
    have hconv_on := TauCeti.convexOn_toReal hψ.convex_epigraph_shiftedPotential
      hψ.shiftedPotential_ne_bot
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (shiftedPotential ψ α u).toReal + (innerₗ U (v - u)) (w - α • u) -
          t * (α / 2 * ‖v - u‖ ^ 2) ≤ (shiftedPotential ψ α v).toReal := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      set vt : U := (1 - t) • u + t • v; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
      have hvt_sh : shiftedPotential ψ α vt ≠ ⊤ :=
        hconv_on.1 hsh_top hv_sh h1t ht.1.le (sub_add_cancel 1 t)
      have hvt : ψ vt ≠ ⊤ := shiftedPotential_ne_top_iff.mp hvt_sh
      have hcomb := hconv_on.2 hsh_top hv_sh h1t ht.1.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hcomb
      have hsub := hw vt hvt
      rw [show vt - u = t • (v - u) by dsimp only [vt]; module,
        innerₗ_apply_apply, real_inner_smul_left] at hsub
      have hnorm : ‖vt‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * ⟪v - u, u⟫_ℝ + t ^ 2 * ‖v - u‖ ^ 2 := by
        rw [show vt = u + t • (v - u) by dsimp only [vt]; module,
          norm_add_sq_real u (t • (v - u)), real_inner_smul_right,
          real_inner_comm u (v - u), norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow]
        ring
      rw [toReal_shiftedPotential (hψ.ne_bot vt) hvt,
        toReal_shiftedPotential (hψ.ne_bot u) hu_top,
        toReal_shiftedPotential (hψ.ne_bot v) hv, hnorm] at hcomb
      rw [toReal_shiftedPotential (hψ.ne_bot u) hu_top,
        toReal_shiftedPotential (hψ.ne_bot v) hv, innerₗ_apply_apply,
        inner_sub_right, real_inner_smul_right]
      have hmul : t * ((ψ u).toReal - α / 2 * ‖u‖ ^ 2 + (⟪v - u, w⟫_ℝ - α * ⟪v - u, u⟫_ℝ) -
          t * (α / 2 * ‖v - u‖ ^ 2)) ≤ t * ((ψ v).toReal - α / 2 * ‖v‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left hmul ht.1
    have hlim : Tendsto (fun t : ℝ ↦ (shiftedPotential ψ α u).toReal +
        (innerₗ U (v - u)) (w - α • u) - t * (α / 2 * ‖v - u‖ ^ 2)) (𝓝[>] (0 : ℝ))
        (𝓝 ((shiftedPotential ψ α u).toReal + (innerₗ U (v - u)) (w - α • u) -
          0 * (α / 2 * ‖v - u‖ ^ 2))) := (by fun_prop : Continuous _).continuousWithinAt
    simpa using le_of_tendsto hlim hev
  · have hineq := hw v (shiftedPotential_ne_top_iff.mpr hv)
    rw [toReal_shiftedPotential (hψ.ne_bot u) hu_top,
      toReal_shiftedPotential (hψ.ne_bot v) hv, innerₗ_apply_apply,
      inner_sub_right, real_inner_smul_right] at hineq
    rw [innerₗ_apply_apply]
    have hnorm : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪v - u, u⟫_ℝ + ‖v - u‖ ^ 2 := by
      conv_lhs => rw [show v = u + (v - u) by abel]
      rw [norm_add_sq_real u (v - u), real_inner_comm u (v - u)]
    have hα_nn : 0 ≤ α / 2 * ‖v - u‖ ^ 2 := by have := hψ.alpha_pos; positivity
    rw [hnorm] at hineq; linarith

/-- Strong paraboloid subgradient inequality for an $\alpha$-strongly convex potential $\psi$:
whenever $w \in \partial \psi(u)$ and $v \in \mathrm{dom}(\psi)$,
$\mathrm{re}(\psi(u)) + \langle v - u, w \rangle + \frac{\alpha}{2}\|v - u\|^2 \le
\mathrm{re}(\psi(v))$. -/
theorem IsStronglyConvexPotential.toReal_add_inner_add_sq_le {ψ : U → EReal} {α : ℝ}
    (hψ : IsStronglyConvexPotential ψ α) {u v w : U}
    (hw : w ∈ TauCeti.subdifferential (innerₗ U) ψ u) (hv : v ∈ effectiveDomain ψ) :
    (ψ u).toReal + ⟪v - u, w⟫_ℝ + α / 2 * ‖v - u‖ ^ 2 ≤ (ψ v).toReal := by
  have hu : ψ u ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ U) hw
  have hv_top : ψ v ≠ ⊤ := mem_effectiveDomain_iff_ne_top.mp hv
  have hw_sh := (mem_subdifferential_iff_sub_smul_mem_shiftedPotential hψ u w).mp hw
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ U) hw_sh
    (shiftedPotential_ne_top_iff.mpr hv_top)
  rw [toReal_shiftedPotential (hψ.ne_bot u) hu, toReal_shiftedPotential (hψ.ne_bot v) hv_top,
    innerₗ_apply_apply, inner_sub_right, real_inner_smul_right] at hineq
  have hnorm : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪v - u, u⟫_ℝ + ‖v - u‖ ^ 2 := by
    conv_lhs => rw [show v = u + (v - u) by abel]
    rw [norm_add_sq_real u (v - u), real_inner_comm u (v - u)]
  rw [hnorm] at hineq; linarith

end SubdifferentialShift

/-! ### Relative Gâteaux differentiability on convex subsets of Hilbert spaces -/

section RelGateauxDefs

/-- A functional $G : U \to \mathbb{R}$ on a real seminormed space $U$ *has relative Gâteaux
derivative $L \in U^*$ relative to $U_1 \subseteq U$ at $v \in U$* if along every radial direction
$h \in U$ with $v + \lambda h \in U_1$ for some $\lambda > 0$, the right-sided directional
difference quotient $t^{-1}(G(v + t h) - G(v))$ converges to $L(h)$ as $t \to 0^+$. -/
def HasRelGateauxDerivAt {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (G : U → ℝ) (U₁ : Set U) (L : U →L[ℝ] ℝ) (v : U) : Prop :=
  ∀ h : U, (∃ lam > (0 : ℝ), v + lam • h ∈ U₁) →
    Tendsto (fun t : ℝ ↦ t⁻¹ * (G (v + t • h) - G v)) (𝓝[>] 0) (𝓝 (L h))

/-- Definitional unfolding of `HasRelGateauxDerivAt`. -/
theorem hasRelGateauxDerivAt_def {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (G : U → ℝ) (U₁ : Set U) (L : U →L[ℝ] ℝ) (v : U) :
    HasRelGateauxDerivAt G U₁ L v =
      (∀ h : U, (∃ lam > (0 : ℝ), v + lam • h ∈ U₁) →
        Tendsto (fun t : ℝ ↦ t⁻¹ * (G (v + t • h) - G v)) (𝓝[>] 0) (𝓝 (L h))) := rfl

/-- Characterization of `HasRelGateauxDerivAt`. -/
@[simp, grind =] theorem hasRelGateauxDerivAt_iff {U : Type*} [SeminormedAddCommGroup U]
    [NormedSpace ℝ U] {G : U → ℝ} {U₁ : Set U} {L : U →L[ℝ] ℝ} {v : U} :
    HasRelGateauxDerivAt G U₁ L v ↔
      ∀ h : U, (∃ lam : ℝ, 0 < lam ∧ v + lam • h ∈ U₁) →
        Tendsto (fun t : ℝ ↦ t⁻¹ * (G (v + t • h) - G v)) (𝓝[>] 0) (𝓝 (L h)) := Iff.rfl

variable {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- On a real inner product space $U$, $G : U \to \mathbb{R}$ *has relative Gâteaux gradient
$g \in U$ relative to $U_1$ at $v$* if it has relative Gâteaux derivative $h \mapsto
\langle g, h \rangle$ relative to $U_1$ at $v$. -/
def HasRelGateauxGradAt (G : U → ℝ) (U₁ : Set U) (g : U) (v : U) : Prop :=
  HasRelGateauxDerivAt G U₁ (innerSL ℝ g) v

/-- Definitional unfolding of `HasRelGateauxGradAt`. -/
theorem hasRelGateauxGradAt_def (G : U → ℝ) (U₁ : Set U) (g : U) (v : U) :
    HasRelGateauxGradAt G U₁ g v = HasRelGateauxDerivAt G U₁ (innerSL ℝ g) v := rfl

/-- Equivalence between `HasRelGateauxGradAt` and `HasRelGateauxDerivAt` with `innerSL ℝ g`. -/
theorem hasRelGateauxGradAt_eq_hasRelGateauxDerivAt {G : U → ℝ} {U₁ : Set U} {g v : U} :
    HasRelGateauxGradAt G U₁ g v ↔ HasRelGateauxDerivAt G U₁ (innerSL ℝ g) v := Iff.rfl

/-- Characterization of `HasRelGateauxGradAt` via right-sided directional limits. -/
@[simp, grind =] theorem hasRelGateauxGradAt_iff {G : U → ℝ} {U₁ : Set U} {g v : U} :
    HasRelGateauxGradAt G U₁ g v ↔
      ∀ h : U, (∃ lam : ℝ, 0 < lam ∧ v + lam • h ∈ U₁) →
        Tendsto (fun t : ℝ ↦ t⁻¹ * (G (v + t • h) - G v)) (𝓝[>] 0) (𝓝 ⟪g, h⟫_ℝ) := Iff.rfl

/-- $G : U \to \mathbb{R}$ is *relatively Gâteaux differentiable relative to $U_1$ at $v$* if it
admits a relative Gâteaux gradient $g \in U$ relative to $U_1$ at $v$. -/
def DifferentiableRelGateauxAt (G : U → ℝ) (U₁ : Set U) (v : U) : Prop :=
  ∃ g : U, HasRelGateauxGradAt G U₁ g v

/-- Definitional unfolding of `DifferentiableRelGateauxAt`. -/
theorem differentiableRelGateauxAt_def (G : U → ℝ) (U₁ : Set U) (v : U) :
    DifferentiableRelGateauxAt G U₁ v = (∃ g : U, HasRelGateauxGradAt G U₁ g v) := rfl

/-- Existential characterization of `DifferentiableRelGateauxAt`. -/
@[grind =] theorem differentiableRelGateauxAt_exists {G : U → ℝ} {U₁ : Set U} {v : U} :
    DifferentiableRelGateauxAt G U₁ v ↔ ∃ g : U, HasRelGateauxGradAt G U₁ g v := Iff.rfl

/-- $G : U \to \mathbb{R}$ is *relatively Gâteaux differentiable on $U_2$ relative to $U_1$* if it
is relatively Gâteaux differentiable relative to $U_1$ at every $v \in U_2$. -/
def DifferentiableRelGateauxOn (G : U → ℝ) (U₁ U₂ : Set U) : Prop :=
  ∀ v ∈ U₂, DifferentiableRelGateauxAt G U₁ v

/-- Definitional unfolding of `DifferentiableRelGateauxOn`. -/
theorem differentiableRelGateauxOn_def (G : U → ℝ) (U₁ U₂ : Set U) :
    DifferentiableRelGateauxOn G U₁ U₂ = (∀ v ∈ U₂, DifferentiableRelGateauxAt G U₁ v) := rfl

/-- Pointwise characterization of `DifferentiableRelGateauxOn`. -/
@[simp, grind =] theorem differentiableRelGateauxOn_forall {G : U → ℝ} {U₁ U₂ : Set U} :
    DifferentiableRelGateauxOn G U₁ U₂ ↔ ∀ v ∈ U₂, DifferentiableRelGateauxAt G U₁ v := Iff.rfl

/-- Selected relative Gâteaux gradient $\nabla_{U_1} G(v) \in U$, returning a witness of
`DifferentiableRelGateauxAt G U₁ v` when one exists and $0$ otherwise. -/
noncomputable def relGateauxGrad (G : U → ℝ) (U₁ : Set U) (v : U) : U := by
  classical exact if h : DifferentiableRelGateauxAt G U₁ v then h.choose else 0

/-- Definitional unfolding of `relGateauxGrad`. -/
theorem relGateauxGrad_def (G : U → ℝ) (U₁ : Set U) (v : U) :
    relGateauxGrad G U₁ v =
      (by classical exact if h : DifferentiableRelGateauxAt G U₁ v then h.choose else 0) := rfl

/-- When $G$ is relatively Gâteaux differentiable relative to $U_1$ at $v$, `relGateauxGrad G U₁ v`
is a relative Gâteaux gradient of $G$ relative to $U_1$ at $v$. -/
theorem hasRelGateauxGradAt_relGateauxGrad {G : U → ℝ} {U₁ : Set U} {v : U}
    (h : DifferentiableRelGateauxAt G U₁ v) :
    HasRelGateauxGradAt G U₁ (relGateauxGrad G U₁ v) v := by
  rw [relGateauxGrad_def]; classical simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- Outside the relative Gâteaux differentiability locus, `relGateauxGrad` returns $0$. -/
theorem relGateauxGrad_of_not_differentiableRelGateauxAt {G : U → ℝ} {U₁ : Set U} {v : U}
    (h : ¬ DifferentiableRelGateauxAt G U₁ v) : relGateauxGrad G U₁ v = 0 := by
  rw [relGateauxGrad_def]; classical simp [h]

end RelGateauxDefs

section RelGateauxUniquenessAndCalculus

/-- Shrinking the reference domain $U_1' \subseteq U_1$ preserves `HasRelGateauxDerivAt`. -/
theorem HasRelGateauxDerivAt.mono_set {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {G : U → ℝ} {U₁ U₁' : Set U} {L : U →L[ℝ] ℝ} {v : U}
    (h : HasRelGateauxDerivAt G U₁ L v) (hsub : U₁' ⊆ U₁) :
    HasRelGateauxDerivAt G U₁' L v := fun d ⟨lam, hlam, hmem⟩ ↦ h d ⟨lam, hlam, hsub hmem⟩

/-- Shrinking the reference domain $U_1' \subseteq U_1$ preserves `HasRelGateauxGradAt`. -/
theorem HasRelGateauxGradAt.mono_set {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]
    {G : U → ℝ} {U₁ U₁' : Set U} {g v : U}
    (h : HasRelGateauxGradAt G U₁ g v) (hsub : U₁' ⊆ U₁) :
    HasRelGateauxGradAt G U₁' g v := HasRelGateauxDerivAt.mono_set h hsub

/-- **Uniqueness of relative Gâteaux derivatives under dense radial span**: if the $\mathbb{R}$-span
of $\{h \in U \mid \exists \lambda > 0,\ v + \lambda h \in U_1\}$ is dense in $U$, then any two
relative Gâteaux derivatives of $G$ relative to $U_1$ at $v$ coincide. -/
theorem HasRelGateauxDerivAt.unique_of_dense {U : Type*} [SeminormedAddCommGroup U]
    [NormedSpace ℝ U] {G : U → ℝ} {U₁ : Set U} {L₁ L₂ : U →L[ℝ] ℝ} {v : U}
    (hdense : Dense (Submodule.span ℝ {h : U | ∃ lam > (0 : ℝ), v + lam • h ∈ U₁} : Set U))
    (h₁ : HasRelGateauxDerivAt G U₁ L₁ v) (h₂ : HasRelGateauxDerivAt G U₁ L₂ v) :
    L₁ = L₂ := by
  set R : Set U := {h : U | ∃ lam > (0 : ℝ), v + lam • h ∈ U₁}
  have hker : Submodule.span ℝ R ≤ LinearMap.ker (L₁ - L₂).toLinearMap :=
    Submodule.span_le.mpr fun h hh ↦ sub_eq_zero.mpr (tendsto_nhds_unique (h₁ h hh) (h₂ h hh))
  have hzero : ⇑(L₁ - L₂) = 0 := Continuous.ext_on hdense (L₁ - L₂).continuous continuous_zero
    fun x hx ↦ hker hx
  ext x; exact sub_eq_zero.mp (congrFun hzero x)

/-- **Uniqueness of relative Gâteaux gradients under dense radial span**: on a normed real inner
product space $U$, if the $\mathbb{R}$-span of $\{h \in U \mid \exists \lambda > 0,\ v + \lambda h
\in U_1\}$ is dense in $U$, then any two relative Gâteaux gradients of $G$ relative to $U_1$ at $v$
are equal. -/
theorem HasRelGateauxGradAt.unique_of_dense {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {G : U → ℝ} {U₁ : Set U} {g₁ g₂ v : U}
    (hdense : Dense (Submodule.span ℝ {h : U | ∃ lam > (0 : ℝ), v + lam • h ∈ U₁} : Set U))
    (h₁ : HasRelGateauxGradAt G U₁ g₁ v) (h₂ : HasRelGateauxGradAt G U₁ g₂ v) :
    g₁ = g₂ := by
  have hL := HasRelGateauxDerivAt.unique_of_dense hdense h₁ h₂
  refine ext_inner_right ℝ fun u ↦ ?_
  simpa only [innerSL_apply_apply] using DFunLike.congr_fun hL u

/-- Under dense radial span at $v$, `relGateauxGrad G U₁ v` equals any relative Gâteaux gradient
$g$ of $G$ relative to $U_1$ at $v$. -/
theorem relGateauxGrad_eq_of_dense {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {G : U → ℝ} {U₁ : Set U} {g v : U}
    (hdense : Dense (Submodule.span ℝ {h : U | ∃ lam > (0 : ℝ), v + lam • h ∈ U₁} : Set U))
    (hg : HasRelGateauxGradAt G U₁ g v) :
    relGateauxGrad G U₁ v = g :=
  (hasRelGateauxGradAt_relGateauxGrad ⟨g, hg⟩).unique_of_dense hdense hg

/-- At any interior point $v \in \mathrm{int}(U_1)$, every $h \in U$ is radial and the radial span
is dense in $U$. -/
theorem dense_span_radial_of_mem_interior {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {U₁ : Set U} {v : U} (hv : v ∈ interior U₁) :
    Dense (Submodule.span ℝ {h : U | ∃ lam > (0 : ℝ), v + lam • h ∈ U₁} : Set U) := by
  have huniv : {h : U | ∃ lam > (0 : ℝ), v + lam • h ∈ U₁} = Set.univ := by
    ext h; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hcont : Continuous (fun t : ℝ ↦ v + t • h) := by fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), v + t • h ∈ U₁ :=
      ((hcont.tendsto' 0 v (by simp)).mono_left nhdsWithin_le_nhds)
        (mem_interior_iff_mem_nhds.mp hv)
    obtain ⟨lam, hmem, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨lam, hpos, hmem⟩
  rw [huniv, Submodule.span_univ, Submodule.top_coe]; exact dense_univ

/-- Fréchet differentiability within a convex set $U_1$ at $v \in U_1$ implies relative Gâteaux
differentiability relative to $U_1$ at $v$. -/
theorem hasRelGateauxDerivAt_of_hasFDerivWithinAt {U : Type*} [SeminormedAddCommGroup U]
    [NormedSpace ℝ U] {G : U → ℝ} {U₁ : Set U} {L : U →L[ℝ] ℝ} {v : U}
    (hU₁ : Convex ℝ U₁) (hv : v ∈ U₁) (hd : HasFDerivWithinAt G L U₁ v) :
    HasRelGateauxDerivAt G U₁ L v := by
  intro h ⟨lam, hlam, hvh⟩
  have htend : Tendsto (fun t : ℝ ↦ v + t • h) (𝓝[>] 0) (𝓝[U₁] v) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, mem_of_superset (Ioo_mem_nhdsGT hlam) fun t ht ↦ ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ v + t • h) := by fun_prop
      exact (hcont.tendsto' 0 v (by simp)).mono_left nhdsWithin_le_nhds
    · have hconv : v + t • h = (1 - t / lam) • v + (t / lam) • (v + lam • h) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ t hlam.ne', sub_smul, one_smul]; abel
      change v + t • h ∈ U₁
      rw [hconv]
      exact hU₁ hv hvh (sub_nonneg.mpr ((div_le_one hlam).mpr ht.2.le))
        (div_nonneg ht.1.le hlam.le) (sub_add_cancel 1 (t / lam))
  have hbig : (fun t : ℝ ↦ (v + t • h) - v) =O[𝓝[>] 0] (fun t : ℝ ↦ t) :=
    Asymptotics.isBigO_iff.mpr ⟨‖h‖, Eventually.of_forall fun t ↦ by
      rw [add_sub_cancel_left, norm_smul, mul_comm]⟩
  have ho := ((hasFDerivWithinAt_iff_isLittleO.mp hd).comp_tendsto htend).trans_isBigO hbig
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [ho.bound (half_pos hε), self_mem_nhdsWithin] with t ht_bound (ht : 0 < t)
  simp only [Function.comp_def, add_sub_cancel_left, map_smul, smul_eq_mul,
    Real.norm_eq_abs, abs_of_pos ht] at ht_bound
  rw [Real.dist_eq, show t⁻¹ * (G (v + t • h) - G v) - L h =
    t⁻¹ * (G (v + t • h) - G v - t * L h) by field_simp [ht.ne'],
    abs_mul, abs_of_pos (inv_pos.mpr ht)]
  have hle := mul_le_mul_of_nonneg_left ht_bound (inv_nonneg.mpr ht.le)
  have hrhs : t⁻¹ * (ε / 2 * t) = ε / 2 := by field_simp [ht.ne']
  linarith

/-- Ambient Fréchet differentiability at $v$ implies relative Gâteaux differentiability relative to
any subset $U_1 \subseteq U$. -/
theorem hasRelGateauxDerivAt_of_hasFDerivAt {U : Type*} [SeminormedAddCommGroup U]
    [NormedSpace ℝ U] {G : U → ℝ} {L : U →L[ℝ] ℝ} {v : U}
    (hd : HasFDerivAt G L v) (U₁ : Set U) : HasRelGateauxDerivAt G U₁ L v :=
  (hasRelGateauxDerivAt_of_hasFDerivWithinAt convex_univ (mem_univ v)
    (hasFDerivWithinAt_univ.mpr hd)).mono_set (subset_univ U₁)

/-- Ambient Hilbert gradient `HasGradientAt G g v` implies `HasRelGateauxGradAt G U₁ g v` relative
to any subset $U_1 \subseteq U$. -/
theorem hasRelGateauxGradAt_of_hasGradientAt {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] {G : U → ℝ} {g v : U}
    (hg : HasGradientAt G g v) (U₁ : Set U) : HasRelGateauxGradAt G U₁ g v := by
  have heq : InnerProductSpace.toDual ℝ U g = innerSL ℝ g := by ext u; rfl
  simpa only [hasRelGateauxGradAt_eq_hasRelGateauxDerivAt, heq] using
    hasRelGateauxDerivAt_of_hasFDerivAt hg.hasFDerivAt U₁

section LinearCalculus

variable {U : Type*} [SeminormedAddCommGroup U]

section DerivCalculus

variable [NormedSpace ℝ U] {U₁ : Set U} {v : U}

/-- A constant function has relative Gâteaux derivative $0$. -/
theorem hasRelGateauxDerivAt_const (c : ℝ) (U₁ : Set U) (v : U) :
    HasRelGateauxDerivAt (fun _ : U ↦ c) U₁ 0 v := fun _ _ ↦ by simp

/-- Sum rule for `HasRelGateauxDerivAt`. -/
theorem HasRelGateauxDerivAt.add {G₁ G₂ : U → ℝ} {L₁ L₂ : U →L[ℝ] ℝ}
    (h₁ : HasRelGateauxDerivAt G₁ U₁ L₁ v) (h₂ : HasRelGateauxDerivAt G₂ U₁ L₂ v) :
    HasRelGateauxDerivAt (fun u ↦ G₁ u + G₂ u) U₁ (L₁ + L₂) v := fun h hh ↦ by
  convert (h₁ h hh).add (h₂ h hh) using 2 with t; ring

/-- Negation rule for `HasRelGateauxDerivAt`. -/
theorem HasRelGateauxDerivAt.neg {G : U → ℝ} {L : U →L[ℝ] ℝ}
    (hG : HasRelGateauxDerivAt G U₁ L v) :
    HasRelGateauxDerivAt (fun u ↦ -G u) U₁ (-L) v := fun h hh ↦ by
  convert (hG h hh).neg using 2 with t; ring

/-- Difference rule for `HasRelGateauxDerivAt`. -/
theorem HasRelGateauxDerivAt.sub {G₁ G₂ : U → ℝ} {L₁ L₂ : U →L[ℝ] ℝ}
    (h₁ : HasRelGateauxDerivAt G₁ U₁ L₁ v) (h₂ : HasRelGateauxDerivAt G₂ U₁ L₂ v) :
    HasRelGateauxDerivAt (fun u ↦ G₁ u - G₂ u) U₁ (L₁ - L₂) v := fun h hh ↦ by
  convert (h₁ h hh).sub (h₂ h hh) using 2 with t; ring

/-- Scalar action rule for `HasRelGateauxDerivAt`. -/
theorem HasRelGateauxDerivAt.const_smul {G : U → ℝ} {L : U →L[ℝ] ℝ} (c : ℝ)
    (hG : HasRelGateauxDerivAt G U₁ L v) :
    HasRelGateauxDerivAt (fun u ↦ c • G u) U₁ (c • L) v := fun h hh ↦ by
  convert (hG h hh).const_mul c using 2 with t; simp only [smul_eq_mul]; ring

/-- Constant multiplication rule for `HasRelGateauxDerivAt`. -/
theorem HasRelGateauxDerivAt.const_mul {G : U → ℝ} {L : U →L[ℝ] ℝ} (c : ℝ)
    (hG : HasRelGateauxDerivAt G U₁ L v) :
    HasRelGateauxDerivAt (fun u ↦ c * G u) U₁ (c • L) v := hG.const_smul c

/-- Finite-sum rule for `HasRelGateauxDerivAt`. -/
theorem hasRelGateauxDerivAt_finset_sum {ι : Type*} (s : Finset ι) {F : ι → U → ℝ}
    {L : ι → U →L[ℝ] ℝ} (hF : ∀ i ∈ s, HasRelGateauxDerivAt (F i) U₁ (L i) v) :
    HasRelGateauxDerivAt (fun u ↦ ∑ i ∈ s, F i u) U₁ (∑ i ∈ s, L i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

end DerivCalculus

section GradCalculus

variable [InnerProductSpace ℝ U] {U₁ : Set U} {v : U}

/-- A constant function has relative Gâteaux gradient $0$. -/
theorem hasRelGateauxGradAt_const (c : ℝ) (U₁ : Set U) (v : U) :
    HasRelGateauxGradAt (fun _ : U ↦ c) U₁ 0 v := by
  simpa only [hasRelGateauxGradAt_eq_hasRelGateauxDerivAt, map_zero] using
    hasRelGateauxDerivAt_const c U₁ v

/-- Sum rule for `HasRelGateauxGradAt`. -/
theorem HasRelGateauxGradAt.add {G₁ G₂ : U → ℝ} {g₁ g₂ : U}
    (h₁ : HasRelGateauxGradAt G₁ U₁ g₁ v) (h₂ : HasRelGateauxGradAt G₂ U₁ g₂ v) :
    HasRelGateauxGradAt (fun u ↦ G₁ u + G₂ u) U₁ (g₁ + g₂) v := by
  rw [hasRelGateauxGradAt_eq_hasRelGateauxDerivAt, map_add]; exact HasRelGateauxDerivAt.add h₁ h₂

/-- Negation rule for `HasRelGateauxGradAt`. -/
theorem HasRelGateauxGradAt.neg {G : U → ℝ} {g : U} (hG : HasRelGateauxGradAt G U₁ g v) :
    HasRelGateauxGradAt (fun u ↦ -G u) U₁ (-g) v := by
  rw [hasRelGateauxGradAt_eq_hasRelGateauxDerivAt, map_neg]; exact HasRelGateauxDerivAt.neg hG

/-- Difference rule for `HasRelGateauxGradAt`. -/
theorem HasRelGateauxGradAt.sub {G₁ G₂ : U → ℝ} {g₁ g₂ : U}
    (h₁ : HasRelGateauxGradAt G₁ U₁ g₁ v) (h₂ : HasRelGateauxGradAt G₂ U₁ g₂ v) :
    HasRelGateauxGradAt (fun u ↦ G₁ u - G₂ u) U₁ (g₁ - g₂) v := by
  rw [hasRelGateauxGradAt_eq_hasRelGateauxDerivAt, map_sub]; exact HasRelGateauxDerivAt.sub h₁ h₂

/-- Scalar action rule for `HasRelGateauxGradAt`. -/
theorem HasRelGateauxGradAt.const_smul {G : U → ℝ} {g : U} (c : ℝ)
    (hG : HasRelGateauxGradAt G U₁ g v) :
    HasRelGateauxGradAt (fun u ↦ c • G u) U₁ (c • g) v := by
  rw [hasRelGateauxGradAt_iff] at hG ⊢; intro h hh; rw [real_inner_smul_left]
  convert (hG h hh).const_mul c using 2 with t; simp only [smul_eq_mul]; ring

/-- Constant multiplication rule for `HasRelGateauxGradAt`. -/
theorem HasRelGateauxGradAt.const_mul {G : U → ℝ} {g : U} (c : ℝ)
    (hG : HasRelGateauxGradAt G U₁ g v) :
    HasRelGateauxGradAt (fun u ↦ c * G u) U₁ (c • g) v := hG.const_smul c

/-- Finite-sum rule for `HasRelGateauxGradAt`. -/
theorem hasRelGateauxGradAt_finset_sum {ι : Type*} (s : Finset ι) {F : ι → U → ℝ} {g : ι → U}
    (hF : ∀ i ∈ s, HasRelGateauxGradAt (F i) U₁ (g i) v) :
    HasRelGateauxGradAt (fun u ↦ ∑ i ∈ s, F i u) U₁ (∑ i ∈ s, g i) v := by
  rw [hasRelGateauxGradAt_eq_hasRelGateauxDerivAt, map_sum]
  exact hasRelGateauxDerivAt_finset_sum s hF

/-- Empirical-average rule for `HasRelGateauxGradAt` over `Fin N`:
$u \mapsto N^{-1} \sum_{i = 0}^{N - 1} F_i(u)$ has relative Gâteaux gradient
$N^{-1} \sum_{i = 0}^{N - 1} g_i$. -/
theorem hasRelGateauxGradAt_fin_avg {N : ℕ} {F : Fin N → U → ℝ} {g : Fin N → U}
    (hF : ∀ i : Fin N, HasRelGateauxGradAt (F i) U₁ (g i) v) :
    HasRelGateauxGradAt (fun u ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, F i u) U₁
      ((N : ℝ)⁻¹ • ∑ i : Fin N, g i) v :=
  (hasRelGateauxGradAt_finset_sum Finset.univ fun i _ ↦ hF i).const_smul (N : ℝ)⁻¹

end GradCalculus

end LinearCalculus
/-- **Leibniz / Dominated Bochner Expectation Interchange for Relative Gâteaux Gradients**: on a
complete real Hilbert space $U$ and a finite measure space $(\Omega, P)$, if $U_1 \subseteq U$ is
convex, $v \in U_1$, $T(u, \cdot)$ is $P$-integrable for all $u \in U_1$, each sample path
$u \mapsto T(u, \omega)$ is $L$-Lipschitz on $U_1$ and has relative Gâteaux gradient
$\mathrm{gradT}(v, \omega)$ relative to $U_1$ at $v$, and $\mathrm{gradT}(v, \cdot)$ is Bochner
$P$-integrable, then $u \mapsto \int_\Omega T(u, \omega)\, \mathrm{d}P(\omega)$ has relative
Gâteaux gradient $\int_\Omega \mathrm{gradT}(v, \omega)\, \mathrm{d}P(\omega)$ relative to $U_1$ at
$v$. -/
theorem hasRelGateauxGradAt_integral {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure P] {U₁ : Set U} (hU₁ : Convex ℝ U₁) {v : U} (hv : v ∈ U₁)
    {T : U → Ω → ℝ} {gradT : U → Ω → U} {L : ℝ≥0}
    (hInt : ∀ u ∈ U₁, MeasureTheory.Integrable (T u) P)
    (hGrad : ∀ ω, HasRelGateauxGradAt (fun u ↦ T u ω) U₁ (gradT v ω) v)
    (hLip : ∀ ω, LipschitzOnWith L (fun u ↦ T u ω) U₁)
    (hIntGrad : MeasureTheory.Integrable (gradT v) P) :
    HasRelGateauxGradAt (fun u ↦ ∫ ω, T u ω ∂P) U₁ (∫ ω, gradT v ω ∂P) v := by
  rw [hasRelGateauxGradAt_iff]; intro h ⟨lam, hlam, hvh⟩
  have hmem_seg : ∀ t ∈ Ioo (0 : ℝ) lam, v + t • h ∈ U₁ := fun t ht ↦ by
    have hconv : v + t • h = (1 - t / lam) • v + (t / lam) • (v + lam • h) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ t hlam.ne', sub_smul, one_smul]; abel
    rw [hconv]
    exact hU₁ hv hvh (sub_nonneg.mpr ((div_le_one hlam).mpr ht.2.le))
      (div_nonneg ht.1.le hlam.le) (sub_add_cancel 1 (t / lam))
  set Q : ℝ → Ω → ℝ := fun t ω ↦ t⁻¹ * (T (v + t • h) ω - T v ω)
  have hQ_meas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), MeasureTheory.AEStronglyMeasurable (Q t) P := by
    filter_upwards [Ioo_mem_nhdsGT hlam] with t ht
    exact (((hInt (v + t • h) (hmem_seg t ht)).sub (hInt v hv)).const_mul t⁻¹).aestronglyMeasurable
  have hQ_bound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P, ‖Q t ω‖ ≤ (L : ℝ) * ‖h‖ := by
    filter_upwards [Ioo_mem_nhdsGT hlam] with t ht
    refine Eventually.of_forall fun ω ↦ ?_
    have hdist := (hLip ω).dist_le_mul (v + t • h) (hmem_seg t ht) v hv
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1.le] at hdist
    dsimp only [Q]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht.1.le)]
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr ht.1.le)).trans_eq
      (by field_simp [ht.1.ne'])
  have hQ_lim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ ↦ Q t ω) (𝓝[>] 0) (𝓝 ⟪gradT v ω, h⟫_ℝ) :=
    Eventually.of_forall fun ω ↦ (hasRelGateauxGradAt_iff.mp (hGrad ω)) h ⟨lam, hlam, hvh⟩
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : Ω ↦ (L : ℝ) * ‖h‖) hQ_meas hQ_bound (MeasureTheory.integrable_const _) hQ_lim
  have hint_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (∫ ω, Q t ω ∂P) = t⁻¹ * ((∫ ω, T (v + t • h) ω ∂P) - ∫ ω, T v ω ∂P) := by
    filter_upwards [Ioo_mem_nhdsGT hlam] with t ht; dsimp only [Q]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (hInt (v + t • h) (hmem_seg t ht)) (hInt v hv)]
  have hlim_eq : (∫ ω, ⟪gradT v ω, h⟫_ℝ ∂P) = ⟪∫ ω, gradT v ω ∂P, h⟫_ℝ := by
    have hcomm : (fun ω ↦ ⟪gradT v ω, h⟫_ℝ) = fun ω ↦ innerSL ℝ h (gradT v ω) :=
      funext fun ω ↦ real_inner_comm h (gradT v ω)
    rw [hcomm, (innerSL ℝ h).integral_comp_comm hIntGrad, innerSL_apply_apply, real_inner_comm]
  exact hlim_eq ▸ hdct.congr' hint_eq

end RelGateauxUniquenessAndCalculus

/-! ### Composite optimality conditions and proximal criticality measures -/

section CompositeObjDefs

variable {U : Type*}

/-- Extended-real composite objective functional $F_{G, \psi}(u) := G(u) + \psi(u)$. -/
noncomputable def compositeObj (G : U → ℝ) (ψ : U → EReal) (u : U) : EReal := (G u : EReal) + ψ u

/-- Definitional unfolding of `compositeObj`. -/
theorem compositeObj_def (G : U → ℝ) (ψ : U → EReal) :
    compositeObj G ψ = fun u ↦ (G u : EReal) + ψ u := rfl

/-- Pointwise evaluation formula for `compositeObj`. -/
@[simp, grind =] theorem compositeObj_apply (G : U → ℝ) (ψ : U → EReal) (u : U) :
    compositeObj G ψ u = (G u : EReal) + ψ u := rfl

/-- `compositeObj G ψ u ≠ ⊥` if and only if `ψ u ≠ ⊥`. -/
theorem compositeObj_ne_bot_iff {G : U → ℝ} {ψ : U → EReal} {u : U} :
    compositeObj G ψ u ≠ ⊥ ↔ ψ u ≠ ⊥ := by
  rw [compositeObj_apply, ne_eq, EReal.add_eq_bot_iff]; simp [EReal.coe_ne_bot]

/-- `compositeObj G ψ u ≠ ⊤` if and only if `ψ u ≠ ⊤`. -/
theorem compositeObj_ne_top_iff {G : U → ℝ} {ψ : U → EReal} {u : U} :
    compositeObj G ψ u ≠ ⊤ ↔ ψ u ≠ ⊤ := by
  rw [compositeObj_apply]
  induction ψ u with
  | bot => simp
  | coe r => rw [← EReal.coe_add]; simp
  | top => simp

/-- Adding a finite real functional preserves the effective domain:
$\mathrm{dom}(G + \psi) = \mathrm{dom}(\psi)$. -/
@[simp] theorem effectiveDomain_compositeObj (G : U → ℝ) (ψ : U → EReal) :
    effectiveDomain (compositeObj G ψ) = effectiveDomain ψ :=
  Set.ext fun _ ↦ by simp only [mem_effectiveDomain_iff_ne_top, compositeObj_ne_top_iff]

/-- Real-value evaluation of `compositeObj G ψ u` on the finite locus of $\psi$. -/
theorem toReal_compositeObj {G : U → ℝ} {ψ : U → EReal} {u : U} (hb : ψ u ≠ ⊥) (ht : ψ u ≠ ⊤) :
    (compositeObj G ψ u).toReal = G u + (ψ u).toReal := by
  rw [compositeObj_apply]; conv_lhs => rw [← EReal.coe_toReal ht hb]
  rw [← EReal.coe_add, EReal.toReal_coe]

/-- At any point $\bar u \in \mathrm{dom}(\psi)$, minimizing `compositeObj G ψ` over
$\mathrm{dom}(\psi)$ is equivalent to minimizing `compositeObj G ψ` over `Set.univ`. -/
theorem isMinOn_compositeObj_effectiveDomain_iff_univ {G : U → ℝ} {ψ : U → EReal} {ū : U} :
    IsMinOn (compositeObj G ψ) (effectiveDomain ψ) ū ↔
      IsMinOn (compositeObj G ψ) Set.univ ū := by
  rw [isMinOn_iff, isMinOn_univ_iff]
  refine ⟨fun h z ↦ ?_, fun h z _ ↦ h z⟩
  by_cases hz : z ∈ effectiveDomain ψ
  · exact h z hz
  · have hzt : ψ z = ⊤ := not_ne_iff.mp (mem_effectiveDomain_iff_ne_top.not.mp hz)
    rw [compositeObj_apply G ψ z, hzt, EReal.coe_add_top]; exact le_top

end CompositeObjDefs

section NecessaryOptimality

variable {U : Type*} [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- **Necessary first-order optimality condition for convex composite problems**: if
$\psi > -\infty$ has convex real epigraph, $\mathrm{dom}(\psi) \subseteq U_1$,
$\bar u \in \mathrm{dom}(\psi)$ is a local minimizer of $G + \psi$ on $\mathrm{dom}(\psi)$, and $G$
has relative Gâteaux gradient $g$ relative to $U_1$ at $\bar u$, then $-g \in \partial \psi(\bar
u)$. -/
theorem neg_mem_subdifferential_of_isLocalMinOn_compositeObj_of_convex
    {G : U → ℝ} {ψ : U → EReal} {U₁ : Set U} {g ū : U}
    (hbot : ∀ u, ψ u ≠ ⊥) (hconv : Convex ℝ {q : U × ℝ | ψ q.1 ≤ q.2})
    (hdom : effectiveDomain ψ ⊆ U₁) (hū : ū ∈ effectiveDomain ψ)
    (hmin : IsLocalMinOn (compositeObj G ψ) (effectiveDomain ψ) ū)
    (hg : HasRelGateauxGradAt G U₁ g ū) :
    -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū := by
  have hū_top : ψ ū ≠ ⊤ := mem_effectiveDomain_iff_ne_top.mp hū
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ U) hbot hū_top).mpr
    fun v hv ↦ ?_
  set h : U := v - ū
  have hrad : ∃ lam : ℝ, 0 < lam ∧ ū + lam • h ∈ U₁ :=
    ⟨1, zero_lt_one, by
      simpa only [one_smul, h, add_sub_cancel] using hdom (mem_effectiveDomain_iff_ne_top.mpr hv)⟩
  have hlim_G : Tendsto (fun t : ℝ ↦ t⁻¹ * (G (ū + t • h) - G ū)) (𝓝[>] 0) (𝓝 ⟪g, h⟫_ℝ) :=
    (hasRelGateauxGradAt_iff.mp hg) h hrad
  have hseg_dom : ∀ t ∈ Ioo (0 : ℝ) 1, ū + t • h ∈ effectiveDomain ψ := fun t ht ↦ by
    rw [mem_effectiveDomain_iff_ne_top, show ū + t • h = (1 - t) • ū + t • v by
      dsimp only [h]; module]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (TauCeti.le_coe_of_convex_epigraph hconv hū_top hv
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t))
  have htend_dom : Tendsto (fun t : ℝ ↦ ū + t • h) (𝓝[>] 0) (𝓝[effectiveDomain ψ] ū) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hseg_dom⟩
    have hcont : Continuous (fun t : ℝ ↦ ū + t • h) := by fun_prop
    exact (hcont.tendsto' 0 ū (by simp)).mono_left nhdsWithin_le_nhds
  have hev_ineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ t⁻¹ * (G (ū + t • h) - G ū) + ((ψ v).toReal - (ψ ū).toReal) := by
    filter_upwards [htend_dom.eventually hmin, Ioo_mem_nhdsGT zero_lt_one] with t ht_min ht
    have hψ_le : ψ (ū + t • h) ≤ (((1 - t) * (ψ ū).toReal + t * (ψ v).toReal : ℝ) : EReal) := by
      rw [show ū + t • h = (1 - t) • ū + t • v by dsimp only [h]; module]
      exact TauCeti.le_coe_of_convex_epigraph hconv hū_top hv
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hcomp_le : compositeObj G ψ ū ≤
        ((G (ū + t • h) + ((1 - t) * (ψ ū).toReal + t * (ψ v).toReal) : ℝ) : EReal) := by
      refine ht_min.trans ?_; rw [compositeObj_apply, EReal.coe_add]
      exact add_le_add_right hψ_le (G (ū + t • h) : EReal)
    conv_lhs at hcomp_le =>
      rw [compositeObj_apply, ← EReal.coe_toReal hū_top (hbot ū), ← EReal.coe_add]
    rw [EReal.coe_le_coe_iff] at hcomp_le
    have hsub : 0 ≤ (G (ū + t • h) - G ū) + t * ((ψ v).toReal - (ψ ū).toReal) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.1.le)
    have hrhs : t⁻¹ * ((G (ū + t • h) - G ū) + t * ((ψ v).toReal - (ψ ū).toReal)) =
        t⁻¹ * (G (ū + t • h) - G ū) + ((ψ v).toReal - (ψ ū).toReal) := by field_simp [ht.1.ne']
    linarith
  have hlim_sum := hlim_G.add (tendsto_const_nhds (x := (ψ v).toReal - (ψ ū).toReal))
  have hnonneg := ge_of_tendsto hlim_sum hev_ineq
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm g h]
  dsimp only [h] at hnonneg ⊢; linarith

/-- **Necessary first-order optimality condition for strongly convex composite problems** (local
minimizer form): if $\psi$ is $\alpha$-strongly convex, $\mathrm{dom}(\psi) \subseteq U_1$,
$\bar u \in \mathrm{dom}(\psi)$ locally minimizes $G + \psi$ on $\mathrm{dom}(\psi)$, and $G$ has
relative Gâteaux gradient $g$ relative to $U_1$ at $\bar u$, then $-g \in \partial \psi(\bar u)$.
-/
theorem neg_mem_subdifferential_of_isLocalMinOn_compositeObj
    {G : U → ℝ} {ψ : U → EReal} {α : ℝ} {U₁ : Set U} {g ū : U}
    (hψ_sc : IsStronglyConvexPotential ψ α)
    (hdom : effectiveDomain ψ ⊆ U₁) (hū : ū ∈ effectiveDomain ψ)
    (hmin : IsLocalMinOn (compositeObj G ψ) (effectiveDomain ψ) ū)
    (hg : HasRelGateauxGradAt G U₁ g ū) :
    -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū :=
  neg_mem_subdifferential_of_isLocalMinOn_compositeObj_of_convex hψ_sc.ne_bot
    hψ_sc.convex_epigraph hdom hū hmin hg

/-- **Necessary first-order optimality condition for strongly convex composite problems** (global
minimizer form): if $\psi$ is $\alpha$-strongly convex, $\mathrm{dom}(\psi) \subseteq U_1$,
$\bar u \in \mathrm{dom}(\psi)$ minimizes $G + \psi$ on $\mathrm{dom}(\psi)$, and $G$ has relative
Gâteaux gradient $g$ relative to $U_1$ at $\bar u$, then $-g \in \partial \psi(\bar u)$. -/
theorem neg_mem_subdifferential_of_isMinOn_compositeObj
    {G : U → ℝ} {ψ : U → EReal} {α : ℝ} {U₁ : Set U} {g ū : U}
    (hψ_sc : IsStronglyConvexPotential ψ α)
    (hdom : effectiveDomain ψ ⊆ U₁) (hū : ū ∈ effectiveDomain ψ)
    (hmin : IsMinOn (compositeObj G ψ) (effectiveDomain ψ) ū)
    (hg : HasRelGateauxGradAt G U₁ g ū) :
    -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū :=
  neg_mem_subdifferential_of_isLocalMinOn_compositeObj hψ_sc hdom hū hmin.isLocalMinOn hg

end NecessaryOptimality

section ProximalOptimalityAndCriticality

/-- Proximal-gradient criticality residual
$\chi_{\psi, \alpha}(g, u) := \|u - \mathrm{prox}_{\psi_\alpha}(u - g - \alpha u)\|$ on a seminormed
group $U$ with $\mathbb{R}$-action. -/
noncomputable def compositeCriticality {U : Type*} [SeminormedAddCommGroup U] [SMul ℝ U]
    (ψ : U → EReal) (α : ℝ) (g u : U) : ℝ :=
  ‖u - proximalOp (shiftedPotential ψ α) 1 (u - g - α • u)‖

/-- Definitional unfolding of `compositeCriticality`. -/
theorem compositeCriticality_def {U : Type*} [SeminormedAddCommGroup U] [SMul ℝ U]
    (ψ : U → EReal) (α : ℝ) (g u : U) :
    compositeCriticality ψ α g u = ‖u - proximalOp (shiftedPotential ψ α) 1 (u - g - α • u)‖ := rfl

/-- Evaluation formula for `compositeCriticality`. -/
@[simp, grind =] theorem compositeCriticality_apply {U : Type*} [SeminormedAddCommGroup U]
    [SMul ℝ U] (ψ : U → EReal) (α : ℝ) (g u : U) :
    compositeCriticality ψ α g u = ‖u - proximalOp (shiftedPotential ψ α) 1 (u - g - α • u)‖ := rfl

/-- The proximal criticality measure is everywhere nonnegative. -/
theorem compositeCriticality_nonneg {U : Type*} [SeminormedAddCommGroup U] [SMul ℝ U]
    (ψ : U → EReal) (α : ℝ) (g u : U) : 0 ≤ compositeCriticality ψ α g u := norm_nonneg _

section HilbertComposite

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {ψ : U → EReal} {α : ℝ}

variable (hψ_prop : IsProperPotential ψ) (hψ_lsc : LowerSemicontinuous ψ)
  (hψ_sc : IsStronglyConvexPotential ψ α)
include hψ_prop hψ_lsc hψ_sc

/-- For every positive step size $\gamma > 0$ and $x \in U$,
$\mathrm{prox}_{\gamma \psi_\alpha}(x)$ lies in $\mathrm{dom}(\psi)$. -/
theorem proximalOp_shiftedPotential_mem_effectiveDomain {γ : ℝ≥0} (hγ : 0 < γ) (x : U) :
    proximalOp (shiftedPotential ψ α) γ x ∈ effectiveDomain ψ := by
  rw [← effectiveDomain_shiftedPotential ψ α, mem_effectiveDomain_iff_ne_top]
  exact apply_proximalOp_ne_top (isProperPotential_shiftedPotential_iff.mpr hψ_prop)
    hψ_sc.convex_epigraph_shiftedPotential
    (lowerSemicontinuous_shiftedPotential_iff.mpr hψ_lsc) hγ x

/-- Any point $\bar u \in U$ represented as $\bar u = \mathrm{prox}_{\gamma \psi_\alpha}(x)$ for
some $\gamma > 0$ automatically belongs to $\mathrm{dom}(\psi)$. -/
theorem mem_effectiveDomain_of_eq_proximalOp_shiftedPotential {γ : ℝ≥0} (hγ : 0 < γ)
    {ū x : U} (h : ū = proximalOp (shiftedPotential ψ α) γ x) :
    ū ∈ effectiveDomain ψ :=
  h ▸ proximalOp_shiftedPotential_mem_effectiveDomain hψ_prop hψ_lsc hψ_sc hγ x

/-- **Single-step proximal fixed-point characterization of composite stationarity**: for any fixed
$\gamma > 0$, $-g \in \partial \psi(\bar u) \iff \bar u = \mathrm{prox}_{\gamma \psi_\alpha}(\bar u
- \gamma g - \alpha \gamma \bar u)$. -/
theorem neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential {γ : ℝ≥0} (hγ : 0 < γ)
    {g ū : U} :
    -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū ↔
      ū = proximalOp (shiftedPotential ψ α) γ (ū - (γ : ℝ) • g - (α * (γ : ℝ)) • ū) := by
  have hγ_ne : (γ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hγ).ne'
  rw [eq_proximalOp_iff_mem_subdifferential (isProperPotential_shiftedPotential_iff.mpr hψ_prop)
      hψ_sc.convex_epigraph_shiftedPotential
      (lowerSemicontinuous_shiftedPotential_iff.mpr hψ_lsc) hγ,
    mem_subdifferential_iff_sub_smul_mem_shiftedPotential hψ_sc ū (-g)]
  have hvec : (γ : ℝ)⁻¹ • ((ū - (γ : ℝ) • g - (α * (γ : ℝ)) • ū) - ū) = -g - α • ū := by
    have hsub : (ū - (γ : ℝ) • g - (α * (γ : ℝ)) • ū) - ū = (γ : ℝ) • (-g - α • ū) := by
      rw [mul_comm α (γ : ℝ), mul_smul, smul_sub, smul_neg]; abel
    rw [hsub, inv_smul_smul₀ hγ_ne]
  rw [hvec]

/-- **Universal-step proximal fixed-point characterization**: $-g \in \partial \psi(\bar u)$ holds
if and only if $\bar u = \mathrm{prox}_{\gamma \psi_\alpha}(\bar u - \gamma g - \alpha \gamma
\bar u)$ for every $\gamma > 0$. -/
theorem neg_mem_subdifferential_iff_forall_eq_proximalOp_shiftedPotential {g ū : U} :
    -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū ↔
      ∀ γ : ℝ≥0, 0 < γ →
        ū = proximalOp (shiftedPotential ψ α) γ (ū - (γ : ℝ) • g - (α * (γ : ℝ)) • ū) :=
  ⟨fun h _ hγ ↦
    (neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential hψ_prop hψ_lsc hψ_sc hγ).mp h,
    fun h ↦ (neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential
      hψ_prop hψ_lsc hψ_sc zero_lt_one).mpr (h 1 zero_lt_one)⟩

/-- **Existential-step proximal fixed-point characterization**: $-g \in \partial \psi(\bar u)$
holds if and only if there exists $\gamma > 0$ such that
$\bar u = \mathrm{prox}_{\gamma \psi_\alpha}(\bar u - \gamma g - \alpha \gamma \bar u)$. -/
theorem neg_mem_subdifferential_iff_exists_eq_proximalOp_shiftedPotential {g ū : U} :
    -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū ↔
      ∃ γ : ℝ≥0, 0 < γ ∧
        ū = proximalOp (shiftedPotential ψ α) γ (ū - (γ : ℝ) • g - (α * (γ : ℝ)) • ū) :=
  ⟨fun h ↦ ⟨1, zero_lt_one,
    (neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential
      hψ_prop hψ_lsc hψ_sc zero_lt_one).mp h⟩,
    fun ⟨_, hγ, heq⟩ ↦ (neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential
      hψ_prop hψ_lsc hψ_sc hγ).mpr heq⟩

/-- **Unit-step ($\gamma = 1$) proximal fixed-point characterization**:
$-g \in \partial \psi(\bar u) \iff \bar u = \mathrm{prox}_{\psi_\alpha}(\bar u - g - \alpha
\bar u)$. -/
theorem neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_one {g ū : U} :
    -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū ↔
      ū = proximalOp (shiftedPotential ψ α) 1 (ū - g - α • ū) := by
  simpa only [NNReal.coe_one, one_smul, mul_one] using
    neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential hψ_prop hψ_lsc hψ_sc zero_lt_one
      (g := g) (ū := ū)

/-- **Inverse-curvature-step ($\gamma = 1/\alpha$) proximal fixed-point characterization**:
$-g \in \partial \psi(\bar u) \iff \bar u = \mathrm{prox}_{(1/\alpha)\psi_\alpha}(-(1/\alpha) g)$,
eliminating $\bar u$ from the right-hand argument. -/
theorem neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_inv_alpha {g ū : U} :
    -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū ↔
      ū = proximalOp (shiftedPotential ψ α) (Real.toNNReal (1 / α)) (-(1 / α) • g) := by
  have hα_pos : 0 < α := hψ_sc.alpha_pos
  have hinv_pos : 0 < 1 / α := one_div_pos.mpr hα_pos
  have hγ_pos : 0 < Real.toNNReal (1 / α) := Real.toNNReal_pos.mpr hinv_pos
  rw [neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential hψ_prop hψ_lsc hψ_sc hγ_pos]
  have harg : ū - (Real.toNNReal (1 / α) : ℝ) • g -
      (α * (Real.toNNReal (1 / α) : ℝ)) • ū = -(1 / α) • g := by
    rw [Real.coe_toNNReal (1 / α) hinv_pos.le, mul_one_div_cancel hα_pos.ne', one_smul, neg_smul]
    abel
  rw [harg]

/-- **Five-way equivalence (`List.TFAE`) for composite critical points** bundling subdifferential
stationarity, universal $\gamma > 0$ fixed-point stationarity, existential $\gamma > 0$ fixed-point
stationarity, the unit-step $\gamma = 1$ residual equation, and the rescaled $\gamma = 1/\alpha$
explicit proximal equation. -/
theorem composite_critical_tfae (g ū : U) :
    List.TFAE [
      -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū,
      ∀ γ : ℝ≥0, 0 < γ →
        ū = proximalOp (shiftedPotential ψ α) γ (ū - (γ : ℝ) • g - (α * (γ : ℝ)) • ū),
      ∃ γ : ℝ≥0, 0 < γ ∧
        ū = proximalOp (shiftedPotential ψ α) γ (ū - (γ : ℝ) • g - (α * (γ : ℝ)) • ū),
      ū = proximalOp (shiftedPotential ψ α) 1 (ū - g - α • ū),
      ū = proximalOp (shiftedPotential ψ α) (Real.toNNReal (1 / α)) (-(1 / α) • g)] := by
  refine List.tfae_of_forall (b := -g ∈ TauCeti.subdifferential (innerₗ U) ψ ū) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (neg_mem_subdifferential_iff_forall_eq_proximalOp_shiftedPotential
      hψ_prop hψ_lsc hψ_sc).symm
  · exact (neg_mem_subdifferential_iff_exists_eq_proximalOp_shiftedPotential
      hψ_prop hψ_lsc hψ_sc).symm
  · exact (neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_one
      hψ_prop hψ_lsc hψ_sc).symm
  · exact (neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_inv_alpha
      hψ_prop hψ_lsc hψ_sc).symm

/-- **Exact stationarity characterization of `compositeCriticality`**:
$\chi_{\psi, \alpha}(g, u) = 0 \iff u \in \mathrm{dom}(\psi) \land -g \in \partial \psi(u)$. -/
theorem compositeCriticality_eq_zero_iff {g u : U} :
    compositeCriticality ψ α g u = 0 ↔
      u ∈ effectiveDomain ψ ∧ -g ∈ TauCeti.subdifferential (innerₗ U) ψ u := by
  rw [compositeCriticality_apply, norm_eq_zero, sub_eq_zero,
    ← neg_mem_subdifferential_iff_eq_proximalOp_shiftedPotential_one hψ_prop hψ_lsc hψ_sc]
  exact ⟨fun h ↦ ⟨mem_effectiveDomain_of_mem_subdifferential h, h⟩, fun h ↦ h.2⟩

private lemma norm_proximalOp_shiftedPotential_sub_le {γ : ℝ≥0} (hγ : 0 < γ) (x y : U) :
    ‖proximalOp (shiftedPotential ψ α) γ x - proximalOp (shiftedPotential ψ α) γ y‖ ≤ ‖x - y‖ := by
  have hlip := (lipschitzWith_one_proximalOp (isProperPotential_shiftedPotential_iff.mpr hψ_prop)
    hψ_sc.convex_epigraph_shiftedPotential
    (lowerSemicontinuous_shiftedPotential_iff.mpr hψ_lsc) hγ).dist_le_mul x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hlip

/-- **$1$-Lipschitz gradient perturbation bound for `compositeCriticality`**:
$|\chi_{\psi, \alpha}(g_1, u) - \chi_{\psi, \alpha}(g_2, u)| \le \|g_1 - g_2\|$. -/
theorem abs_compositeCriticality_sub_le (g₁ g₂ u : U) :
    |compositeCriticality ψ α g₁ u - compositeCriticality ψ α g₂ u| ≤ ‖g₁ - g₂‖ := by
  simp only [compositeCriticality_apply]
  set p₁ := proximalOp (shiftedPotential ψ α) 1 (u - g₁ - α • u)
  set p₂ := proximalOp (shiftedPotential ψ α) 1 (u - g₂ - α • u)
  calc |‖u - p₁‖ - ‖u - p₂‖|
      ≤ ‖(u - p₁) - (u - p₂)‖ := abs_norm_sub_norm_le (u - p₁) (u - p₂)
    _ = ‖p₁ - p₂‖ := by rw [show (u - p₁) - (u - p₂) = -(p₁ - p₂) by abel, norm_neg]
    _ ≤ ‖(u - g₁ - α • u) - (u - g₂ - α • u)‖ :=
      norm_proximalOp_shiftedPotential_sub_le hψ_prop hψ_lsc hψ_sc zero_lt_one _ _
    _ = ‖g₁ - g₂‖ := by
      rw [show (u - g₁ - α • u) - (u - g₂ - α • u) = -(g₁ - g₂) by abel, norm_neg]

/-- **Lipschitz regularity of $u \mapsto \chi_{\psi, \alpha}(g(u), u)$**: if $g : U \to U$ is
$L$-Lipschitz on $S \subseteq U$, then $u \mapsto \chi_{\psi, \alpha}(g(u), u)$ is
$(1 + |1 - \alpha| + L)$-Lipschitz on $S$. -/
theorem lipschitzOnWith_compositeCriticality {S : Set U} {g : U → U} {L : ℝ≥0}
    (hg : LipschitzOnWith L g S) :
    LipschitzOnWith (1 + ‖1 - α‖₊ + L) (fun u ↦ compositeCriticality ψ α (g u) u) S := by
  refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
  rw [Real.dist_eq]
  simp only [compositeCriticality_apply, NNReal.coe_add, NNReal.coe_one, coe_nnNorm,
    Real.norm_eq_abs]
  set x₁ := u₁ - g u₁ - α • u₁; set x₂ := u₂ - g u₂ - α • u₂
  set p₁ := proximalOp (shiftedPotential ψ α) 1 x₁
  set p₂ := proximalOp (shiftedPotential ψ α) 1 x₂
  have hprox : ‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖ :=
    norm_proximalOp_shiftedPotential_sub_le hψ_prop hψ_lsc hψ_sc zero_lt_one x₁ x₂
  have hgu : ‖g u₁ - g u₂‖ ≤ (L : ℝ) * ‖u₁ - u₂‖ := by
    simpa only [dist_eq_norm] using hg.dist_le_mul u₁ hu₁ u₂ hu₂
  have hx : ‖x₁ - x₂‖ ≤ |1 - α| * ‖u₁ - u₂‖ + (L : ℝ) * ‖u₁ - u₂‖ := by
    rw [show x₁ - x₂ = (1 - α) • (u₁ - u₂) - (g u₁ - g u₂) by dsimp only [x₁, x₂]; module]
    calc ‖(1 - α) • (u₁ - u₂) - (g u₁ - g u₂)‖
        ≤ ‖(1 - α) • (u₁ - u₂)‖ + ‖g u₁ - g u₂‖ := norm_sub_le _ _
      _ = |1 - α| * ‖u₁ - u₂‖ + ‖g u₁ - g u₂‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |1 - α| * ‖u₁ - u₂‖ + (L : ℝ) * ‖u₁ - u₂‖ := by linarith
  rw [dist_eq_norm]
  calc |‖u₁ - p₁‖ - ‖u₂ - p₂‖|
      ≤ ‖(u₁ - p₁) - (u₂ - p₂)‖ := abs_norm_sub_norm_le (u₁ - p₁) (u₂ - p₂)
    _ = ‖(u₁ - u₂) - (p₁ - p₂)‖ := by
      rw [show (u₁ - p₁) - (u₂ - p₂) = (u₁ - u₂) - (p₁ - p₂) by abel]
    _ ≤ ‖u₁ - u₂‖ + ‖p₁ - p₂‖ := norm_sub_le _ _
    _ ≤ ‖u₁ - u₂‖ + (|1 - α| * ‖u₁ - u₂‖ + (L : ℝ) * ‖u₁ - u₂‖) := by linarith
    _ = (1 + |1 - α| + (L : ℝ)) * ‖u₁ - u₂‖ := by ring

/-- **Continuity of $u \mapsto \chi_{\psi, \alpha}(g(u), u)$ on $S$** whenever $g : U \to U$ is
continuous on $S \subseteq U$. -/
theorem continuousOn_compositeCriticality {S : Set U} {g : U → U} (hg : ContinuousOn g S) :
    ContinuousOn (fun u ↦ compositeCriticality ψ α (g u) u) S := by
  have hprox_cont : Continuous (proximalOp (shiftedPotential ψ α) 1) :=
    (lipschitzWith_one_proximalOp (isProperPotential_shiftedPotential_iff.mpr hψ_prop)
      hψ_sc.convex_epigraph_shiftedPotential
      (lowerSemicontinuous_shiftedPotential_iff.mpr hψ_lsc) zero_lt_one).continuous
  have harg : ContinuousOn (fun u ↦ u - g u - α • u) S :=
    (continuousOn_id.sub hg).sub (continuous_const.smul continuous_id).continuousOn
  exact (continuousOn_id.sub (hprox_cont.comp_continuousOn harg)).norm

/-- **Global continuity of $u \mapsto \chi_{\psi, \alpha}(g(u), u)$** whenever $g : U \to U$ is
continuous (yielding Borel measurability of $\omega \mapsto \chi_{\psi, \alpha}(g(u(\omega)),
u(\omega))$ for measurable $u$). -/
theorem continuous_compositeCriticality {g : U → U} (hg : Continuous g) :
    Continuous (fun u ↦ compositeCriticality ψ α (g u) u) :=
  continuousOn_univ.mp (continuousOn_compositeCriticality hψ_prop hψ_lsc hψ_sc hg.continuousOn)

/-- **Rescaled $\alpha^{-1}$-Lipschitz proximal bound**: for all $w_1, w_2 \in U$,
$\|\mathrm{prox}_{(1/\alpha)\psi_\alpha}(-(1/\alpha) w_1) -
\mathrm{prox}_{(1/\alpha)\psi_\alpha}(-(1/\alpha) w_2)\| \le \frac{1}{\alpha}\|w_1 - w_2\|$. -/
theorem dist_proximalOp_shiftedPotential_inv_alpha_le (w₁ w₂ : U) :
    ‖proximalOp (shiftedPotential ψ α) (Real.toNNReal (1 / α)) (-(1 / α) • w₁) -
        proximalOp (shiftedPotential ψ α) (Real.toNNReal (1 / α)) (-(1 / α) • w₂)‖ ≤
      (1 / α) * ‖w₁ - w₂‖ := by
  have hinv_pos : 0 < 1 / α := one_div_pos.mpr hψ_sc.alpha_pos
  have hγ_pos : 0 < Real.toNNReal (1 / α) := Real.toNNReal_pos.mpr hinv_pos
  refine (norm_proximalOp_shiftedPotential_sub_le hψ_prop hψ_lsc hψ_sc hγ_pos _ _).trans_eq ?_
  rw [show (-(1 / α) • w₁) - (-(1 / α) • w₂) = -((1 / α) • (w₁ - w₂)) by module,
    norm_neg, norm_smul, Real.norm_of_nonneg hinv_pos.le]

end HilbertComposite

end ProximalOptimalityAndCriticality

/-! ### Domain-authentic `[Nontrivial]` separation witnesses -/

section Witnesses

private lemma halfNormSq_regularity (U : Type*) [SeminormedAddCommGroup U] [NormedSpace ℝ U] :
    IsProperPotential (fun u : U ↦ ((1 / 2 * ‖u‖ ^ 2 : ℝ) : EReal)) ∧
      LowerSemicontinuous (fun u : U ↦ ((1 / 2 * ‖u‖ ^ 2 : ℝ) : EReal)) ∧
      IsStronglyConvexPotential (fun u : U ↦ ((1 / 2 * ‖u‖ ^ 2 : ℝ) : EReal)) 1 := by
  have heq : (fun u : U ↦ ((1 / 2 * ‖u‖ ^ 2 : ℝ) : EReal)) =
      fun u : U ↦ ((1 / 2 * ‖u‖ ^ 2 : ℝ) : EReal) + charIndicator Set.univ u := by
    ext u; rw [charIndicator_of_mem (mem_univ u), add_zero]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous, ?_⟩
  rw [heq]; exact isStronglyConvexPotential_quad_add_charIndicator zero_lt_one convex_univ

/-- On any nontrivial real normed space $U$, $\psi(u) := \frac{1}{2}\|u\|^2$ is a nonconstant,
proper, lower semicontinuous, $1$-strongly convex extended-real potential. -/
theorem exists_nontrivial_isStronglyConvexPotential (U : Type*) [NormedAddCommGroup U]
    [NormedSpace ℝ U] [Nontrivial U] :
    ∃ (ψ : U → EReal) (u₁ u₂ : U), u₁ ≠ u₂ ∧ ψ u₁ ≠ ψ u₂ ∧ IsProperPotential ψ ∧
      LowerSemicontinuous ψ ∧ IsStronglyConvexPotential ψ 1 := by
  obtain ⟨e, he⟩ := exists_ne (0 : U)
  obtain ⟨hprop, hlsc, hsc⟩ := halfNormSq_regularity U
  refine ⟨fun u ↦ ((1 / 2 * ‖u‖ ^ 2 : ℝ) : EReal), 0, e, he.symm, ?_, hprop, hlsc, hsc⟩
  rw [ne_eq, EReal.coe_eq_coe_iff, norm_zero]
  have hpos : 0 < ‖e‖ := norm_pos_iff.mpr he
  nlinarith

/-- On any nontrivial real normed space $U$, the constant zero potential $\psi \equiv 0$ fails
`IsStronglyConvexPotential` for every $\alpha \in \mathbb{R}$. -/
theorem not_isStronglyConvexPotential_const_zero (U : Type*) [NormedAddCommGroup U]
    [NormedSpace ℝ U] [Nontrivial U] (α : ℝ) :
    ¬ IsStronglyConvexPotential (fun _ : U ↦ (0 : EReal)) α := by
  rintro ⟨hα, -, hconv⟩
  obtain ⟨e, he⟩ := exists_ne (0 : U)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  set r : ℝ := -(α / 2 * ‖e‖ ^ 2)
  have hp : (e, r) ∈ {q : U × ℝ | shiftedPotential (fun _ : U ↦ (0 : EReal)) α q.1 ≤ q.2} := by
    change (0 : EReal) - ((α / 2 * ‖e‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal)
    rw [← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]; dsimp only [r]; linarith
  have hq : (-e, r) ∈ {q : U × ℝ | shiftedPotential (fun _ : U ↦ (0 : EReal)) α q.1 ≤ q.2} := by
    change (0 : EReal) - ((α / 2 * ‖-e‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal)
    rw [norm_neg, ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    dsimp only [r]; linarith
  have hmid := hconv hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_neg, ← sub_eq_add_neg,
    sub_self, shiftedPotential_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, EReal.coe_zero, sub_zero, smul_eq_mul, ← left_distrib] at hmid
  have hr_eq : (1 / 2 : ℝ) * (r + r) = r := by ring
  rw [hr_eq] at hmid
  have hr_nonneg : 0 ≤ r := EReal.coe_nonneg.mp hmid
  dsimp only [r] at hr_nonneg
  nlinarith [mul_pos (half_pos hα) (sq_pos_of_pos he_pos)]

/-- On any nontrivial real normed space $U$, the norm potential $\psi(u) := \|u\|$ is nonconstant,
proper, lower semicontinuous, and has convex real epigraph, yet fails `IsStronglyConvexPotential`
for every $\alpha \in \mathbb{R}$. -/
theorem exists_nontrivial_not_isStronglyConvexPotential (U : Type*) [NormedAddCommGroup U]
    [NormedSpace ℝ U] [Nontrivial U] :
    ∃ (ψ : U → EReal) (u₁ u₂ : U), u₁ ≠ u₂ ∧ ψ u₁ ≠ ψ u₂ ∧ IsProperPotential ψ ∧
      LowerSemicontinuous ψ ∧ Convex ℝ {q : U × ℝ | ψ q.1 ≤ q.2} ∧
      ∀ α : ℝ, ¬ IsStronglyConvexPotential ψ α := by
  obtain ⟨e, he⟩ := exists_ne (0 : U)
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  set ψ : U → EReal := fun u ↦ (‖u‖ : EReal)
  have hconv : Convex ℝ {q : U × ℝ | ψ q.1 ≤ q.2} := by
    convert (convexOn_univ_norm (E := U)).convex_epigraph using 1; ext ⟨u, r⟩; simp [ψ]
  refine ⟨ψ, 0, e, he.symm, ?_, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous, hconv,
    fun α ⟨hα, _, hsc⟩ ↦ ?_⟩
  · rw [ne_eq, EReal.coe_eq_coe_iff, norm_zero]; exact he_pos.ne
  · have ht_pos : 0 < 4 / (α * ‖e‖) := by positivity
    set w : U := (4 / (α * ‖e‖)) • e
    have hw_norm : ‖w‖ = 4 / α := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      field_simp [hα.ne', he_pos.ne']
    set r : ℝ := ‖w‖ - α / 2 * ‖w‖ ^ 2
    have hp : (w, r) ∈ {q : U × ℝ | shiftedPotential ψ α q.1 ≤ q.2} := by
      change (‖w‖ : EReal) - ((α / 2 * ‖w‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal)
      rw [← EReal.coe_sub]
    have hq : (-w, r) ∈ {q : U × ℝ | shiftedPotential ψ α q.1 ≤ q.2} := by
      change (‖-w‖ : EReal) - ((α / 2 * ‖-w‖ ^ 2 : ℝ) : EReal) ≤ (r : EReal)
      rw [norm_neg, ← EReal.coe_sub]
    have hmid := hsc hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_neg, ← sub_eq_add_neg,
      sub_self, shiftedPotential_apply, ψ, norm_zero, EReal.coe_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, smul_eq_mul,
      ← left_distrib] at hmid
    have hr_eq : (1 / 2 : ℝ) * (r + r) = r := by ring
    rw [hr_eq] at hmid
    have hr_nonneg : 0 ≤ r := EReal.coe_nonneg.mp hmid
    have hr_val : r = -(4 / α) := by dsimp only [r]; rw [hw_norm]; field_simp [hα.ne']; ring
    linarith [div_pos (by norm_num : (0 : ℝ) < 4) hα]

/-- On any nontrivial real normed inner product space $U$, there exist a convex half-space
$U_1 \subseteq U$ containing $0$ and a functional $G : U \to \mathbb{R}$ that is relatively Gâteaux
differentiable relative to $U_1$ at $0$, yet not relatively Gâteaux differentiable relative to
`Set.univ` at $0$. -/
theorem exists_nontrivial_differentiableRelGateauxAt (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [Nontrivial U] :
    ∃ (G : U → ℝ) (U₁ : Set U), Convex ℝ U₁ ∧ (0 : U) ∈ U₁ ∧
      DifferentiableRelGateauxAt G U₁ 0 ∧ ¬ DifferentiableRelGateauxAt G Set.univ 0 := by
  obtain ⟨e, he⟩ := exists_ne (0 : U)
  have he_sq : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he)
  set U₁ : Set U := {u : U | 0 ≤ ⟪e, u⟫_ℝ}
  set G : U → ℝ := fun u ↦ |⟪e, u⟫_ℝ|
  have hU₁ : Convex ℝ U₁ := fun u₁ hu₁ u₂ hu₂ a b ha hb _ ↦ by
    simp only [Set.mem_ofPred_eq, U₁, inner_add_right, real_inner_smul_right] at hu₁ hu₂ ⊢
    exact add_nonneg (mul_nonneg ha hu₁) (mul_nonneg hb hu₂)
  have hpos : HasRelGateauxGradAt G U₁ e 0 := by
    rw [hasRelGateauxGradAt_iff]; intro h ⟨lam, hlam, hmem⟩
    simp only [Set.mem_ofPred_eq, U₁, zero_add, real_inner_smul_right] at hmem
    have heh : 0 ≤ ⟪e, h⟫_ℝ := nonneg_of_mul_nonneg_right hmem hlam
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ⟪e, h⟫_ℝ = t⁻¹ * (G (0 + t • h) - G 0) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [G, zero_add, inner_zero_right, abs_zero, sub_zero, real_inner_smul_right,
        abs_mul, abs_of_pos ht, abs_of_nonneg heh]
      field_simp [ht.ne']
    exact tendsto_const_nhds.congr' hev
  refine ⟨G, U₁, hU₁, by simp [U₁], ⟨e, hpos⟩, ?_⟩
  rintro ⟨g, hg⟩
  have hge : ⟪g, e⟫_ℝ = ‖e‖ ^ 2 := by
    have hlim := (hasRelGateauxGradAt_iff.mp hg) e ⟨1, zero_lt_one, mem_univ _⟩
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖e‖ ^ 2 = t⁻¹ * (G (0 + t • e) - G 0) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [G, zero_add, inner_zero_right, abs_zero, sub_zero, real_inner_smul_right,
        real_inner_self_eq_norm_sq, abs_mul, abs_of_pos ht, abs_of_nonneg (sq_nonneg ‖e‖)]
      field_simp [ht.ne']
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)
  have hgne : ⟪g, -e⟫_ℝ = ‖e‖ ^ 2 := by
    have hlim := (hasRelGateauxGradAt_iff.mp hg) (-e) ⟨1, zero_lt_one, mem_univ _⟩
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖e‖ ^ 2 = t⁻¹ * (G (0 + t • -e) - G 0) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [G, zero_add, inner_zero_right, abs_zero, sub_zero, real_inner_smul_right,
        inner_neg_right, real_inner_self_eq_norm_sq, abs_mul, abs_neg, abs_of_pos ht,
        abs_of_nonneg (sq_nonneg ‖e‖)]
      field_simp [ht.ne']
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)
  rw [inner_neg_right] at hgne; linarith

/-- Non-tautology witness for `DifferentiableRelGateauxAt`: on any nontrivial real normed inner
product space $U$, there exists a nonconstant functional that is not relatively Gâteaux
differentiable relative to `Set.univ` at $0$. -/
theorem exists_nontrivial_not_differentiableRelGateauxAt (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [Nontrivial U] :
    ∃ G : U → ℝ, (∃ u₁ u₂ : U, u₁ ≠ u₂ ∧ G u₁ ≠ G u₂) ∧
      ¬ DifferentiableRelGateauxAt G Set.univ 0 := by
  obtain ⟨G, -, -, -, -, hnot⟩ := exists_nontrivial_differentiableRelGateauxAt U
  refine ⟨G, ?_, hnot⟩
  by_contra hconst; push Not at hconst
  have hG_const : G = fun _ ↦ G 0 := funext fun u ↦ by
    by_cases hu : u = 0
    · subst hu; rfl
    · exact (hconst 0 u (Ne.symm hu)).symm
  rw [hG_const] at hnot
  exact hnot ⟨0, hasRelGateauxGradAt_const (G 0) Set.univ 0⟩

/-- Closed-form evaluation of `compositeCriticality` for $\psi(u) = \frac{1}{2}\|u\|^2$ ($\alpha =
1$) on a complete real Hilbert space: $\chi_{\psi, 1}(g, u) = \|u + g\|$. -/
theorem compositeCriticality_half_norm_sq {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (g u : U) :
    compositeCriticality (fun z : U ↦ ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) 1 g u = ‖u + g‖ := by
  set ψ : U → EReal := fun z ↦ ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hsh : shiftedPotential ψ 1 = fun _ ↦ (0 : EReal) := by
    ext z; change ψ z - ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal) = 0
    dsimp only [ψ]; rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
  have hprop : IsProperPotential (fun _ : U ↦ (0 : EReal)) :=
    ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
  have hconv : Convex ℝ {q : U × ℝ | (0 : EReal) ≤ q.2} := by
    convert (convex_epigraph_charIndicator_iff (E := U) (S := Set.univ)).mpr convex_univ using 1
    ext ⟨z, r⟩; simp
  have hlsc : LowerSemicontinuous (fun _ : U ↦ (0 : EReal)) := continuous_const.lowerSemicontinuous
  have hprox_id : ∀ x : U, proximalOp (fun _ : U ↦ (0 : EReal)) 1 x = x := fun x ↦
    (proximalOp_eq_self_iff_isMinOn hprop hconv hlsc zero_lt_one).mpr
      (isMinOn_univ_iff.mpr fun _ ↦ le_rfl)
  rw [compositeCriticality_apply, hsh, hprox_id, one_smul]
  congr 1; abel

/-- Positive witness for composite stationarity on any nontrivial complete real Hilbert space:
there exist a strongly convex proper lower-semicontinuous potential $\psi$ and nonzero $g, u \in U$
with $\chi_{\psi, 1}(g, u) = 0$. -/
theorem exists_nontrivial_compositeCriticality_eq_zero (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [Nontrivial U] :
    ∃ (ψ : U → EReal) (g u : U), g ≠ 0 ∧ u ≠ 0 ∧ IsProperPotential ψ ∧ LowerSemicontinuous ψ ∧
      IsStronglyConvexPotential ψ 1 ∧ compositeCriticality ψ 1 g u = 0 := by
  obtain ⟨e, he⟩ := exists_ne (0 : U)
  obtain ⟨hprop, hlsc, hsc⟩ := halfNormSq_regularity U
  refine ⟨fun z ↦ ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal), e, -e, he, neg_ne_zero.mpr he,
    hprop, hlsc, hsc, ?_⟩
  rw [compositeCriticality_half_norm_sq, neg_add_cancel, norm_zero]

/-- Non-stationarity witness on any nontrivial complete real Hilbert space: there exist a strongly
convex proper lower-semicontinuous potential $\psi$ and $g, u \in U$ with
$\chi_{\psi, 1}(g, u) > 0$. -/
theorem exists_nontrivial_compositeCriticality_pos (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [Nontrivial U] :
    ∃ (ψ : U → EReal) (g u : U), IsProperPotential ψ ∧ LowerSemicontinuous ψ ∧
      IsStronglyConvexPotential ψ 1 ∧ 0 < compositeCriticality ψ 1 g u := by
  obtain ⟨e, he⟩ := exists_ne (0 : U)
  obtain ⟨hprop, hlsc, hsc⟩ := halfNormSq_regularity U
  refine ⟨fun z ↦ ((1 / 2 * ‖z‖ ^ 2 : ℝ) : EReal), e, 0, hprop, hlsc, hsc, ?_⟩
  rw [compositeCriticality_half_norm_sq, zero_add]; exact norm_pos_iff.mpr he

end Witnesses

end VariationalAnalysis
