module

public import PaperLib.Optimization.FirstOrder.BregmanMirror.Legendre
public import PaperLib.Optimization.VariationalAnalysis.UniformConvexity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Subgradient Bregman Distances and `p`-Convex Conjugate Regularity

Nonsmooth subgradient-indexed Bregman distances on real inner product and Hilbert spaces,
`p`-convex extended-real potentials (`p > 1`), subgradient Bregman `p`-growth, and Zălinescu's
dimension-free Hilbert-space `p`-convex conjugate regularity theorem: equivalence of segment
`p`-convexity and Bregman `p`-growth, full dual domain, global Fréchet differentiability and
`(1 / (p - 1))`-Hölder `C¹` conjugate regularity, primal-dual optimality, composite Bregman curve
derivatives, and dual `p*`-power upper bounds.

## Main declarations

- Subgradient Bregman distances & identities: `subgradBregmanEReal`, `subgradBregman`,
  `subgradBregmanEReal_eq_coe_subgradBregman`, `subgradBregmanEReal_eq_top_of_eq_top`,
  `subgradBregman_self`, `subgradBregmanEReal_self`, `subgradBregman_eq_erealBregmanDiv`,
  `subgradBregman_eq_erealBregmanDiv_of_mem_subdifferential`, `subgradBregmanEReal_nonneg`,
  `subgradBregman_nonneg`, `subgradBregman_three_point`, `subgradBregman_eq_add_three_point`,
  `subgradBregman_sub_subgradBregman`, `subgradBregman_eq_sub_three_point`,
  `subgradBregman_add_symm`, `toReal_add_legendreConj_of_mem_subdifferential`,
  `fenchelConjugate_ne_top_of_mem_subdifferential`,
  `fenchelConjugate_ne_bot_of_mem_subdifferential`,
  `subgradBregman_eq_toReal_add_legendreConj_sub`, `subgradBregman_eq_legendreConj_sub`,
  `mem_subdifferential_iff_mem_subdifferential_fenchelConjugate`.
- `p`-convexity, Zălinescu duality & witnesses: `IsPConvexWith`, `isPConvexWith_iff_forall_Icc`,
  `IsPConvex`, `HasBregmanPGrowth`, `hasBregmanPGrowth_iff_subgradBregman`,
  `HasBregmanPGrowth.le_subgradBregman`, `IsPConvexWith.hasBregmanPGrowth`,
  `HasBregmanPGrowth.isPConvexWith`, `exists_isPConvexWith_iff_exists_hasBregmanPGrowth`,
  `isPConvex_iff_exists_hasBregmanPGrowth`, `IsPConvexWith.isSupercoercive`,
  `HasBregmanPGrowth.isSupercoercive`, `mem_subdifferential_iff_isMinOn_sub_inner`,
  `norm_sub_le_of_hasBregmanPGrowth`, `fenchelConjugate_ne_top_of_hasBregmanPGrowth`,
  `effDom_fenchelConjugate_eq_univ_of_hasBregmanPGrowth`,
  `fenchelConjugate_eq_coe_legendreConj_of_hasBregmanPGrowth`,
  `hasGradientAt_legendreConj_of_mem_subdifferential`,
  `differentiable_legendreConj_of_hasBregmanPGrowth`,
  `eq_gradient_legendreConj_iff_mem_subdifferential`, `gradient_legendreConj_mem_subdifferential`,
  `gradient_legendreConj_ne_top`, `eq_gradient_legendreConj_iff_isMinOn`,
  `norm_gradient_legendreConj_sub_le`, `continuous_gradient_legendreConj_of_hasBregmanPGrowth`,
  `contDiff_one_legendreConj_of_hasBregmanPGrowth`,
  `hasDerivAt_subgradBregman_gradient_legendreConj`, `subgradBregman_le_dual_rpow`,
  `inGamma0_half_norm_sq`, `isPConvexWith_half_norm_sq`, `isPConvex_half_norm_sq`,
  `hasBregmanPGrowth_half_norm_sq`, `subdifferential_half_norm_sq`, `subgradBregman_half_norm_sq`,
  `legendreConj_half_norm_sq`, `gradient_legendreConj_half_norm_sq`, `inGamma0_pow_four`,
  `subdifferential_pow_four`, `hasBregmanPGrowth_pow_four`, `isPConvexWith_pow_four_one_fourth`,
  `not_isPConvexWith_pow_four_of_gt`, `not_isPConvexWith_pow_four_one_third`.

## References

* Min Zhong, Wei Wang, *On the asymptotical regularization with convex constraints for inverse
  problems*, arXiv:2110.03242 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsCoercive IsProperPotential IsSupercoercive)
open scoped ENNReal InnerProductSpace

namespace PaperLib.Optimization

/-! ### Subgradient Bregman Distance Definitions and Smooth Bridges -/

section SubgradBregmanDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extended-real subgradient Bregman distance `Θ xBar - Θ x - ⟪ξ, xBar - x⟫_ℝ`. -/
@[expose] noncomputable def subgradBregmanEReal (Θ : H → EReal) (ξ xBar x : H) : EReal :=
  Θ xBar - Θ x - (⟪ξ, xBar - x⟫_ℝ : EReal)

/-- Definitional unfolding of `subgradBregmanEReal`. -/
theorem subgradBregmanEReal_def (Θ : H → EReal) (ξ xBar x : H) :
    subgradBregmanEReal Θ ξ xBar x = Θ xBar - Θ x - (⟪ξ, xBar - x⟫_ℝ : EReal) := rfl

/-- Evaluation formula for `subgradBregmanEReal`. -/
@[grind =] theorem subgradBregmanEReal_apply (Θ : H → EReal) (ξ xBar x : H) :
    subgradBregmanEReal Θ ξ xBar x = Θ xBar - Θ x - (⟪ξ, xBar - x⟫_ℝ : EReal) := rfl

/-- Real-valued subgradient Bregman distance `(Θ xBar).toReal - (Θ x).toReal - ⟪ξ, xBar - x⟫_ℝ`. -/
@[expose] noncomputable def subgradBregman (Θ : H → EReal) (ξ xBar x : H) : ℝ :=
  (Θ xBar).toReal - (Θ x).toReal - ⟪ξ, xBar - x⟫_ℝ

/-- Definitional unfolding of `subgradBregman`. -/
theorem subgradBregman_def (Θ : H → EReal) (ξ xBar x : H) :
    subgradBregman Θ ξ xBar x = (Θ xBar).toReal - (Θ x).toReal - ⟪ξ, xBar - x⟫_ℝ := rfl

/-- Evaluation formula for `subgradBregman`. -/
@[grind =] theorem subgradBregman_apply (Θ : H → EReal) (ξ xBar x : H) :
    subgradBregman Θ ξ xBar x = (Θ xBar).toReal - (Θ x).toReal - ⟪ξ, xBar - x⟫_ℝ := rfl

/-- On finite values, `subgradBregmanEReal` is the coercion of `subgradBregman`. -/
theorem subgradBregmanEReal_eq_coe_subgradBregman {Θ : H → EReal} {xBar x : H}
    (hxBar_top : Θ xBar ≠ ⊤) (hxBar_bot : Θ xBar ≠ ⊥) (hx_top : Θ x ≠ ⊤) (hx_bot : Θ x ≠ ⊥)
    (ξ : H) : subgradBregmanEReal Θ ξ xBar x = (subgradBregman Θ ξ xBar x : EReal) := by
  rw [subgradBregmanEReal_def, subgradBregman_def]
  conv_lhs => rw [← EReal.coe_toReal hxBar_top hxBar_bot, ← EReal.coe_toReal hx_top hx_bot]
  rw [← EReal.coe_sub, ← EReal.coe_sub]

/-- Outside `dom Θ` (`Θ xBar = ⊤`) relative to `Θ x ≠ ⊤`, `subgradBregmanEReal Θ ξ xBar x = ⊤`. -/
theorem subgradBregmanEReal_eq_top_of_eq_top {Θ : H → EReal} {xBar x : H}
    (hxBar : Θ xBar = ⊤) (hx : Θ x ≠ ⊤) (ξ : H) : subgradBregmanEReal Θ ξ xBar x = ⊤ := by
  rw [subgradBregmanEReal_def, hxBar]
  cases hΘx : Θ x <;> simp_all

/-- Diagonal vanishing of `subgradBregman`. -/
@[simp, grind =] theorem subgradBregman_self (Θ : H → EReal) (ξ x : H) :
    subgradBregman Θ ξ x x = 0 := by simp [subgradBregman_def]

/-- Diagonal vanishing of `subgradBregmanEReal` at any point where `Θ x` is finite. -/
@[simp] theorem subgradBregmanEReal_self {Θ : H → EReal} {x : H}
    (hx_top : Θ x ≠ ⊤) (hx_bot : Θ x ≠ ⊥) (ξ : H) : subgradBregmanEReal Θ ξ x x = 0 := by
  rw [subgradBregmanEReal_eq_coe_subgradBregman hx_top hx_bot hx_top hx_bot, subgradBregman_self,
    EReal.coe_zero]

/-- On a Hilbert space, at a point `x` where `z ↦ (Θ z).toReal` is Fréchet differentiable,
`subgradBregman` indexed by `gradient (fun z ↦ (Θ z).toReal) x` equals `erealBregmanDiv`. -/
theorem subgradBregman_eq_erealBregmanDiv [CompleteSpace H] {Θ : H → EReal} {x : H}
    (hx : DifferentiableAt ℝ (fun z ↦ (Θ z).toReal) x) (xBar : H) :
    subgradBregman Θ (gradient (fun z ↦ (Θ z).toReal) x) xBar x = erealBregmanDiv Θ xBar x :=
  (erealBregmanDiv_eq_inner hx xBar).symm

/-- On a Hilbert space, if `ξ ∈ ∂Θ(x)` and `Θ` is finite near `x` with differentiable real
representative at `x`, then `subgradBregman Θ ξ xBar x = erealBregmanDiv Θ xBar x`. -/
theorem subgradBregman_eq_erealBregmanDiv_of_mem_subdifferential [CompleteSpace H]
    {Θ : H → EReal} {x ξ : H} (hξ : ξ ∈ subdifferential (innerₗ H) Θ x)
    (hdom : ∀ᶠ z in 𝓝 x, Θ z ≠ ⊤) (hx : DifferentiableAt ℝ (fun z ↦ (Θ z).toReal) x) (xBar : H) :
    subgradBregman Θ ξ xBar x = erealBregmanDiv Θ xBar x := by
  rw [← TauCeti.gradient_toReal_eq_of_mem_subdifferential hξ hdom hx,
    subgradBregman_eq_erealBregmanDiv hx]

end SubgradBregmanDefs

/-! ### Nonnegativity, Algebraic Identities, and Fenchel–Young Conjugate Representations -/

section SubgradBregmanIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nonnegativity of `subgradBregman` on the effective domain for `ξ ∈ ∂Θ(x)`. -/
theorem subgradBregman_nonneg {Θ : H → EReal} {x ξ xBar : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x) (hxBar : Θ xBar ≠ ⊤) :
    0 ≤ subgradBregman Θ ξ xBar x := by
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hξ hxBar
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  rw [subgradBregman_def]; linarith

/-- Global nonnegativity of `subgradBregmanEReal` for `ξ ∈ ∂Θ(x)`. -/
theorem subgradBregmanEReal_nonneg {Θ : H → EReal} {x ξ : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x) (xBar : H) :
    0 ≤ subgradBregmanEReal Θ ξ xBar x := by
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ
  have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hξ
  rcases eq_or_ne (Θ xBar) ⊤ with hxBar_top | hxBar_fin
  · rw [subgradBregmanEReal_eq_top_of_eq_top hxBar_top hx_top]; exact le_top
  · rw [subgradBregmanEReal_eq_coe_subgradBregman hxBar_fin
      (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hξ xBar) hx_top hx_bot]
    exact EReal.coe_nonneg.mpr (subgradBregman_nonneg hξ hxBar_fin)

/-- Three-point identity for `subgradBregman` (difference form anchored at `x₂`). -/
theorem subgradBregman_three_point (Θ : H → EReal) (ξ₁ ξ₂ x x₁ x₂ : H) :
    subgradBregman Θ ξ₁ x x₁ - subgradBregman Θ ξ₂ x x₂ =
      subgradBregman Θ ξ₁ x₂ x₁ + ⟪ξ₂ - ξ₁, x - x₂⟫_ℝ := by
  simp only [subgradBregman_def, inner_sub_left, inner_sub_right]; ring

/-- Rearranged three-point decomposition for `subgradBregman` anchored at `x₂`. -/
theorem subgradBregman_eq_add_three_point (Θ : H → EReal) (ξ₁ ξ₂ x x₁ x₂ : H) :
    subgradBregman Θ ξ₁ x x₁ =
      subgradBregman Θ ξ₂ x x₂ + subgradBregman Θ ξ₁ x₂ x₁ + ⟪ξ₂ - ξ₁, x - x₂⟫_ℝ := by
  linarith [subgradBregman_three_point Θ ξ₁ ξ₂ x x₁ x₂]

/-- Three-point identity for `subgradBregman` (difference form anchored at `x₁`). -/
theorem subgradBregman_sub_subgradBregman (Θ : H → EReal) (ξ₁ ξ₂ x x₁ x₂ : H) :
    subgradBregman Θ ξ₁ x x₁ - subgradBregman Θ ξ₂ x x₂ =
      -subgradBregman Θ ξ₂ x₁ x₂ + ⟪ξ₂ - ξ₁, x - x₁⟫_ℝ := by
  simp only [subgradBregman_def, inner_sub_left, inner_sub_right]; ring

/-- Rearranged three-point identity for `subgradBregman` anchored at `x₁`. -/
theorem subgradBregman_eq_sub_three_point (Θ : H → EReal) (ξ₁ ξ₂ x x₁ x₂ : H) :
    subgradBregman Θ ξ₁ x x₁ =
      subgradBregman Θ ξ₂ x x₂ - subgradBregman Θ ξ₂ x₁ x₂ + ⟪ξ₂ - ξ₁, x - x₁⟫_ℝ := by
  linarith [subgradBregman_sub_subgradBregman Θ ξ₁ ξ₂ x x₁ x₂]

/-- Symmetric subgradient Bregman identity:
$D_{\xi_1}\Theta(x_2, x_1) + D_{\xi_2}\Theta(x_1, x_2) = \langle \xi_1 - \xi_2, x_1 - x_2 \rangle$.
-/
theorem subgradBregman_add_symm (Θ : H → EReal) (ξ₁ ξ₂ x₁ x₂ : H) :
    subgradBregman Θ ξ₁ x₂ x₁ + subgradBregman Θ ξ₂ x₁ x₂ = ⟪ξ₁ - ξ₂, x₁ - x₂⟫_ℝ := by
  simp only [subgradBregman_def, inner_sub_left, inner_sub_right]; ring

/-- Fenchel–Young equality in real form via `legendreConj` for `ξ ∈ ∂Θ(x)`. -/
theorem toReal_add_legendreConj_of_mem_subdifferential {Θ : H → EReal} {x ξ : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x) : (Θ x).toReal + legendreConj Θ ξ = ⟪ξ, x⟫_ℝ := by
  rw [legendreConj_def,
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hξ,
    innerₗ_apply_apply, real_inner_comm]

/-- For `ξ ∈ ∂Θ(x)`, `fenchelConjugate (innerₗ H) Θ ξ ≠ ⊤`. -/
theorem fenchelConjugate_ne_top_of_mem_subdifferential {Θ : H → EReal} {x ξ : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x) : fenchelConjugate (innerₗ H) Θ ξ ≠ ⊤ :=
  TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hξ

/-- For `ξ ∈ ∂Θ(x)`, `fenchelConjugate (innerₗ H) Θ ξ ≠ ⊥`. -/
theorem fenchelConjugate_ne_bot_of_mem_subdifferential {Θ : H → EReal} {x ξ : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x) : fenchelConjugate (innerₗ H) Θ ξ ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (innerₗ H)
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ) ξ

/-- Primal–dual Fenchel–Young formula for `subgradBregman` when `ξ ∈ ∂Θ(x)`. -/
theorem subgradBregman_eq_toReal_add_legendreConj_sub {Θ : H → EReal} {x ξ xBar : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x) :
    subgradBregman Θ ξ xBar x = (Θ xBar).toReal + legendreConj Θ ξ - ⟪ξ, xBar⟫_ℝ := by
  have hfy := toReal_add_legendreConj_of_mem_subdifferential hξ
  rw [subgradBregman_def, inner_sub_right]; linarith

/-- Purely dual representation of `subgradBregman` for `ξ ∈ ∂Θ(x)` and `ξBar ∈ ∂Θ(xBar)`. -/
theorem subgradBregman_eq_legendreConj_sub {Θ : H → EReal} {x xBar ξ ξBar : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x)
    (hξBar : ξBar ∈ subdifferential (innerₗ H) Θ xBar) :
    subgradBregman Θ ξ xBar x =
      legendreConj Θ ξ - legendreConj Θ ξBar - ⟪xBar, ξ - ξBar⟫_ℝ := by
  have hfy := toReal_add_legendreConj_of_mem_subdifferential hξBar
  rw [real_inner_comm] at hfy
  rw [subgradBregman_eq_toReal_add_legendreConj_sub hξ, real_inner_comm xBar ξ, inner_sub_right]
  linarith

/-- Hilbert-space Fenchel–Moreau subdifferential reciprocity for `Θ ∈ Γ₀(H)`:
$\xi \in \partial\Theta(x) \iff x \in \partial\Theta^*(\xi)$. -/
theorem mem_subdifferential_iff_mem_subdifferential_fenchelConjugate [CompleteSpace H]
    {Θ : H → EReal} (hΘ : InGamma0 Θ) {x ξ : H} :
    ξ ∈ subdifferential (innerₗ H) Θ x ↔
      x ∈ subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) Θ) ξ :=
  hΘ.mem_subdifferential_fenchelConjugate_iff.symm

end SubgradBregmanIdentities

/-! ### `p`-Convex Potentials and Subgradient Bregman `p`-Growth -/

section PConvexDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A functional $\Theta : H \to \overline{\mathbb{R}}$ is *$p$-convex with constant $c_0$* if
$c_0 > 0$, $p > 1$, and $\Theta$ is uniformly convex with modulus $t \mapsto c_0 |t|^p$. -/
@[expose] def IsPConvexWith (c₀ p : ℝ) (Θ : H → EReal) : Prop :=
  0 < c₀ ∧ 1 < p ∧
    VariationalAnalysis.IsUniformlyConvexWith (fun t : ℝ ↦ ENNReal.ofReal (c₀ * |t| ^ p)) Θ

/-- Definitional unfolding of `IsPConvexWith`. -/
theorem isPConvexWith_def (c₀ p : ℝ) (Θ : H → EReal) :
    IsPConvexWith c₀ p Θ = (0 < c₀ ∧ 1 < p ∧
      VariationalAnalysis.IsUniformlyConvexWith (fun t : ℝ ↦ ENNReal.ofReal (c₀ * |t| ^ p)) Θ) :=
  rfl

/-- Characterization of `IsPConvexWith`. -/
@[grind =] theorem isPConvexWith_iff {c₀ p : ℝ} {Θ : H → EReal} :
    IsPConvexWith c₀ p Θ ↔ 0 < c₀ ∧ 1 < p ∧
      VariationalAnalysis.IsUniformlyConvexWith (fun t : ℝ ↦ ENNReal.ofReal (c₀ * |t| ^ p)) Θ :=
  Iff.rfl

/-- Positivity of `c₀` from `IsPConvexWith c₀ p Θ`. -/
theorem IsPConvexWith.c₀_pos {c₀ p : ℝ} {Θ : H → EReal} (h : IsPConvexWith c₀ p Θ) : 0 < c₀ := h.1

/-- Exponent bound `1 < p` from `IsPConvexWith c₀ p Θ`. -/
theorem IsPConvexWith.one_lt_p {c₀ p : ℝ} {Θ : H → EReal} (h : IsPConvexWith c₀ p Θ) : 1 < p :=
  h.2.1

/-- Underlying `IsUniformlyConvexWith` modulus from `IsPConvexWith`. -/
theorem IsPConvexWith.isUniformlyConvexWith {c₀ p : ℝ} {Θ : H → EReal}
    (h : IsPConvexWith c₀ p Θ) :
    VariationalAnalysis.IsUniformlyConvexWith (fun t : ℝ ↦ ENNReal.ofReal (c₀ * |t| ^ p)) Θ :=
  h.2.2

/-- Every `p`-convex functional has convex real epigraph. -/
theorem IsPConvexWith.convex_epigraph {c₀ p : ℝ} {Θ : H → EReal} (h : IsPConvexWith c₀ p Θ) :
    Convex ℝ {q : H × ℝ | Θ q.1 ≤ (q.2 : EReal)} :=
  h.isUniformlyConvexWith.convex_epigraph

/-- Closed-segment `[0, 1]` characterization of `IsPConvexWith c₀ p Θ`:
$\Theta(t x + (1 - t)\bar{x}) + c_0 t(1 - t)\|x - \bar{x}\|^p \le
t\Theta(x) + (1 - t)\Theta(\bar{x})$ for all $x, \bar{x} \in H$ and $t \in [0, 1]$. -/
theorem isPConvexWith_iff_forall_Icc {c₀ p : ℝ} {Θ : H → EReal} :
    IsPConvexWith c₀ p Θ ↔ 0 < c₀ ∧ 1 < p ∧ ∀ x xBar : H, ∀ t ∈ Icc (0 : ℝ) 1,
      Θ (t • x + (1 - t) • xBar) + ((c₀ * t * (1 - t) * ‖x - xBar‖ ^ p : ℝ) : EReal) ≤
        (t : EReal) * Θ x + ((1 - t : ℝ) : EReal) * Θ xBar := by
  rw [isPConvexWith_iff, VariationalAnalysis.isUniformlyConvexWith_iff]
  refine and_congr_right fun hc₀ ↦ and_congr_right fun hp ↦
    ⟨fun huc x xBar t ht ↦ ?_, fun hseg xBar x t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp
    rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp
    have h := @huc xBar x t ⟨ht0, ht1⟩
    rw [abs_of_nonneg (norm_nonneg _), norm_sub_rev xBar x, EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity : 0 ≤ c₀ * ‖x - xBar‖ ^ p), ← EReal.coe_mul,
      show (t * (1 - t)) * (c₀ * ‖x - xBar‖ ^ p) = c₀ * t * (1 - t) * ‖x - xBar‖ ^ p by ring,
      add_comm ((1 - t) • xBar) (t • x), add_comm (((1 - t : ℝ) : EReal) * Θ xBar)] at h
    exact h
  · have h := hseg x xBar t ⟨ht.1.le, ht.2.le⟩
    rw [abs_of_nonneg (norm_nonneg _), norm_sub_rev xBar x, EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity : 0 ≤ c₀ * ‖x - xBar‖ ^ p), ← EReal.coe_mul,
      show (t * (1 - t)) * (c₀ * ‖x - xBar‖ ^ p) = c₀ * t * (1 - t) * ‖x - xBar‖ ^ p by ring,
      add_comm ((1 - t) • xBar) (t • x), add_comm (((1 - t : ℝ) : EReal) * Θ xBar)]
    exact h

/-- A potential $\Theta : H \to \overline{\mathbb{R}}$ is *$p$-convex* if $\Theta \in \Gamma_0(H)$
and there exists $c_0 > 0$ such that `IsPConvexWith c₀ p Θ`. -/
@[expose] def IsPConvex (p : ℝ) (Θ : H → EReal) : Prop :=
  InGamma0 Θ ∧ ∃ c₀ : ℝ, IsPConvexWith c₀ p Θ

/-- Definitional unfolding of `IsPConvex`. -/
theorem isPConvex_def (p : ℝ) (Θ : H → EReal) :
    IsPConvex p Θ = (InGamma0 Θ ∧ ∃ c₀ : ℝ, IsPConvexWith c₀ p Θ) := rfl

/-- Characterization of `IsPConvex`. -/
@[grind =] theorem isPConvex_iff {p : ℝ} {Θ : H → EReal} :
    IsPConvex p Θ ↔ InGamma0 Θ ∧ ∃ c₀ : ℝ, IsPConvexWith c₀ p Θ := Iff.rfl

/-- Subgradient Bregman $p$-growth with constant $c_0$: $c_0 > 0$, $p > 1$, and
$c_0 \|\bar{x} - x\|^p \le \widetilde{D}_\xi \Theta(\bar{x}, x)$ for all $\xi \in \partial\Theta(x)$
and $\bar{x} \in H$. -/
@[expose] def HasBregmanPGrowth (c₀ p : ℝ) (Θ : H → EReal) : Prop :=
  0 < c₀ ∧ 1 < p ∧ ∀ ⦃x ξ : H⦄, ξ ∈ subdifferential (innerₗ H) Θ x → ∀ xBar : H,
    ((c₀ * ‖xBar - x‖ ^ p : ℝ) : EReal) ≤ subgradBregmanEReal Θ ξ xBar x

/-- Definitional unfolding of `HasBregmanPGrowth`. -/
theorem hasBregmanPGrowth_def (c₀ p : ℝ) (Θ : H → EReal) :
    HasBregmanPGrowth c₀ p Θ = (0 < c₀ ∧ 1 < p ∧ ∀ ⦃x ξ : H⦄, ξ ∈ subdifferential (innerₗ H) Θ x →
      ∀ xBar : H, ((c₀ * ‖xBar - x‖ ^ p : ℝ) : EReal) ≤ subgradBregmanEReal Θ ξ xBar x) := rfl

/-- Characterization of `HasBregmanPGrowth`. -/
@[grind =] theorem hasBregmanPGrowth_iff {c₀ p : ℝ} {Θ : H → EReal} :
    HasBregmanPGrowth c₀ p Θ ↔ 0 < c₀ ∧ 1 < p ∧ ∀ ⦃x ξ : H⦄, ξ ∈ subdifferential (innerₗ H) Θ x →
      ∀ xBar : H, ((c₀ * ‖xBar - x‖ ^ p : ℝ) : EReal) ≤ subgradBregmanEReal Θ ξ xBar x := Iff.rfl

/-- Positivity of `c₀` from `HasBregmanPGrowth c₀ p Θ`. -/
theorem HasBregmanPGrowth.c₀_pos {c₀ p : ℝ} {Θ : H → EReal} (h : HasBregmanPGrowth c₀ p Θ) :
    0 < c₀ := h.1

/-- Exponent bound `1 < p` from `HasBregmanPGrowth c₀ p Θ`. -/
theorem HasBregmanPGrowth.one_lt_p {c₀ p : ℝ} {Θ : H → EReal} (h : HasBregmanPGrowth c₀ p Θ) :
    1 < p := h.2.1

/-- Finite-domain real characterization of `HasBregmanPGrowth` via `subgradBregman`. -/
theorem hasBregmanPGrowth_iff_subgradBregman {c₀ p : ℝ} {Θ : H → EReal} :
    HasBregmanPGrowth c₀ p Θ ↔ 0 < c₀ ∧ 1 < p ∧ ∀ ⦃x ξ : H⦄, ξ ∈ subdifferential (innerₗ H) Θ x →
      ∀ ⦃xBar : H⦄, Θ xBar ≠ ⊤ → c₀ * ‖xBar - x‖ ^ p ≤ subgradBregman Θ ξ xBar x := by
  rw [hasBregmanPGrowth_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ξ hξ xBar hxBar ↦ ?_, fun h x ξ hξ xBar ↦ ?_⟩
  · have h1 := h hξ xBar
    rw [subgradBregmanEReal_eq_coe_subgradBregman hxBar
      (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hξ xBar)
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hξ), EReal.coe_le_coe_iff] at h1
    exact h1
  · rcases eq_or_ne (Θ xBar) ⊤ with hxBar_top | hxBar_fin
    · rw [subgradBregmanEReal_eq_top_of_eq_top hxBar_top
        (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ)]; exact le_top
    · rw [subgradBregmanEReal_eq_coe_subgradBregman hxBar_fin
        (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hξ xBar)
        (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ)
        (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hξ), EReal.coe_le_coe_iff]
      exact h hξ hxBar_fin

/-- Real-valued lower bound `c₀ * ‖xBar - x‖ ^ p ≤ subgradBregman Θ ξ xBar x` on `dom Θ`. -/
theorem HasBregmanPGrowth.le_subgradBregman {c₀ p : ℝ} {Θ : H → EReal}
    (hg : HasBregmanPGrowth c₀ p Θ) {x ξ xBar : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x) (hxBar : Θ xBar ≠ ⊤) :
    c₀ * ‖xBar - x‖ ^ p ≤ subgradBregman Θ ξ xBar x :=
  (hasBregmanPGrowth_iff_subgradBregman.mp hg).2.2 hξ hxBar

end PConvexDefs

/-! ### Zălinescu's Hilbert-Space `p`-Convex Bregman and Conjugate Regularity -/

section ZalinescuDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Zălinescu's theorem, part (1a)**: segment `p`-convexity with constant `c₀` implies
subgradient Bregman `p`-growth with the same constant `c₀`. -/
theorem IsPConvexWith.hasBregmanPGrowth {c₀ p : ℝ} {Θ : H → EReal}
    (h : IsPConvexWith c₀ p Θ) : HasBregmanPGrowth c₀ p Θ := by
  refine hasBregmanPGrowth_iff_subgradBregman.mpr ⟨h.c₀_pos, h.one_lt_p, fun x ξ hξ xBar hxBar ↦ ?_⟩
  have hc₀ := h.c₀_pos
  have hle := VariationalAnalysis.add_le_of_mem_subdifferential_of_isUniformlyConvexWith
    h.isUniformlyConvexWith hξ (y := xBar)
  have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ
  have hx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hξ
  have hxBar_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hξ xBar
  rw [abs_of_nonneg (norm_nonneg _), norm_sub_rev x xBar, EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity : 0 ≤ c₀ * ‖xBar - x‖ ^ p)] at hle
  conv_lhs at hle => rw [← EReal.coe_toReal hx_top hx_bot]
  conv_rhs at hle => rw [← EReal.coe_toReal hxBar hxBar_bot]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm] at hle
  rw [subgradBregman_def]; linarith

/-- Subgradient Hölder inverse estimate from Bregman `p`-growth:
if `ξ₁ ∈ ∂Θ(x₁)` and `ξ₂ ∈ ∂Θ(x₂)`, then
`‖x₁ - x₂‖ ≤ (‖ξ₁ - ξ₂‖ / (2 * c₀)) ^ (1 / (p - 1))`. -/
theorem norm_sub_le_of_hasBregmanPGrowth {c₀ p : ℝ} {Θ : H → EReal}
    (hg : HasBregmanPGrowth c₀ p Θ) {x₁ x₂ ξ₁ ξ₂ : H}
    (hξ₁ : ξ₁ ∈ subdifferential (innerₗ H) Θ x₁)
    (hξ₂ : ξ₂ ∈ subdifferential (innerₗ H) Θ x₂) :
    ‖x₁ - x₂‖ ≤ (‖ξ₁ - ξ₂‖ / (2 * c₀)) ^ (1 / (p - 1)) := by
  have hc₀ := hg.c₀_pos; have hp1 : 0 < p - 1 := sub_pos.mpr hg.one_lt_p
  rcases eq_or_ne x₁ x₂ with rfl | hne
  · rw [sub_self, norm_zero]; exact Real.rpow_nonneg (by positivity) _
  · have hd : 0 < ‖x₁ - x₂‖ := norm_sub_pos_iff.mpr hne
    have h1 := hg.le_subgradBregman hξ₁ (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ₂)
    have h2 := hg.le_subgradBregman hξ₂ (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ₁)
    rw [norm_sub_rev x₂ x₁] at h1
    have hsum : 2 * c₀ * ‖x₁ - x₂‖ ^ p ≤ ‖ξ₁ - ξ₂‖ * ‖x₁ - x₂‖ := by
      linarith [subgradBregman_add_symm Θ ξ₁ ξ₂ x₁ x₂, real_inner_le_norm (ξ₁ - ξ₂) (x₁ - x₂)]
    have hpow : ‖x₁ - x₂‖ ^ p = ‖x₁ - x₂‖ ^ (p - 1) * ‖x₁ - x₂‖ := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hd, Real.rpow_one]
    rw [hpow, ← mul_assoc] at hsum
    have hdiv : ‖x₁ - x₂‖ ^ (p - 1) ≤ ‖ξ₁ - ξ₂‖ / (2 * c₀) :=
      (le_div_iff₀ (by positivity : 0 < 2 * c₀)).mpr (by linarith [le_of_mul_le_mul_right hsum hd])
    calc ‖x₁ - x₂‖ = (‖x₁ - x₂‖ ^ (p - 1)) ^ (1 / (p - 1)) := by
          rw [← Real.rpow_mul hd.le, mul_one_div_cancel hp1.ne', Real.rpow_one]
      _ ≤ (‖ξ₁ - ξ₂‖ / (2 * c₀)) ^ (1 / (p - 1)) :=
          Real.rpow_le_rpow (by positivity) hdiv (by positivity)

/-- **Zălinescu's theorem, part (1b)**: on a complete Hilbert space, if `Θ ∈ Γ₀(H)` satisfies
subgradient Bregman `p`-growth with constant `c₀`, then `Θ` is `p`-convex with constant
`2 * c₀ / 4 ^ p`. -/
theorem HasBregmanPGrowth.isPConvexWith [CompleteSpace H] {c₀ p : ℝ} {Θ : H → EReal}
    (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) : IsPConvexWith (2 * c₀ / 4 ^ p) p Θ := by
  have hc₀ := hg.c₀_pos; have hp := hg.one_lt_p
  let ρ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (2 * c₀ * |t| ^ p)
  have hρ0 : ρ 0 = 0 := by simp [ρ, Real.zero_rpow (by linarith : p ≠ 0)]
  have hmono : VariationalAnalysis.IsMonotoneWithModulus ρ (subdifferential (innerₗ H) Θ) := by
    rw [VariationalAnalysis.isMonotoneWithModulus_iff]; intro x y u v hu hv
    have h1 := hg.le_subgradBregman hu (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv)
    have h2 := hg.le_subgradBregman hv (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu)
    rw [norm_sub_rev y x] at h1
    have hsum : 2 * c₀ * ‖x - y‖ ^ p ≤ ⟪x - y, u - v⟫_ℝ := by
      have hsymm := subgradBregman_add_symm Θ u v x y; rw [real_inner_comm] at hsymm; linarith
    dsimp only [ρ]
    rw [abs_of_nonneg (norm_nonneg _), EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity : 0 ≤ 2 * c₀ * ‖x - y‖ ^ p), EReal.coe_le_coe_iff]
    exact hsum
  have huc := VariationalAnalysis.isUniformlyConvexWith_of_isMonotoneWithModulus_subdifferential
    hΘ.isProperPotential hΘ.convex_epigraph hΘ.lowerSemicontinuous hρ0 hmono
  refine ⟨by positivity, hp, ?_⟩
  have hmod : (fun t : ℝ ↦ ENNReal.ofReal (2 * c₀ / 4 ^ p * |t| ^ p)) = fun t ↦ ρ (t / 4) := by
    ext t; dsimp only [ρ]; congr 1
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.div_rpow (abs_nonneg t) (by norm_num)]; ring
  rwa [hmod]

/-- Quantitative existential equivalence between `IsPConvexWith` and `HasBregmanPGrowth` on a
complete Hilbert space for `Θ ∈ Γ₀(H)`. -/
theorem exists_isPConvexWith_iff_exists_hasBregmanPGrowth [CompleteSpace H] {p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) :
    (∃ c₀ : ℝ, IsPConvexWith c₀ p Θ) ↔ ∃ c₀ : ℝ, HasBregmanPGrowth c₀ p Θ :=
  ⟨fun ⟨c₀, hc⟩ ↦ ⟨c₀, hc.hasBregmanPGrowth⟩,
   fun ⟨c₀, hg⟩ ↦ ⟨2 * c₀ / 4 ^ p, hg.isPConvexWith hΘ⟩⟩

/-- Hilbert-space characterization of `IsPConvex p Θ` via subgradient Bregman `p`-growth. -/
theorem isPConvex_iff_exists_hasBregmanPGrowth [CompleteSpace H] {p : ℝ} {Θ : H → EReal} :
    IsPConvex p Θ ↔ InGamma0 Θ ∧ ∃ c₀ : ℝ, HasBregmanPGrowth c₀ p Θ :=
  ⟨fun ⟨hΘ, c₀, hc⟩ ↦ ⟨hΘ, c₀, hc.hasBregmanPGrowth⟩,
   fun ⟨hΘ, _, hg⟩ ↦ ⟨hΘ, _, hg.isPConvexWith hΘ⟩⟩

/-- Every `p`-convex potential in `Γ₀(H)` is supercoercive (`Θ(x) / ‖x‖ → +∞` as `‖x‖ → ∞`). -/
theorem IsPConvexWith.isSupercoercive {c₀ p : ℝ} {Θ : H → EReal}
    (hΘ : InGamma0 Θ) (h : IsPConvexWith c₀ p Θ) : IsSupercoercive Θ := by
  have hc₀ := h.c₀_pos; have hp := h.one_lt_p; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨x₀, hx₀⟩ := hΘ.exists_ne_top
  obtain ⟨ℓ, b, haff, -⟩ := TauCeti.exists_affine_le_of_lt hΘ.convex_epigraph
    hΘ.lowerSemicontinuous hΘ.ne_bot (x₀ := x₀) (t := (Θ x₀).toReal - 1)
    ((EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hΘ.ne_bot x₀)))
  have hseg := (isPConvexWith_iff_forall_Icc.mp h).2.2
  rw [VariationalAnalysis.isSupercoercive_iff]; intro M
  set K : ℝ := max 0 (M + ‖ℓ‖ + |ℓ x₀ + 2 * b - (Θ x₀).toReal|) + 1
  have hK_pos : 0 < K := by positivity
  set R₁ : ℝ := (2 ^ (p + 1) * K / c₀) ^ (1 / (p - 1))
  refine ⟨max (max (2 * ‖x₀‖) 1) R₁, fun z hz ↦ ?_⟩
  rcases eq_or_ne (Θ z) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  have hz_2x₀ : 2 * ‖x₀‖ ≤ ‖z‖ := (le_max_left _ 1).trans ((le_max_left _ R₁).trans hz)
  have hz_1 : 1 ≤ ‖z‖ := (le_max_right _ 1).trans ((le_max_left _ R₁).trans hz)
  have hz_R₁ : R₁ ≤ ‖z‖ := (le_max_right _ R₁).trans hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz_1
  have hmid := hseg z x₀ (1 / 2) ⟨by norm_num, by norm_num⟩
  set m : H := (1 / 2 : ℝ) • z + (1 - 1 / 2 : ℝ) • x₀
  have hm_fin : Θ m ≠ ⊤ := fun hmt ↦ by
    rw [hmt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hmid
    rw [← EReal.coe_toReal hfin (hΘ.ne_bot z), ← EReal.coe_toReal hx₀ (hΘ.ne_bot x₀),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hmid
    exact EReal.coe_ne_top _ (top_le_iff.mp hmid)
  rw [← EReal.coe_toReal hm_fin (hΘ.ne_bot m), ← EReal.coe_toReal hfin (hΘ.ne_bot z),
    ← EReal.coe_toReal hx₀ (hΘ.ne_bot x₀), ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hmid
  have hm_aff : (1 / 2 : ℝ) * ℓ z + (1 / 2 : ℝ) * ℓ x₀ + b ≤ (Θ m).toReal := by
    have ha := haff m
    rw [← EReal.coe_toReal hm_fin (hΘ.ne_bot m), EReal.coe_le_coe_iff] at ha
    have hmap : ℓ m = (1 / 2 : ℝ) * ℓ z + (1 / 2 : ℝ) * ℓ x₀ := by
      dsimp only [m]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    linarith
  have hdiff_norm : ‖z‖ / 2 ≤ ‖z - x₀‖ := by have htri := norm_sub_norm_le z x₀; linarith
  have hpow_ge : (‖z‖ / 2) ^ p ≤ ‖z - x₀‖ ^ p :=
    Real.rpow_le_rpow (by positivity) hdiff_norm (by linarith)
  have hK_le : K ≤ (c₀ / 2 ^ (p + 1)) * ‖z‖ ^ (p - 1) := by
    have hrpow : R₁ ^ (p - 1) ≤ ‖z‖ ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hz_R₁ hp1.le
    have hR₁_pow : R₁ ^ (p - 1) = 2 ^ (p + 1) * K / c₀ := by
      dsimp only [R₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp1.ne', Real.rpow_one]
    rw [hR₁_pow, div_le_iff₀ hc₀] at hrpow
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (p + 1))]; linarith
  have hc_term : K * ‖z‖ ≤ (c₀ / 2) * ‖z - x₀‖ ^ p := by
    calc K * ‖z‖ ≤ ((c₀ / 2 ^ (p + 1)) * ‖z‖ ^ (p - 1)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hK_le hz_pos.le
      _ = (c₀ / 2) * (‖z‖ / 2) ^ p := by
          rw [Real.div_rpow hz_pos.le zero_le_two, mul_assoc, show ‖z‖ ^ (p - 1) * ‖z‖ = ‖z‖ ^ p by
            conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hz_pos, Real.rpow_one],
            show (2 : ℝ) ^ (p + 1) = 2 ^ p * 2 by rw [Real.rpow_add zero_lt_two, Real.rpow_one]]
          ring
      _ ≤ (c₀ / 2) * ‖z - x₀‖ ^ p := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  have hℓz : -‖ℓ‖ * ‖z‖ ≤ ℓ z := by linarith [(abs_le.mp (ℓ.le_opNorm z)).1]
  have hconst_abs : -(‖z‖ * |ℓ x₀ + 2 * b - (Θ x₀).toReal|) ≤ ℓ x₀ + 2 * b - (Θ x₀).toReal := by
    nlinarith [neg_abs_le (ℓ x₀ + 2 * b - (Θ x₀).toReal), abs_nonneg (ℓ x₀ + 2 * b - (Θ x₀).toReal)]
  rw [← EReal.coe_toReal hfin (hΘ.ne_bot z), EReal.coe_le_coe_iff]
  have hK_bound : M + ‖ℓ‖ + |ℓ x₀ + 2 * b - (Θ x₀).toReal| ≤ K :=
    (le_max_right 0 _).trans (le_add_of_nonneg_right zero_le_one)
  nlinarith [mul_le_mul_of_nonneg_right hK_bound hz_pos.le]

/-- On a complete Hilbert space, every `Θ ∈ Γ₀(H)` with Bregman `p`-growth is supercoercive. -/
theorem HasBregmanPGrowth.isSupercoercive [CompleteSpace H] {c₀ p : ℝ} {Θ : H → EReal}
    (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) : IsSupercoercive Θ :=
  (hg.isPConvexWith hΘ).isSupercoercive hΘ

/-- For any proper potential `Θ`, `ξ ∈ ∂Θ(x)` iff `x` globally minimizes `z ↦ Θ z - ⟪ξ, z⟫_ℝ`. -/
theorem mem_subdifferential_iff_isMinOn_sub_inner {Θ : H → EReal} (hΘ : IsProperPotential Θ)
    {x ξ : H} :
    ξ ∈ subdifferential (innerₗ H) Θ x ↔ IsMinOn (fun z : H ↦ Θ z - (⟪ξ, z⟫_ℝ : EReal)) univ x := by
  let ψ : H → EReal := fun z ↦ Θ z + ((innerₗ H z (-ξ) + 0 : ℝ) : EReal)
  have hψ_eq : ψ = fun z : H ↦ Θ z - (⟪ξ, z⟫_ℝ : EReal) := by
    ext z; simp [ψ, inner_neg_right, real_inner_comm, sub_eq_add_neg]
  have hψ_prop : IsProperPotential ψ :=
    ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hΘ.ne_bot z, EReal.coe_ne_bot _⟩,
     let ⟨z₀, hz₀⟩ := hΘ.exists_ne_top; ⟨z₀, EReal.add_ne_top hz₀ (EReal.coe_ne_top _)⟩⟩
  have hmin := VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ H) hψ_prop (x := x)
  rwa [TauCeti.mem_subdifferential_add_affine_iff (innerₗ H) (-ξ) 0, zero_sub, neg_neg, hψ_eq]
    at hmin

private lemma exists_mem_subdifferential_of_hasBregmanPGrowth [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) (ξ : H) :
    ∃ x : H, ξ ∈ subdifferential (innerₗ H) Θ x := by
  have hsc := hg.isSupercoercive hΘ
  let Φ : H → EReal := fun z ↦ Θ z + ((⟪z, -ξ⟫_ℝ + 0 : ℝ) : EReal)
  have hΦ_coer : IsCoercive Φ := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
    obtain ⟨R, hR⟩ := VariationalAnalysis.isSupercoercive_iff.mp hsc (max (M + ‖ξ‖) (1 + ‖ξ‖))
    refine ⟨max R 1, fun z hz ↦ ?_⟩
    have hz1 : 1 ≤ ‖z‖ := (le_max_right R 1).trans hz
    have hΘz := hR z ((le_max_left R 1).trans hz)
    rcases eq_or_ne (Θ z) ⊤ with htop | hfin
    · simp [Φ, htop]
    · dsimp only [Φ]
      rw [← EReal.coe_toReal hfin (hΘ.ne_bot z), EReal.coe_le_coe_iff] at hΘz
      rw [← EReal.coe_toReal hfin (hΘ.ne_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff,
        inner_neg_right, add_zero]
      have hcs : -⟪z, ξ⟫_ℝ ≥ -‖z‖ * ‖ξ‖ := by
        linarith [(le_abs_self ⟪z, ξ⟫_ℝ).trans (abs_real_inner_le_norm z ξ)]
      nlinarith [le_max_left (M + ‖ξ‖) (1 + ‖ξ‖), le_max_right (M + ‖ξ‖) (1 + ‖ξ‖), norm_nonneg ξ]
  obtain ⟨x, hx_min⟩ := (hΘ.add_affine (-ξ) 0).exists_isMinOn_of_isCoercive hΦ_coer
  refine ⟨x, (mem_subdifferential_iff_isMinOn_sub_inner hΘ.isProperPotential).mpr ?_⟩
  convert hx_min using 2 with z; simp [inner_neg_right, real_inner_comm, sub_eq_add_neg]

/-- **Zălinescu's theorem, part (2a)**: under Bregman `p`-growth on a complete Hilbert space,
`fenchelConjugate (innerₗ H) Θ` is finite everywhere. -/
theorem fenchelConjugate_ne_top_of_hasBregmanPGrowth [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) (ξ : H) :
    fenchelConjugate (innerₗ H) Θ ξ ≠ ⊤ := by
  obtain ⟨x, hx⟩ := exists_mem_subdifferential_of_hasBregmanPGrowth hΘ hg ξ
  exact fenchelConjugate_ne_top_of_mem_subdifferential hx

/-- Under Bregman `p`-growth on a complete Hilbert space, the dual effective domain is `univ`. -/
theorem effDom_fenchelConjugate_eq_univ_of_hasBregmanPGrowth [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) :
    {ξ : H | fenchelConjugate (innerₗ H) Θ ξ ≠ ⊤} = univ :=
  eq_univ_of_forall (fenchelConjugate_ne_top_of_hasBregmanPGrowth hΘ hg)

/-- Under Bregman `p`-growth on a complete Hilbert space, `fenchelConjugate (innerₗ H) Θ ξ`
coincides with `(legendreConj Θ ξ : EReal)` everywhere. -/
theorem fenchelConjugate_eq_coe_legendreConj_of_hasBregmanPGrowth [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) (ξ : H) :
    fenchelConjugate (innerₗ H) Θ ξ = (legendreConj Θ ξ : EReal) := by
  obtain ⟨x, hx⟩ := exists_mem_subdifferential_of_hasBregmanPGrowth hΘ hg ξ
  rw [legendreConj_def, EReal.coe_toReal (fenchelConjugate_ne_top_of_mem_subdifferential hx)
    (fenchelConjugate_ne_bot_of_mem_subdifferential hx)]

/-- **Zălinescu's theorem, part (2b)**: if `ξ ∈ ∂Θ(x)`, then `legendreConj Θ` has Fréchet
gradient `x` at `ξ`. -/
theorem hasGradientAt_legendreConj_of_mem_subdifferential [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) {x ξ : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x) : HasGradientAt (legendreConj Θ) x ξ := by
  have hc₀ := hg.c₀_pos; have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hg.one_lt_p)
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  have hcont : ContinuousAt (fun η : H ↦ (‖η - ξ‖ / (2 * c₀)) ^ (1 / (p - 1))) ξ :=
    (((continuous_id.sub continuous_const).norm.div_const (2 * c₀)).rpow_const
      fun _ ↦ Or.inr hp1.le).continuousAt
  have hval0 : (‖ξ - ξ‖ / (2 * c₀)) ^ (1 / (p - 1)) = 0 := by
    rw [sub_self, norm_zero, zero_div, Real.zero_rpow hp1.ne']
  filter_upwards [hcont.eventually (hval0.symm ▸ Iio_mem_nhds hε)] with η hη_lt
  obtain ⟨y, hy⟩ := exists_mem_subdifferential_of_hasBregmanPGrowth hΘ hg η
  have hlow : 0 ≤ legendreConj Θ η - legendreConj Θ ξ - ⟪x, η - ξ⟫_ℝ := by
    rw [← subgradBregman_eq_legendreConj_sub hy hξ]
    exact subgradBregman_nonneg hy (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hξ)
  have hhigh : legendreConj Θ η - legendreConj Θ ξ - ⟪x, η - ξ⟫_ℝ ≤
      (‖η - ξ‖ / (2 * c₀)) ^ (1 / (p - 1)) * ‖η - ξ‖ := by
    have hrev : 0 ≤ legendreConj Θ ξ - legendreConj Θ η - ⟪y, ξ - η⟫_ℝ := by
      rw [← subgradBregman_eq_legendreConj_sub hξ hy]
      exact subgradBregman_nonneg hξ (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hy)
    have hdiff : legendreConj Θ η - legendreConj Θ ξ - ⟪x, η - ξ⟫_ℝ ≤ ⟪y - x, η - ξ⟫_ℝ := by
      rw [show ξ - η = -(η - ξ) by abel, inner_neg_right] at hrev; rw [inner_sub_left]; linarith
    exact hdiff.trans ((real_inner_le_norm (y - x) (η - ξ)).trans
      (mul_le_mul_of_nonneg_right (norm_sub_le_of_hasBregmanPGrowth hg hy hξ) (norm_nonneg _)))
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]
  exact hhigh.trans (mul_le_mul_of_nonneg_right (mem_Iio.mp hη_lt).le (norm_nonneg _))

/-- Global Fréchet differentiability of `legendreConj Θ` under Bregman `p`-growth. -/
theorem differentiable_legendreConj_of_hasBregmanPGrowth [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) :
    Differentiable ℝ (legendreConj Θ) := fun ξ ↦ by
  obtain ⟨x, hx⟩ := exists_mem_subdifferential_of_hasBregmanPGrowth hΘ hg ξ
  exact (hasGradientAt_legendreConj_of_mem_subdifferential hΘ hg hx).differentiableAt

/-- **Zălinescu's theorem, part (3a)**: `x = gradient (legendreConj Θ) ξ` iff `ξ ∈ ∂Θ(x)`. -/
theorem eq_gradient_legendreConj_iff_mem_subdifferential [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) {x ξ : H} :
    x = gradient (legendreConj Θ) ξ ↔ ξ ∈ subdifferential (innerₗ H) Θ x := by
  refine ⟨fun hx ↦ ?_, fun hξ ↦
    (hasGradientAt_legendreConj_of_mem_subdifferential hΘ hg hξ).gradient.symm⟩
  obtain ⟨y, hy⟩ := exists_mem_subdifferential_of_hasBregmanPGrowth hΘ hg ξ
  rwa [hx, (hasGradientAt_legendreConj_of_mem_subdifferential hΘ hg hy).gradient]

/-- For every `ξ : H`, `ξ ∈ ∂Θ(gradient (legendreConj Θ) ξ)`. -/
theorem gradient_legendreConj_mem_subdifferential [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) (ξ : H) :
    ξ ∈ subdifferential (innerₗ H) Θ (gradient (legendreConj Θ) ξ) :=
  (eq_gradient_legendreConj_iff_mem_subdifferential hΘ hg).mp rfl

/-- For every `ξ : H`, `gradient (legendreConj Θ) ξ ∈ dom Θ`. -/
theorem gradient_legendreConj_ne_top [CompleteSpace H] {c₀ p : ℝ} {Θ : H → EReal}
    (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) (ξ : H) :
    Θ (gradient (legendreConj Θ) ξ) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (gradient_legendreConj_mem_subdifferential hΘ hg ξ)

/-- **Zălinescu's theorem, part (3b)**: `x = gradient (legendreConj Θ) ξ` iff `x` globally
minimizes `z ↦ Θ z - ⟪ξ, z⟫_ℝ`. -/
theorem eq_gradient_legendreConj_iff_isMinOn [CompleteSpace H] {c₀ p : ℝ} {Θ : H → EReal}
    (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) {x ξ : H} :
    x = gradient (legendreConj Θ) ξ ↔ IsMinOn (fun z : H ↦ Θ z - (⟪ξ, z⟫_ℝ : EReal)) univ x :=
  (eq_gradient_legendreConj_iff_mem_subdifferential hΘ hg).trans
    (mem_subdifferential_iff_isMinOn_sub_inner hΘ.isProperPotential)

/-- **Zălinescu's theorem, part (2c)**: global `(1 / (p - 1))`-Hölder continuity of
`gradient (legendreConj Θ)`. -/
theorem norm_gradient_legendreConj_sub_le [CompleteSpace H] {c₀ p : ℝ} {Θ : H → EReal}
    (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) (ξ₁ ξ₂ : H) :
    ‖gradient (legendreConj Θ) ξ₁ - gradient (legendreConj Θ) ξ₂‖ ≤
      (‖ξ₁ - ξ₂‖ / (2 * c₀)) ^ (1 / (p - 1)) :=
  norm_sub_le_of_hasBregmanPGrowth hg
    (gradient_legendreConj_mem_subdifferential hΘ hg ξ₁)
    (gradient_legendreConj_mem_subdifferential hΘ hg ξ₂)

/-- Continuity of `gradient (legendreConj Θ)` on `H` under Bregman `p`-growth. -/
theorem continuous_gradient_legendreConj_of_hasBregmanPGrowth [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) :
    Continuous (gradient (legendreConj Θ)) := by
  have hc₀ := hg.c₀_pos; have hp1 : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hg.one_lt_p)
  rw [continuous_iff_continuousAt]; intro ξ₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hcont : ContinuousAt (fun ξ : H ↦ (‖ξ - ξ₀‖ / (2 * c₀)) ^ (1 / (p - 1))) ξ₀ :=
    (((continuous_id.sub continuous_const).norm.div_const (2 * c₀)).rpow_const
      fun _ ↦ Or.inr hp1.le).continuousAt
  have h0 : (‖ξ₀ - ξ₀‖ / (2 * c₀)) ^ (1 / (p - 1)) = 0 := by
    rw [sub_self, norm_zero, zero_div, Real.zero_rpow hp1.ne']
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (h0.symm ▸ Iio_mem_nhds hε))
  refine ⟨δ, hδ, fun {ξ} hξ ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_gradient_legendreConj_sub_le hΘ hg ξ ξ₀).trans_lt (mem_Iio.mp (hball hξ))

/-- Global `C¹` regularity of `legendreConj Θ` on `H` under Bregman `p`-growth. -/
theorem contDiff_one_legendreConj_of_hasBregmanPGrowth [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) :
    ContDiff ℝ 1 (legendreConj Θ) := by
  have hd := differentiable_legendreConj_of_hasBregmanPGrowth hΘ hg
  rw [contDiff_one_iff_fderiv]
  refine ⟨hd, ?_⟩
  rw [show fderiv ℝ (legendreConj Θ) =
      fun ξ ↦ InnerProductSpace.toDual ℝ H (gradient (legendreConj Θ) ξ) from
    funext fun ξ ↦ (hd ξ).hasGradientAt.hasFDerivAt.fderiv]
  exact (InnerProductSpace.toDual ℝ H).continuous.comp
    (continuous_gradient_legendreConj_of_hasBregmanPGrowth hΘ hg)

/-- Chain-rule derivative of the composite subgradient Bregman functional
`s ↦ subgradBregman Θ (γ s) xHat (gradient (legendreConj Θ) (γ s))` along a differentiable
curve `γ : ℝ → H`. -/
theorem hasDerivAt_subgradBregman_gradient_legendreConj [CompleteSpace H] {c₀ p : ℝ}
    {Θ : H → EReal} (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ)
    {γ : ℝ → H} {γ' : H} {t : ℝ} (hγ : HasDerivAt γ γ' t) (xHat : H) :
    HasDerivAt (fun s : ℝ ↦ subgradBregman Θ (γ s) xHat (gradient (legendreConj Θ) (γ s)))
      ⟪γ', gradient (legendreConj Θ) (γ t) - xHat⟫_ℝ t := by
  have heq : (fun s : ℝ ↦ subgradBregman Θ (γ s) xHat (gradient (legendreConj Θ) (γ s))) =
      fun s : ℝ ↦ (Θ xHat).toReal + legendreConj Θ (γ s) - ⟪γ s, xHat⟫_ℝ :=
    funext fun s ↦ subgradBregman_eq_toReal_add_legendreConj_sub
      (gradient_legendreConj_mem_subdifferential hΘ hg (γ s))
  rw [heq]
  have hd_conj : HasDerivAt (fun s : ℝ ↦ legendreConj Θ (γ s))
      ⟪γ', gradient (legendreConj Θ) (γ t)⟫_ℝ t := by
    have hcomp := ((differentiable_legendreConj_of_hasBregmanPGrowth hΘ hg (γ t)).hasGradientAt
      |>.hasFDerivAt.comp_hasDerivAt t hγ)
    rwa [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hcomp
  have hd_lin : HasDerivAt (fun s : ℝ ↦ ⟪γ s, xHat⟫_ℝ) ⟪γ', xHat⟫_ℝ t := by
    simpa using hγ.inner ℝ (hasDerivAt_const t xHat)
  exact (((hasDerivAt_const t (Θ xHat).toReal).add hd_conj).sub hd_lin).congr_deriv
    (by rw [inner_sub_right]; ring)

/-- **Zălinescu's theorem, part (4)**: upper dual Bregman bound with Hölder conjugate exponent
`p* = p / (p - 1)` for `(x, ξ), (xBar, ξBar) ∈ gra ∂Θ`. -/
theorem subgradBregman_le_dual_rpow [CompleteSpace H] {c₀ p : ℝ} {Θ : H → EReal}
    (hΘ : InGamma0 Θ) (hg : HasBregmanPGrowth c₀ p Θ) {x xBar ξ ξBar : H}
    (hξ : ξ ∈ subdifferential (innerₗ H) Θ x)
    (hξBar : ξBar ∈ subdifferential (innerₗ H) Θ xBar) :
    subgradBregman Θ ξ xBar x ≤
      ((p / (p - 1)) * (2 * c₀) ^ (p / (p - 1) - 1))⁻¹ * ‖ξ - ξBar‖ ^ (p / (p - 1)) := by
  have hc₀ := hg.c₀_pos; have hp := hg.one_lt_p; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1); have hq_pos : 0 < q := div_pos (by linarith) hp1
  have hq_sub : q - 1 = 1 / (p - 1) := by dsimp only [q]; field_simp [hp1.ne']; ring
  rw [subgradBregman_eq_legendreConj_sub hξ hξBar]
  rcases eq_or_ne ξ ξBar with rfl | hne; · simp [Real.zero_rpow hq_pos.ne']
  have hδ_pos : 0 < ‖ξ - ξBar‖ := norm_sub_pos_iff.mpr hne
  have hxBar_grad : xBar = gradient (legendreConj Θ) ξBar :=
    (eq_gradient_legendreConj_iff_mem_subdifferential hΘ hg).mpr hξBar
  set C : ℝ := (q * (2 * c₀) ^ (q - 1))⁻¹ * ‖ξ - ξBar‖ ^ q
  let g : ℝ → ℝ := fun t ↦ legendreConj Θ (ξBar + t • (ξ - ξBar)) - t * ⟪xBar, ξ - ξBar⟫_ℝ
  let f : ℝ → ℝ := fun t ↦ g t - C * t ^ q
  have hg_deriv (t : ℝ) : HasDerivAt g
      (⟪gradient (legendreConj Θ) (ξBar + t • (ξ - ξBar)) - xBar, ξ - ξBar⟫_ℝ) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ ξBar + s • (ξ - ξBar)) (ξ - ξBar) t := by
      simpa using ((hasDerivAt_id t).smul_const (ξ - ξBar)).const_add ξBar
    have hcomp : HasDerivAt (fun s : ℝ ↦ legendreConj Θ (ξBar + s • (ξ - ξBar)))
        ⟪gradient (legendreConj Θ) (ξBar + t • (ξ - ξBar)), ξ - ξBar⟫_ℝ t := by
      have hc := ((differentiable_legendreConj_of_hasBregmanPGrowth hΘ hg
        (ξBar + t • (ξ - ξBar))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline)
      rwa [InnerProductSpace.toDual_apply_apply] at hc
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪xBar, ξ - ξBar⟫_ℝ) ⟪xBar, ξ - ξBar⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪xBar, ξ - ξBar⟫_ℝ
    exact (hcomp.sub hlin).congr_deriv (by rw [inner_sub_left])
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    hg_cont.sub (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq_pos.le))
  have hf_deriv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f (⟪gradient (legendreConj Θ) (ξBar + t • (ξ - ξBar)) - xBar, ξ - ξBar⟫_ℝ -
        C * (q * t ^ (q - 1))) t :=
    (hg_deriv t).sub ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul C)
  obtain ⟨t₀, ht₀, hslope⟩ := exists_deriv_eq_slope f zero_lt_one hf_cont
    fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : deriv f t₀ ≤ 0 := by
    rw [(hf_deriv t₀ ht₀).deriv]
    have ht₀_pos : 0 < t₀ := ht₀.1
    have hcs := real_inner_le_norm (gradient (legendreConj Θ) (ξBar + t₀ • (ξ - ξBar)) - xBar)
      (ξ - ξBar)
    have hgrad : ‖gradient (legendreConj Θ) (ξBar + t₀ • (ξ - ξBar)) - xBar‖ ≤
        (t₀ * ‖ξ - ξBar‖ / (2 * c₀)) ^ (q - 1) := by
      have hb := norm_gradient_legendreConj_sub_le hΘ hg (ξBar + t₀ • (ξ - ξBar)) ξBar
      rwa [← hxBar_grad, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀_pos.le,
        ← hq_sub] at hb
    have hprod : (t₀ * ‖ξ - ξBar‖ / (2 * c₀)) ^ (q - 1) * ‖ξ - ξBar‖ =
        C * (q * t₀ ^ (q - 1)) := by
      dsimp only [C]
      have hpow_q : ‖ξ - ξBar‖ ^ (q - 1) * ‖ξ - ξBar‖ = ‖ξ - ξBar‖ ^ q := by
        conv_rhs => rw [show q = (q - 1) + 1 by ring, Real.rpow_add hδ_pos, Real.rpow_one]
      rw [Real.div_rpow (mul_nonneg ht₀_pos.le hδ_pos.le) (by positivity),
        Real.mul_rpow ht₀_pos.le hδ_pos.le, div_mul_eq_mul_div, mul_assoc, hpow_q]
      have h2c : (2 * c₀) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      field_simp [hq_pos.ne', h2c]
    nlinarith [mul_le_mul_of_nonneg_right hgrad hδ_pos.le]
  rw [sub_zero, div_one] at hslope
  have hf0 : f 0 = legendreConj Θ ξBar := by simp [f, g, Real.zero_rpow hq_pos.ne']
  have hf1 : f 1 = legendreConj Θ ξ - ⟪xBar, ξ - ξBar⟫_ℝ - C := by simp [f, g]
  linarith

end ZalinescuDuality

/-! ### Non-Vacuity and Constant-Separation Witnesses -/

section QuadraticWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma eq_halfNormSq :
    (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) = VariationalAnalysis.halfNormSq := by
  ext x; rw [VariationalAnalysis.halfNormSq_apply]; ring_nf

/-- The Euclidean quadratic potential `x ↦ ‖x‖² / 2` belongs to `Γ₀(H)`. -/
theorem inGamma0_half_norm_sq : InGamma0 (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  rw [eq_halfNormSq]; exact VariationalAnalysis.inGamma0_halfNormSq

/-- The Euclidean quadratic potential `x ↦ ‖x‖² / 2` is `2`-convex with constant `c₀ = 1 / 2`. -/
theorem isPConvexWith_half_norm_sq :
    IsPConvexWith (1 / 2) 2 (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  convert VariationalAnalysis.isUniformlyConvexWith_half_norm_sq (H := H) using 2 with t
  rw [Real.rpow_two, sq_abs]; ring_nf

/-- The Euclidean quadratic potential `x ↦ ‖x‖² / 2` is `2`-convex. -/
theorem isPConvex_half_norm_sq : IsPConvex 2 (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) :=
  ⟨inGamma0_half_norm_sq, 1 / 2, isPConvexWith_half_norm_sq⟩

/-- The Euclidean quadratic potential `x ↦ ‖x‖² / 2` satisfies Bregman `2`-growth (`c₀ = 1 / 2`). -/
theorem hasBregmanPGrowth_half_norm_sq :
    HasBregmanPGrowth (1 / 2) 2 (fun x : H ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) :=
  isPConvexWith_half_norm_sq.hasBregmanPGrowth

/-- Subdifferential of `x ↦ ‖x‖² / 2`: `∂(‖·‖² / 2)(x) = {x}`. -/
@[simp] theorem subdifferential_half_norm_sq (x : H) :
    subdifferential (innerₗ H) (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) x = {x} := by
  rw [eq_halfNormSq]; exact VariationalAnalysis.subdifferential_halfNormSq x

/-- Subgradient Bregman distance of `x ↦ ‖x‖² / 2` equals `‖xBar - x‖² / 2`. -/
@[simp] theorem subgradBregman_half_norm_sq (xBar x : H) :
    subgradBregman (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) x xBar x = ‖xBar - x‖ ^ 2 / 2 := by
  rw [subgradBregman_def, EReal.toReal_coe, EReal.toReal_coe, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm xBar x, norm_sub_sq_real]
  ring

/-- Legendre conjugate of `x ↦ ‖x‖² / 2` equals `ξ ↦ ‖ξ‖² / 2`. -/
@[simp] theorem legendreConj_half_norm_sq (ξ : H) :
    legendreConj (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) ξ = ‖ξ‖ ^ 2 / 2 := by
  rw [eq_halfNormSq, legendreConj_def, VariationalAnalysis.fenchelConjugate_halfNormSq,
    VariationalAnalysis.toReal_halfNormSq]; ring

/-- On a Hilbert space, the dual gradient of `x ↦ ‖x‖² / 2` is the identity `ξ ↦ ξ`. -/
@[simp] theorem gradient_legendreConj_half_norm_sq [CompleteSpace H] (ξ : H) :
    gradient (legendreConj (fun z : H ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))) ξ = ξ := by
  symm
  rw [eq_gradient_legendreConj_iff_mem_subdifferential inGamma0_half_norm_sq
    hasBregmanPGrowth_half_norm_sq, subdifferential_half_norm_sq, mem_singleton_iff]

end QuadraticWitness

section QuarticSeparationWitness

private lemma rpow_four_norm_sub (a b : ℝ) : ‖a - b‖ ^ (4 : ℝ) = (a - b) ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
  calc |a - b| ^ 4 = (|a - b| ^ 2) ^ 2 := by ring
    _ = ((a - b) ^ 2) ^ 2 := by rw [sq_abs]
    _ = (a - b) ^ 4 := by ring

private lemma quartic_segment_identity (x y t : ℝ) :
    (1 - t) * x ^ 4 + t * y ^ 4 - ((1 - t) * x + t * y) ^ 4 =
      t * (1 - t) * (y - x) ^ 2 *
        (6 * (x + (1 + t) / 3 * (y - x)) ^ 2 + (1 / 3) * (t - 1 / 2) ^ 2 * (y - x) ^ 2) +
      (1 / 4) * t * (1 - t) * (x - y) ^ 4 := by ring

/-- The quartic potential `x ↦ x⁴` on `ℝ` is `4`-convex with sharp constant `c₀ = 1 / 4`. -/
theorem isPConvexWith_pow_four_one_fourth :
    IsPConvexWith (1 / 4) 4 (fun x : ℝ ↦ ((x ^ 4 : ℝ) : EReal)) := by
  refine isPConvexWith_iff_forall_Icc.mpr ⟨by norm_num, by norm_num, fun x xBar t ht ↦ ?_⟩
  rw [rpow_four_norm_sub]
  simp only [smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid := quartic_segment_identity xBar x t
  have hnn : 0 ≤ t * (1 - t) * (x - xBar) ^ 2 *
      (6 * (xBar + (1 + t) / 3 * (x - xBar)) ^ 2 +
        (1 / 3) * (t - 1 / 2) ^ 2 * (x - xBar) ^ 2) := by
    have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; positivity
  have hsym : (xBar - x) ^ 4 = (x - xBar) ^ 4 := by ring
  linarith

/-- The quartic potential `x ↦ x⁴` on `ℝ` belongs to `Γ₀(ℝ)`. -/
theorem inGamma0_pow_four : InGamma0 (fun x : ℝ ↦ ((x ^ 4 : ℝ) : EReal)) :=
  ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
   (continuous_coe_real_ereal.comp (continuous_pow 4)).lowerSemicontinuous,
   isPConvexWith_pow_four_one_fourth.convex_epigraph⟩

/-- Subdifferential of `x ↦ x⁴` on `ℝ`: `∂(·⁴)(x) = {4 * x ^ 3}`. -/
theorem subdifferential_pow_four (x : ℝ) :
    subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((z ^ 4 : ℝ) : EReal)) x = {4 * x ^ 3} := by
  ext ξ; rw [TauCeti.mem_subdifferential_coe_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
  · have hmin : IsLocalMin (fun z : ℝ ↦ z ^ 4 - z * ξ) x := Eventually.of_forall fun z ↦ by
      have hz := h z
      simp only [innerₗ_apply_apply, inner, star_trivial, RCLike.re_to_real] at hz; linarith
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 4 - z * ξ) (4 * x ^ (4 - 1) - 1 * ξ) x :=
      (hasDerivAt_pow 4 x).sub ((hasDerivAt_id x).mul_const ξ)
    have h0 := hmin.hasDerivAt_eq_zero hd; norm_num at h0; linarith
  · subst h; simp only [innerₗ_apply_apply, inner, star_trivial, RCLike.re_to_real]
    have hid : z ^ 4 - (x ^ 4 + (4 * x ^ 3) * (z - x)) =
        (z - x) ^ 2 * (6 * (x + (z - x) / 3) ^ 2 + (z - x) ^ 2 / 3) := by ring
    nlinarith [sq_nonneg (z - x), sq_nonneg (x + (z - x) / 3)]

/-- **Constant-separation witness (Bregman growth)**: `x ↦ x⁴` on `ℝ` satisfies subgradient
Bregman `4`-growth with constant `c₀ = 1 / 3`. -/
theorem hasBregmanPGrowth_pow_four :
    HasBregmanPGrowth (1 / 3) 4 (fun x : ℝ ↦ ((x ^ 4 : ℝ) : EReal)) := by
  refine hasBregmanPGrowth_iff_subgradBregman.mpr
    ⟨by norm_num, by norm_num, fun x ξ hξ xBar _ ↦ ?_⟩
  rw [subdifferential_pow_four, mem_singleton_iff] at hξ; subst hξ
  rw [rpow_four_norm_sub, subgradBregman_def, EReal.toReal_coe, EReal.toReal_coe]
  simp only [inner, star_trivial, RCLike.re_to_real]
  have hid : xBar ^ 4 - x ^ 4 - (xBar - x) * (4 * x ^ 3) - (1 / 3) * (xBar - x) ^ 4 =
      6 * (xBar - x) ^ 2 * (x + (xBar - x) / 3) ^ 2 := by ring
  nlinarith [sq_nonneg (xBar - x), sq_nonneg (x + (xBar - x) / 3)]

/-- **Sharpness of segment `4`-convexity**: `x ↦ x⁴` on `ℝ` is not `4`-convex with any constant
`c₀ > 1 / 4`. -/
theorem not_isPConvexWith_pow_four_of_gt {c₀ : ℝ} (hc₀ : 1 / 4 < c₀) :
    ¬ IsPConvexWith c₀ 4 (fun x : ℝ ↦ ((x ^ 4 : ℝ) : EReal)) := by
  intro h
  have hmid := (isPConvexWith_iff_forall_Icc.mp h).2.2 1 (-1) (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmid
  have hnorm : ‖(1 : ℝ) - (-1)‖ ^ (4 : ℝ) = 16 := by rw [rpow_four_norm_sub]; norm_num
  rw [hnorm] at hmid; linarith

/-- **Constant separation (`1 / 3` vs `1 / 4`)**: `x ↦ x⁴` on `ℝ` satisfies `HasBregmanPGrowth
(1 / 3) 4` yet fails `IsPConvexWith (1 / 3) 4`. -/
theorem not_isPConvexWith_pow_four_one_third :
    ¬ IsPConvexWith (1 / 3) 4 (fun x : ℝ ↦ ((x ^ 4 : ℝ) : EReal)) :=
  not_isPConvexWith_pow_four_of_gt (by norm_num)

end QuarticSeparationWitness

end PaperLib.Optimization
