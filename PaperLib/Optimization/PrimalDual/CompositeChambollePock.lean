/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.PrimalDual.ChambollePock

import PaperLib.Analysis.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Composite Chambolle–Pock Primal–Dual Duality and Splitting for Linear Operators

Given proper, lower semicontinuous, convex functionals `f : H₂ → EReal` and `g : H₁ → EReal` on
real Hilbert spaces coupled by a bounded linear operator `K : H₁ →L[ℝ] H₂`, the composite program
`min_{x : H₁} (g x + f (K x))` has Fenchel–Rockafellar dual `min_{u : H₂} (g*(-K† u) + f*(u))` and
saddle system `-K† u ∈ ∂g(x)`, `K x ∈ ∂f*(u)`. Building directly on the canonical Chambolle–Pock
saddle KKT operator `Optimization.chambollePockKKTOp`, Lyapunov energy
`Optimization.chambollePockEnergy`, and `θ`-extrapolated splitting iterations
`Optimization.chambollePockThetaStep`, `Optimization.chambollePockThetaIter`, and
`Optimization.chambollePockThetaDualFirstIter` from
`PaperLib.Optimization.PrimalDual.ChambollePock`, this module establishes composite
Fenchel–Rockafellar weak duality, zero-duality-gap primal and dual optimality, Moreau–Rockafellar
first-order optimality, conjugate-specialized Fejér descent and finite-dimensional convergence
under `γ * τ * ‖K‖ ^ 2 < 1`, reduction to `Optimization.IsPrimalDualSaddle` at `K = id`, a
rank-one active Hilbert witness on arbitrary nontrivial Hilbert spaces, and step-size sharpness
against the unsquared bound `γ * τ = ‖K‖⁻¹`.

## Main declarations

* Composite Fenchel–Rockafellar saddle duality: `Optimization.IsCompositePrimalDualSaddle`,
  `Optimization.isCompositePrimalDualSaddle_iff_mem_zeroSet`,
  `Optimization.isCompositePrimalDualSaddle_id_iff`, `Optimization.compositeWeakDuality`,
  `Optimization.isCompositePrimalDualSaddle_iff_mem_subdifferential`,
  `Optimization.isCompositePrimalDualSaddle_iff_duality_gap_zero`,
  `Optimization.IsCompositePrimalDualSaddle.isMinOn_primal`,
  `Optimization.IsCompositePrimalDualSaddle.isMinOn_dual`,
  `Optimization.IsCompositePrimalDualSaddle.zero_mem_subdifferential_add_comp`,
  `Optimization.IsCompositePrimalDualSaddle.lagrangian_saddle`.
* Conjugate-specialized Chambolle–Pock fixed points, Fejér descent, and convergence:
  `Optimization.isCompositePrimalDualSaddle_iff_proximalMap_fixed`,
  `Optimization.chambollePockThetaStep_fenchelConjugate_eq_self_iff`,
  `Optimization.continuous_chambollePockThetaStep_fenchelConjugate`,
  `Optimization.chambollePockEnergy_step_le_of_isCompositePrimalDualSaddle`,
  `Optimization.antitone_chambollePockEnergy_iter_of_isCompositePrimalDualSaddle`,
  `Optimization.sum_chambollePockEnergy_step_le_of_isCompositePrimalDualSaddle`,
  `Optimization.tendsto_norm_compositeChambollePockIter_sub_zero`,
  `Optimization.tendsto_compositeChambollePockIter`,
  `Optimization.tendsto_compositeChambollePockDualFirstIter`.
* Active sharpness witness:
  `Optimization.exists_compositeChambollePockIter_not_convergent_of_step_eq_inv_opNorm`.

## References

* Ajinkya Kadu, Tristan van Leeuwen, K. Joost Batenburg, *CoShaRP: A Convex Program for
  Single-shot Tomographic Shape Sensing*, arXiv:2012.04551 (2020) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

/-! ### 1. Composite Primal–Dual Saddle Points and Fenchel–Rockafellar Zero-Gap Duality -/

section CompositeSaddleDuality

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma inner_adjoint_eq {K : H₁ →L[ℝ] H₂} (x : H₁) (u : H₂) :
    innerₗ H₁ x (K.adjoint.toLinearMap u) = innerₗ H₂ (K.toLinearMap x) u := by
  simp only [innerₗ_apply_apply, ContinuousLinearMap.coe_coe]
  exact ContinuousLinearMap.adjoint_inner_right K x u

/-- A pair `(x, u) : H₁ × H₂` is a *composite primal–dual saddle point* for `f : H₂ → EReal`,
`g : H₁ → EReal`, and `K : H₁ →L[ℝ] H₂` if `-(K† u) ∈ ∂g(x)` and `K x ∈ ∂f*(u)`. -/
@[expose]
def IsCompositePrimalDualSaddle (f : H₂ → EReal) (g : H₁ → EReal) (K : H₁ →L[ℝ] H₂)
    (x : H₁) (u : H₂) : Prop :=
  -(K.adjoint u) ∈ TauCeti.subdifferential (innerₗ H₁) g x ∧
    K x ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) f) u

/-- Defining equivalence of `Optimization.IsCompositePrimalDualSaddle`. -/
theorem isCompositePrimalDualSaddle_def (f : H₂ → EReal) (g : H₁ → EReal) (K : H₁ →L[ℝ] H₂)
    (x : H₁) (u : H₂) : IsCompositePrimalDualSaddle f g K x u ↔
      -(K.adjoint u) ∈ TauCeti.subdifferential (innerₗ H₁) g x ∧
        K x ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) f) u :=
  Iff.rfl

/-- `simp`-normal unfolding of `Optimization.IsCompositePrimalDualSaddle`. -/
@[simp, grind =]
theorem isCompositePrimalDualSaddle_iff {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} {x : H₁} {u : H₂} :
    IsCompositePrimalDualSaddle f g K x u ↔
      -(K.adjoint u) ∈ TauCeti.subdifferential (innerₗ H₁) g x ∧
        K x ∈ TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) f) u :=
  Iff.rfl

/-- Exact identification of `IsCompositePrimalDualSaddle f g K x u` with membership of `(x, u)` in
`MonotoneOperator.zeroSet (chambollePockKKTOp g f* K)`. -/
theorem isCompositePrimalDualSaddle_iff_mem_zeroSet {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} {x : H₁} {u : H₂} :
    IsCompositePrimalDualSaddle f g K x u ↔
      WithLp.toLp 2 (x, u) ∈ MonotoneOperator.zeroSet
        (chambollePockKKTOp g (TauCeti.fenchelConjugate (innerₗ H₂) f) K) :=
  (mem_zeroSet_chambollePockKKTOp_iff (z := WithLp.toLp 2 (x, u))).symm

/-- Specialization of `IsCompositePrimalDualSaddle` at `K = ContinuousLinearMap.id ℝ H₁` to
`Optimization.IsPrimalDualSaddle g f`. -/
theorem isCompositePrimalDualSaddle_id_iff (f g : H₁ → EReal) (x u : H₁) :
    IsCompositePrimalDualSaddle f g (ContinuousLinearMap.id ℝ H₁) x u ↔
      IsPrimalDualSaddle g f x u := by
  simp [ContinuousLinearMap.adjoint_id]

/-- **Hilbert-space composite weak duality** for `g(x) + f(K x)`: whenever `g` and `f` never take
`⊥`, every `x : H₁` and `u : H₂` satisfy `-(g*(-K† u) + f*(u)) ≤ g x + f (K x)`. -/
theorem compositeWeakDuality {f : H₂ → EReal} {g : H₁ → EReal} {K : H₁ →L[ℝ] H₂}
    (hg : ∀ z, g z ≠ ⊥) (hf : ∀ w, f w ≠ ⊥) (x : H₁) (u : H₂) :
    -(TauCeti.fenchelConjugate (innerₗ H₁) g (-(K.adjoint u)) +
        TauCeti.fenchelConjugate (innerₗ H₂) f u) ≤ g x + f (K x) := by
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [hgx, EReal.top_add_of_ne_bot (hf (K x))]; exact le_top
  rcases eq_or_ne (f (K x)) ⊤ with hfx | hfx
  · rw [hfx, EReal.add_top_of_ne_bot (hg x)]; exact le_top
  have hr₁ := (EReal.coe_toReal hgx (hg x)).symm
  have hr₂ := (EReal.coe_toReal hfx (hf (K x))).symm
  have h₁ := TauCeti.sub_le_fenchelConjugate (innerₗ H₁) g x (-(K.adjoint u))
  have h₂ := TauCeti.sub_le_fenchelConjugate (innerₗ H₂) f (K x) u
  rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    hr₁, ← EReal.coe_sub] at h₁
  rw [innerₗ_apply_apply, hr₂, ← EReal.coe_sub] at h₂
  have hsum := add_le_add h₁ h₂
  rw [← EReal.coe_add, show (-⟪K x, u⟫ - (g x).toReal) + (⟪K x, u⟫ - (f (K x)).toReal) =
    -((g x).toReal + (f (K x)).toReal) by ring, EReal.coe_neg] at hsum
  have hneg := EReal.neg_le_neg_iff.2 hsum; rwa [neg_neg, EReal.coe_add, ← hr₁, ← hr₂] at hneg

/-- Equivalent subdifferential form of `IsCompositePrimalDualSaddle` via Fenchel–Moreau
biconjugation on `f`: `IsCompositePrimalDualSaddle f g K x u ↔ -(K† u) ∈ ∂g(x) ∧ u ∈ ∂f(K x)`. -/
theorem isCompositePrimalDualSaddle_iff_mem_subdifferential {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {x : H₁} {u : H₂} :
    IsCompositePrimalDualSaddle f g K x u ↔
      -(K.adjoint u) ∈ TauCeti.subdifferential (innerₗ H₁) g x ∧
        u ∈ TauCeti.subdifferential (innerₗ H₂) f (K x) := by
  have hb := congrFun
    (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc hf.ne_bot) (K x)
  have hr := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H₂) (f := f) (y := u)
    (by rwa [flip_innerₗ])
  rw [flip_innerₗ] at hr; rw [isCompositePrimalDualSaddle_iff, hr]

/-- **Zero-duality-gap characterization of composite primal–dual saddle points:** for proper `g`
and proper lower semicontinuous convex `f`, `IsCompositePrimalDualSaddle f g K x u` holds iff
`g x`, `f (K x)`, `g*(-K† u)`, `f*(u)` are `≠ ⊤` and `g x + f (K x) = -(g*(-K† u) + f*(u))`. -/
theorem isCompositePrimalDualSaddle_iff_duality_gap_zero {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g) {x : H₁} {u : H₂} :
    IsCompositePrimalDualSaddle f g K x u ↔
      g x ≠ ⊤ ∧ f (K x) ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ H₁) g (-(K.adjoint u)) ≠ ⊤ ∧
        TauCeti.fenchelConjugate (innerₗ H₂) f u ≠ ⊤ ∧
        g x + f (K x) = -(TauCeti.fenchelConjugate (innerₗ H₁) g (-(K.adjoint u)) +
          TauCeti.fenchelConjugate (innerₗ H₂) f u) := by
  rw [isCompositePrimalDualSaddle_iff_mem_subdifferential hf hf_conv hf_lsc]
  have hkt := TauCeti.kuhn_tucker_fenchel_iff (innerₗ H₁) (innerₗ H₂)
    K.toLinearMap K.adjoint.toLinearMap inner_adjoint_eq hg.ne_bot hf.ne_bot x (-u)
  simp only [ContinuousLinearMap.coe_coe, map_neg, neg_neg] at hkt; rw [← hkt]
  refine ⟨fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩,
    fun ⟨h1, h2, h3, h4, hgap⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩⟩ <;>
  · rw [hgap, ← EReal.coe_toReal h3 (TauCeti.fenchelConjugate_ne_bot (innerₗ H₁) h1 _),
      ← EReal.coe_toReal h4 (TauCeti.fenchelConjugate_ne_bot (innerₗ H₂) h2 u)]; norm_cast; ring

/-- Any composite primal–dual saddle point `(x, u)` globally minimizes `z ↦ g z + f (K z)`. -/
theorem IsCompositePrimalDualSaddle.isMinOn_primal {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) {x : H₁} {u : H₂}
    (hsad : IsCompositePrimalDualSaddle f g K x u) :
    IsMinOn (fun z ↦ g z + f (K z)) univ x :=
  isMinOn_primal_of_mem_zeroSet_chambollePockKKTOp (TauCeti.isProper_iff.1 hf) hf_conv hf_lsc
    (isCompositePrimalDualSaddle_iff_mem_zeroSet.1 hsad)

/-- Any composite primal–dual saddle point `(x, u)` globally minimizes `v ↦ g*(-K† v) + f*(v)`. -/
theorem IsCompositePrimalDualSaddle.isMinOn_dual {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg : TauCeti.IsProper g) {x : H₁} {u : H₂}
    (hsad : IsCompositePrimalDualSaddle f g K x u) :
    IsMinOn (fun v ↦ TauCeti.fenchelConjugate (innerₗ H₁) g (-(K.adjoint v)) +
      TauCeti.fenchelConjugate (innerₗ H₂) f v) univ u := by
  obtain ⟨_, _, _, _, hgap⟩ :=
    (isCompositePrimalDualSaddle_iff_duality_gap_zero hf hf_conv hf_lsc hg).1 hsad
  exact isMinOn_univ_iff.2 fun v ↦
    EReal.neg_le_neg_iff.1 (hgap ▸ compositeWeakDuality hg.ne_bot hf.ne_bot x v)

/-- At any composite primal–dual saddle point `(x, u)`, `0 ∈ ∂(g + f ∘ K)(x)`. -/
theorem IsCompositePrimalDualSaddle.zero_mem_subdifferential_add_comp {f : H₂ → EReal}
    {g : H₁ → EReal} {K : H₁ →L[ℝ] H₂} (hf : TauCeti.IsProper f)
    (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) {x : H₁} {u : H₂} (hsad : IsCompositePrimalDualSaddle f g K x u) :
    (0 : H₁) ∈ TauCeti.subdifferential (innerₗ H₁) (fun z ↦ g z + f (K z)) x := by
  obtain ⟨hgx, hfKx, _, _, _⟩ :=
    (isCompositePrimalDualSaddle_iff_duality_gap_zero hf hf_conv hf_lsc hg).1 hsad
  exact (TauCeti.zero_mem_subdifferential_iff_isMinOn (innerₗ H₁)
    (TauCeti.isProper_iff.2 ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hg.ne_bot z, hf.ne_bot (K z)⟩,
      x, EReal.add_ne_top hgx hfKx⟩) x).2 (hsad.isMinOn_primal hf hf_conv hf_lsc)

/-- Every composite primal–dual saddle point `(x, u)` satisfies the primal–dual Lagrangian
minimax inequalities for `(z, v) ↦ g z + ⟪K z, v⟫ - f*(v)`. -/
theorem IsCompositePrimalDualSaddle.lagrangian_saddle {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} {x : H₁} {u : H₂} (hsad : IsCompositePrimalDualSaddle f g K x u) :
    let fStar := TauCeti.fenchelConjugate (innerₗ H₂) f
    (∀ v : H₂, g x + (⟪K x, v⟫ : EReal) - fStar v ≤ g x + (⟪K x, u⟫ : EReal) - fStar u) ∧
      (∀ z : H₁, g x + (⟪K x, u⟫ : EReal) - fStar u ≤ g z + (⟪K z, u⟫ : EReal) - fStar u) := by
  obtain ⟨_, _, _, _, h1, h2⟩ := isSaddlePoint_of_mem_zeroSet_chambollePockKKTOp
    (isCompositePrimalDualSaddle_iff_mem_zeroSet.1 hsad)
  exact ⟨h1, h2⟩

end CompositeSaddleDuality

/-! ### 2. Conjugate-Specialized Fixed Points, Fejér Descent, and Global Convergence -/

section CompositeConvergence

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Proximal fixed-point characterization of `IsCompositePrimalDualSaddle`:** for proper lower
semicontinuous convex `f, g` and `0 < γ`, `0 < τ`, `IsCompositePrimalDualSaddle f g K x u` holds
iff `prox_{γ g}(x - γ K† u) = x` and `prox_{τ f*}(u + τ K x) = u`. -/
theorem isCompositePrimalDualSaddle_iff_proximalMap_fixed {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ) (x : H₁) (u : H₂) :
    IsCompositePrimalDualSaddle f g K x u ↔
      TauCeti.proximalMap g γ (x - (γ : ℝ) • K.adjoint u) = x ∧
        TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ H₂) f) τ (u + (τ : ℝ) • K x) = u := by
  rw [isCompositePrimalDualSaddle_iff_mem_zeroSet]
  exact mem_zeroSet_chambollePockKKTOp_iff_proximalMap_fixed hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ x u

/-- **Fixed points of `chambollePockThetaStep g f* K γ τ θ` are composite saddle points** for every
`θ : ℝ` and positive steps `0 < γ`, `0 < τ`. -/
theorem chambollePockThetaStep_fenchelConjugate_eq_self_iff {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ) (θ : ℝ) (p : H₁ × H₂) :
    chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f) K γ τ θ p = p ↔
      IsCompositePrimalDualSaddle f g K p.1 p.2 :=
  (chambollePockThetaStep_eq_self_iff_mem_zeroSet hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ θ p).trans
    isCompositePrimalDualSaddle_iff_mem_zeroSet.symm

/-- Continuity of `chambollePockThetaStep g f* K γ τ θ` on `H₁ × H₂` for proper lower
semicontinuous convex `f, g` and `0 < γ`, `0 < τ`. -/
theorem continuous_chambollePockThetaStep_fenchelConjugate {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ) (θ : ℝ) :
    Continuous (chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f) K γ τ θ) :=
  continuous_chambollePockThetaStep hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ θ

/-- **One-step Fejér descent for composite Chambolle–Pock at `θ = 1`** relative to any composite
primal–dual saddle point `(xStar, uStar)`. -/
theorem chambollePockEnergy_step_le_of_isCompositePrimalDualSaddle {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ)
    {xStar : H₁} {uStar : H₂} (hsad : IsCompositePrimalDualSaddle f g K xStar uStar)
    (p : H₁ × H₂) :
    let q := chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f) K γ τ 1 p
    chambollePockEnergy K γ τ q.1 q.2 xStar uStar + chambollePockEnergy K γ τ q.1 q.2 p.1 p.2 ≤
      chambollePockEnergy K γ τ p.1 p.2 xStar uStar :=
  chambollePockEnergy_step_le hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ
    (isCompositePrimalDualSaddle_iff_mem_zeroSet.1 hsad) p

/-- Monotonicity (`Antitone`) of `chambollePockEnergy` along `chambollePockThetaIter g f* K γ τ 1`
when `γ * τ * ‖K‖ ^ 2 ≤ 1`. -/
theorem antitone_chambollePockEnergy_iter_of_isCompositePrimalDualSaddle {f : H₂ → EReal}
    {g : H₁ → EReal} {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ)
    (hγτK : (γ : ℝ) * (τ : ℝ) * ‖K‖ ^ 2 ≤ 1) {xStar : H₁} {uStar : H₂}
    (hsad : IsCompositePrimalDualSaddle f g K xStar uStar) (x₀ : H₁) (u₀ : H₂) :
    Antitone (fun n ↦ chambollePockEnergy K γ τ
      (chambollePockThetaIter g (TauCeti.fenchelConjugate (innerₗ H₂) f) K γ τ 1 x₀ u₀ n).1
      (chambollePockThetaIter g (TauCeti.fenchelConjugate (innerₗ H₂) f) K γ τ 1 x₀ u₀ n).2
      xStar uStar) :=
  antitone_chambollePockEnergy_iter hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ hγτK
    (isCompositePrimalDualSaddle_iff_mem_zeroSet.1 hsad) x₀ u₀

/-- Telescoping bound on step energies along `chambollePockThetaIter g f* K γ τ 1` when
`γ * τ * ‖K‖ ^ 2 ≤ 1`. -/
theorem sum_chambollePockEnergy_step_le_of_isCompositePrimalDualSaddle {f : H₂ → EReal}
    {g : H₁ → EReal} {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ)
    (hγτK : (γ : ℝ) * (τ : ℝ) * ‖K‖ ^ 2 ≤ 1) {xStar : H₁} {uStar : H₂}
    (hsad : IsCompositePrimalDualSaddle f g K xStar uStar) (x₀ : H₁) (u₀ : H₂) (N : ℕ) :
    let z := chambollePockThetaIter g (TauCeti.fenchelConjugate (innerₗ H₂) f) K γ τ 1 x₀ u₀
    ∑ n ∈ Finset.range N,
        chambollePockEnergy K γ τ (z (n + 1)).1 (z (n + 1)).2 (z n).1 (z n).2 ≤
      chambollePockEnergy K γ τ x₀ u₀ xStar uStar :=
  sum_chambollePockEnergy_step_le hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ hγτK
    (isCompositePrimalDualSaddle_iff_mem_zeroSet.1 hsad) x₀ u₀ N

/-- **Boundedness and asymptotic regularity of composite Chambolle–Pock iterates** at `θ = 1` with
`0 < γ`, `0 < τ`, and `γ * τ * ‖K‖ ^ 2 < 1`. -/
theorem tendsto_norm_compositeChambollePockIter_sub_zero {f : H₂ → EReal} {g : H₁ → EReal}
    {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ)
    (hγτK : (γ : ℝ) * (τ : ℝ) * ‖K‖ ^ 2 < 1) {xStar : H₁} {uStar : H₂}
    (hsad : IsCompositePrimalDualSaddle f g K xStar uStar) (x₀ : H₁) (u₀ : H₂) :
    let z := chambollePockThetaIter g (TauCeti.fenchelConjugate (innerₗ H₂) f) K γ τ 1 x₀ u₀
    (∃ R : ℝ, ∀ n, ‖z n‖ ≤ R) ∧
      Tendsto (fun n ↦ ‖(z (n + 1)).1 - (z n).1‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(z (n + 1)).2 - (z n).2‖) atTop (𝓝 0) :=
  tendsto_norm_chambollePockThetaIter_sub_zero hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ hγτK
    (isCompositePrimalDualSaddle_iff_mem_zeroSet.1 hsad) x₀ u₀

/-- **Composite Chambolle–Pock primal–dual convergence theorem** in finite-dimensional real Hilbert
spaces `H₁`, `H₂`: if `f : H₂ → EReal` and `g : H₁ → EReal` are proper, convex, and lower
semicontinuous, `0 < γ`, `0 < τ`, `γ * τ * ‖K‖ ^ 2 < 1`, and a composite primal–dual saddle point
exists, then from every `(x₀, u₀)` the sequence `chambollePockThetaIter g f* K γ τ 1 x₀ u₀`
converges to a composite primal–dual saddle point `(xHat, uHat)`. -/
theorem tendsto_compositeChambollePockIter [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {f : H₂ → EReal} {g : H₁ → EReal} {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ)
    (hγτK : (γ : ℝ) * (τ : ℝ) * ‖K‖ ^ 2 < 1)
    (hex : ∃ (xStar : H₁) (uStar : H₂), IsCompositePrimalDualSaddle f g K xStar uStar)
    (x₀ : H₁) (u₀ : H₂) :
    ∃ (xHat : H₁) (uHat : H₂), IsCompositePrimalDualSaddle f g K xHat uHat ∧
      Tendsto (chambollePockThetaIter g (TauCeti.fenchelConjugate (innerₗ H₂) f) K γ τ 1 x₀ u₀)
        atTop (𝓝 (xHat, uHat)) := by
  obtain ⟨xStar, uStar, hsad⟩ := hex
  obtain ⟨xHat, uHat, hzHat, hlim⟩ := tendsto_chambollePockThetaIter_zeroSet hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ hγτK
    ⟨WithLp.toLp 2 (xStar, uStar), isCompositePrimalDualSaddle_iff_mem_zeroSet.1 hsad⟩ x₀ u₀
  exact ⟨xHat, uHat, isCompositePrimalDualSaddle_iff_mem_zeroSet.2 hzHat, hlim⟩

/-- **Dual-first composite Chambolle–Pock convergence** in finite-dimensional real Hilbert spaces
from any initialization `(x₀, xBar₀, u₀) : H₁ × H₁ × H₂` under `γ * τ * ‖K‖ ^ 2 < 1`. -/
theorem tendsto_compositeChambollePockDualFirstIter
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {f : H₂ → EReal} {g : H₁ → EReal} {K : H₁ →L[ℝ] H₂} {γ τ : ℝ≥0}
    (hf : TauCeti.IsProper f) (hf_conv : Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f)
    (hg : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) (hγ : 0 < γ) (hτ : 0 < τ)
    (hγτK : (γ : ℝ) * (τ : ℝ) * ‖K‖ ^ 2 < 1)
    (hex : ∃ (xStar : H₁) (uStar : H₂), IsCompositePrimalDualSaddle f g K xStar uStar)
    (x₀ xBar₀ : H₁) (u₀ : H₂) :
    ∃ (xHat : H₁) (uHat : H₂), IsCompositePrimalDualSaddle f g K xHat uHat ∧
      Tendsto (chambollePockThetaDualFirstIter g (TauCeti.fenchelConjugate (innerₗ H₂) f)
        K γ τ 1 x₀ xBar₀ u₀) atTop (𝓝 (xHat, xHat, uHat)) := by
  obtain ⟨xStar, uStar, hsad⟩ := hex
  obtain ⟨xHat, uHat, hzHat, hlim⟩ := tendsto_chambollePockThetaDualFirstIter_zeroSet
    hg hg_conv hg_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hf hf_conv hf_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) f)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f) hγ hτ hγτK
    ⟨WithLp.toLp 2 (xStar, uStar), isCompositePrimalDualSaddle_iff_mem_zeroSet.1 hsad⟩ x₀ xBar₀ u₀
  exact ⟨xHat, uHat, isCompositePrimalDualSaddle_iff_mem_zeroSet.2 hzHat, hlim⟩

end CompositeConvergence

/-! ### 3. Active Rank-One Hilbert Witness and Unsquared Step-Size Sharpness -/

section CompositeWitnessesAndSharpness

private lemma proximalMap_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    TauCeti.proximalMap (0 : H → EReal) τ x = x := by
  have h0_prop : TauCeti.IsProper (0 : H → EReal) := TauCeti.isProper_coe fun _ : H ↦ (0 : ℝ)
  have h0_conv : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ p.2} := by
    rw [show (0 : H → EReal) = TauCeti.erealIndicator univ from TauCeti.erealIndicator_univ.symm]
    exact TauCeti.convex_epigraph_erealIndicator_iff.2 convex_univ
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent h0_prop h0_conv
      continuous_const.lowerSemicontinuous hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential h0_prop h0_conv hτ,
    sub_self, smul_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) h0_prop]
  exact fun _ ↦ le_rfl

/-- **Active `[Nontrivial H₁] [Nontrivial H₂]` Hilbert-space witness:** on nontrivial real Hilbert
spaces `H₁`, `H₂`, taking unit vectors `v₁ : H₁`, `v₂ : H₂`, rank-one `K x = ⟪v₁, x⟫ • v₂`
(`K ≠ 0`, `‖K‖ = 1`), `g x = ‖x‖ ^ 2 / 2`, `f = erealIndicator {0}`, and `γ = τ = 1 / 2`, `(0, 0)`
is a saddle point while `(v₁, 0)` has positive energy and moves in both coordinates at `θ = 1`. -/
private theorem exists_nontrivial_compositeChambollePock_witness {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [Nontrivial H₂] :
    ∃ (f : H₂ → EReal) (g : H₁ → EReal) (K : H₁ →L[ℝ] H₂) (γ τ : ℝ≥0) (x₀ : H₁),
      TauCeti.IsProper f ∧ Convex ℝ {p : H₂ × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : H₁ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      K ≠ 0 ∧ ‖K‖ = 1 ∧ 0 < γ ∧ 0 < τ ∧ (γ : ℝ) * (τ : ℝ) * ‖K‖ ^ 2 < 1 ∧
      x₀ ≠ 0 ∧ IsCompositePrimalDualSaddle f g K 0 0 ∧
      ¬ IsCompositePrimalDualSaddle f g K x₀ 0 ∧
      0 < chambollePockEnergy K γ τ x₀ 0 0 0 ∧
      (chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f)
        K γ τ 1 (x₀, 0)).1 ≠ x₀ ∧
      (chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f)
        K γ τ 1 (x₀, 0)).2 ≠ 0 := by
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : H₁); obtain ⟨e₂, he₂⟩ := exists_ne (0 : H₂)
  set v₁ : H₁ := ‖e₁‖⁻¹ • e₁; set v₂ : H₂ := ‖e₂‖⁻¹ • e₂
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he₁)]
  have hv₂ : ‖v₂‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he₂)]
  have hv₁_ne : v₁ ≠ 0 := fun h ↦ by simp [h] at hv₁
  have hv₂_ne : v₂ ≠ 0 := fun h ↦ by simp [h] at hv₂
  let K : H₁ →L[ℝ] H₂ := (innerSL ℝ v₁).smulRight v₂
  have hK_v₁ : K v₁ = v₂ := by
    change ⟪v₁, v₁⟫ • v₂ = v₂; rw [real_inner_self_eq_norm_sq, hv₁, one_pow, one_smul]
  have hK_norm : ‖K‖ = 1 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound K zero_le_one fun x ↦ by
      change ‖⟪v₁, x⟫ • v₂‖ ≤ 1 * ‖x‖; rw [norm_smul, Real.norm_eq_abs, hv₂, mul_one, one_mul]
      simpa [hv₁] using abs_real_inner_le_norm v₁ x)
    (by simpa [hK_v₁, hv₁, hv₂] using K.le_opNorm v₁)
  let f : H₂ → EReal := TauCeti.erealIndicator ({0} : Set H₂)
  let g : H₁ → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  let γ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hγ : 0 < γ := by change (0 : ℝ) < 1 / 2; norm_num
  have hγτK : (γ : ℝ) * (γ : ℝ) * ‖K‖ ^ 2 < 1 := by
    rw [hK_norm]; change (1 / 2 : ℝ) * (1 / 2 : ℝ) * 1 ^ 2 < 1; norm_num
  have hf_prop := TauCeti.isProper_erealIndicator_iff.2 (singleton_nonempty (0 : H₂))
  have hf_conv := TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton (0 : H₂))
  have hf_lsc : LowerSemicontinuous f :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  have hf_conj : TauCeti.fenchelConjugate (innerₗ H₂) f = 0 :=
    funext fun ξ ↦ TauCeti.fenchelConjugate_erealIndicator_zero (innerₗ H₂) ξ
  have hsad0 : IsCompositePrimalDualSaddle f g K 0 0 :=
    (isCompositePrimalDualSaddle_iff_mem_subdifferential hf_prop hf_conv hf_lsc).2 ⟨by
      rw [map_zero, neg_zero, TauCeti.zero_mem_subdifferential_iff_forall_le
        (innerₗ H₁) TauCeti.isProper_half_norm_sq 0]
      intro z; simp only [norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_zero]
      exact EReal.coe_nonneg.2 (by positivity), by
      rw [map_zero, TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H₂) hf_prop 0]
      intro w; rw [TauCeti.erealIndicator_of_mem (mem_singleton (0 : H₂))]
      exact TauCeti.erealIndicator_nonneg ({0} : Set H₂) w⟩
  have hnot_sad : ¬ IsCompositePrimalDualSaddle f g K v₁ 0 := fun hs ↦ by
    have hsub := hs.1; rw [map_zero, neg_zero, TauCeti.zero_mem_subdifferential_iff_forall_le
      (innerₗ H₁) TauCeti.isProper_half_norm_sq v₁] at hsub
    have hle := hsub 0
    simp only [norm_zero, zero_pow two_ne_zero, zero_div, hv₁, one_pow,
      EReal.coe_le_coe_iff] at hle
    norm_num at hle
  have hE_pos : 0 < chambollePockEnergy K γ γ v₁ 0 0 0 := by
    rw [chambollePockEnergy_def]
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, inner_zero_right,
      hv₁, one_pow]
    have : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ; positivity
  have hstep1 : (chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f)
      K γ γ 1 (v₁, 0)).1 = (2 / 3 : ℝ) • v₁ := by
    rw [chambollePockThetaStep_fst, map_zero, smul_zero, sub_zero,
      TauCeti.proximalMap_half_norm_sq]
    change ((1 + (1 / 2 : ℝ))⁻¹) • v₁ = (2 / 3 : ℝ) • v₁; norm_num
  have hmove1 : (chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f)
      K γ γ 1 (v₁, 0)).1 ≠ v₁ := by
    rw [hstep1]; intro heq
    have hsmul : ((2 / 3 : ℝ) - 1) • v₁ = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact hv₁_ne ((smul_eq_zero.1 hsmul).resolve_left (by norm_num))
  have hmove2 : (chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f)
      K γ γ 1 (v₁, 0)).2 ≠ 0 := by
    have hsnd : (chambollePockThetaStep g (TauCeti.fenchelConjugate (innerₗ H₂) f)
        K γ γ 1 (v₁, 0)).2 = (1 / 6 : ℝ) • v₂ := by
      rw [chambollePockThetaStep_snd, hf_conj, proximalMap_zero hγ, ← chambollePockThetaStep_fst,
        hstep1,
        show (2 / 3 : ℝ) • v₁ + (1 : ℝ) • ((2 / 3 : ℝ) • v₁ - v₁) = (1 / 3 : ℝ) • v₁ by module,
        map_smul, hK_v₁, zero_add, smul_smul]
      change ((1 / 2 : ℝ) * (1 / 3 : ℝ)) • v₂ = (1 / 6 : ℝ) • v₂; norm_num
    rw [hsnd]; exact smul_ne_zero (by norm_num) hv₂_ne
  exact ⟨f, g, K, γ, γ, v₁, hf_prop, hf_conv, hf_lsc, TauCeti.isProper_half_norm_sq,
    TauCeti.convex_epigraph_half_norm_sq, TauCeti.lowerSemicontinuous_half_norm_sq,
    fun h ↦ by simp [h] at hK_norm, hK_norm, hγ, hγ, hγτK, hv₁_ne, hsad0, hnot_sad, hE_pos,
    hmove1, hmove2⟩

/-- **Sharpness counterexample for `γ * τ * ‖K‖ ^ 2 < 1`:** on `H₁ = H₂ = ℝ` with `K = 2 • id`
(`‖K‖ = 2`), `g = 0`, `f = erealIndicator {0}`, `γ = 1`, and `τ = 1 / 2`, we have
`γ * τ = ‖K‖⁻¹ = 1 / 2` while `γ * τ * ‖K‖ ^ 2 = 2 > 1`, `(0, 0)` is the unique saddle point, yet
the extrapolated (`θ = 1`) Chambolle–Pock sequence from `(1, 0)` fails to converge. -/
theorem exists_compositeChambollePockIter_not_convergent_of_step_eq_inv_opNorm :
    ∃ (f g : ℝ → EReal) (K : ℝ →L[ℝ] ℝ) (γ τ : ℝ≥0) (x₀ u₀ : ℝ),
      TauCeti.IsProper f ∧ Convex ℝ {p : ℝ × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f ∧
      TauCeti.IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      0 < γ ∧ 0 < τ ∧ ‖K‖ = 2 ∧ (γ : ℝ) * (τ : ℝ) = ‖K‖⁻¹ ∧
      1 < (γ : ℝ) * (τ : ℝ) * ‖K‖ ^ 2 ∧
      (∀ x u : ℝ, IsCompositePrimalDualSaddle f g K x u ↔ x = 0 ∧ u = 0) ∧
      ¬ ∃ p : ℝ × ℝ, Tendsto (chambollePockThetaIter g (TauCeti.fenchelConjugate (innerₗ ℝ) f)
        K γ τ 1 x₀ u₀) atTop (𝓝 p) := by
  let f : ℝ → EReal := TauCeti.erealIndicator ({0} : Set ℝ); let g : ℝ → EReal := 0
  let K : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let γ : ℝ≥0 := ⟨1, by norm_num⟩; let τ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hγ : 0 < γ := by change (0 : ℝ) < 1; norm_num
  have hτ : 0 < τ := by change (0 : ℝ) < 1 / 2; norm_num
  have hK_adj : K.adjoint = K := ((ContinuousLinearMap.eq_adjoint_iff K K).2 fun x y ↦ by
    simp only [K, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right]).symm
  have hK_apply (x : ℝ) : K x = 2 * x := by simp [K]
  have hK_norm : ‖K‖ = 2 := by
    rw [show K = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ from rfl, norm_smul,
      ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := ℝ)]; norm_num
  have hf_prop := TauCeti.isProper_erealIndicator_iff.2 (singleton_nonempty (0 : ℝ))
  have hf_conv := TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_singleton (0 : ℝ))
  have hf_lsc : LowerSemicontinuous f :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 isClosed_singleton
  have hg_prop : TauCeti.IsProper g := TauCeti.isProper_coe fun _ : ℝ ↦ (0 : ℝ)
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := by
    rw [show g = TauCeti.erealIndicator univ from TauCeti.erealIndicator_univ.symm]
    exact TauCeti.convex_epigraph_erealIndicator_iff.2 convex_univ
  have hg_lsc : LowerSemicontinuous g := continuous_const.lowerSemicontinuous
  have hf_conj : TauCeti.fenchelConjugate (innerₗ ℝ) f = 0 :=
    funext fun ξ ↦ TauCeti.fenchelConjugate_erealIndicator_zero (innerₗ ℝ) ξ
  have hsad_iff (x u : ℝ) : IsCompositePrimalDualSaddle f g K x u ↔ x = 0 ∧ u = 0 := by
    rw [isCompositePrimalDualSaddle_iff_proximalMap_fixed
        hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hγ hτ x u,
      hf_conj, proximalMap_zero hγ, proximalMap_zero hτ, hK_adj]
    simp only [hK_apply, smul_eq_mul, sub_eq_self, add_eq_left, mul_eq_zero]
    have hγne := (NNReal.coe_pos.2 hγ).ne'; have hτne := (NNReal.coe_pos.2 hτ).ne'
    exact ⟨fun ⟨h1, h2⟩ ↦ by
      simp only [hγne, hτne, OfNat.ofNat_ne_zero, false_or] at h1 h2; exact ⟨h2, h1⟩,
      fun ⟨hx, hu⟩ ↦ by simp [hx, hu]⟩
  let fStar := TauCeti.fenchelConjugate (innerₗ ℝ) f
  have hstep_eq (p : ℝ × ℝ) :
      chambollePockThetaStep g fStar K γ τ 1 p = (p.1 - 2 * p.2, p.1 - 3 * p.2) := by
    rw [chambollePockThetaStep_def, show fStar = 0 from hf_conj, proximalMap_zero hγ,
      proximalMap_zero hτ, hK_adj]; simp only [hK_apply, smul_eq_mul]
    change (p.1 - 1 * (2 * p.2), p.2 + (1 / 2 : ℝ) * (2 * ((p.1 - 1 * (2 * p.2)) +
      1 * ((p.1 - 1 * (2 * p.2)) - p.1)))) = (p.1 - 2 * p.2, p.1 - 3 * p.2); ext <;> ring
  have hiter_ge (n : ℕ) :
      1 ≤ (-1 : ℝ) ^ n * (chambollePockThetaIter g fStar K γ τ 1 1 0 (n + 1)).1 ∧
      (-1 : ℝ) ^ n * (chambollePockThetaIter g fStar K γ τ 1 1 0 (n + 1)).1 ≤
        (-1 : ℝ) ^ n * (chambollePockThetaIter g fStar K γ τ 1 1 0 (n + 1)).2 := by
    induction n with
    | zero =>
      simp only [chambollePockThetaIter_succ, chambollePockThetaIter_zero, hstep_eq]; norm_num
    | succ k ih =>
      rw [chambollePockThetaIter_succ, hstep_eq, show (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) by ring]
      dsimp only; constructor <;> linarith [ih.1, ih.2]
  have hnorm_ge (n : ℕ) : 1 ≤ |(chambollePockThetaIter g fStar K γ τ 1 1 0 n).1| := by
    cases n with
    | zero => simp [chambollePockThetaIter_zero]
    | succ k =>
      have habs : |(-1 : ℝ) ^ k * (chambollePockThetaIter g fStar K γ τ 1 1 0 (k + 1)).1| =
          |(chambollePockThetaIter g fStar K γ τ 1 1 0 (k + 1)).1| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      linarith [(hiter_ge k).1,
        le_abs_self ((-1 : ℝ) ^ k * (chambollePockThetaIter g fStar K γ τ 1 1 0 (k + 1)).1)]
  refine ⟨f, g, K, γ, τ, 1, 0, hf_prop, hf_conv, hf_lsc, hg_prop, hg_conv, hg_lsc, hγ, hτ,
    hK_norm, by rw [hK_norm]; change (1 : ℝ) * (1 / 2 : ℝ) = 2⁻¹; norm_num,
    by rw [hK_norm]; change (1 : ℝ) < 1 * (1 / 2 : ℝ) * 2 ^ 2; norm_num, hsad_iff,
    fun ⟨p, hp⟩ ↦ ?_⟩
  have hfix := tendsto_nhds_unique (((continuous_chambollePockThetaStep_fenchelConjugate
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hγ hτ 1).tendsto p).comp hp)
    (hp.comp (tendsto_add_atTop_nat 1))
  obtain ⟨hp1, _⟩ := (hsad_iff p.1 p.2).1 ((chambollePockThetaStep_fenchelConjugate_eq_self_iff
    hf_prop hf_conv hf_lsc hg_prop hg_conv hg_lsc hγ hτ 1 p).1 hfix)
  have hp1_lim : Tendsto (fun n ↦ |(chambollePockThetaIter g fStar K γ τ 1 1 0 n).1|)
      atTop (𝓝 0) := by
    simpa only [hp1, abs_zero, Function.comp_def] using
      continuous_abs.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hp)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hp1_lim hnorm_ge]

end CompositeWitnessesAndSharpness

end Optimization

end
