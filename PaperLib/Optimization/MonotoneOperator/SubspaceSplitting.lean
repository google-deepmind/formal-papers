/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.FirstOrder.ProximalSplitting.PerturbedKM

/-!
# Operator Douglas–Rachford Splitting and Subspace-Coupled ADMM

General single-valued two-operator Douglas–Rachford splitting
(`PaperLib.MonotoneOperator.opDrsStep`, coinciding on resolvents with the canonical
`MonotoneOperator.douglasRachfordOp` and `MonotoneOperator.drOperator ... 1`) and
Hilbert-space / finite-dimensional convergence of linear-subspace-coupled Alternating Direction
Method of Multipliers (ADMM) iterations driven by an arbitrary firmly nonexpansive operator
(resolvent of a maximally monotone operator, not restricted to scalar proximity maps), proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MonotoneOperator.opDrsStep`: single-valued two-operator Douglas–Rachford splitting step
  `z ↦ z + T₂ (2 • T₁ z - z) - T₁ z`.

## Main results

* **Operator Douglas–Rachford splitting**: `PaperLib.MonotoneOperator.opDrsStep_def`,
  `PaperLib.MonotoneOperator.two_smul_opDrsStep_sub`,
  `PaperLib.MonotoneOperator.isFixedPt_opDrsStep_iff`,
  `PaperLib.MonotoneOperator.opDrsStep_resolvent_eq_douglasRachfordOp`,
  `PaperLib.MonotoneOperator.opDrsStep_resolvent_eq_drOperator`,
  `PaperLib.MonotoneOperator.isFirmlyNonexpansive_opDrsStep`,
  `PaperLib.MonotoneOperator.isAveraged_opDrsStep`,
  `PaperLib.MonotoneOperator.mem_zeroSet_opAdd_of_isFixedPt_opDrsStep`,
  `PaperLib.MonotoneOperator.exists_isFixedPt_opDrsStep_of_mem_zeroSet_opAdd`,
  `PaperLib.MonotoneOperator.fixedPoints_opDrsStep_nonempty_iff`.
* **Linear-range normal cone and least-squares projection**:
  `PaperLib.MonotoneOperator.injective_of_mul_norm_le_norm`,
  `PaperLib.MonotoneOperator.isClosed_range_of_mul_norm_le_norm`,
  `PaperLib.MonotoneOperator.mem_convexNormalCone_range_iff_adjoint_eq_zero`,
  `PaperLib.MonotoneOperator.norm_apply_sub_sq_sub`,
  `PaperLib.MonotoneOperator.isMinOn_norm_apply_sub_sq_iff_adjoint_eq_zero`,
  `PaperLib.MonotoneOperator.eq_nearestPointProj_range_iff_adjoint_eq_zero`,
  `PaperLib.MonotoneOperator.existsUnique_isMinOn_norm_apply_sub_sq_of_mul_norm_le_norm`,
  `PaperLib.MonotoneOperator.exists_mul_norm_le_norm_iff_unique_isMinOn`.
* **Subspace-coupled ADMM reduction and convergence**:
  `PaperLib.MonotoneOperator.admm_subspace_opDrsStep_succ`,
  `PaperLib.MonotoneOperator.admm_subspace_weak_convergence`,
  `PaperLib.MonotoneOperator.admm_subspace_strong_convergence`,
  `PaperLib.MonotoneOperator.admm_subspace_primal_convergence`,
  `PaperLib.MonotoneOperator.admm_subspace_primal_convergence_of_unique_isMinOn`.
* **Sharpness examples**:
  `PaperLib.MonotoneOperator.exists_admm_subspace_divergent_of_empty_zeroSet`,
  `PaperLib.MonotoneOperator.exists_admm_subspace_gamma_inv_scaling_sharp`.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, Cham, 2017,
  doi:10.1007/978-3-319-48311-5.
* J. Eckstein and D. P. Bertsekas, *On the Douglas–Rachford splitting method and the proximal point
  algorithm for maximal monotone operators*, Math. Program. 55 (1992), 293–318,
  doi:10.1007/bf01581204.
* M. Hong and Z.-Q. Luo, *On the linear convergence of the alternating direction method of
  multipliers*, Math. Program. 162 (2017), 165–199, doi:10.1007/s10107-016-1034-2.
* P.-L. Lions and B. Mercier, *Splitting algorithms for the sum of two nonlinear operators*,
  SIAM J. Numer. Anal. 16 (1979), 964–979, doi:10.1137/0716071.
* E. K. Ryu and W. Yin, *Large-Scale Convex Optimization*, Cambridge University Press, 2022,
  doi:10.1017/9781009160865.
* Alessandro Benfenati, *A Relaxed Gradient Step Denoiser for Splitting Methods in Poisson
  Inverse Problems*, arXiv:2607.26864 (2026) (source licensed under CC BY 4.0).

## Tags

Douglas-Rachford splitting, ADMM, monotone operator, resolvent, firmly nonexpansive
-/

open Filter Set Topology
open MonotoneOperator
open scoped NNReal RealInnerProductSpace

public section

namespace PaperLib.MonotoneOperator

/-! ### 1. General Two-Operator Douglas–Rachford Splitting -/

section OpDrsAlgebra

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Single-valued **operator Douglas–Rachford splitting step** associated with `(T₁, T₂)`:
`opDrsStep T₁ T₂ z = z + T₂ ((2 : ℝ) • T₁ z - z) - T₁ z`. -/
@[expose]
def opDrsStep (T₁ T₂ : H → H) (z : H) : H :=
  z + T₂ ((2 : ℝ) • T₁ z - z) - T₁ z

/-- Definitional unfolding of `PaperLib.MonotoneOperator.opDrsStep`. -/
theorem opDrsStep_def (T₁ T₂ : H → H) (z : H) :
    opDrsStep T₁ T₂ z = z + T₂ ((2 : ℝ) • T₁ z - z) - T₁ z :=
  rfl

/-- Reflected-composition identity `2 • opDrsStep T₁ T₂ z - z = R₂ (R₁ z)` where
`Rᵢ = 2 • Tᵢ - id`. -/
@[simp, grind =]
theorem two_smul_opDrsStep_sub (T₁ T₂ : H → H) (z : H) :
    (2 : ℝ) • opDrsStep T₁ T₂ z - z =
      (2 : ℝ) • T₂ ((2 : ℝ) • T₁ z - z) - ((2 : ℝ) • T₁ z - z) := by
  rw [opDrsStep_def]
  module

/-- A point `z` is a fixed point of `opDrsStep T₁ T₂` if and only if
`T₂ ((2 : ℝ) • T₁ z - z) = T₁ z`. -/
@[simp, grind =]
theorem isFixedPt_opDrsStep_iff {T₁ T₂ : H → H} {z : H} :
    Function.IsFixedPt (opDrsStep T₁ T₂) z ↔ T₂ ((2 : ℝ) • T₁ z - z) = T₁ z := by
  change z + T₂ ((2 : ℝ) • T₁ z - z) - T₁ z = z ↔ T₂ ((2 : ℝ) • T₁ z - z) = T₁ z
  constructor
  · intro h
    calc T₂ ((2 : ℝ) • T₁ z - z)
        = (z + T₂ ((2 : ℝ) • T₁ z - z) - T₁ z) - z + T₁ z := by abel
      _ = z - z + T₁ z := by rw [h]
      _ = T₁ z := by abel
  · intro h
    rw [h]
    abel

/-- On resolvents `(resolvent A₁ γ, resolvent A₂ γ)`, `opDrsStep` coincides with the canonical
Douglas–Rachford splitting operator `MonotoneOperator.douglasRachfordOp A₂ A₁ γ`. -/
theorem opDrsStep_resolvent_eq_douglasRachfordOp {A₁ A₂ : H → Set H} (γ : ℝ) :
    opDrsStep (resolvent A₁ γ) (resolvent A₂ γ) = douglasRachfordOp A₂ A₁ γ := by
  funext z
  rw [opDrsStep_def, douglasRachfordOp_apply]
  abel

/-- On resolvents `(resolvent A₁ γ, resolvent A₂ γ)`, `opDrsStep` coincides with the canonical
unit-relaxation Douglas–Rachford operator `MonotoneOperator.drOperator A₂ A₁ γ 1`. -/
theorem opDrsStep_resolvent_eq_drOperator {A₁ A₂ : H → Set H} (γ : ℝ) :
    opDrsStep (resolvent A₁ γ) (resolvent A₂ γ) = drOperator A₂ A₁ γ 1 :=
  opDrsStep_resolvent_eq_douglasRachfordOp γ

end OpDrsAlgebra

section OpDrsFirmAndResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Firm nonexpansiveness of operator Douglas–Rachford splitting**: if `T₁` and `T₂` are firmly
nonexpansive on a real inner product space, then `opDrsStep T₁ T₂` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_opDrsStep {T₁ T₂ : H → H}
    (h₁ : IsFirmlyNonexpansive T₁) (h₂ : IsFirmlyNonexpansive T₂) :
    IsFirmlyNonexpansive (opDrsStep T₁ T₂) := by
  rw [isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id]
  let R₁ : H → H := fun z ↦ (2 : ℝ) • T₁ z - z
  let R₂ : H → H := fun z ↦ (2 : ℝ) • T₂ z - z
  have hR₁ : LipschitzWith 1 R₁ := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp h₁
  have hR₂ : LipschitzWith 1 R₂ := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp h₂
  have heq : (fun z ↦ (2 : ℝ) • opDrsStep T₁ T₂ z - z) = fun z ↦ R₂ (R₁ z) :=
    funext (two_smul_opDrsStep_sub T₁ T₂)
  rw [heq]
  simpa only [Function.comp_def, mul_one] using hR₂.comp hR₁

/-- Every operator Douglas–Rachford step of firmly nonexpansive maps is `(1 / 2)`-averaged. -/
theorem isAveraged_opDrsStep {T₁ T₂ : H → H}
    (h₁ : IsFirmlyNonexpansive T₁) (h₂ : IsFirmlyNonexpansive T₂) :
    IsAveraged (1 / 2 : ℝ) (opDrsStep T₁ T₂) :=
  isFirmlyNonexpansive_iff_isAveraged_one_half.mp (isFirmlyNonexpansive_opDrsStep h₁ h₂)

section CompleteResolvent

variable [CompleteSpace H]

/-- **Shadow-point zero inclusion for operator DRS**: if `A₁, A₂ : H → Set H` are maximally
monotone, `γ > 0`, and `z` is a fixed point of `opDrsStep (resolvent A₁ γ) (resolvent A₂ γ)`,
then `p = resolvent A₁ γ z` satisfies `γ⁻¹ • (z - p) ∈ A₁ p`, `-(γ⁻¹ • (z - p)) ∈ A₂ p`, and
`p ∈ zeroSet (opAdd A₁ A₂)`. -/
theorem mem_zeroSet_opAdd_of_isFixedPt_opDrsStep {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) {z : H}
    (hz : Function.IsFixedPt (opDrsStep (resolvent A₁ γ) (resolvent A₂ γ)) z) :
    γ⁻¹ • (z - resolvent A₁ γ z) ∈ A₁ (resolvent A₁ γ z) ∧
      -(γ⁻¹ • (z - resolvent A₁ γ z)) ∈ A₂ (resolvent A₁ γ z) ∧
      resolvent A₁ γ z ∈ zeroSet (opAdd A₁ A₂) := by
  set p := resolvent A₁ γ z
  have hp_eq : resolvent A₂ γ ((2 : ℝ) • p - z) = p := isFixedPt_opDrsStep_iff.mp hz
  have hu₁ : γ⁻¹ • (z - p) ∈ A₁ p := hA₁.sub_resolvent_mem hγ z
  have hu₂_raw : γ⁻¹ • (((2 : ℝ) • p - z) - p) ∈ A₂ p :=
    (hA₂.eq_resolvent_iff_mem hγ).mp hp_eq.symm
  have hrew : γ⁻¹ • (((2 : ℝ) • p - z) - p) = -(γ⁻¹ • (z - p)) := by
    rw [show (2 : ℝ) • p - z - p = -(z - p) by module, smul_neg]
  rw [hrew] at hu₂_raw
  exact ⟨hu₁, hu₂_raw, ⟨γ⁻¹ • (z - p), hu₁, -(γ⁻¹ • (z - p)), hu₂_raw, add_neg_cancel _⟩⟩

/-- **Fixed-point construction for operator DRS**: if `p ∈ zeroSet (opAdd A₁ A₂)` for maximally
monotone `A₁, A₂` and `γ > 0`, then there exists
`z ∈ Fix(opDrsStep (resolvent A₁ γ) (resolvent A₂ γ))` such that `resolvent A₁ γ z = p`. -/
theorem exists_isFixedPt_opDrsStep_of_mem_zeroSet_opAdd {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) {p : H}
    (hp : p ∈ zeroSet (opAdd A₁ A₂)) :
    ∃ z : H, Function.IsFixedPt (opDrsStep (resolvent A₁ γ) (resolvent A₂ γ)) z ∧
      resolvent A₁ γ z = p := by
  rw [opAdd_comm] at hp
  obtain ⟨z, hz, rfl⟩ := exists_isFixedPt_douglasRachfordOp_of_mem_zeroSet_opAdd hA₂ hA₁ hγ hp
  exact ⟨z, by rwa [opDrsStep_resolvent_eq_douglasRachfordOp], rfl⟩

/-- Nonemptiness equivalence between
`Function.fixedPoints (opDrsStep (resolvent A₁ γ) (resolvent A₂ γ))` and `zeroSet (opAdd A₁ A₂)`. -/
theorem fixedPoints_opDrsStep_nonempty_iff {A₁ A₂ : H → Set H}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂) {γ : ℝ} (hγ : 0 < γ) :
    (Function.fixedPoints (opDrsStep (resolvent A₁ γ) (resolvent A₂ γ))).Nonempty ↔
      (zeroSet (opAdd A₁ A₂)).Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨resolvent A₁ γ z, (mem_zeroSet_opAdd_of_isFixedPt_opDrsStep hA₁ hA₂ hγ hz).2.2⟩,
    fun ⟨_, hp⟩ ↦ let ⟨z, hz, _⟩ := exists_isFixedPt_opDrsStep_of_mem_zeroSet_opAdd hA₁ hA₂ hγ hp
      ⟨z, hz⟩⟩

end CompleteResolvent

end OpDrsFirmAndResolvent

/-! ### 2. Linear-Range Normal Cone and Least-Squares Projection -/

section Coercivity

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Lower-boundedness `c * ‖x‖ ≤ ‖M x‖` (`c > 0`) implies injectivity of `M`. -/
theorem injective_of_mul_norm_le_norm {M : X →L[ℝ] W} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : X, c * ‖x‖ ≤ ‖M x‖) : Function.Injective M := fun x y hxy ↦ by
  have h0 : c * ‖x - y‖ ≤ 0 := by
    simpa [map_sub, hxy] using hcoerc (x - y)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hc))

/-- Lower-boundedness `c * ‖x‖ ≤ ‖M x‖` (`c > 0`) on a complete space `X` implies that
`Set.range M` is closed in `W`. -/
theorem isClosed_range_of_mul_norm_le_norm [CompleteSpace X] {M : X →L[ℝ] W} {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : X, c * ‖x‖ ≤ ‖M x‖) : IsClosed (Set.range M) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  choose x hx using hu
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (c * ε) (mul_pos hc hε)
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have h1 : c * dist (x k) (x l) ≤ dist (u k) (u l) := by
      simpa only [dist_eq_norm, map_sub, hx k, hx l] using hcoerc (x k - x l)
    have h2 : c * dist (x k) (x l) < c * ε := h1.trans_lt (hN k hk l hl)
    exact lt_of_mul_lt_mul_left h2 hc.le
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨xStar, tendsto_nhds_unique ((M.continuous.tendsto xStar).comp hxStar) ?_⟩
  exact hy.congr fun n ↦ (hx n).symm

end Coercivity

section LinearRangeProjection

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- For a continuous linear operator `M : X →L[ℝ] W` between real Hilbert spaces, the convex normal
cone to `Set.range M` at `M x` is precisely `ker (ContinuousLinearMap.adjoint M)`. -/
theorem mem_convexNormalCone_range_iff_adjoint_eq_zero (M : X →L[ℝ] W) (x : X) (u : W) :
    u ∈ VariationalAnalysis.convexNormalCone (Set.range M) (M x) ↔
      ContinuousLinearMap.adjoint M u = 0 := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨_, hle⟩
    have h0 : ∀ y : X, ⟪ContinuousLinearMap.adjoint M u, y⟫ = 0 := fun y ↦ by
      have h1 := hle (M (x + y)) ⟨x + y, rfl⟩
      have h2 := hle (M (x - y)) ⟨x - y, rfl⟩
      rw [map_add, add_sub_cancel_left, ← ContinuousLinearMap.adjoint_inner_left] at h1
      rw [map_sub, show M x - M y - M x = -M y by abel, inner_neg_right,
        ← ContinuousLinearMap.adjoint_inner_left] at h2
      linarith
    have hself := h0 (ContinuousLinearMap.adjoint M u)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
  · intro hadj
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, hadj, inner_zero_left]

/-- Exact quadratic expansion of `‖M y - z‖ ^ 2 - ‖M x - z‖ ^ 2` around `x`. -/
theorem norm_apply_sub_sq_sub (M : X →L[ℝ] W) (y x : X) (z : W) :
    ‖M y - z‖ ^ 2 - ‖M x - z‖ ^ 2 =
      ‖M (y - x)‖ ^ 2 + 2 * ⟪y - x, ContinuousLinearMap.adjoint M (M x - z)⟫ := by
  have hsplit : M y - z = M (y - x) + (M x - z) := by rw [map_sub]; abel
  rw [hsplit, norm_add_sq_real, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Normal-equation characterization of least-squares minimizers: `x` globally minimizes
`y ↦ ‖M y - z‖ ^ 2` on `X` if and only if `ContinuousLinearMap.adjoint M (M x - z) = 0`. -/
theorem isMinOn_norm_apply_sub_sq_iff_adjoint_eq_zero (M : X →L[ℝ] W) (x : X) (z : W) :
    IsMinOn (fun y : X ↦ ‖M y - z‖ ^ 2) univ x ↔
      ContinuousLinearMap.adjoint M (M x - z) = 0 := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    set g : X := ContinuousLinearMap.adjoint M (M x - z)
    by_contra hg_ne
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    by_cases hMg : M g = 0
    · have hexp := norm_apply_sub_sq_sub M (x - g) x z
      have hle := hmin (x - g)
      change ‖M x - z‖ ^ 2 ≤ ‖M (x - g) - z‖ ^ 2 at hle
      rw [show x - g - x = -g by abel, map_neg, hMg, neg_zero, norm_zero, zero_pow two_ne_zero,
        zero_add, inner_neg_left, real_inner_self_eq_norm_sq] at hexp
      linarith
    · have hMg_pos : 0 < ‖M g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hMg)
      let t : ℝ := ‖g‖ ^ 2 / ‖M g‖ ^ 2
      have hexp := norm_apply_sub_sq_sub M (x - t • g) x z
      have hle := hmin (x - t • g)
      change ‖M x - z‖ ^ 2 ≤ ‖M (x - t • g) - z‖ ^ 2 at hle
      rw [show x - t • g - x = -(t • g) by abel, map_neg, map_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ t), mul_pow, inner_neg_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq] at hexp
      have hval : t ^ 2 * ‖M g‖ ^ 2 + 2 * -(t * ‖g‖ ^ 2) = -(‖g‖ ^ 4 / ‖M g‖ ^ 2) := by
        dsimp only [t]
        field_simp [hMg_pos.ne']
        ring
      have hneg : -(‖g‖ ^ 4 / ‖M g‖ ^ 2) < 0 := neg_neg_of_pos (by positivity)
      linarith
  · intro hadj y
    have hexp := norm_apply_sub_sq_sub M y x z
    rw [hadj, inner_zero_right, mul_zero, add_zero] at hexp
    linarith [sq_nonneg ‖M (y - x)‖]

/-- When `Set.range M` is closed in `W`, `M x = Metric.nearestPointProj (Set.range M) z` if and
only if `ContinuousLinearMap.adjoint M (M x - z) = 0`. -/
theorem eq_nearestPointProj_range_iff_adjoint_eq_zero {M : X →L[ℝ] W}
    (hclosed : IsClosed (Set.range M)) (x : X) (z : W) :
    M x = Metric.nearestPointProj (Set.range M) z ↔
      ContinuousLinearMap.adjoint M (M x - z) = 0 := by
  have hne : (Set.range M).Nonempty := ⟨0, 0, M.map_zero⟩
  have hconv : Convex ℝ (Set.range M) := (LinearMap.range M.toLinearMap).convex
  have hmem : M x ∈ Set.range M := ⟨x, rfl⟩
  have hproj := VariationalAnalysis.mem_convexNormalCone_iff_proj_eq hne hclosed hconv
    (v := z - M x) hmem
  rw [add_sub_cancel] at hproj
  rw [eq_comm, ← hproj, mem_convexNormalCone_range_iff_adjoint_eq_zero,
    show z - M x = -(M x - z) by abel, map_neg, neg_eq_zero]

/-- Under `c * ‖x‖ ≤ ‖M x‖` (`c > 0`), for every `z : W` there exists a unique `x : X` globally
minimizing `y ↦ ‖M y - z‖ ^ 2`. -/
theorem existsUnique_isMinOn_norm_apply_sub_sq_of_mul_norm_le_norm {M : X →L[ℝ] W} {c : ℝ}
    (hc : 0 < c) (hcoerc : ∀ x : X, c * ‖x‖ ≤ ‖M x‖) (z : W) :
    ∃! x : X, IsMinOn (fun y : X ↦ ‖M y - z‖ ^ 2) univ x := by
  have hclosed := isClosed_range_of_mul_norm_le_norm hc hcoerc
  have hinj := injective_of_mul_norm_le_norm hc hcoerc
  have hne : (Set.range M).Nonempty := ⟨0, 0, M.map_zero⟩
  have hconv : Convex ℝ (Set.range M) := (LinearMap.range M.toLinearMap).convex
  have hp_mem : Metric.nearestPointProj (Set.range M) z ∈ Set.range M := by
    have hsub := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hne hclosed
      hconv z
    exact (VariationalAnalysis.mem_convexNormalCone_iff.mp hsub).1
  obtain ⟨x₀, hx₀⟩ := hp_mem
  have hx₀_min : IsMinOn (fun y : X ↦ ‖M y - z‖ ^ 2) univ x₀ := by
    rw [isMinOn_norm_apply_sub_sq_iff_adjoint_eq_zero,
      ← eq_nearestPointProj_range_iff_adjoint_eq_zero hclosed]
    exact hx₀
  refine ⟨x₀, hx₀_min, fun x hx ↦ hinj ?_⟩
  rw [hx₀, eq_nearestPointProj_range_iff_adjoint_eq_zero hclosed]
  exact (isMinOn_norm_apply_sub_sq_iff_adjoint_eq_zero M x z).mp hx

private lemma injective_of_existsUnique_isMinOn {X' W' : Type*} [NormedAddCommGroup X']
    [NormedSpace ℝ X'] [NormedAddCommGroup W'] [NormedSpace ℝ W'] (M : X' →L[ℝ] W') (z : W')
    (huniq : ∃! x : X', IsMinOn (fun y : X' ↦ ‖M y - z‖ ^ 2) univ x) :
    Function.Injective M := by
  obtain ⟨x₀, hx₀, huniq⟩ := huniq
  intro x y hxy
  have hval : M (x₀ + (x - y)) = M x₀ := by simp [map_add, map_sub, hxy]
  have hshift : IsMinOn (fun w : X' ↦ ‖M w - z‖ ^ 2) univ (x₀ + (x - y)) := fun w hw ↦ by
    simpa [hval] using hx₀ hw
  have heq : x₀ + (x - y) = x₀ := huniq (x₀ + (x - y)) hshift
  exact sub_eq_zero.mp (add_left_cancel (heq.trans (add_zero x₀).symm))

end LinearRangeProjection

section LinearRangeProjectionFiniteDim

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- On a finite-dimensional Hilbert space `X`, existence of a unique least-squares minimizer of
`y ↦ ‖M y - z‖ ^ 2` (for any fixed `z : W`) is equivalent to coercivity
`∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖M x‖` (and to injectivity of `M`). -/
theorem exists_mul_norm_le_norm_iff_unique_isMinOn [FiniteDimensional ℝ X] (M : X →L[ℝ] W)
    (z : W) :
    (∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖M x‖) ↔
      ∃! x : X, IsMinOn (fun y : X ↦ ‖M y - z‖ ^ 2) univ x := by
  constructor
  · rintro ⟨c, hc, hcoerc⟩
    exact existsUnique_isMinOn_norm_apply_sub_sq_of_mul_norm_le_norm hc hcoerc z
  · intro huniq
    have hinj : Function.Injective M := injective_of_existsUnique_isMinOn M z huniq
    by_cases hnt : Nontrivial X
    · have hcomp : IsCompact (Metric.sphere (0 : X) 1) := isCompact_sphere 0 1
      have hs_ne : (Metric.sphere (0 : X) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
      obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
        hcomp.exists_isMinOn hs_ne (continuous_norm.comp M.continuous).continuousOn
      have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_mem
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
      have hMv₀_pos : 0 < ‖M v₀‖ :=
        norm_pos_iff.mpr fun hM0 ↦ hv₀_ne (hinj (hM0.trans M.map_zero.symm))
      refine ⟨‖M v₀‖, hMv₀_pos, fun x ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : X := ‖x‖⁻¹ • x
        have hu_mem : u ∈ Metric.sphere (0 : X) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
        have hle : ‖M v₀‖ ≤ ‖M u‖ := hv₀_min hu_mem
        rw [show M u = ‖x‖⁻¹ • M x from M.map_smul _ _, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hle
        exact (le_inv_mul_iff₀' hx_pos).mp hle
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      rw [Subsingleton.elim x 0, norm_zero, mul_zero, M.map_zero, norm_zero]

end LinearRangeProjectionFiniteDim

/-! ### 3. Subspace-Coupled ADMM Reduction and Convergence -/

section SubspaceADMM

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **Exact operator-DRS reduction of subspace-coupled ADMM**: if `(x, w, lam)` satisfies the
normal-equation `x`-update `M* (M (x (k + 1)) - (w k - lam k)) = 0`, the `w`-update
`w (k + 1) = D (M (x (k + 1)) + lam k)`, and the dual update
`lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1)`, and `Set.range M` is closed, then the auxiliary
sequence `u k = M (x (k + 1)) + lam k` satisfies the exact autonomous Douglas–Rachford recurrence
`u (k + 1) = opDrsStep D (Metric.nearestPointProj (Set.range M)) (u k)` for every `k : ℕ`. -/
theorem admm_subspace_opDrsStep_succ {M : X →L[ℝ] W} (hclosed : IsClosed (Set.range M))
    {D : W → W} {x : ℕ → X} {w lam : ℕ → W}
    (hx : ∀ k, ContinuousLinearMap.adjoint M (M (x (k + 1)) - (w k - lam k)) = 0)
    (hw : ∀ k, w (k + 1) = D (M (x (k + 1)) + lam k))
    (hlam : ∀ k, lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1)) (k : ℕ) :
    M (x (k + 2)) + lam (k + 1) =
      opDrsStep D (Metric.nearestPointProj (Set.range M)) (M (x (k + 1)) + lam k) := by
  let u : W := M (x (k + 1)) + lam k
  have hp_next : M (x (k + 2)) =
      Metric.nearestPointProj (Set.range M) (w (k + 1) - lam (k + 1)) :=
    (eq_nearestPointProj_range_iff_adjoint_eq_zero hclosed (x (k + 2))
      (w (k + 1) - lam (k + 1))).mpr (hx (k + 1))
  have hlam_eq : lam (k + 1) = u - D u := by
    rw [hlam k, hw k]
    dsimp only [u]
    abel
  have hdiff_eq : w (k + 1) - lam (k + 1) = (2 : ℝ) • D u - u := by
    rw [hw k, hlam_eq]
    dsimp only [u]
    module
  change M (x (k + 2)) + lam (k + 1) = opDrsStep D (Metric.nearestPointProj (Set.range M)) u
  rw [hp_next, hdiff_eq, hlam_eq, opDrsStep_def]
  abel

/-- **Weak Hilbert-space convergence of subspace-coupled ADMM**: for a continuous linear operator
`M : X →L[ℝ] W` with closed range, `γ > 0`, and `D = resolvent A γ` for a maximally monotone
`A : W → Set W` such that `∃ xBar, ∃ uBar ∈ A (M xBar), M* uBar = 0`, the auxiliary sequence
`u k = M (x (k + 1)) + lam k` converges weakly in `W` to a unique fixed point `uStar` of
`opDrsStep D (Metric.nearestPointProj (Set.range M))`, and `wHat = D uStar`,
`lamHat = uStar - wHat` satisfy `wHat ∈ Set.range M`, `M* lamHat = 0`, and
`γ⁻¹ • lamHat ∈ A wHat`. -/
theorem admm_subspace_weak_convergence {M : X →L[ℝ] W} (hclosed : IsClosed (Set.range M))
    {A : W → Set W} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ)
    (hsol : ∃ xBar : X, ∃ uBar ∈ A (M xBar), ContinuousLinearMap.adjoint M uBar = 0)
    {x : ℕ → X} {w lam : ℕ → W}
    (hx : ∀ k, ContinuousLinearMap.adjoint M (M (x (k + 1)) - (w k - lam k)) = 0)
    (hw : ∀ k, w (k + 1) = resolvent A γ (M (x (k + 1)) + lam k))
    (hlam : ∀ k, lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1)) :
    ∃! uStar : W,
      uStar ∈ Function.fixedPoints
        (opDrsStep (resolvent A γ) (Metric.nearestPointProj (Set.range M))) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ W (M (x (k + 1)) + lam k))
        atTop (𝓝 (toWeakSpace ℝ W uStar)) ∧
      resolvent A γ uStar ∈ Set.range M ∧
      ContinuousLinearMap.adjoint M (uStar - resolvent A γ uStar) = 0 ∧
      γ⁻¹ • (uStar - resolvent A γ uStar) ∈ A (resolvent A γ uStar) := by
  have hne : (Set.range M).Nonempty := ⟨0, 0, M.map_zero⟩
  have hconv : Convex ℝ (Set.range M) := (LinearMap.range M.toLinearMap).convex
  have hNV : IsMaximalMonotone (VariationalAnalysis.convexNormalCone (Set.range M)) :=
    isMaximalMonotone_convexNormalCone hne hclosed hconv
  have hresNV : resolvent (VariationalAnalysis.convexNormalCone (Set.range M)) γ =
      Metric.nearestPointProj (Set.range M) :=
    funext (resolvent_convexNormalCone_eq_nearestPointProj hne hclosed hconv hγ)
  let S : W → W := opDrsStep (resolvent A γ) (Metric.nearestPointProj (Set.range M))
  have hS_eq : S = opDrsStep (resolvent A γ)
      (resolvent (VariationalAnalysis.convexNormalCone (Set.range M)) γ) := by
    dsimp only [S]
    rw [hresNV]
  have hS_fne : IsFirmlyNonexpansive S := by
    rw [hS_eq]
    exact isFirmlyNonexpansive_opDrsStep (hA.isFirmlyNonexpansive_resolvent hγ)
      (hNV.isFirmlyNonexpansive_resolvent hγ)
  have hfix : (Function.fixedPoints S).Nonempty := by
    rw [hS_eq, fixedPoints_opDrsStep_nonempty_iff hA hNV hγ]
    obtain ⟨xBar, uBar, huBar, hadj⟩ := hsol
    refine ⟨M xBar, uBar, huBar, -uBar, ?_, add_neg_cancel uBar⟩
    rw [mem_convexNormalCone_range_iff_adjoint_eq_zero, map_neg, hadj, neg_zero]
  let u : ℕ → W := fun k ↦ M (x (k + 1)) + lam k
  have hstep : ∀ k, u (k + 1) = u k + (1 : ℝ) • (S (u k) + (0 : W) - u k) := fun k ↦ by
    have hrec := admm_subspace_opDrsStep_succ hclosed hx hw hlam k
    dsimp only [u, S] at hrec ⊢
    rw [hrec, one_smul, add_zero, add_sub_cancel]
  have hlam_bd : ∀ _ : ℕ, (1 / 2 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 2 - (1 / 2 : ℝ) := fun _ ↦ by
    constructor <;> norm_num
  have heps : Summable (fun _ : ℕ ↦ ‖(0 : W)‖) := by simp
  obtain ⟨uStar, ⟨hu_fix, hu_weak⟩, huniq⟩ := by
    open PaperLib.Optimization in
    exact existsUnique_mem_and_tendsto_toWeakSpace_perturbedKM_of_isFirmlyNonexpansive
      hS_fne hfix (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hlam_bd hstep heps
  have hu_fix' : Function.IsFixedPt
      (opDrsStep (resolvent A γ)
        (resolvent (VariationalAnalysis.convexNormalCone (Set.range M)) γ)) uStar := by
    rwa [← hS_eq]
  obtain ⟨huA, huNV, _⟩ := mem_zeroSet_opAdd_of_isFixedPt_opDrsStep hA hNV hγ hu_fix'
  have hw_mem : resolvent A γ uStar ∈ Set.range M :=
    (VariationalAnalysis.mem_convexNormalCone_iff.mp huNV).1
  obtain ⟨xTilde, hxTilde⟩ := hw_mem
  have hadj_neg : ContinuousLinearMap.adjoint M (-(γ⁻¹ • (uStar - resolvent A γ uStar))) = 0 := by
    rw [← mem_convexNormalCone_range_iff_adjoint_eq_zero, hxTilde]
    exact huNV
  have hadj_zero : ContinuousLinearMap.adjoint M (uStar - resolvent A γ uStar) = 0 := by
    rw [map_neg, map_smul, neg_eq_zero, smul_eq_zero] at hadj_neg
    exact hadj_neg.resolve_left (inv_ne_zero hγ.ne')
  refine ⟨uStar, ⟨hu_fix, hu_weak, ⟨xTilde, hxTilde⟩, hadj_zero, huA⟩, ?_⟩
  rintro y ⟨hy_fix, hy_weak, _, _, _⟩
  exact huniq y ⟨hy_fix, hy_weak⟩

end SubspaceADMM

section SubspaceADMMFiniteDim

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Strong finite-dimensional convergence of `(w, lam)` and residuals in subspace-coupled ADMM**:
when `W` is finite-dimensional, `w k → wHat`, `lam k → lamHat` strongly in `W`, the primal residual
`‖M (x (k + 1)) - w (k + 1)‖ → 0` and dual residual `‖M* (w (k + 1) - w k)‖ → 0`,
`wHat ∈ Set.range M`, `M* lamHat = 0`, and `γ⁻¹ • lamHat ∈ A wHat`. -/
theorem admm_subspace_strong_convergence [FiniteDimensional ℝ W] {M : X →L[ℝ] W}
    {A : W → Set W} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ)
    (hsol : ∃ xBar : X, ∃ uBar ∈ A (M xBar), ContinuousLinearMap.adjoint M uBar = 0)
    {x : ℕ → X} {w lam : ℕ → W}
    (hx : ∀ k, ContinuousLinearMap.adjoint M (M (x (k + 1)) - (w k - lam k)) = 0)
    (hw : ∀ k, w (k + 1) = resolvent A γ (M (x (k + 1)) + lam k))
    (hlam : ∀ k, lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1)) :
    ∃ wHat lamHat : W,
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      Tendsto (fun k ↦ ‖M (x (k + 1)) - w (k + 1)‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖ContinuousLinearMap.adjoint M (w (k + 1) - w k)‖) atTop (𝓝 0) ∧
      wHat ∈ Set.range M ∧
      ContinuousLinearMap.adjoint M lamHat = 0 ∧
      γ⁻¹ • lamHat ∈ A wHat := by
  have hclosed : IsClosed (Set.range M) :=
    (LinearMap.range M.toLinearMap).isClosed_of_finiteDimensional
  obtain ⟨uStar, ⟨_, hu_weak, hw_mem, hadj, huA⟩, _⟩ :=
    admm_subspace_weak_convergence hclosed hA hγ hsol hx hw hlam
  have hu_strong : Tendsto (fun k ↦ M (x (k + 1)) + lam k) atTop (𝓝 uStar) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hu_weak
  let wHat : W := resolvent A γ uStar
  let lamHat : W := uStar - wHat
  have hD_cont : Continuous (resolvent A γ) :=
    (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.continuous
  have hw_succ : Tendsto (fun k ↦ w (k + 1)) atTop (𝓝 wHat) := by
    have hcomp := (hD_cont.tendsto uStar).comp hu_strong
    exact hcomp.congr fun k ↦ (hw k).symm
  have hw_lim : Tendsto w atTop (𝓝 wHat) := (tendsto_add_atTop_iff_nat 1).mp hw_succ
  have hlam_succ : Tendsto (fun k ↦ lam (k + 1)) atTop (𝓝 lamHat) := by
    have hsub : Tendsto (fun k ↦ (M (x (k + 1)) + lam k) - w (k + 1)) atTop (𝓝 (uStar - wHat)) :=
      hu_strong.sub hw_succ
    refine hsub.congr fun k ↦ ?_
    rw [hlam k]
    abel
  have hlam_lim : Tendsto lam atTop (𝓝 lamHat) := (tendsto_add_atTop_iff_nat 1).mp hlam_succ
  have hprim : Tendsto (fun k ↦ ‖M (x (k + 1)) - w (k + 1)‖) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ lam (k + 1) - lam k) atTop (𝓝 (lamHat - lamHat)) :=
      hlam_succ.sub hlam_lim
    rw [sub_self] at hdiff
    have hnorm := hdiff.norm
    rw [norm_zero] at hnorm
    refine hnorm.congr fun k ↦ ?_
    congr 1
    rw [hlam k]
    abel
  have hdual : Tendsto (fun k ↦ ‖ContinuousLinearMap.adjoint M (w (k + 1) - w k)‖) atTop (𝓝 0) := by
    have hw_diff : Tendsto (fun k ↦ w (k + 1) - w k) atTop (𝓝 (wHat - wHat)) :=
      hw_succ.sub hw_lim
    rw [sub_self] at hw_diff
    have hadj_diff := ((ContinuousLinearMap.adjoint M).continuous.tendsto 0).comp hw_diff
    rw [map_zero] at hadj_diff
    simpa using hadj_diff.norm
  exact ⟨wHat, lamHat, hw_lim, hlam_lim, hprim, hdual, hw_mem, hadj, huA⟩

/-- **Strong primal convergence of `(x, w, lam)` in subspace-coupled ADMM under coercivity**:
when `W` is finite-dimensional and `c * ‖v‖ ≤ ‖M v‖` (`c > 0`), the sequences `w`, `lam`, and `x`
converge strongly to `wHat`, `lamHat`, and a limit `xTilde : X` satisfying `M xTilde = wHat`,
`M* lamHat = 0`, `γ⁻¹ • lamHat ∈ A (M xTilde)` (so `0 = M* (γ⁻¹ • lamHat) ∈ M* A (M xTilde)`),
and vanishing primal and dual residuals `‖M (x k) - w k‖ → 0`, `‖M* (w (k + 1) - w k)‖ → 0`. -/
theorem admm_subspace_primal_convergence [FiniteDimensional ℝ W] {M : X →L[ℝ] W} {c : ℝ}
    (hc : 0 < c) (hcoerc : ∀ v : X, c * ‖v‖ ≤ ‖M v‖)
    {A : W → Set W} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ)
    (hsol : ∃ xBar : X, ∃ uBar ∈ A (M xBar), ContinuousLinearMap.adjoint M uBar = 0)
    {x : ℕ → X} {w lam : ℕ → W}
    (hx : ∀ k, ContinuousLinearMap.adjoint M (M (x (k + 1)) - (w k - lam k)) = 0)
    (hw : ∀ k, w (k + 1) = resolvent A γ (M (x (k + 1)) + lam k))
    (hlam : ∀ k, lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1)) :
    ∃ xTilde : X, ∃ wHat lamHat : W,
      Tendsto x atTop (𝓝 xTilde) ∧
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      Tendsto (fun k ↦ ‖M (x k) - w k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖ContinuousLinearMap.adjoint M (w (k + 1) - w k)‖) atTop (𝓝 0) ∧
      M xTilde = wHat ∧
      ContinuousLinearMap.adjoint M lamHat = 0 ∧
      γ⁻¹ • lamHat ∈ A (M xTilde) ∧
      ContinuousLinearMap.adjoint M (γ⁻¹ • lamHat) = 0 := by
  obtain ⟨wHat, lamHat, hw_lim, hlam_lim, _, hdual, ⟨xTilde, hxTilde⟩, hadj, huA⟩ :=
    admm_subspace_strong_convergence hA hγ hsol hx hw hlam
  have hMx_succ : Tendsto (fun k ↦ M (x (k + 1))) atTop (𝓝 (M xTilde)) := by
    have h1 : Tendsto (fun k ↦ lam (k + 1) - lam k + w (k + 1)) atTop
        (𝓝 (lamHat - lamHat + wHat)) :=
      (((tendsto_add_atTop_iff_nat 1).mpr hlam_lim).sub hlam_lim).add
        ((tendsto_add_atTop_iff_nat 1).mpr hw_lim)
    rw [sub_self, zero_add, ← hxTilde] at h1
    refine h1.congr fun k ↦ ?_
    rw [hlam k]
    abel
  have hx_succ_norm : Tendsto (fun k ↦ ‖x (k + 1) - xTilde‖) atTop (𝓝 0) := by
    have hM_norm : Tendsto (fun k ↦ c⁻¹ * ‖M (x (k + 1)) - M xTilde‖) atTop (𝓝 0) := by
      simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_sub_nhds_zero_iff.mpr hMx_succ)).const_mul c⁻¹)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hM_norm
    have hc_le := hcoerc (x (k + 1) - xTilde)
    rw [map_sub, mul_comm] at hc_le
    exact (le_inv_mul_iff₀' hc).mpr hc_le
  have hx_succ : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xTilde) :=
    tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hx_succ_norm)
  have hx_lim : Tendsto x atTop (𝓝 xTilde) := (tendsto_add_atTop_iff_nat 1).mp hx_succ
  have hprim_full : Tendsto (fun k ↦ ‖M (x k) - w k‖) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ M (x k) - w k) atTop (𝓝 (M xTilde - wHat)) :=
      ((M.continuous.tendsto xTilde).comp hx_lim).sub hw_lim
    rw [hxTilde, sub_self] at hdiff
    simpa using hdiff.norm
  refine ⟨xTilde, wHat, lamHat, hx_lim, hw_lim, hlam_lim, hprim_full, hdual, hxTilde, hadj,
    by rwa [hxTilde], ?_⟩
  rw [map_smul, hadj, smul_zero]

/-- **Strong primal convergence under uniqueness of the limiting least-squares subproblem**:
when `W` is finite-dimensional, `(w, lam)` converges unconditionally to `(wHat, lamHat)`, and if
`y ↦ ‖M y - (wHat - lamHat)‖ ^ 2` admits a unique minimizer on `X`, then `x` converges strongly
to `xTilde` with `M xTilde = wHat` and `0 = M* (γ⁻¹ • lamHat)` for
`γ⁻¹ • lamHat ∈ A (M xTilde)`. -/
theorem admm_subspace_primal_convergence_of_unique_isMinOn
    [FiniteDimensional ℝ W] {M : X →L[ℝ] W}
    {A : W → Set W} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ)
    (hsol : ∃ xBar : X, ∃ uBar ∈ A (M xBar), ContinuousLinearMap.adjoint M uBar = 0)
    {x : ℕ → X} {w lam : ℕ → W}
    (hx : ∀ k, ContinuousLinearMap.adjoint M (M (x (k + 1)) - (w k - lam k)) = 0)
    (hw : ∀ k, w (k + 1) = resolvent A γ (M (x (k + 1)) + lam k))
    (hlam : ∀ k, lam (k + 1) = lam k + M (x (k + 1)) - w (k + 1))
    (huniq_ls : ∀ wHat lamHat : W,
      Tendsto w atTop (𝓝 wHat) → Tendsto lam atTop (𝓝 lamHat) →
      ∃! y : X, IsMinOn (fun v : X ↦ ‖M v - (wHat - lamHat)‖ ^ 2) univ y) :
    ∃ xTilde : X, ∃ wHat lamHat : W,
      Tendsto x atTop (𝓝 xTilde) ∧
      Tendsto w atTop (𝓝 wHat) ∧
      Tendsto lam atTop (𝓝 lamHat) ∧
      Tendsto (fun k ↦ ‖M (x k) - w k‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖ContinuousLinearMap.adjoint M (w (k + 1) - w k)‖) atTop (𝓝 0) ∧
      M xTilde = wHat ∧
      ContinuousLinearMap.adjoint M lamHat = 0 ∧
      γ⁻¹ • lamHat ∈ A (M xTilde) ∧
      ContinuousLinearMap.adjoint M (γ⁻¹ • lamHat) = 0 := by
  obtain ⟨wHat, lamHat, hw_lim, hlam_lim, _, _, _, _, _⟩ :=
    admm_subspace_strong_convergence hA hγ hsol hx hw hlam
  have huniq := huniq_ls wHat lamHat hw_lim hlam_lim
  have hinj : Function.Injective M := injective_of_existsUnique_isMinOn M (wHat - lamHat) huniq
  have : FiniteDimensional ℝ X := Module.Finite.of_injective M.toLinearMap hinj
  obtain ⟨c, hc, hcoerc⟩ := (exists_mul_norm_le_norm_iff_unique_isMinOn M (wHat - lamHat)).mpr huniq
  exact admm_subspace_primal_convergence hc hcoerc hA hγ hsol hx hw hlam

end SubspaceADMMFiniteDim

/-! ### 4. Sharpness Witnesses -/

section SharpnessWitnesses

/-- **Sharpness of zero-set nonemptiness**: on `X = W = ℝ` with `M = id`, `γ = 1`, and constant
maximally monotone operator `A y = {-1}` (`resolvent A 1 y = y + 1`), `zeroSet A = ∅`,
`1 * ‖v‖ ≤ ‖M v‖` holds, and the ADMM primal sequence from `(0, 0, 0)` diverges to `+∞`. -/
theorem exists_admm_subspace_divergent_of_empty_zeroSet :
    ∃ (A : ℝ → Set ℝ) (x w lam : ℕ → ℝ),
      IsMaximalMonotone A ∧
      zeroSet A = ∅ ∧
      (∀ k, ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ ℝ)
        (x (k + 1) - (w k - lam k)) = 0) ∧
      (∀ k, w (k + 1) = resolvent A 1 (x (k + 1) + lam k)) ∧
      (∀ k, lam (k + 1) = lam k + x (k + 1) - w (k + 1)) ∧
      Tendsto x atTop atTop := by
  let A : ℝ → Set ℝ := ofFun (fun _ : ℝ ↦ (-1 : ℝ))
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_ofFun_of_continuous (fun _ _ ↦ by simp) continuous_const
  have hres : ∀ y : ℝ, resolvent A 1 y = y + 1 := fun y ↦ by
    symm
    rw [hA.eq_resolvent_iff_mem zero_lt_one, mem_ofFun_iff]
    ring
  have hzer : zeroSet A = ∅ := by
    ext y
    simp [A]
  let x : ℕ → ℝ
    | 0 => 0
    | 1 => 0
    | k + 2 => (k : ℝ) + 2
  let w : ℕ → ℝ
    | 0 => 0
    | k + 1 => (k : ℝ) + 1
  let lam : ℕ → ℝ
    | 0 => 0
    | _ + 1 => -1
  have hx_eq : ∀ k, x (k + 1) = w k - lam k := by
    intro k
    cases k with
    | zero => simp [x, w, lam]
    | succ k => simp [x, w, lam]; ring
  have hw_eq : ∀ k, w (k + 1) = resolvent A 1 (x (k + 1) + lam k) := by
    intro k
    rw [hres]
    cases k with
    | zero => simp [x, w, lam]
    | succ k => simp [x, w, lam]; ring
  have hlam_eq : ∀ k, lam (k + 1) = lam k + x (k + 1) - w (k + 1) := by
    intro k
    cases k with
    | zero => simp [x, w, lam]
    | succ k => simp [x, w, lam]; ring
  refine ⟨A, x, w, lam, hA, hzer, ?_, hw_eq, hlam_eq, ?_⟩
  · intro k
    rw [hx_eq k, sub_self, map_zero]
  · rw [← tendsto_add_atTop_iff_nat 2]
    have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact hnat.congr fun k ↦ rfl

/-- **Sharpness of the `γ⁻¹` scaling factor when `D = resolvent B 1` is run at ADMM step `γ ≠ 1`**:
for `γ = 2`, `C y = {y}`, and `B y = {y - 2}` (`resolvent B 1 = resolvent (opSmul 2⁻¹ B) 2`),
the limit `xTilde = 2 / 3` satisfies `0 ∈ C xTilde + 2⁻¹ • B xTilde` whereas
`0 ∉ C xTilde + B xTilde`. -/
theorem exists_admm_subspace_gamma_inv_scaling_sharp :
    ∃ (C B : ℝ → Set ℝ) (xTilde : ℝ),
      IsMaximalMonotone C ∧
      IsMaximalMonotone B ∧
      resolvent B 1 = resolvent (opSmul (2 : ℝ)⁻¹ B) 2 ∧
      (0 : ℝ) ∈ opAdd C (opSmul (2 : ℝ)⁻¹ B) xTilde ∧
      (0 : ℝ) ∉ opAdd C B xTilde := by
  let C : ℝ → Set ℝ := ofFun id
  let B : ℝ → Set ℝ := ofFun (fun y : ℝ ↦ y - 2)
  have hC : IsMaximalMonotone C := isMaximalMonotone_ofFun_id
  have hB : IsMaximalMonotone B := by
    refine isMaximalMonotone_ofFun_of_continuous (fun x y ↦ ?_) (continuous_id.sub continuous_const)
    change 0 ≤ (x - y) * (x - 2 - (y - 2))
    nlinarith [sq_nonneg (x - y)]
  have hscale : resolvent B 1 = resolvent (opSmul (2 : ℝ)⁻¹ B) 2 := by
    funext y
    rw [hB.resolvent_opSmul (by norm_num : (0 : ℝ) < 2⁻¹) zero_lt_two,
      show (2 : ℝ) * 2⁻¹ = 1 by norm_num]
  refine ⟨C, B, 2 / 3, hC, hB, hscale, ?_, ?_⟩
  · refine ⟨2 / 3, rfl, -2 / 3, ⟨2 / 3 - 2, rfl, ?_⟩, by norm_num⟩
    norm_num
  · rintro ⟨u, rfl, v, rfl, hsum⟩
    norm_num [C, B] at hsum

end SharpnessWitnesses

end PaperLib.MonotoneOperator
