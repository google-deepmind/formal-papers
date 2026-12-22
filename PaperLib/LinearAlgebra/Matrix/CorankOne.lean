/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.RCLike.Basic
public import PaperLib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Deriv.Matrix

/-!
# Jacobi Determinant Derivative and Corank-One Complementary Pseudoinversion

This module develops two general matrix-calculus tools in `namespace PaperLib.Matrix`:

1. **Entrywise Jacobi formula** (`PaperLib.Matrix.hasDerivAt_det_of_entries`): for a matrix curve
   `A : ι → Matrix n n 𝕜` over a normed `ι`-algebra `𝕜` (`[NontriviallyNormedField ι]`,
   `[NontriviallyNormedField 𝕜]`, `[NormedAlgebra ι 𝕜]`), entrywise differentiability at `t`
   yields `HasDerivAt (fun s ↦ (A s).det) (((A t).adjugate * A').trace) t`.
2. **Corank-one adjugate factorization and complementary pseudoinverse**
   (`PaperLib.Matrix.exists_corankOne_nullVecs_of_det_eq_zero`,
   `PaperLib.Matrix.exists_corankOne_pinv`): from `M.det = 0` and `M.adjugate ≠ 0` over any field,
   extraction of `M.rank + 1 = Fintype.card n` and nonzero right/left null vectors `v₀, w₀` with
   `M.adjugate = vecMulVec v₀ w₀`; and over `[RCLike 𝕜]`, construction of a continuous `𝕜`-linear
   pseudoinverse `K : (n → 𝕜) →L[𝕜] (n → 𝕜)` mapping into `ker (star v₀ ⬝ᵥ ·)` that inverts
   `M *ᵥ ·` between `ker (star v₀ ⬝ᵥ ·)` and `ker (w₀ ⬝ᵥ ·)`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Matrix.hasDerivAt_det_of_entries`: entrywise Jacobi derivative of `Matrix.det`.
* `PaperLib.Matrix.exists_corankOne_nullVecs_of_det_eq_zero`: rank-one outer-product
  factorization of `M.adjugate` and corank-one identification from `M.det = 0` and
  `M.adjugate ≠ 0`.
* `PaperLib.Matrix.exists_corankOne_pinv`: bounded complementary pseudoinverse for corank-one
  matrices over `[RCLike 𝕜]` on arbitrary finite index types `[Fintype n] [DecidableEq n]`.

## References

* J. R. Magnus and H. Neudecker, *Matrix Differential Calculus with Applications in Statistics
  and Econometrics* (2019), John Wiley & Sons, doi:10.1002/9781119541219.
* R. A. Horn and C. R. Johnson, *Matrix Analysis* (2013), Cambridge University Press,
  doi:10.1017/cbo9781139020411.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications* (2003),
  Springer, ISBN 978-0-387-00293-4.

## Tags

matrix, determinant, Jacobi formula, adjugate, corank one, pseudoinverse
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

section JacobiDeriv

/-- Entrywise Jacobi formula for `Matrix.det`: if every entry `s ↦ A s i j` has derivative
`A' i j` at `t`, then `s ↦ (A s).det` has derivative `((A t).adjugate * A').trace` at `t`. -/
theorem hasDerivAt_det_of_entries {n ι 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [NontriviallyNormedField ι] [NontriviallyNormedField 𝕜] [NormedAlgebra ι 𝕜]
    {A : ι → _root_.Matrix n n 𝕜} {A' : _root_.Matrix n n 𝕜} {t : ι}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t) :
    HasDerivAt (fun s ↦ (A s).det) (((A t).adjugate * A').trace) t :=
  _root_.Matrix.hasDerivAt_det_of_entries_adjugate hA

end JacobiDeriv

section CorankOne

/-- If a square matrix `M` over a field `K` satisfies `M.det = 0` and `M.adjugate ≠ 0`, then
`M` has corank `1` (`M.rank + 1 = Fintype.card n`) and admits nonzero right and left null
vectors `v₀, w₀` such that `M.adjugate = Matrix.vecMulVec v₀ w₀`. -/
theorem exists_corankOne_nullVecs_of_det_eq_zero {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {M : _root_.Matrix n n K} (hdet : M.det = 0) (hadj : M.adjugate ≠ 0) :
    ∃ v₀ w₀ : n → K,
      v₀ ≠ 0 ∧ w₀ ≠ 0 ∧ M *ᵥ v₀ = 0 ∧ Mᵀ *ᵥ w₀ = 0 ∧
      M.adjugate = _root_.Matrix.vecMulVec v₀ w₀ ∧ M.rank + 1 = Fintype.card n := by
  have hcorank : M.rank + 1 = Fintype.card n :=
    _root_.Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mpr ⟨hdet, hadj⟩
  obtain ⟨v₀, w₀, hv₀, hw₀, hMv, hMw, huv⟩ :=
    _root_.Matrix.exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card hcorank
  exact ⟨v₀, w₀, hv₀, hw₀, hMv, hMw, huv, hcorank⟩

private theorem dotProduct_star_self_pos {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {v : n → 𝕜} (hv : v ≠ 0) :
    0 < ∑ i : n, ‖v i‖ ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  refine Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖v i‖) ⟨i₀, Finset.mem_univ _, ?_⟩
  exact sq_pos_of_pos (norm_pos_iff.mpr hi₀)

private theorem star_dotProduct_self_eq_ofReal {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (v : n → 𝕜) :
    star v ⬝ᵥ v = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
    RCLike.ofReal_sum, RCLike.ofReal_pow]

private theorem dotProduct_star_self_eq_ofReal {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (w : n → 𝕜) :
    w ⬝ᵥ star w = ((∑ i : n, ‖w i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.mul_conj,
    RCLike.ofReal_sum, RCLike.ofReal_pow]

/-- **Corank-one complementary continuous pseudoinverse.** Given a corank-one matrix
`M : Matrix n n 𝕜` (`M.rank + 1 = Fintype.card n`) over `[RCLike 𝕜]` with nonzero right and left
null vectors `v₀, w₀` (`M *ᵥ v₀ = 0`, `Mᵀ *ᵥ w₀ = 0`), there exists a continuous `𝕜`-linear
operator `K : (n → 𝕜) →L[𝕜] (n → 𝕜)` mapping into `ker (star v₀ ⬝ᵥ ·)` that inverts `M *ᵥ ·`
between `ker (star v₀ ⬝ᵥ ·)` and `ker (w₀ ⬝ᵥ ·)`. -/
theorem exists_corankOne_pinv {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    (M : _root_.Matrix n n 𝕜) (hrank : M.rank + 1 = Fintype.card n) {v₀ w₀ : n → 𝕜}
    (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hMv : M *ᵥ v₀ = 0) (hMw : Mᵀ *ᵥ w₀ = 0) :
    ∃ K : (n → 𝕜) →L[𝕜] (n → 𝕜),
      (∀ b : n → 𝕜, star v₀ ⬝ᵥ K b = 0) ∧
      (∀ b : n → 𝕜, w₀ ⬝ᵥ b = 0 → M *ᵥ K b = b) ∧
      (∀ u : n → 𝕜, star v₀ ⬝ᵥ u = 0 → K (M *ᵥ u) = u) := by
  let lv : (n → 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun := fun u ↦ star v₀ ⬝ᵥ u
      map_add' := fun u₁ u₂ ↦ dotProduct_add _ u₁ u₂
      map_smul' := fun c u ↦ by simp [dotProduct_smul] }
  let lw : (n → 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun := fun b ↦ w₀ ⬝ᵥ b
      map_add' := fun b₁ b₂ ↦ dotProduct_add _ b₁ b₂
      map_smul' := fun c b ↦ by simp [dotProduct_smul] }
  let Pv : Submodule 𝕜 (n → 𝕜) := LinearMap.ker lv
  let Qw : Submodule 𝕜 (n → 𝕜) := LinearMap.ker lw
  let nv : ℝ := ∑ i : n, ‖v₀ i‖ ^ 2
  let nw : ℝ := ∑ i : n, ‖w₀ i‖ ^ 2
  have hnv_pos : 0 < nv := dotProduct_star_self_pos hv₀
  have hnw_pos : 0 < nw := dotProduct_star_self_pos hw₀
  have hnv_ne : (nv : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnv_pos.ne'
  have hnw_ne : (nw : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnw_pos.ne'
  have hlv_v₀ : lv v₀ = (nv : 𝕜) := star_dotProduct_self_eq_ofReal v₀
  have hlw_w₀ : lw (star w₀) = (nw : 𝕜) := dotProduct_star_self_eq_ofReal w₀
  have hM_maps : ∀ u : n → 𝕜, lw (M *ᵥ u) = 0 := fun u ↦ by
    change w₀ ⬝ᵥ (M *ᵥ u) = 0
    rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose]
    change (Mᵀ *ᵥ w₀) ⬝ᵥ u = 0
    rw [hMw, zero_dotProduct]
  let MP : Pv →ₗ[𝕜] Qw :=
    { toFun := fun u ↦ ⟨M *ᵥ u.val, hM_maps u.val⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (_root_.Matrix.mulVec_add M u₁.val u₂.val)
      map_smul' := fun c u ↦ Subtype.ext (_root_.Matrix.mulVec_smul M c u.val) }
  have hker_dim : Module.finrank 𝕜 (LinearMap.ker M.mulVecLin) = 1 := by
    have hbal := M.mulVecLin.finrank_range_add_finrank_ker
    rw [_root_.Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hbal
    omega
  have hspan_ker : Submodule.span 𝕜 {v₀} = LinearMap.ker M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply]
      exact hMv
    · rw [finrank_span_singleton hv₀, hker_dim]
  have hMP_inj : Function.Injective MP := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hMu : M *ᵥ u.val = 0 := congrArg Subtype.val hu
    have hu_mem : u.val ∈ Submodule.span 𝕜 {v₀} := by
      rw [hspan_ker, LinearMap.mem_ker, _root_.Matrix.mulVecLin_apply]
      exact hMu
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
    have hlv0 : lv u.val = 0 := u.property
    rw [← hc, map_smul, hlv_v₀, smul_eq_mul] at hlv0
    have hc0 : c = 0 := (mul_eq_zero.mp hlv0).resolve_right hnv_ne
    ext i
    rw [← hc, hc0, zero_smul]
    rfl
  have hlw_surj : LinearMap.range lw = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c / (nw : 𝕜)) • star w₀, ?_⟩
    rw [map_smul, hlw_w₀, smul_eq_mul, div_mul_cancel₀ _ hnw_ne]
  have hQw_dim : Module.finrank 𝕜 Qw = M.rank := by
    have hbal := lw.finrank_range_add_finrank_ker
    rw [hlw_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at hbal
    change 1 + Module.finrank 𝕜 Qw = Fintype.card n at hbal
    omega
  have hrange_eq : LinearMap.range M.mulVecLin = Qw := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact hM_maps u
    · rw [_root_.Matrix.finrank_range_mulVecLin]
      exact hQw_dim.symm
  have hMP_surj : Function.Surjective MP := by
    intro b
    have hb : b.val ∈ LinearMap.range M.mulVecLin := by
      rw [hrange_eq]
      exact b.property
    obtain ⟨u₀, hu₀⟩ := hb
    let u₁ : n → 𝕜 := u₀ - (lv u₀ / (nv : 𝕜)) • v₀
    have hu₁_mem : u₁ ∈ Pv := by
      change lv u₁ = 0
      simp only [u₁, map_sub, map_smul, hlv_v₀, smul_eq_mul, div_mul_cancel₀ _ hnv_ne, sub_self]
    refine ⟨⟨u₁, hu₁_mem⟩, Subtype.ext ?_⟩
    change M *ᵥ u₁ = b.val
    simp only [u₁, _root_.Matrix.mulVec_sub, _root_.Matrix.mulVec_smul, hMv, smul_zero, sub_zero]
    exact hu₀
  let eMP : Pv ≃ₗ[𝕜] Qw := LinearEquiv.ofBijective MP ⟨hMP_inj, hMP_surj⟩
  let projW : (n → 𝕜) →ₗ[𝕜] Qw :=
    { toFun := fun b ↦ ⟨b - (lw b / (nw : 𝕜)) • star w₀, by
        change lw (b - (lw b / (nw : 𝕜)) • star w₀) = 0
        rw [map_sub, map_smul, hlw_w₀, smul_eq_mul, div_mul_cancel₀ _ hnw_ne, sub_self]⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext (by
        ext i
        change (b₁ i + b₂ i) - (lw (b₁ + b₂) / (nw : 𝕜)) * star (w₀ i) =
          (b₁ i - (lw b₁ / (nw : 𝕜)) * star (w₀ i)) + (b₂ i - (lw b₂ / (nw : 𝕜)) * star (w₀ i))
        rw [map_add, add_div]
        ring)
      map_smul' := fun c b ↦ Subtype.ext (by
        ext i
        change c * b i - (lw (c • b) / (nw : 𝕜)) * star (w₀ i) =
          c * (b i - (lw b / (nw : 𝕜)) * star (w₀ i))
        rw [map_smul, smul_eq_mul, mul_div_assoc]
        ring) }
  let K_lin : (n → 𝕜) →ₗ[𝕜] (n → 𝕜) :=
    Pv.subtype.comp (eMP.symm.toLinearMap.comp projW)
  let K : (n → 𝕜) →L[𝕜] (n → 𝕜) :=
    { K_lin with cont := K_lin.continuous_of_finiteDimensional }
  refine ⟨K, ?_, ?_, ?_⟩
  · intro b
    exact (eMP.symm (projW b)).property
  · intro b hb
    have hproj : projW b = ⟨b, hb⟩ := by
      apply Subtype.ext
      change b - (lw b / (nw : 𝕜)) • star w₀ = b
      rw [show lw b = 0 from hb, zero_div, zero_smul, sub_zero]
    have hMP_val : (MP (eMP.symm ⟨b, hb⟩)).val = b :=
      congrArg Subtype.val (eMP.apply_symm_apply ⟨b, hb⟩)
    change M *ᵥ (eMP.symm (projW b)).val = b
    rw [hproj]
    exact hMP_val
  · intro u hu
    have hproj : projW (M *ᵥ u) = MP ⟨u, hu⟩ := by
      apply Subtype.ext
      change M *ᵥ u - (lw (M *ᵥ u) / (nw : 𝕜)) • star w₀ = M *ᵥ u
      rw [hM_maps u, zero_div, zero_smul, sub_zero]
    change (eMP.symm (projW (M *ᵥ u))).val = u
    rw [hproj]
    exact congrArg Subtype.val (eMP.symm_apply_apply ⟨u, hu⟩)

end CorankOne

end PaperLib.Matrix
