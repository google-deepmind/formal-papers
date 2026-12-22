/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.CompactInverse
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Order.Northcott.Enumeration
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Positive-Definite Self-Adjoint Operators with Compact Resolvent

Bridge results between compact resolvent, compact inverse, uniform coercivity, monotone
`ℕ`-indexed orthonormal eigenbases (with multiplicity), and spectral-cutoff lower bounds for
positive-definite self-adjoint unbounded operators `A : X →ₗ.[𝕜] X` on `RCLike` Hilbert spaces.

## Main declarations

* `LinearPMap.IsNonnegative.norm_le_norm_neg_one_smul_sub`,
  `LinearPMap.IsSelfAdjoint.neg_one_mem_resolventSet_of_isNonnegative`
* `LinearPMap.hasCompactInverse_of_isPositiveDefinite_of_hasCompactResolvent`
* `LinearPMap.exists_pos_mul_norm_sq_le_re_inner_of_isPositiveDefinite`
* `LinearPMap.exists_hilbertBasis_nat_monotone_of_hasCompactResolvent`
* `LinearPMap.finiteProjection_mem_domain`, `LinearPMap.apply_finiteProjection_eq_sum`,
  `LinearPMap.finiteProjection_apply_comm`
* `LinearPMap.mul_norm_sq_le_re_inner_of_orthogonal_lt`
* `LinearPMap.mul_norm_sq_le_re_inner_finiteProjection_orthogonal`
* `LinearPMap.harmonicMulOp_compactResolvent_eigenbasis_witness`
* `LinearPMap.zero_fin1_sharpness_witness`

## References

* Amadou Cissé, *Structural Compatibility and Uniform Stability of Temporally Degenerate
  Parabolic Systems*, arXiv:2609.03136 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Module Module.End Submodule Topology
open scoped InnerProductSpace LinearPMap

namespace LinearPMap

section CompactInverseBridge

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- If `A : X →ₗ.[𝕜] X` is nonnegative, then `‖x‖ ≤ ‖(-1) • x - A x‖` for all `x ∈ A.domain`. -/
theorem IsNonnegative.norm_le_norm_neg_one_smul_sub {A : X →ₗ.[𝕜] X}
    (hnn : A.IsNonnegative) (x : A.domain) :
    ‖(x : X)‖ ≤ ‖(-1 : 𝕜) • (x : X) - A x‖ := by
  have hre : ‖(x : X)‖ ^ 2 ≤ RCLike.re ⟪(x : X), -((-1 : 𝕜) • (x : X) - A x)⟫_𝕜 := by
    have h1 : -((-1 : 𝕜) • (x : X) - A x) = (x : X) + A x := by
      rw [neg_sub, neg_one_smul]; abel
    rw [h1, inner_add_right, _root_.map_add, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
    linarith [hnn.re_inner_nonneg x]
  have hcs : ‖(x : X)‖ ^ 2 ≤ ‖(x : X)‖ * ‖(-1 : 𝕜) • (x : X) - A x‖ := by
    calc ‖(x : X)‖ ^ 2 ≤ RCLike.re ⟪(x : X), -((-1 : 𝕜) • (x : X) - A x)⟫_𝕜 := hre
      _ ≤ ‖⟪(x : X), -((-1 : 𝕜) • (x : X) - A x)⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖(x : X)‖ * ‖-((-1 : 𝕜) • (x : X) - A x)‖ := norm_inner_le_norm _ _
      _ = ‖(x : X)‖ * ‖(-1 : 𝕜) • (x : X) - A x‖ := by rw [norm_neg]
  by_cases hx : (x : X) = 0
  · simp [hx]
  · have hpos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx
    rw [sq] at hcs
    exact le_of_mul_le_mul_left hcs hpos

/-- If `A : X →ₗ.[𝕜] X` is self-adjoint and nonnegative, then
`-1 ∈ A.continuousResolventSet`. -/
theorem IsSelfAdjoint.neg_one_mem_resolventSet_of_isNonnegative {A : X →ₗ.[𝕜] X}
    (hA : _root_.IsSelfAdjoint A) (hnn : A.IsNonnegative) :
    (-1 : 𝕜) ∈ A.continuousResolventSet := by
  refine _root_.IsSelfAdjoint.mem_continuousResolventSet_of_norm_le hA one_pos fun x ↦ ?_
  rw [one_mul]
  exact hnn.norm_le_norm_neg_one_smul_sub x

/-- A self-adjoint, positive-definite operator with compact resolvent has compact inverse
(in particular `0 ∈ A.continuousResolventSet`). -/
theorem hasCompactInverse_of_isPositiveDefinite_of_hasCompactResolvent {A : X →ₗ.[𝕜] X}
    (hA : _root_.IsSelfAdjoint A) (hpos : A.IsPositiveDefinite) (hcomp : A.HasCompactResolvent) :
    A.HasCompactInverse := by
  have hm1 : (-1 : 𝕜) ∈ A.continuousResolventSet :=
    IsSelfAdjoint.neg_one_mem_resolventSet_of_isNonnegative hA hpos.isNonnegative
  let T : X →L[𝕜] X := -(A.resolvent (-1))
  have hTcomp : IsCompactOperator T := (hcomp.isCompactOperator_resolvent hm1).neg
  have hT_no_eig : ¬ HasEigenvalue (T : Module.End 𝕜 X) 1 := by
    intro heig
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hTv : T v = v := by simpa [one_smul] using hv.apply_eq_smul
    have hmem : v ∈ A.domain := by
      have hm : -(A.resolvent (-1) v) ∈ A.domain := A.domain.neg_mem (A.resolvent_mem_domain hm1 v)
      exact hTv ▸ hm
    have happly : A ⟨v, hmem⟩ = 0 := by
      have hsub :
          (⟨v, hmem⟩ : A.domain) = -⟨A.resolvent (-1) v, A.resolvent_mem_domain hm1 v⟩ := by
        ext1; change v = -A.resolvent (-1) v; exact hTv.symm
      rw [hsub, map_neg, A.apply_resolvent hm1 v]
      have hv_eq : -A.resolvent (-1) v = v := hTv
      calc -((-1 : 𝕜) • A.resolvent (-1) v - v)
          = v - (-A.resolvent (-1) v) := by rw [neg_sub, neg_one_smul]
        _ = v - v := by rw [hv_eq]
        _ = 0 := sub_self v
    exact hv0 (congrArg Subtype.val (hpos.injective (happly.trans A.map_zero.symm)))
  have h1res : (1 : 𝕜) ∈ _root_.resolventSet 𝕜 T :=
    (hTcomp.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : 𝕜) ≠ 0)).resolve_left hT_no_eig
  have h1unit : IsUnit (1 - T) := by simpa [_root_.resolventSet] using h1res
  let S : X →L[𝕜] X := Ring.inverse (1 - T)
  let R : X →L[𝕜] X := -(T.comp S)
  have hST : (1 - T) * S = 1 := Ring.mul_inverse_cancel (1 - T) h1unit
  have hTS_alg : S * (1 - T) = 1 := Ring.inverse_mul_cancel (1 - T) h1unit
  have hTS_mem (y : X) : T (S y) ∈ A.domain := by
    change -(A.resolvent (-1) (S y)) ∈ A.domain
    exact A.domain.neg_mem (A.resolvent_mem_domain hm1 (S y))
  have hT_mem (y : X) : T y ∈ A.domain := by
    change -(A.resolvent (-1) y) ∈ A.domain
    exact A.domain.neg_mem (A.resolvent_mem_domain hm1 y)
  have hAT (y : X) : A ⟨T y, hT_mem y⟩ = y - T y := by
    have hsub :
        (⟨T y, hT_mem y⟩ : A.domain) = -⟨A.resolvent (-1) y, A.resolvent_mem_domain hm1 y⟩ := rfl
    rw [hsub, map_neg, A.apply_resolvent hm1 y, neg_sub, neg_one_smul]
    rfl
  have hres0 : IsResolventAt A 0 R :=
    { mem_domain := fun y ↦ A.domain.neg_mem (hTS_mem y)
      smul_sub_apply := fun y ↦ by
        have hsub : (⟨R y, A.domain.neg_mem (hTS_mem y)⟩ : A.domain) =
            -⟨T (S y), hTS_mem y⟩ := rfl
        rw [zero_smul, zero_sub, hsub, map_neg, neg_neg, hAT (S y)]
        change ((1 - T) * S) y = y
        rw [hST]; rfl
      apply_smul_sub := fun x ↦ by
        rw [zero_smul, zero_sub]
        have hTA : T (A x) = (1 - T) (x : X) := by
          have h1 := A.resolvent_smul_sub_apply hm1 x
          have h2 : (-1 : 𝕜) • (x : X) - A x = -((x : X) + A x) := by
            rw [neg_one_smul]; abel
          rw [h2, ContinuousLinearMap.map_neg] at h1
          have hTx : T ((x : X) + A x) = (x : X) := h1
          rw [T.map_add] at hTx
          change T (A x) = (x : X) - T (x : X)
          exact eq_sub_of_add_eq' hTx
        change -(T (S (-A x))) = (x : X)
        rw [S.map_neg, T.map_neg, neg_neg]
        have hST_comm : T * S = S * T := by
          have hleft : T * S = S - 1 := by
            have h1 : S - T * S = 1 := by rwa [sub_mul, one_mul] at hST
            exact eq_sub_of_add_eq' (add_eq_of_eq_sub h1.symm)
          have hright : S * T = S - 1 := by
            have h1 : S - S * T = 1 := by rwa [mul_sub, mul_one] at hTS_alg
            exact eq_sub_of_add_eq' (add_eq_of_eq_sub h1.symm)
          exact hleft.trans hright.symm
        calc T (S (A x)) = (T * S) (A x) := rfl
          _ = (S * T) (A x) := by rw [hST_comm]
          _ = S (T (A x)) := rfl
          _ = S ((1 - T) (x : X)) := by rw [hTA]
          _ = (S * (1 - T)) (x : X) := rfl
          _ = (x : X) := by rw [hTS_alg]; rfl }
  exact (A.hasCompactInverse_iff).mpr ⟨hres0.mem_continuousResolventSet, hcomp⟩

/-- Every self-adjoint, positive-definite operator with compact resolvent satisfies a uniform
spectral coercivity bound `c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫` for some `c > 0`. -/
theorem exists_pos_mul_norm_sq_le_re_inner_of_isPositiveDefinite {A : X →ₗ.[𝕜] X}
    (hA : _root_.IsSelfAdjoint A) (hpos : A.IsPositiveDefinite) (hcomp : A.HasCompactResolvent) :
    ∃ c > 0, ∀ x : A.domain, c * ‖(x : X)‖ ^ 2 ≤ RCLike.re ⟪(x : X), A x⟫_𝕜 := by
  have hinv := hasCompactInverse_of_isPositiveDefinite_of_hasCompactResolvent hA hpos hcomp
  refine ⟨compactInverseEigval A hA hpos hinv 0,
    compactInverseEigval_pos A hA hpos hinv 0, fun x ↦ ?_⟩
  have hnorm := hasSum_norm_sq_compactInverseEigProj A hA hpos hinv (x : X)
  have hsumA := hasSum_smul_compactInverseEigProj_apply A hA hpos hinv x
  have hinner_hasSum : HasSum
      (fun n : ℕ ↦ ⟪(x : X), (compactInverseEigval A hA hpos hinv n : 𝕜) •
        compactInverseEigProj A hA hpos hinv n (x : X)⟫_𝕜)
      ⟪(x : X), A x⟫_𝕜 :=
    (innerSL 𝕜 (x : X)).hasSum hsumA
  have hre_hasSum : HasSum
      (fun n : ℕ ↦ RCLike.re ⟪(x : X), (compactInverseEigval A hA hpos hinv n : 𝕜) •
        compactInverseEigProj A hA hpos hinv n (x : X)⟫_𝕜)
      (RCLike.re ⟪(x : X), A x⟫_𝕜) :=
    RCLike.reCLM.hasSum hinner_hasSum
  have hterm (n : ℕ) :
      RCLike.re ⟪(x : X), (compactInverseEigval A hA hpos hinv n : 𝕜) •
        compactInverseEigProj A hA hpos hinv n (x : X)⟫_𝕜 =
      compactInverseEigval A hA hpos hinv n *
        ‖compactInverseEigProj A hA hpos hinv n (x : X)‖ ^ 2 := by
    rw [inner_smul_right]
    conv_lhs =>
      arg 2; arg 2
      rw [← compactInverseEigProj_apply_compactInverseEigProj A hA hpos hinv n (x : X),
        inner_compactInverseEigProj_right]
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
  simp_rw [hterm] at hre_hasSum
  exact hasSum_le (fun n ↦ mul_le_mul_of_nonneg_right
    (compactInverseEigval_mono A hA hpos hinv (Nat.zero_le n)) (sq_nonneg _))
    (hnorm.mul_left _) hre_hasSum

/-- On an infinite-dimensional Hilbert space, every self-adjoint, positive-definite operator with
compact resolvent admits a `ℕ`-indexed orthonormal Hilbert basis of eigenvectors with positive,
monotone nondecreasing eigenvalues diverging to `+∞`. -/
theorem exists_hilbertBasis_nat_monotone_of_hasCompactResolvent
    (hinf : ¬ FiniteDimensional 𝕜 X) {A : X →ₗ.[𝕜] X}
    (hA : _root_.IsSelfAdjoint A) (hpos : A.IsPositiveDefinite) (hcomp : A.HasCompactResolvent) :
    ∃ (b : HilbertBasis ℕ 𝕜 X) (lam : ℕ → ℝ),
      (∀ n, 0 < lam n) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
        ∀ n, ∃ hn : b n ∈ A.domain, A ⟨b n, hn⟩ = (lam n : 𝕜) • b n := by
  have hinv := hasCompactInverse_of_isPositiveDefinite_of_hasCompactResolvent hA hpos hcomp
  let E : ℕ → Submodule 𝕜 X := fun n ↦
    eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X)
      (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜)
  have hE_fin : ∀ n, FiniteDimensional 𝕜 (E n) := fun n ↦
    ContinuousLinearMap.finite_dimensional_eigenspace
      hinv.isCompactOperator_resolvent_zero.neg _
      (RCLike.ofReal_ne_zero.mpr (inv_ne_zero (compactInverseEigval_ne_zero A hA hpos hinv n)))
  have hE_orth : OrthogonalFamily 𝕜 (fun n ↦ E n) fun n ↦ (E n).subtypeₗᵢ := by
    intro n m hnm
    have hTsym : ((-A.resolvent 0 : X →L[𝕜] X) : X →ₗ[𝕜] X).IsSymmetric :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        ((hA.isSelfAdjoint_resolvent hinv.zero_mem_resolventSet RCLike.zero_im).neg)
    have hne : (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜) ≠
        (((compactInverseEigval A hA hpos hinv m)⁻¹ : ℝ) : 𝕜) := fun h ↦
      hnm (compactInverseEigval_injective A hA hpos hinv (inv_inj.mp (RCLike.ofReal_inj.mp h)))
    exact hTsym.orthogonalFamily_eigenspaces hne
  have hE_dom : ∀ n, E n ≤ A.domain := fun n y hy ↦ by
    have hmem : y ∈ eigenspace ((-A.resolvent 0 : X →L[𝕜] X) : Module.End 𝕜 X) _ := hy
    rw [mem_eigenspace_iff] at hmem
    have hy_eq : y = (compactInverseEigval A hA hpos hinv n : 𝕜) • (-A.resolvent 0 y) := by
      have hrk : (compactInverseEigval A hA hpos hinv n : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (compactInverseEigval_ne_zero A hA hpos hinv n)
      change -(A.resolvent 0) y =
        (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜) • y at hmem
      rw [hmem, RCLike.ofReal_inv, smul_smul, mul_inv_cancel₀ hrk, one_smul]
    rw [hy_eq]
    exact A.domain.smul_mem _
      (A.domain.neg_mem (A.resolvent_mem_domain hinv.zero_mem_resolventSet y))
  have hE_inv : ∀ n, A.IsInvariant (E n) := fun n ↦
    isInvariant_iff.mpr fun x hx ↦ by
      have hx' := hx
      rw [mem_eigenspace_iff] at hx'
      change (-A.resolvent 0) (x : X) =
          (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜) • (x : X) at hx'
      have hcomm := A.resolvent_apply_comm hinv.zero_mem_resolventSet x
      have hAx : (-A.resolvent 0) (A x) =
          (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜) • A x := by
        change -(A.resolvent 0 (A x)) = _
        rw [hcomm]
        have hsub : (⟨A.resolvent 0 (x : X), A.resolvent_mem_domain hinv.zero_mem_resolventSet _⟩ :
            A.domain) = -⟨(-A.resolvent 0) (x : X),
              A.domain.neg_mem (A.resolvent_mem_domain hinv.zero_mem_resolventSet _)⟩ := by
          ext1; simp
        rw [hsub, map_neg, neg_neg]
        have hdom_eq : (⟨(-A.resolvent 0) (x : X),
            A.domain.neg_mem (A.resolvent_mem_domain hinv.zero_mem_resolventSet _)⟩ : A.domain) =
            (((compactInverseEigval A hA hpos hinv n)⁻¹ : ℝ) : 𝕜) • x := Subtype.ext hx'
        rw [hdom_eq, map_smul]
      exact mem_eigenspace_iff.mpr hAx
  have hE_span : (⨆ n, E n)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hy0 : ∀ n, compactInverseEigProj A hA hpos hinv n y = 0 := fun n ↦ by
      have hmem := compactInverseEigProj_mem_domain A hA hpos hinv n y
      have hmemE : compactInverseEigProj A hA hpos hinv n y ∈ E n := by
        rw [mem_eigenspace_iff]
        have hAx := apply_compactInverseEigProj A hA hpos hinv n y
        have hres := A.resolvent_apply_of_apply_eq_smul hinv.zero_mem_resolventSet
          ⟨compactInverseEigProj A hA hpos hinv n y, hmem⟩ hAx
        change -A.resolvent 0 (compactInverseEigProj A hA hpos hinv n y) = _
        rw [hres, zero_sub, inv_neg, _root_.neg_smul, neg_neg, RCLike.ofReal_inv]
      have horth := (Submodule.mem_orthogonal' _ y).mp hy _ (Submodule.mem_iSup_of_mem n hmemE)
      have hinner : ⟪compactInverseEigProj A hA hpos hinv n y,
          compactInverseEigProj A hA hpos hinv n y⟫_𝕜 = 0 := by
        rw [inner_compactInverseEigProj_left, compactInverseEigProj_apply_compactInverseEigProj]
        exact (inner_eq_zero_symm.mp horth).symm ▸ by rw [inner_compactInverseEigProj_left]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        simpa [inner_self_eq_norm_sq_to_K] using congrArg RCLike.re hinner))
    have hsum := tsum_compactInverseEigProj A hA hpos hinv y
    simp only [hy0, tsum_zero] at hsum
    exact hsum.symm
  obtain ⟨κ, b₀, lam₀, hb₀⟩ :=
    hA.isFormalAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_orthogonalFamily E hE_orth
      hE_dom hE_inv hE_span
  have hκ_inf : Infinite κ := by
    by_contra hfin
    have : Finite κ := not_infinite_iff_finite.mp hfin
    have : Fintype κ := Fintype.ofFinite κ
    let f : X →ₗ[𝕜] (κ → 𝕜) :=
      { toFun := fun x i ↦ b₀.repr x i
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun c x ↦ by ext i; simp }
    have hinj : Function.Injective f := fun x y hxy ↦
      b₀.repr.injective (lp.ext (funext fun i ↦ congrFun hxy i))
    exact hinf (Module.Finite.of_injective f hinj)
  have hfin_le : ∀ R : ℝ, {k : κ | lam₀ k ≤ R}.Finite := fun R ↦ by
    have hn := hcomp.northcott_norm_of_orthonormal b₀.orthonormal hb₀
    refine (hn.finite_le R).subset fun k hk ↦ ?_
    have hk_pos : 0 < lam₀ k := by
      obtain ⟨hkdom, hAk⟩ := hb₀ k
      have hre := hpos.re_inner_pos (b₀.orthonormal.ne_zero k) (x := ⟨b₀ k, hkdom⟩)
      rw [hAk, inner_smul_right, inner_self_eq_norm_sq_to_K, b₀.orthonormal.1 k, RCLike.ofReal_one,
        one_pow, mul_one, RCLike.ofReal_re] at hre
      exact hre
    simpa [Set.mem_ofPred_eq, RCLike.norm_ofReal, abs_of_pos hk_pos] using hk
  obtain ⟨e, he_mono⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le lam₀ hfin_le
  have hspan : (span 𝕜 (Set.range (b₀ ∘ e)))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have h1 : ∀ k, ⟪b₀ k, y⟫_𝕜 = 0 := fun k ↦
      (Submodule.mem_orthogonal _ y).mp hy (b₀ k)
        (Submodule.subset_span ⟨e.symm k, by simp⟩)
    exact b₀.repr.injective (lp.ext (funext fun k ↦ by
      simpa [b₀.repr_apply_apply] using h1 k))
  let b : HilbertBasis ℕ 𝕜 X :=
    HilbertBasis.mkOfOrthogonalEqBot (b₀.orthonormal.comp e e.injective) hspan
  have hb_eq : ⇑b = b₀ ∘ e := HilbertBasis.coe_mkOfOrthogonalEqBot _ hspan
  refine ⟨b, lam₀ ∘ e, fun n ↦ ?_, he_mono,
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin_le e.injective, fun n ↦ ?_⟩
  · obtain ⟨hkdom, hAk⟩ := hb₀ (e n)
    have hre := hpos.re_inner_pos (b₀.orthonormal.ne_zero (e n)) (x := ⟨b₀ (e n), hkdom⟩)
    rw [hAk, inner_smul_right, inner_self_eq_norm_sq_to_K, b₀.orthonormal.1 (e n),
      RCLike.ofReal_one, one_pow, mul_one, RCLike.ofReal_re] at hre
    exact hre
  · obtain ⟨hkdom, hAk⟩ := hb₀ (e n)
    refine ⟨by rw [hb_eq]; exact hkdom, ?_⟩
    have hsub : (⟨b n, by rw [hb_eq]; exact hkdom⟩ : A.domain) = ⟨b₀ (e n), hkdom⟩ :=
      Subtype.ext (congrFun hb_eq n)
    rw [hsub, hAk, congrFun hb_eq n]
    rfl

end CompactInverseBridge

/-! ### Finite spectral projections and cutoff coercivity -/

section SpectralCutoff

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  {A : X →ₗ.[𝕜] X}

/-- Every finite spectral projection vector `b.finiteProjection n x` lies in `A.domain`. -/
theorem finiteProjection_mem_domain {b : HilbertBasis ℕ 𝕜 X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A.domain, A ⟨b n, hn⟩ = (lam n : 𝕜) • b n)
    (n : ℕ) (x : X) :
    b.finiteProjection n x ∈ A.domain := by
  rw [HilbertBasis.finiteProjection_apply]
  exact A.domain.sum_mem fun i _ ↦ A.domain.smul_mem _ (hb i).choose

/-- Explicit spectral expansion of `A (b.finiteProjection n x)`. -/
theorem apply_finiteProjection_eq_sum {b : HilbertBasis ℕ 𝕜 X} {lam : ℕ → ℝ}
    (hb : ∀ n, ∃ hn : b n ∈ A.domain, A ⟨b n, hn⟩ = (lam n : 𝕜) • b n)
    (n : ℕ) (x : X) :
    A ⟨b.finiteProjection n x, finiteProjection_mem_domain hb n x⟩ =
      ∑ i : Fin (n + 1), (lam i : 𝕜) • (b.repr x i • b i) := by
  have hsub : (⟨b.finiteProjection n x, finiteProjection_mem_domain hb n x⟩ : A.domain) =
      ∑ i : Fin (n + 1), b.repr x i • ⟨b i, (hb i).choose⟩ := by
    ext1
    simp only [HilbertBasis.finiteProjection_apply, Submodule.coe_sum, Submodule.coe_smul]
  rw [hsub]
  change A.toFun (∑ i : Fin (n + 1), b.repr x i • ⟨b i, (hb i).choose⟩) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.toFun.map_smul]
  change b.repr x i • A ⟨b i, (hb i).choose⟩ = _
  rw [(hb i).choose_spec, smul_comm]

/-- A finite spectral projection commutes with a formally self-adjoint operator `A` on its
domain. -/
theorem finiteProjection_apply_comm (hA : A.IsFormalAdjoint A) {b : HilbertBasis ℕ 𝕜 X}
    {lam : ℕ → ℝ} (hb : ∀ n, ∃ hn : b n ∈ A.domain, A ⟨b n, hn⟩ = (lam n : 𝕜) • b n)
    (n : ℕ) (x : A.domain) :
    b.finiteProjection n (A x) =
      A ⟨b.finiteProjection n (x : X), finiteProjection_mem_domain hb n x⟩ := by
  rw [apply_finiteProjection_eq_sum hb n (x : X), HilbertBasis.finiteProjection_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [b.repr_apply_apply, b.repr_apply_apply]
  have hinner : ⟪b i, A x⟫_𝕜 = (lam i : 𝕜) * ⟪b i, (x : X)⟫_𝕜 := by
    obtain ⟨hi, hAi⟩ := hb i
    have hsym := hA ⟨b i, hi⟩ x
    rw [← hsym, hAi, inner_smul_left, RCLike.conj_ofReal]
  rw [hinner, smul_smul]

omit [CompleteSpace X] in
/-- Monotone spectral cutoff coercivity: for `x ∈ A.domain` orthogonal to `b 0, ..., b (N - 1)`,
`lam N * ‖x‖ ^ 2 ≤ RCLike.re ⟪(x : X), A x⟫`. -/
theorem mul_norm_sq_le_re_inner_of_orthogonal_lt (hA : A.IsFormalAdjoint A)
    {b : HilbertBasis ℕ 𝕜 X} {lam : ℕ → ℝ} (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A.domain, A ⟨b n, hn⟩ = (lam n : 𝕜) • b n)
    (N : ℕ) (x : A.domain) (hx : ∀ i : ℕ, i < N → ⟪b i, (x : X)⟫_𝕜 = 0) :
    lam N * ‖(x : X)‖ ^ 2 ≤ RCLike.re ⟪(x : X), A x⟫_𝕜 := by
  have h1 := hA.mul_norm_sq_le_re_inner_of_hilbertBasis b hb x (c := lam N) fun k hk ↦
    hx k (not_le.mp fun hNk ↦ hk.not_ge (hmono hNk))
  rw [← RCLike.conj_re ⟪A x, (x : X)⟫_𝕜, inner_conj_symm] at h1
  exact h1

/-- Monotone spectral cutoff coercivity on the kernel of `b.finiteProjection N`:
`lam (N + 1) * ‖x‖ ^ 2 ≤ RCLike.re ⟪(x : X), A x⟫`. -/
theorem mul_norm_sq_le_re_inner_finiteProjection_orthogonal (hA : A.IsFormalAdjoint A)
    {b : HilbertBasis ℕ 𝕜 X} {lam : ℕ → ℝ} (hmono : Monotone lam)
    (hb : ∀ n, ∃ hn : b n ∈ A.domain, A ⟨b n, hn⟩ = (lam n : 𝕜) • b n)
    (N : ℕ) (x : A.domain) (hx : b.finiteProjection N (x : X) = 0) :
    lam (N + 1) * ‖(x : X)‖ ^ 2 ≤ RCLike.re ⟪(x : X), A x⟫_𝕜 := by
  refine mul_norm_sq_le_re_inner_of_orthogonal_lt hA hmono hb (N + 1) x fun i hi ↦ ?_
  have hrep := b.repr_finiteProjection N (x : X) i
  rw [hx] at hrep
  have h0 : b.repr 0 i = 0 := by simp
  simp only [h0, hi, ↓reduceIte, b.repr_apply_apply] at hrep
  exact hrep.symm

end SpectralCutoff

/-! ### Base and sharpness witnesses -/

section Witnesses

private lemma not_finiteDimensional_lp_nat_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have horth : Orthonormal ℝ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)) :=
    ⟨fun n ↦ by rw [lp.norm_single (by norm_num), norm_one], fun m n hmn ↦ by
      dsimp only
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]⟩
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    simpa [Cardinal.mk_nat] using horth.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- Base witness: `harmonicMulOp` on `ℓ²(ℕ, ℝ)` satisfies all hypotheses of
`exists_hilbertBasis_nat_monotone_of_hasCompactResolvent` (infinite-dimensional, self-adjoint,
positive-definite, compact resolvent) and admits a monotone `ℕ`-indexed orthonormal eigenbasis with
eigenvalues diverging to `+∞`. -/
theorem harmonicMulOp_compactResolvent_eigenbasis_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    _root_.IsSelfAdjoint harmonicMulOp ∧
    harmonicMulOp.IsPositiveDefinite ∧
    harmonicMulOp.HasCompactResolvent ∧
    ∃ (b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (lam : ℕ → ℝ),
      (∀ n, 0 < lam n) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
        ∀ n, ∃ hn : b n ∈ harmonicMulOp.domain, harmonicMulOp ⟨b n, hn⟩ = lam n • b n :=
  ⟨not_finiteDimensional_lp_nat_witness, isSelfAdjoint_harmonicMulOp,
    isPositiveDefinite_harmonicMulOp, hasCompactInverse_harmonicMulOp.hasCompactResolvent,
    exists_hilbertBasis_nat_monotone_of_hasCompactResolvent not_finiteDimensional_lp_nat_witness
      isSelfAdjoint_harmonicMulOp isPositiveDefinite_harmonicMulOp
      hasCompactInverse_harmonicMulOp.hasCompactResolvent⟩

/-- Sharpness witness: on `ℝ¹`, the zero operator is self-adjoint with compact resolvent (`1` lies
in its resolvent set), yet fails `IsPositiveDefinite` and admits no compact inverse. -/
theorem zero_fin1_sharpness_witness :
    let Z : EuclideanSpace ℝ (Fin 1) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 1) := 0
    _root_.IsSelfAdjoint Z ∧ Z.HasCompactResolvent ∧ ¬ Z.IsPositiveDefinite ∧
      ¬ Z.HasCompactInverse := by
  let Z : EuclideanSpace ℝ (Fin 1) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 1) := 0
  have hZsa : _root_.IsSelfAdjoint Z := isSelfAdjoint_zero
  have hres1 : IsResolventAt Z 1 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) :=
    { mem_domain := fun _ ↦ Submodule.mem_top
      smul_sub_apply := fun y ↦ by change (1 : ℝ) • y - 0 = y; simp
      apply_smul_sub := fun x ↦ by
        change (1 : ℝ) • (x : EuclideanSpace ℝ (Fin 1)) - 0 = x; simp }
  have hZres : (1 : ℝ) ∈ Z.continuousResolventSet := hres1.mem_continuousResolventSet
  have hZcomp : Z.HasCompactResolvent := by
    refine HasCompactResolvent.of_isCompactOperator_resolvent hZres ?_
    rw [resolvent_eq_of_isResolventAt hres1]
    have hfr : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)).HasFiniteRange :=
      LinearMap.hasFiniteRange_iff_range.mpr (IsNoetherian.noetherian _)
    exact hfr.isCompactOperator
  have hZpos : ¬ Z.IsPositiveDefinite := fun hpos ↦ by
    let e : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 1
    have he : e ≠ 0 := by
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp [e] at h00
    have hlt := hpos.re_inner_pos (x := ⟨e, Submodule.mem_top⟩) he
    change 0 < ⟪e, (0 : EuclideanSpace ℝ (Fin 1))⟫_ℝ at hlt
    rw [inner_zero_right] at hlt
    exact lt_irrefl 0 hlt
  have hZinv : ¬ Z.HasCompactInverse := fun hinv ↦ by
    let e : EuclideanSpace ℝ (Fin 1) := PiLp.single 2 0 1
    have he : e ≠ 0 := by
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      simp [e] at h00
    have hsm := Z.resolvent_smul_sub_apply hinv.zero_mem_resolventSet ⟨e, Submodule.mem_top⟩
    rw [zero_smul, zero_sub] at hsm
    change Z.resolvent 0 (-0) = e at hsm
    rw [neg_zero, ContinuousLinearMap.map_zero] at hsm
    exact he hsm.symm
  exact ⟨hZsa, hZcomp, hZpos, hZinv⟩

end Witnesses

end LinearPMap

end
