/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.CoordMatrix
public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.RankThreeFactor

import PaperLib.Algebra.Jordan.QuadraticOperator
import PaperLib.Algebra.NonAssociative.Jordan.Peirce
import PaperLib.Analysis.JordanBanach.OrderStateCone

/-!
# Hilbert-Space Coordinatization of Type I JBW-Factors of Rank $\ge 4$ and Full Dispatch

This module completes the Type I JBW-factor representation theorem for two-generated unital
JB-algebras (Hanche-Olsen and Størmer 1984, *Jordan Operator Algebras*, §2.8, §5.2, §7.2):

1. **Finite-compression $C^*$-bound (`finSum_norm_sq_le`)**: using continuous functional calculus
   (`CommJordan.jbCfc`) on finite compressions `yK = U_{pK} y`, the finite matrix operator norm
   is bounded uniformly by `‖y‖`.
2. **Bounded symmetric Hilbert-space representation (`coordOp`, `coordHom`, `coordHom_injective`)**:
   the coordinate matrix entries induce an injective unital Jordan homomorphism from `M` into
   `CStarAlgebra.selfAdjointSubalgebra (Complexify H_ℝ →L[ℂ] Complexify H_ℝ)`.
3. **Full Type I factor dispatch (`exists_cstar_rep_ne_zero`)**: combining the rank-$1$, rank-$2$,
   rank-$3$, and rank-$\ge 4$ cases yields separating $C^*$-representations for every
   two-generated closed JB-subalgebra `ClosedJordanSubalgebra.adjoinTwo ℝ a b`.

## Main declarations

* `PaperLib.JBAlgebra.TypeIFactorCoord.finSum_norm_sq_le`
* `PaperLib.JBAlgebra.TypeIFactorCoord.coordOp`
* `PaperLib.JBAlgebra.TypeIFactorCoord.coordHom`
* `PaperLib.JBAlgebra.TypeIFactorCoord.coordHom_injective`
* `PaperLib.JBAlgebra.TypeIFactorCoord.exists_cstar_rep_ne_zero`

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, Theorems 2.8.9, 5.2.3, and 7.2.5.
* F. W. Shultz, *On normed Jordan algebras which are Banach dual spaces*, J. Funct. Anal. 31
  (1979), 360–376.
-/

public section

noncomputable section

open CommJordan PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib.JBAlgebra.BidualJBW PaperLib.JBAlgebra.BidualExposedFactor
open PaperLib.JBAlgebra.TypeIFactorPeirce PaperLib.JBAlgebra.TypeIFactorRank3
open PaperLib.JBAlgebra.TypeIFactorCoordFrame PaperLib.JBAlgebra.TypeIFactorCoordAlg
open PaperLib.JBAlgebra.TypeIFactorCoordMatrix
open scoped JordanAlgHom InnerProductSpace

namespace PaperLib.JBAlgebra.TypeIFactorCoord

section FiniteCompression

variable {M : Type*} [JBAlgebra M] (fr : CoordFrame M)

/-! ### 4. Finite-Compression Norm Bound via Continuous Functional Calculus -/

/-- For any finite subset `K : Finset ↥fr.F`, `y : M`, and vector `ξ : ↥fr.F → CoordAlg fr`,
`∑ f ∈ K, ‖∑ g ∈ K, cmul (matEntry fr y f g) (ξ g)‖ ^ 2 ≤ ‖y‖ ^ 2 * ∑ f ∈ K, ‖ξ f‖ ^ 2`. -/
theorem finSum_norm_sq_le [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0)
    (K : Finset ↥fr.F) (y : M) (ξ : ↥fr.F → CoordAlg fr) :
    ∑ f ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr y f g) (ξ g)‖ ^ 2 ≤
      ‖y‖ ^ 2 * ∑ f ∈ K, ‖ξ f‖ ^ 2 := by
  let pK : M := ∑ f ∈ K, f.val
  have hpK_idem : pK * pK = pK := by
    dsimp only [pK]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single f]
    · exact fr.idem_of f
    · intro g _ hgf; exact fr.orth_of hgf.symm
    · intro hnot; exact absurd hf hnot
  have hpK_mem : ∀ f ∈ K, f.val * pK = f.val := fun f hf ↦ by
    dsimp only [pK]
    rw [Finset.mul_sum, Finset.sum_eq_single f]
    · exact fr.idem_of f
    · intro g _ hgf; exact fr.orth_of hgf.symm
    · intro hnot; exact absurd hf hnot
  have hpK_notMem : ∀ f ∉ K, f.val * pK = 0 := fun f hf ↦ by
    dsimp only [pK]
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun g hg ↦ fr.orth_of (fun e ↦ hf (e ▸ hg))
  -- Matrix entries of any `z` with `pK * z = z` vanish outside `K × K`.
  have hmat_zero_out : ∀ z : M, pK * z = z → ∀ f g : ↥fr.F, f ∉ K ∨ g ∉ K →
      matEntry fr z f g = 0 := by
    intro z hz f g hfg_out
    have hmul0 : ∀ h ∉ K, h.val * z = 0 := fun h hh ↦
      mul_eq_zero_of_orthog_proj_mem hpK_idem (hpK_notMem h hh) hz
    by_cases hfg : f = g
    · subst hfg
      have hfnot : f ∉ K := hfg_out.elim id id
      rw [matEntry_diag]
      have hm0 : minCoeff (fr.min_of f) z = 0 := by
        refine minCoeff_eq_of_quadOp (fr.min_of f) ?_
        rw [CommJordan.quadOp_apply, fr.idem_of f, hmul0 f hfnot, mul_zero, smul_zero, sub_self,
          zero_smul]
      rw [hm0, zero_smul]
    · apply CoordAlg.ext
      rw [matEntry_offDiag fr z hfg]
      rcases hfg_out with hfnot | hgnot
      · rw [offDiag_eq_zero_of_mul_zero_left fr hfg (hmul0 f hfnot), fr.transport_zero]; rfl
      · rw [offDiag_eq_zero_of_mul_zero_right fr (hmul0 g hgnot), fr.transport_zero]; rfl
  -- Finite quadratic-form identity for any `z` with `pK * z = z`.
  have hquad_form : ∀ z : M, pK * z = z →
      ∑ h ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr z h g) (ξ g)‖ ^ 2 =
        ∑ f ∈ K, ∑ g ∈ K, inner ℝ (ξ f) (CoordAlg.cmul (matEntry fr (z * z) f g) (ξ g)) := by
    intro z hz
    have hzz_mat : ∀ f ∈ K, ∀ g ∈ K,
        matEntry fr (z * z) f g =
          ∑ h ∈ K, CoordAlg.cmul (matEntry fr z f h) (matEntry fr z h g) := by
      intro f _ g _
      have hhas := matEntry_mul_self fr hmax z f g
      have hfin : HasSum (fun h : ↥fr.F ↦ CoordAlg.cmul (matEntry fr z f h) (matEntry fr z h g))
          (∑ h ∈ K, CoordAlg.cmul (matEntry fr z f h) (matEntry fr z h g)) :=
        hasSum_sum_of_ne_finset_zero fun h hh ↦ by
          rw [hmat_zero_out z hz f h (Or.inr hh), CoordAlg.zero_cmul]
      exact hhas.unique hfin
    have hcmul_sum_left : ∀ (T : Finset ↥fr.F) (φ : ↥fr.F → CoordAlg fr) (v : CoordAlg fr),
        CoordAlg.cmul (∑ h ∈ T, φ h) v = ∑ h ∈ T, CoordAlg.cmul (φ h) v := by
      intro T φ v
      induction T using Finset.induction_on with
      | empty => simp [CoordAlg.zero_cmul]
      | insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, CoordAlg.add_cmul, ih]
    calc
      ∑ h ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr z h g) (ξ g)‖ ^ 2
          = ∑ h ∈ K, inner ℝ (∑ f ∈ K, CoordAlg.cmul (matEntry fr z h f) (ξ f))
              (∑ g ∈ K, CoordAlg.cmul (matEntry fr z h g) (ξ g)) := by
            refine Finset.sum_congr rfl fun h _ ↦ (real_inner_self_eq_norm_sq _).symm
      _ = ∑ h ∈ K, ∑ f ∈ K, ∑ g ∈ K,
            inner ℝ (CoordAlg.cmul (matEntry fr z h f) (ξ f))
              (CoordAlg.cmul (matEntry fr z h g) (ξ g)) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [sum_inner]
            refine Finset.sum_congr rfl fun f _ ↦ inner_sum _ _ _
      _ = ∑ h ∈ K, ∑ f ∈ K, ∑ g ∈ K,
            inner ℝ (ξ f)
              (CoordAlg.cmul (CoordAlg.cmul (matEntry fr z f h) (matEntry fr z h g)) (ξ g)) := by
            refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun f _ ↦
              Finset.sum_congr rfl fun g _ ↦ ?_
            rw [CoordAlg.inner_cmul_left, matEntry_conj_symm, CoordAlg.cmul_assoc]
      _ = ∑ f ∈ K, ∑ g ∈ K, ∑ h ∈ K,
            inner ℝ (ξ f)
              (CoordAlg.cmul (CoordAlg.cmul (matEntry fr z f h) (matEntry fr z h g)) (ξ g)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_comm
      _ = ∑ f ∈ K, ∑ g ∈ K, inner ℝ (ξ f) (CoordAlg.cmul (matEntry fr (z * z) f g) (ξ g)) := by
            refine Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr rfl fun g hg ↦ ?_
            rw [hzz_mat f hf g hg, hcmul_sum_left, inner_sum]
  -- Symmetry `s = 2 • pK - 1` (`s * s = 1`).
  let s : M := (2 : ℝ) • pK - 1
  have hs : s * s = 1 := by
    dsimp only [s]
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hpK_idem,
      one_mul, one_mul, mul_one]
    module
  let yK : M := CommJordan.quadOp ℝ pK y
  have hyK_pK : pK * yK = yK := by
    dsimp only [yK]; rw [quadOp_proj_eq_peirceProjOne hpK_idem]; exact mul_peirceProjOne hpK_idem y
  have hyK_norm : ‖yK‖ ≤ ‖y‖ := norm_quadOp_proj_le hpK_idem y
  have hUs_fix : ∀ x : M, pK * x = x → CommJordan.quadOp ℝ s x = x := fun x hx ↦ by
    have hsx : s * x = x := by dsimp only [s]; rw [sub_mul, smul_mul_assoc, hx, one_mul]; module
    rw [CommJordan.quadOp_apply, hs, hsx, hsx, one_mul]; module
  have hUs_neg : ∀ x : M, pK * x = (1 / 2 : ℝ) • x → CommJordan.quadOp ℝ s x = -x := fun x hx ↦ by
    have hsx : s * x = 0 := by dsimp only [s]; rw [sub_mul, smul_mul_assoc, hx, one_mul]; module
    rw [CommJordan.quadOp_apply, hs, hsx, mul_zero, smul_zero, one_mul, zero_sub]
  -- Show `matEntry fr yK f g = matEntry fr y f g` for `f, g ∈ K`.
  have hmat_yK : ∀ f ∈ K, ∀ g ∈ K, matEntry fr yK f g = matEntry fr y f g := by
    intro f hf g hg
    have hy_split : y =
        yK + CommJordan.peirceProjHalf ℝ pK y + CommJordan.peirceProjZero ℝ pK y := by
      dsimp only [yK]
      rw [quadOp_proj_eq_peirceProjOne hpK_idem]
      exact CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ pK y
    have h0_zero : ∀ h ∈ K, h.val * CommJordan.peirceProjZero ℝ pK y = 0 := fun h hh ↦ by
      have h1 : (1 - pK) * CommJordan.peirceProjZero ℝ pK y = CommJordan.peirceProjZero ℝ pK y := by
        rw [sub_mul, one_mul, mul_peirceProjZero hpK_idem y, sub_zero]
      have hq : (1 - pK) * (1 - pK) = 1 - pK := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hpK_idem]; abel
      have hhq : h.val * (1 - pK) = 0 := by rw [mul_sub, mul_one, hpK_mem h hh, sub_self]
      exact mul_eq_zero_of_orthog_proj_mem hq hhq h1
    have hhalf_zero : matEntry fr (CommJordan.peirceProjHalf ℝ pK y) f g = 0 := by
      set zh : M := CommJordan.peirceProjHalf ℝ pK y
      have hzh : pK * zh = (1 / 2 : ℝ) • zh := by
        dsimp only [zh]
        rw [CommJordan.peirceProjHalf_apply]
        simpa [one_div] using mul_peirceProjHalf hpK_idem y
      have hUs_zh : CommJordan.quadOp ℝ s zh = -zh := hUs_neg zh hzh
      have hUs_f : CommJordan.quadOp ℝ s f.val = f.val :=
          hUs_fix f.val (by rw [mul_comm, hpK_mem f hf])
      by_cases hfg : f = g
      · subst hfg
        rw [matEntry_diag]
        have hq := quadOp_eq_minCoeff (fr.min_of f) zh
        have h1 : CommJordan.quadOp ℝ s (CommJordan.quadOp ℝ f.val zh) =
            minCoeff (fr.min_of f) zh • f.val := by
          rw [hq, map_smul, hUs_f]
        have h2 : CommJordan.quadOp ℝ s (CommJordan.quadOp ℝ f.val zh) =
            -(minCoeff (fr.min_of f) zh • f.val) := by
          conv_lhs => arg 2; rw [CommJordan.quadOp_apply]
          rw [map_sub, map_smul, quadOp_symm_mul hs, quadOp_symm_mul hs, quadOp_symm_mul hs,
            quadOp_symm_mul hs, hUs_f, hUs_zh, mul_neg, mul_neg, mul_neg, smul_neg, ← hq,
            CommJordan.quadOp_apply]
          abel
        have h3 : ((2 : ℝ) * minCoeff (fr.min_of f) zh) • f.val = 0 := by
          rw [mul_smul, two_smul]
          have hsub : minCoeff (fr.min_of f) zh • f.val - -(minCoeff (fr.min_of f) zh • f.val) =
              0 := by
            calc
              minCoeff (fr.min_of f) zh • f.val - -(minCoeff (fr.min_of f) zh • f.val)
                  = CommJordan.quadOp ℝ s (CommJordan.quadOp ℝ f.val zh) -
                      CommJordan.quadOp ℝ s (CommJordan.quadOp ℝ f.val zh) :=
                    congrArg₂ HSub.hSub h1.symm h2.symm
              _ = 0 := sub_self _
          simpa [sub_neg_eq_add] using hsub
        have hm0 : minCoeff (fr.min_of f) zh = 0 := by
          have := (smul_eq_zero.mp h3).resolve_right (fr.min_of f).2.1
          linarith
        rw [hm0, zero_smul]
      · have hfg : f ≠ g := hfg
        apply CoordAlg.ext
        rw [matEntry_offDiag fr zh hfg]
        have hUs_g : CommJordan.quadOp ℝ s g.val = g.val :=
            hUs_fix g.val (by rw [mul_comm, hpK_mem g hg])
        have hp_od : pK * offDiag fr f g zh = offDiag fr f g zh := by
          dsimp only [pK]
          rw [Finset.sum_mul, ← Finset.add_sum_erase K _ hf,
            ← Finset.add_sum_erase (K.erase f) _ (Finset.mem_erase.mpr ⟨hfg.symm, hg⟩)]
          have hrest : ∑ h ∈ (K.erase f).erase g, h.val * offDiag fr f g zh = 0 :=
            Finset.sum_eq_zero fun h hh ↦
              fr.mul_eq_zero_of_peirceHalf_pair hfg
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hh)).symm
                (Finset.ne_of_mem_erase hh).symm
                (offDiag_mem fr hfg zh).1 (offDiag_mem fr hfg zh).2
          rw [hrest, add_zero, (offDiag_mem fr hfg zh).1, (offDiag_mem fr hfg zh).2, ← add_smul]
          norm_num
        have h1 : CommJordan.quadOp ℝ s (offDiag fr f g zh) = offDiag fr f g zh :=
          hUs_fix _ hp_od
        have h2 : CommJordan.quadOp ℝ s (offDiag fr f g zh) = -offDiag fr f g zh := by
          rw [offDiag_def, map_smul, quadOp_symm_mul hs, quadOp_symm_mul hs, hUs_f, hUs_g, hUs_zh,
            mul_neg, mul_neg, smul_neg]
        have hod0 : offDiag fr f g zh = 0 := by
          have h2x : (2 : ℝ) • offDiag fr f g zh = 0 := by
            rw [two_smul]
            have hsub : offDiag fr f g zh - -offDiag fr f g zh = 0 := by
              calc
                offDiag fr f g zh - -offDiag fr f g zh
                    = CommJordan.quadOp ℝ s (offDiag fr f g zh) -
                        CommJordan.quadOp ℝ s (offDiag fr f g zh) :=
                      congrArg₂ HSub.hSub h1.symm h2.symm
                _ = 0 := sub_self _
            simpa [sub_neg_eq_add] using hsub
          exact (smul_eq_zero.mp h2x).resolve_left (by norm_num)
        rw [hod0, fr.transport_zero]; rfl
    have hzero_zero : matEntry fr (CommJordan.peirceProjZero ℝ pK y) f g = 0 := by
      by_cases hfg : f = g
      · subst hfg
        rw [matEntry_diag]
        have hm0 : minCoeff (fr.min_of f) (CommJordan.peirceProjZero ℝ pK y) = 0 := by
          refine minCoeff_eq_of_quadOp (fr.min_of f) ?_
          rw [CommJordan.quadOp_apply, fr.idem_of f, h0_zero f hf, mul_zero, smul_zero, sub_self,
            zero_smul]
        rw [hm0, zero_smul]
      · apply CoordAlg.ext
        rw [matEntry_offDiag fr _ hfg, offDiag_eq_zero_of_mul_zero_right fr (h0_zero g hg),
          fr.transport_zero]; rfl
    conv_rhs => rw [hy_split]
    rw [matEntry_add, matEntry_add, hhalf_zero, hzero_zero, add_zero, add_zero]
  -- Construct `w₁` via `jbCfc` with `pK * w₁ = w₁` and `w₁ * w₁ = ‖y‖ ^ 2 • pK - yK * yK`.
  have hnt : Nontrivial M := ⟨⟨fr.e₀.val, 0, (fr.min_of fr.e₀).2.1⟩⟩
  let φ : ℝ → ℝ := fun t ↦ Real.sqrt (max 0 (‖y‖ ^ 2 - t ^ 2))
  have hφ_cont : Continuous φ :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (continuous_pow 2)))
  let w : M := @CommJordan.jbCfc M _ hnt yK φ
  have hUs_w : CommJordan.quadOp ℝ s w = w := by
    let Φs : M →ⱼ[ℝ] M :=
      { toFun := CommJordan.quadOp ℝ s
        map_zero' := map_zero _
        map_one' := by rw [quadOp_one_apply, hs]
        map_add' := fun a b ↦ map_add _ a b
        map_smul' := fun c a ↦ map_smul _ c a
        map_mul' := fun a b ↦ quadOp_symm_mul hs a b }
    have hmap := @JBAlgebra.OrderStateCone.map_jbCfc M M _ _ hnt hnt Φs yK φ hφ_cont
    have hsym_yK : Φs yK = yK := hUs_fix yK hyK_pK
    rw [hsym_yK] at hmap
    exact hmap
  let w₁ : M := CommJordan.quadOp ℝ pK w
  let w₀ : M := CommJordan.quadOp ℝ (1 - pK) w
  have hw₁_pK : pK * w₁ = w₁ := by
    dsimp only [w₁]; rw [quadOp_proj_eq_peirceProjOne hpK_idem]; exact mul_peirceProjOne hpK_idem w
  have hw₀_pK : pK * w₀ = 0 := by
    dsimp only [w₀]; rw [← peirceProjZero_eq_quadOp_one_sub hpK_idem]
    exact mul_peirceProjZero hpK_idem w
  have hw_split : w = w₁ + w₀ := by
    have h := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ pK w
    rw [← quadOp_proj_eq_peirceProjOne hpK_idem, peirceProjZero_eq_quadOp_one_sub hpK_idem] at h
    have hUs_w₁ : CommJordan.quadOp ℝ s w₁ = w₁ := hUs_fix w₁ hw₁_pK
    have hUs_w₀ : CommJordan.quadOp ℝ s w₀ = w₀ := by
      have hs0 : s * w₀ = -w₀ := by
        dsimp only [s]; rw [sub_mul, smul_mul_assoc, hw₀_pK, smul_zero, one_mul, zero_sub]
      rw [CommJordan.quadOp_apply, hs, hs0, mul_neg, hs0, neg_neg, one_mul]; module
    have hUs_wh : CommJordan.quadOp ℝ s (CommJordan.peirceProjHalf ℝ pK w) =
        -CommJordan.peirceProjHalf ℝ pK w :=
      hUs_neg _ (by
        rw [CommJordan.peirceProjHalf_apply]
        simpa [one_div] using mul_peirceProjHalf hpK_idem w)
    have hhalf0 : CommJordan.peirceProjHalf ℝ pK w = 0 := by
      have h1 := congrArg (CommJordan.quadOp ℝ s) h
      rw [hUs_w, map_add, map_add, hUs_w₁, hUs_wh, hUs_w₀] at h1
      have h2 : (2 : ℝ) • CommJordan.peirceProjHalf ℝ pK w = 0 := by
        have hsub : (w₁ + CommJordan.peirceProjHalf ℝ pK w + w₀) -
            (w₁ + -CommJordan.peirceProjHalf ℝ pK w + w₀) = 0 := by
          rw [← h, ← h1, sub_self]
        rw [two_smul]
        convert hsub using 1; abel
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hhalf0, add_zero] at h
    exact h
  have hw₁_w₀ : w₁ * w₀ = 0 :=
    CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hpK_idem
      ((CommJordan.mem_peirceOne_iff ℝ).mpr hw₁_pK)
      ((CommJordan.mem_peirceZero_iff ℝ).mpr hw₀_pK)
  have hww : w * w = (‖y‖ ^ 2) • (1 : M) - yK * yK := by
    have hmul :=
      (@CommJordan.jbCfc_mul M _ hnt yK φ φ hφ_cont.continuousOn hφ_cont.continuousOn).symm
    have hcongr : @CommJordan.jbCfc M _ hnt yK (fun t ↦ φ t * φ t) =
        @CommJordan.jbCfc M _ hnt yK (fun t ↦ ‖y‖ ^ 2 - t * t) := by
      have hc1 : ContinuousOn (fun t ↦ φ t * φ t) (CommJordan.jbSpectrum yK) :=
        (hφ_cont.mul hφ_cont).continuousOn
      have hc2 : ContinuousOn (fun t ↦ ‖y‖ ^ 2 - t * t) (CommJordan.jbSpectrum yK) :=
        (continuous_const.sub (continuous_id.mul continuous_id)).continuousOn
      rw [@CommJordan.jbCfc_apply_of_continuousOn M _ hnt yK _ hc1,
        @CommJordan.jbCfc_apply_of_continuousOn M _ hnt yK _ hc2]
      congr 1; ext ⟨t, ht⟩
      change Real.sqrt (max 0 (‖y‖ ^ 2 - t ^ 2)) * Real.sqrt (max 0 (‖y‖ ^ 2 - t ^ 2)) =
        ‖y‖ ^ 2 - t * t
      have htle : |t| ≤ ‖y‖ := (CommJordan.mem_jbSpectrum_norm_le yK ht).trans hyK_norm
      have hnn : 0 ≤ ‖y‖ ^ 2 - t ^ 2 := by
        have hsq : t ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) htle 2
        linarith
      rw [Real.mul_self_sqrt (le_max_left 0 _), max_eq_right hnn]
      ring
    have hsub_cfc : @CommJordan.jbCfc M _ hnt yK (fun t ↦ ‖y‖ ^ 2 - t * t) =
        (‖y‖ ^ 2) • (1 : M) - yK * yK := by
      have h1 : (fun t : ℝ ↦ ‖y‖ ^ 2 - t * t) =
          fun t ↦ (‖y‖ ^ 2 : ℝ) * (1 : ℝ) + (-1 : ℝ) * (t * t) := by
        funext t; ring
      have hc_id2 : ContinuousOn (fun t : ℝ ↦ t * t) (CommJordan.jbSpectrum yK) :=
        (continuous_id.mul continuous_id).continuousOn
      have hadd := @CommJordan.jbCfc_add M _ hnt yK
        (fun _ : ℝ ↦ (‖y‖ ^ 2 : ℝ) * (1 : ℝ)) (fun t : ℝ ↦ (-1 : ℝ) * (t * t))
        continuousOn_const (continuousOn_const.mul hc_id2)
      have hsm1 := @CommJordan.jbCfc_smul M _ hnt yK (‖y‖ ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
        continuousOn_const
      have hsm2 := @CommJordan.jbCfc_smul M _ hnt yK (-1 : ℝ) (fun t : ℝ ↦ t * t) hc_id2
      have hmul2 := @CommJordan.jbCfc_mul M _ hnt yK id id continuousOn_id continuousOn_id
      rw [h1, hadd, hsm1, hsm2, @CommJordan.jbCfc_one M _ hnt yK]
      rw [show (fun t : ℝ ↦ t * t) = (fun t : ℝ ↦ id t * id t) from rfl, hmul2,
        @CommJordan.jbCfc_id M _ hnt yK, neg_one_smul, ← sub_eq_add_neg]
    exact hmul.trans (hcongr.trans hsub_cfc)
  have hw₁_sq : yK * yK + w₁ * w₁ = (‖y‖ ^ 2) • pK := by
    have h1 : w * w = w₁ * w₁ + w₀ * w₀ := by
      conv_lhs => rw [hw_split]
      rw [add_mul, mul_add, mul_add, hw₁_w₀, mul_comm w₀ w₁, hw₁_w₀, add_zero, zero_add]
    have hUp_w₁sq : CommJordan.quadOp ℝ pK (w₁ * w₁) = w₁ * w₁ := by
      have hmem : pK * (w₁ * w₁) = w₁ * w₁ :=
        (CommJordan.mem_peirceOne_iff ℝ).mp (CommJordan.mul_mem_peirceOne ℝ hpK_idem
          ((CommJordan.mem_peirceOne_iff ℝ).mpr hw₁_pK)
          ((CommJordan.mem_peirceOne_iff ℝ).mpr hw₁_pK))
      rw [CommJordan.quadOp_apply, hpK_idem, hmem, hmem]; module
    have hUp_w₀sq : CommJordan.quadOp ℝ pK (w₀ * w₀) = 0 := by
      have hmem : pK * (w₀ * w₀) = 0 :=
        (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ hpK_idem
          ((CommJordan.mem_peirceZero_iff ℝ).mpr hw₀_pK)
          ((CommJordan.mem_peirceZero_iff ℝ).mpr hw₀_pK))
      rw [CommJordan.quadOp_apply, hpK_idem, hmem, mul_zero, smul_zero, sub_self]
    have hUp_yKsq : CommJordan.quadOp ℝ pK (yK * yK) = yK * yK := by
      have hmem : pK * (yK * yK) = yK * yK :=
        (CommJordan.mem_peirceOne_iff ℝ).mp (CommJordan.mul_mem_peirceOne ℝ hpK_idem
          ((CommJordan.mem_peirceOne_iff ℝ).mpr hyK_pK)
          ((CommJordan.mem_peirceOne_iff ℝ).mpr hyK_pK))
      rw [CommJordan.quadOp_apply, hpK_idem, hmem, hmem]; module
    have hUp_one : CommJordan.quadOp ℝ pK (1 : M) = pK := by
      rw [quadOp_one_apply, hpK_idem]
    have h2 := congrArg (CommJordan.quadOp ℝ pK) (h1.symm.trans hww)
    rw [map_add, hUp_w₁sq, hUp_w₀sq, add_zero, map_sub, map_smul, hUp_one, hUp_yKsq] at h2
    rw [h2]; abel
  -- Combine the quadratic forms for `yK` and `w₁`!
  have hsum_eq :
      (∑ h ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr yK h g) (ξ g)‖ ^ 2) +
      (∑ h ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr w₁ h g) (ξ g)‖ ^ 2) =
      ‖y‖ ^ 2 * ∑ f ∈ K, ‖ξ f‖ ^ 2 := by
    rw [hquad_form yK hyK_pK, hquad_form w₁ hw₁_pK, ← Finset.sum_add_distrib]
    have hmat_pK : ∀ f ∈ K, ∀ g ∈ K,
        matEntry fr pK f g = if f = g then CoordAlg.one fr else 0 := by
      intro f hf g hg
      by_cases hfg : f = g
      · subst hfg
        rw [ite_eq_left rfl, matEntry_diag]
        have hm1 : minCoeff (fr.min_of f) pK = 1 := by
          refine minCoeff_eq_of_quadOp (fr.min_of f) ?_
          rw [CommJordan.quadOp_apply, fr.idem_of f, hpK_mem f hf, fr.idem_of f]
          module
        rw [hm1, one_smul]
      · rw [ite_eq_right hfg]
        apply CoordAlg.ext
        rw [matEntry_offDiag fr pK hfg, offDiag_def, hpK_mem g hg, fr.orth_of hfg, smul_zero,
          fr.transport_zero]
        rfl
    have hinner : ∀ f ∈ K,
        (∑ g ∈ K, inner ℝ (ξ f) (CoordAlg.cmul (matEntry fr (yK * yK) f g) (ξ g))) +
        (∑ g ∈ K, inner ℝ (ξ f) (CoordAlg.cmul (matEntry fr (w₁ * w₁) f g) (ξ g))) =
        ‖y‖ ^ 2 * ‖ξ f‖ ^ 2 := by
      intro f hf
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ g ∈ K,
          inner ℝ (ξ f) (CoordAlg.cmul (matEntry fr (yK * yK) f g) (ξ g)) +
          inner ℝ (ξ f) (CoordAlg.cmul (matEntry fr (w₁ * w₁) f g) (ξ g)) =
          if f = g then ‖y‖ ^ 2 * ‖ξ f‖ ^ 2 else 0 := by
        intro g hg
        rw [← inner_add_right, ← CoordAlg.add_cmul, ← matEntry_add, hw₁_sq, matEntry_smul,
          hmat_pK f hf g hg]
        by_cases hfg : f = g
        · subst hfg
          simp only [↓reduceIte, CoordAlg.smul_cmul, CoordAlg.one_cmul, inner_smul_right,
            real_inner_self_eq_norm_sq]
        · simp only [hfg, ↓reduceIte, smul_zero, CoordAlg.zero_cmul, inner_zero_right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hf]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hreplace : ∑ h ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr y h g) (ξ g)‖ ^ 2 =
      ∑ h ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr yK h g) (ξ g)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    congr 2
    exact Finset.sum_congr rfl fun g hg ↦ by rw [hmat_yK h hh g hg]
  rw [hreplace]
  have hw₁_nonneg : 0 ≤ ∑ h ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr w₁ h g) (ξ g)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end FiniteCompression

/-! ### 5. Bounded Symmetric Hilbert-Space Representation `coordHom` -/

section CoordRep

variable {M : Type*} [JBAlgebra M] (fr : CoordFrame M)

/-- The real Hilbert space `ℓ²(F; CoordAlg fr)`. -/
abbrev CoordHilbert (fr : CoordFrame M) := lp (fun _ : ↥fr.F ↦ CoordAlg fr) 2

private theorem lp_hasSum_norm_sq (ξ : CoordHilbert fr) :
    HasSum (fun g : ↥fr.F ↦ ‖ξ g‖ ^ 2) (‖ξ‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) ξ
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private theorem tendsto_sum_single [DecidableEq ↥fr.F] (ξ : CoordHilbert fr) :
    Filter.Tendsto (fun K : Finset ↥fr.F ↦ ∑ g ∈ K, lp.single 2 g (ξ g))
      Filter.atTop (nhds ξ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas := lp_hasSum_norm_sq fr ξ
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hhas (ε ^ 2) (by positivity)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  rw [dist_eq_norm]
  have hdiff_sq : ‖(∑ g ∈ K, lp.single 2 g (ξ g)) - ξ‖ ^ 2 =
      ‖ξ‖ ^ 2 - ∑ g ∈ K, ‖ξ g‖ ^ 2 := by
    have hcoe : ∀ i : ↥fr.F, ((∑ g ∈ K, lp.single 2 g (ξ g)) - ξ) i =
        if i ∈ K then 0 else -ξ i := by
      intro i
      rw [FunLike.coe_sub, Pi.sub_apply]
      have hsum_coe : ∀ S : Finset ↥fr.F,
          (∑ g ∈ S, lp.single 2 g (ξ g)) i = if i ∈ S then ξ i else 0 := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          rw [Finset.sum_insert has, FunLike.coe_add, Pi.add_apply, ih, lp.coeFn_single,
            Pi.single_apply]
          by_cases hia : i = a
          · subst hia; simp [has]
          · simp [hia]
      rw [hsum_coe K]
      split_ifs <;> abel
    have h1 := lp_hasSum_norm_sq fr ((∑ g ∈ K, lp.single 2 g (ξ g)) - ξ)
    have h2 : HasSum (fun i : ↥fr.F ↦ if i ∈ K then ‖ξ i‖ ^ 2 else 0) (∑ g ∈ K, ‖ξ g‖ ^ 2) := by
      have hraw : HasSum (fun i : ↥fr.F ↦ if i ∈ K then ‖ξ i‖ ^ 2 else 0)
          (∑ b ∈ K, if b ∈ K then ‖ξ b‖ ^ 2 else 0) :=
        hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
      have hsum : ∑ b ∈ K, (if b ∈ K then ‖ξ b‖ ^ 2 else 0) = ∑ g ∈ K, ‖ξ g‖ ^ 2 :=
        Finset.sum_congr rfl fun b hb ↦ ite_eq_left hb
      rwa [hsum] at hraw
    have hadd := h1.add h2
    have hsame : HasSum (fun i : ↥fr.F ↦ ‖ξ i‖ ^ 2)
        (‖(∑ g ∈ K, lp.single 2 g (ξ g)) - ξ‖ ^ 2 + ∑ g ∈ K, ‖ξ g‖ ^ 2) := by
      refine hadd.congr_fun fun i ↦ ?_
      rw [hcoe i]
      split_ifs <;> simp
    have heq := hhas.unique hsame
    linarith
  have hlt : |∑ g ∈ K, ‖ξ g‖ ^ 2 - ‖ξ‖ ^ 2| < ε ^ 2 := by
    simpa [Real.dist_eq] using hK₀ K hK
  have hsq_lt : ‖(∑ g ∈ K, lp.single 2 g (ξ g)) - ξ‖ ^ 2 < ε ^ 2 := by
    rw [hdiff_sq]; linarith [(abs_lt.mp hlt).1]
  nlinarith [norm_nonneg ((∑ g ∈ K, lp.single 2 g (ξ g)) - ξ)]

private theorem summable_row_entry [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0)
    (y : M) (f : ↥fr.F) (ξ : CoordHilbert fr) :
    Summable (fun g : ↥fr.F ↦ CoordAlg.cmul (matEntry fr y f g) (ξ g)) := by
  have h1 : Summable (fun g : ↥fr.F ↦ ‖matEntry fr y f g‖ ^ 2) :=
    (tendsto_sum_offDiag fr hmax f y).2.summable
  have h2 : Summable (fun g : ↥fr.F ↦ ‖ξ g‖ ^ 2) := (lp_hasSum_norm_sq fr ξ).summable
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun g ↦ ?_) ((h1.add h2).mul_left (1 / 2 : ℝ))
  rw [CoordAlg.norm_cmul]
  nlinarith [sq_nonneg (‖matEntry fr y f g‖ - ‖ξ g‖)]

private theorem coordOp_finset_bound [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0)
    (y : M) (ξ : CoordHilbert fr) (L : Finset ↥fr.F) :
    ∑ f ∈ L, ‖∑' g : ↥fr.F, CoordAlg.cmul (matEntry fr y f g) (ξ g)‖ ^ 2 ≤
      ‖y‖ ^ 2 * ‖ξ‖ ^ 2 := by
  have htend : ∀ S : Finset ↥fr.F, Filter.Tendsto
      (fun K : Finset ↥fr.F ↦
        ∑ f ∈ S, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr y f g) (ξ g)‖ ^ 2)
      Filter.atTop
      (nhds (∑ f ∈ S, ‖∑' g : ↥fr.F, CoordAlg.cmul (matEntry fr y f g) (ξ g)‖ ^ 2)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact ((summable_row_entry fr hmax y a ξ).hasSum.norm.pow 2).add ih
  refine le_of_tendsto (htend L) (Filter.eventually_atTop.mpr ⟨L, fun K hK ↦ ?_⟩)
  calc
    ∑ f ∈ L, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr y f g) (ξ g)‖ ^ 2
        ≤ ∑ f ∈ K, ‖∑ g ∈ K, CoordAlg.cmul (matEntry fr y f g) (ξ g)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hK fun _ _ _ ↦ sq_nonneg _
    _ ≤ ‖y‖ ^ 2 * ∑ g ∈ K, ‖ξ g‖ ^ 2 := finSum_norm_sq_le fr hmax K y (fun g ↦ ξ g)
    _ ≤ ‖y‖ ^ 2 * ‖ξ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact (lp_hasSum_norm_sq fr ξ).summable.sum_le_tsum K (fun _ _ ↦ sq_nonneg _)
            |>.trans_eq (lp_hasSum_norm_sq fr ξ).tsum_eq

private theorem coordOp_memℓp [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0)
    (y : M) (ξ : CoordHilbert fr) :
    Memℓp (fun f ↦ ∑' g : ↥fr.F, CoordAlg.cmul (matEntry fr y f g) (ξ g)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact summable_of_sum_le (c := ‖y‖ ^ 2 * ‖ξ‖ ^ 2) (fun _ ↦ sq_nonneg _)
    (coordOp_finset_bound fr hmax y ξ)

/-- The bounded symmetric linear operator on `CoordHilbert fr` representing `y : M`. -/
def coordOp [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) (y : M) :
    CoordHilbert fr →L[ℝ] CoordHilbert fr :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦
        ⟨fun f ↦ ∑' g : ↥fr.F, CoordAlg.cmul (matEntry fr y f g) (ξ g),
          coordOp_memℓp fr hmax y ξ⟩
      map_add' := fun ξ η ↦ by
        apply lp.ext; funext f
        change (∑' g, CoordAlg.cmul (matEntry fr y f g) (ξ g + η g)) =
          (∑' g, CoordAlg.cmul (matEntry fr y f g) (ξ g)) +
          (∑' g, CoordAlg.cmul (matEntry fr y f g) (η g))
        simp_rw [CoordAlg.cmul_add]
        exact (summable_row_entry fr hmax y f ξ).tsum_add (summable_row_entry fr hmax y f η)
      map_smul' := fun c ξ ↦ by
        apply lp.ext; funext f
        change (∑' g, CoordAlg.cmul (matEntry fr y f g) (c • ξ g)) =
          c • (∑' g, CoordAlg.cmul (matEntry fr y f g) (ξ g))
        simp_rw [CoordAlg.cmul_smul]
        exact (summable_row_entry fr hmax y f ξ).tsum_const_smul c }
    ‖y‖
    fun ξ ↦ by
      let η : CoordHilbert fr :=
        ⟨fun f ↦ ∑' g : ↥fr.F, CoordAlg.cmul (matEntry fr y f g) (ξ g),
          coordOp_memℓp fr hmax y ξ⟩
      change ‖η‖ ≤ ‖y‖ * ‖ξ‖
      have hsq : ‖η‖ ^ 2 ≤ (‖y‖ * ‖ξ‖) ^ 2 := by
        rw [mul_pow]
        have hhas := lp_hasSum_norm_sq fr η
        rw [← hhas.tsum_eq]
        exact hhas.summable.tsum_le_of_sum_le (coordOp_finset_bound fr hmax y ξ)
      nlinarith [norm_nonneg η, mul_nonneg (norm_nonneg y) (norm_nonneg ξ)]

private theorem coordOp_apply [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0)
    (y : M) (ξ : CoordHilbert fr) (f : ↥fr.F) :
    coordOp fr hmax y ξ f = ∑' g : ↥fr.F, CoordAlg.cmul (matEntry fr y f g) (ξ g) := rfl

private theorem coordOp_single [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0)
    (y : M) (g : ↥fr.F) (u : CoordAlg fr) (f : ↥fr.F) :
    coordOp fr hmax y (lp.single 2 g u) f = CoordAlg.cmul (matEntry fr y f g) u := by
  rw [coordOp_apply, tsum_eq_single g]
  · simp
  · intro h hhg; simp [Pi.single_eq_of_ne hhg, CoordAlg.cmul_zero]

private theorem coordOp_eq_of_single [DecidableEq ↥fr.F]
    {S T : CoordHilbert fr →L[ℝ] CoordHilbert fr}
    (h : ∀ (g : ↥fr.F) (u : CoordAlg fr) (f : ↥fr.F) (v : CoordAlg fr),
      inner ℝ (S (lp.single 2 g u)) (lp.single 2 f v) =
      inner ℝ (T (lp.single 2 g u)) (lp.single 2 f v)) : S = T := by
  ext1 ξ
  refine ext_inner_right ℝ fun η ↦ ?_
  have hsingle_right : ∀ (g : ↥fr.F) (u : CoordAlg fr),
      inner ℝ (S (lp.single 2 g u)) η = inner ℝ (T (lp.single 2 g u)) η := by
    intro g u
    have ht1 : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        inner ℝ (S (lp.single 2 g u)) (∑ f ∈ K, lp.single 2 f (η f)))
        Filter.atTop (nhds (inner ℝ (S (lp.single 2 g u)) η)) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp
        (tendsto_sum_single fr η)
    have ht2 : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        inner ℝ (T (lp.single 2 g u)) (∑ f ∈ K, lp.single 2 f (η f)))
        Filter.atTop (nhds (inner ℝ (T (lp.single 2 g u)) η)) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp
        (tendsto_sum_single fr η)
    have heq : (fun K : Finset ↥fr.F ↦
        inner ℝ (S (lp.single 2 g u)) (∑ f ∈ K, lp.single 2 f (η f))) =
        (fun K : Finset ↥fr.F ↦
        inner ℝ (T (lp.single 2 g u)) (∑ f ∈ K, lp.single 2 f (η f))) := by
      funext K
      rw [inner_sum, inner_sum]
      exact Finset.sum_congr rfl fun f _ ↦ h g u f (η f)
    exact tendsto_nhds_unique (heq ▸ ht1) ht2
  have ht1 : Filter.Tendsto (fun K : Finset ↥fr.F ↦
      inner ℝ (S (∑ g ∈ K, lp.single 2 g (ξ g))) η)
      Filter.atTop (nhds (inner ℝ (S ξ) η)) :=
    (S.continuous.inner continuous_const).continuousAt.tendsto.comp (tendsto_sum_single fr ξ)
  have ht2 : Filter.Tendsto (fun K : Finset ↥fr.F ↦
      inner ℝ (T (∑ g ∈ K, lp.single 2 g (ξ g))) η)
      Filter.atTop (nhds (inner ℝ (T ξ) η)) :=
    (T.continuous.inner continuous_const).continuousAt.tendsto.comp (tendsto_sum_single fr ξ)
  have heq : (fun K : Finset ↥fr.F ↦ inner ℝ (S (∑ g ∈ K, lp.single 2 g (ξ g))) η) =
      (fun K : Finset ↥fr.F ↦ inner ℝ (T (∑ g ∈ K, lp.single 2 g (ξ g))) η) := by
    funext K
    rw [map_sum, map_sum, sum_inner, sum_inner]
    exact Finset.sum_congr rfl fun g _ ↦ hsingle_right g (ξ g)
  exact tendsto_nhds_unique (heq ▸ ht1) ht2

private theorem coordOp_symm [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) (y : M) (ξ η : CoordHilbert fr) :
    inner ℝ (coordOp fr hmax y ξ) η = inner ℝ ξ (coordOp fr hmax y η) := by
  have hsingle : ∀ (g : ↥fr.F) (u : CoordAlg fr) (f : ↥fr.F) (v : CoordAlg fr),
      inner ℝ (coordOp fr hmax y (lp.single 2 g u)) (lp.single 2 f v) =
      inner ℝ (lp.single 2 g u) (coordOp fr hmax y (lp.single 2 f v)) := by
    intro g u f v
    rw [lp.inner_single_right, lp.inner_single_left, coordOp_single, coordOp_single,
      CoordAlg.inner_cmul_left, matEntry_conj_symm]
  have hleft : ∀ (g : ↥fr.F) (u : CoordAlg fr),
      inner ℝ (coordOp fr hmax y (lp.single 2 g u)) η =
      inner ℝ (lp.single 2 g u) (coordOp fr hmax y η) := by
    intro g u
    have ht1 : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        inner ℝ (coordOp fr hmax y (lp.single 2 g u)) (∑ f ∈ K, lp.single 2 f (η f)))
        Filter.atTop (nhds (inner ℝ (coordOp fr hmax y (lp.single 2 g u)) η)) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp (tendsto_sum_single fr η)
    have ht2 : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        inner ℝ (lp.single 2 g u) (coordOp fr hmax y (∑ f ∈ K, lp.single 2 f (η f))))
        Filter.atTop (nhds (inner ℝ (lp.single 2 g u) (coordOp fr hmax y η))) :=
      (continuous_const.inner (coordOp fr hmax y).continuous).continuousAt.tendsto.comp
        (tendsto_sum_single fr η)
    have heq : (fun K : Finset ↥fr.F ↦
        inner ℝ (coordOp fr hmax y (lp.single 2 g u)) (∑ f ∈ K, lp.single 2 f (η f))) =
        (fun K : Finset ↥fr.F ↦
        inner ℝ (lp.single 2 g u) (coordOp fr hmax y (∑ f ∈ K, lp.single 2 f (η f)))) := by
      funext K
      rw [map_sum, inner_sum, inner_sum]
      exact Finset.sum_congr rfl fun f _ ↦ hsingle g u f (η f)
    exact tendsto_nhds_unique (heq ▸ ht1) ht2
  have ht1 : Filter.Tendsto (fun K : Finset ↥fr.F ↦
      inner ℝ (coordOp fr hmax y (∑ g ∈ K, lp.single 2 g (ξ g))) η)
      Filter.atTop (nhds (inner ℝ (coordOp fr hmax y ξ) η)) :=
    ((coordOp fr hmax y).continuous.inner continuous_const).continuousAt.tendsto.comp
      (tendsto_sum_single fr ξ)
  have ht2 : Filter.Tendsto (fun K : Finset ↥fr.F ↦
      inner ℝ (∑ g ∈ K, lp.single 2 g (ξ g)) (coordOp fr hmax y η))
      Filter.atTop (nhds (inner ℝ ξ (coordOp fr hmax y η))) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp (tendsto_sum_single fr ξ)
  have heq : (fun K : Finset ↥fr.F ↦
      inner ℝ (coordOp fr hmax y (∑ g ∈ K, lp.single 2 g (ξ g))) η) =
      (fun K : Finset ↥fr.F ↦
      inner ℝ (∑ g ∈ K, lp.single 2 g (ξ g)) (coordOp fr hmax y η)) := by
    funext K
    rw [map_sum, sum_inner, sum_inner]
    exact Finset.sum_congr rfl fun g _ ↦ hleft g (ξ g)
  exact tendsto_nhds_unique (heq ▸ ht1) ht2

private theorem coordOp_one [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) :
    coordOp fr hmax 1 = ContinuousLinearMap.id ℝ (CoordHilbert fr) := by
  refine coordOp_eq_of_single fr fun g u f v ↦ ?_
  rw [lp.inner_single_right, coordOp_single, matEntry_one, ContinuousLinearMap.id_apply,
    lp.inner_single_right, lp.coeFn_single, Pi.single_apply]
  by_cases hfg : f = g
  · subst hfg; simp [CoordAlg.one_cmul]
  · simp [hfg, CoordAlg.zero_cmul]

@[simp]
theorem coordOp_add [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) (x y : M) :
    coordOp fr hmax (x + y) = coordOp fr hmax x + coordOp fr hmax y := by
  refine coordOp_eq_of_single fr fun g u f v ↦ ?_
  rw [add_apply, inner_add_left, lp.inner_single_right,
    lp.inner_single_right, lp.inner_single_right, coordOp_single, coordOp_single, coordOp_single,
    matEntry_add, CoordAlg.add_cmul, inner_add_left]

@[simp]
theorem coordOp_smul [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) (c : ℝ) (y : M) :
    coordOp fr hmax (c • y) = c • coordOp fr hmax y := by
  refine coordOp_eq_of_single fr fun g u f v ↦ ?_
  rw [smul_apply, inner_smul_left, lp.inner_single_right,
    lp.inner_single_right, coordOp_single, coordOp_single, matEntry_smul, CoordAlg.smul_cmul,
    inner_smul_left]

@[simp]
theorem coordOp_zero [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) :
    coordOp fr hmax 0 = 0 := by
  have h := coordOp_smul fr hmax 0 (0 : M)
  rwa [zero_smul, zero_smul] at h

private theorem coordOp_mul_self [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) (y : M) :
    coordOp fr hmax (y * y) = (coordOp fr hmax y).comp (coordOp fr hmax y) := by
  refine coordOp_eq_of_single fr fun g u f v ↦ ?_
  rw [lp.inner_single_right, coordOp_single, ContinuousLinearMap.comp_apply,
    coordOp_symm fr hmax y]
  have hlin : Continuous (fun a : CoordAlg fr ↦ inner ℝ (CoordAlg.cmul a u) v) := by
    let L : CoordAlg fr →ₗ[ℝ] ℝ :=
      { toFun := fun a ↦ inner ℝ (CoordAlg.cmul a u) v
        map_add' := fun a b ↦ by rw [CoordAlg.add_cmul, inner_add_left]
        map_smul' := fun c a ↦ by simp [CoordAlg.smul_cmul, inner_smul_left] }
    exact (L.mkContinuous (‖u‖ * ‖v‖) fun a ↦ by
      change |inner ℝ (CoordAlg.cmul a u) v| ≤ ‖u‖ * ‖v‖ * ‖a‖
      calc
        |inner ℝ (CoordAlg.cmul a u) v| ≤ ‖CoordAlg.cmul a u‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ = ‖a‖ * ‖u‖ * ‖v‖ := by rw [CoordAlg.norm_cmul]
        _ = ‖u‖ * ‖v‖ * ‖a‖ := by ring).continuous
  let L : CoordAlg fr →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ inner ℝ (CoordAlg.cmul a u) v
      map_add' := fun a b ↦ by rw [CoordAlg.add_cmul, inner_add_left]
      map_smul' := fun c a ↦ by simp [CoordAlg.smul_cmul, inner_smul_left] }
  have h1 := (matEntry_mul_self fr hmax y f g).map L hlin
  have h2 := lp.hasSum_inner (𝕜 := ℝ)
    (coordOp fr hmax y (lp.single 2 g u)) (coordOp fr hmax y (lp.single 2 f v))
  refine h1.unique (h2.congr_fun fun h ↦ ?_)
  change inner ℝ (CoordAlg.cmul (CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h g)) u) v =
    inner ℝ (coordOp fr hmax y (lp.single 2 g u) h) (coordOp fr hmax y (lp.single 2 f v) h)
  rw [coordOp_single, coordOp_single, CoordAlg.cmul_assoc, CoordAlg.inner_cmul_left,
    matEntry_conj_symm, real_inner_comm]

private theorem coordOp_mul [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) (x y : M) :
    coordOp fr hmax (x * y) =
      (1 / 2 : ℝ) • ((coordOp fr hmax x).comp (coordOp fr hmax y) +
        (coordOp fr hmax y).comp (coordOp fr hmax x)) := by
  have hpol : (2 : ℝ) • (x * y) = (x + y) * (x + y) - x * x - y * y := by
    rw [add_mul, mul_add, mul_add, mul_comm y x, two_smul]; abel
  have h1 := congrArg (coordOp fr hmax) hpol
  rw [coordOp_smul, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (x * x),
    ← neg_one_smul ℝ (y * y), coordOp_add, coordOp_add, coordOp_smul, coordOp_smul,
    coordOp_mul_self, coordOp_mul_self, coordOp_mul_self, coordOp_add,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
    neg_one_smul, neg_one_smul] at h1
  have h2 : (2 : ℝ) • coordOp fr hmax (x * y) =
      (coordOp fr hmax x).comp (coordOp fr hmax y) +
      (coordOp fr hmax y).comp (coordOp fr hmax x) := by
    rw [h1]; abel
  have h3 := congrArg (fun T : CoordHilbert fr →L[ℝ] CoordHilbert fr ↦ (1 / 2 : ℝ) • T) h2
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h3
  exact h3

private def liftSelfAdjointHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (hT : T.IsSymmetric) :
    CStarAlgebra.selfAdjointSubalgebra (Complexify H →L[ℂ] Complexify H) :=
  ⟨NormSymAlg.toNormSym ℝ (Complexify.liftCLM T),
    CStarAlgebra.mem_selfAdjointSubalgebra.mpr (by
      rw [NormSymAlg.ofNormSym_toNormSym]
      exact Complexify.isSelfAdjoint_liftCLM T hT)⟩

private theorem liftSelfAdjointHom_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T₁ T₂ : H →L[ℝ] H}
    {h₁ : T₁.IsSymmetric} {h₂ : T₂.IsSymmetric} (h : T₁ = T₂) :
    liftSelfAdjointHom T₁ h₁ = liftSelfAdjointHom T₂ h₂ := by
  subst h; rfl

private theorem liftSelfAdjointHom_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h0 : (0 : H →L[ℝ] H).IsSymmetric) :
    liftSelfAdjointHom (0 : H →L[ℝ] H) h0 = 0 := by
  apply Subtype.ext; apply NormSymAlg.ext
  dsimp only [liftSelfAdjointHom]
  rw [NormSymAlg.ofNormSym_toNormSym, ClosedJordanSubalgebra.coe_zero, NormSymAlg.ofNormSym_zero]
  have h := Complexify.liftCLM_smul (H := H) (0 : ℝ) 0
  rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h

private theorem liftSelfAdjointHom_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (h1 : (1 : H →L[ℝ] H).IsSymmetric) :
    liftSelfAdjointHom (1 : H →L[ℝ] H) h1 = 1 := by
  apply Subtype.ext; apply NormSymAlg.ext
  dsimp only [liftSelfAdjointHom]
  rw [NormSymAlg.ofNormSym_toNormSym, ClosedJordanSubalgebra.coe_one, NormSymAlg.ofNormSym_one]
  exact Complexify.liftCLM_one

private theorem liftSelfAdjointHom_add {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T S : H →L[ℝ] H)
    (hT : T.IsSymmetric) (hS : S.IsSymmetric) (hTS : (T + S).IsSymmetric) :
    liftSelfAdjointHom (T + S) hTS = liftSelfAdjointHom T hT + liftSelfAdjointHom S hS := by
  apply Subtype.ext; apply NormSymAlg.ext
  dsimp only [liftSelfAdjointHom]
  rw [ClosedJordanSubalgebra.coe_add, NormSymAlg.ofNormSym_add,
    NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
    NormSymAlg.ofNormSym_toNormSym, Complexify.liftCLM_add]

private theorem liftSelfAdjointHom_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (T : H →L[ℝ] H)
    (hT : T.IsSymmetric) (hcT : (c • T).IsSymmetric) :
    liftSelfAdjointHom (c • T) hcT = c • liftSelfAdjointHom T hT := by
  apply Subtype.ext; apply NormSymAlg.ext
  dsimp only [liftSelfAdjointHom]
  rw [ClosedJordanSubalgebra.coe_smul, NormSymAlg.ofNormSym_smul,
    NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym, Complexify.liftCLM_smul]
  exact Complex.coe_smul c (Complexify.liftCLM T)

private theorem liftSelfAdjointHom_jordanMul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T S : H →L[ℝ] H)
    (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hTS : ((1 / 2 : ℝ) • (T.comp S + S.comp T)).IsSymmetric) :
    liftSelfAdjointHom ((1 / 2 : ℝ) • (T.comp S + S.comp T)) hTS =
      liftSelfAdjointHom T hT * liftSelfAdjointHom S hS := by
  apply Subtype.ext; apply NormSymAlg.ext
  dsimp only [liftSelfAdjointHom]
  rw [ClosedJordanSubalgebra.coe_mul, NormSymAlg.ofNormSym_mul,
    NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
    NormSymAlg.ofNormSym_toNormSym, Complexify.liftCLM_smul, Complexify.liftCLM_add,
    Complexify.liftCLM_comp, Complexify.liftCLM_comp, invOf_eq_inv, one_div]
  rfl

private theorem liftSelfAdjointHom_inj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T₁ T₂ : H →L[ℝ] H}
    {h₁ : T₁.IsSymmetric} {h₂ : T₂.IsSymmetric}
    (h : liftSelfAdjointHom T₁ h₁ = liftSelfAdjointHom T₂ h₂) : T₁ = T₂ := by
  have hlift : Complexify.liftCLM T₁ = Complexify.liftCLM T₂ := by
    have h1 := congrArg (fun u : CStarAlgebra.selfAdjointSubalgebra _ ↦ NormSymAlg.ofNormSym
        u.val) h
    dsimp only [liftSelfAdjointHom] at h1
    rwa [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym] at h1
  have hsub : Complexify.liftCLM (T₁ - T₂) = 0 := by
    rw [sub_eq_add_neg, Complexify.liftCLM_add, ← neg_one_smul ℝ T₂,
      Complexify.liftCLM_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul,
      ← sub_eq_add_neg, hlift, sub_self]
  have hn : ‖T₁ - T₂‖ = 0 := by
    rw [← Complexify.norm_liftCLM, hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The canonical unital Jordan homomorphism from a Type I JBW-factor of rank `≥ 4` into
`CStarAlgebra.selfAdjointSubalgebra (Complexify (CoordHilbert fr) →L[ℂ] ...)`.
-/
def coordHom [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) :
    M →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra
      (Complexify (CoordHilbert fr) →L[ℂ] Complexify (CoordHilbert fr)) where
  toFun y := liftSelfAdjointHom (coordOp fr hmax y) (coordOp_symm fr hmax y)
  map_zero' :=
    (liftSelfAdjointHom_congr (h₂ := coordOp_zero fr hmax ▸ coordOp_symm fr hmax 0)
      (coordOp_zero fr hmax)).trans (liftSelfAdjointHom_zero _)
  map_one' :=
    (liftSelfAdjointHom_congr (h₂ := coordOp_one fr hmax ▸ coordOp_symm fr hmax 1)
      (coordOp_one fr hmax)).trans (liftSelfAdjointHom_one _)
  map_add' x y :=
    (liftSelfAdjointHom_congr (h₂ := coordOp_add fr hmax x y ▸ coordOp_symm fr hmax (x + y))
      (coordOp_add fr hmax x y)).trans
      (liftSelfAdjointHom_add _ _ (coordOp_symm fr hmax x) (coordOp_symm fr hmax y) _)
  map_smul' c y :=
    (liftSelfAdjointHom_congr (h₂ := coordOp_smul fr hmax c y ▸ coordOp_symm fr hmax (c • y))
      (coordOp_smul fr hmax c y)).trans
      (liftSelfAdjointHom_smul c _ (coordOp_symm fr hmax y) _)
  map_mul' x y :=
    (liftSelfAdjointHom_congr (h₂ := coordOp_mul fr hmax x y ▸ coordOp_symm fr hmax (x * y))
      (coordOp_mul fr hmax x y)).trans
      (liftSelfAdjointHom_jordanMul _ _ (coordOp_symm fr hmax x) (coordOp_symm fr hmax y) _)

/-- `coordHom fr hmax` is injective. -/
theorem coordHom_injective [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) :
    Function.Injective (coordHom fr hmax) := by
  intro x y hxy
  have hop_eq : coordOp fr hmax x = coordOp fr hmax y :=
    liftSelfAdjointHom_inj (h₁ := coordOp_symm fr hmax x) (h₂ := coordOp_symm fr hmax y) hxy
  have hop0' : coordOp fr hmax (x - y) = 0 := by
    rw [sub_eq_add_neg, coordOp_add, ← neg_one_smul ℝ y, coordOp_smul, neg_one_smul,
      ← sub_eq_add_neg, hop_eq, sub_self]
  suffices hz : ∀ z : M, coordOp fr hmax z = 0 → z = 0 from sub_eq_zero.mp (hz (x - y) hop0')
  intro z hop0
  have hmat0 : ∀ f g : ↥fr.F, matEntry fr z f g = 0 := fun f g ↦ by
    have h1 := congrArg (fun T : CoordHilbert fr →L[ℝ] CoordHilbert fr ↦
      T (lp.single 2 g (CoordAlg.one fr)) f) hop0
    rw [coordOp_single, CoordAlg.cmul_one] at h1
    exact h1
  refine hmax z fun f hfF ↦ ?_
  let f' : ↥fr.F := ⟨f, hfF⟩
  have hmc0 : minCoeff (fr.min_of f') z = 0 := by
    have h1 := hmat0 f' f'
    rw [matEntry_diag] at h1
    have h2 : ‖minCoeff (fr.min_of f') z • CoordAlg.one fr‖ = 0 := by rw [h1, norm_zero]
    rw [norm_smul, CoordAlg.norm_one, mul_one, norm_eq_zero] at h2
    exact h2
  have hUf0 : CommJordan.quadOp ℝ f'.val z = 0 := by
    rw [quadOp_eq_minCoeff (fr.min_of f') z, hmc0, zero_smul]
  have hyh0 : (2 : ℝ) • (f'.val * z - CommJordan.quadOp ℝ f'.val z) = 0 := by
    have htend := (tendsto_sum_offDiag fr hmax f' z).1
    have hconst : (fun K : Finset ↥fr.F ↦ ∑ h ∈ K.erase f', offDiag fr f' h z) = fun _ ↦ 0 := by
      funext K
      refine Finset.sum_eq_zero fun h hh ↦ ?_
      have hfh : f' ≠ h := (Finset.ne_of_mem_erase hh).symm
      have hn : ‖offDiag fr f' h z‖ = 0 := by
        rw [← norm_matEntry_offDiag fr z hfh, hmat0 f' h, norm_zero]
      exact norm_eq_zero.mp hn
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  rw [hUf0, sub_zero] at hyh0
  exact (smul_eq_zero.mp hyh0).resolve_left (by norm_num)

end CoordRep

/-! ### 6. Full Type I Factor Dispatch (`exists_cstar_rep_ne_zero`) -/

section Dispatch

/-- **Headline separating $C^*$-representation theorem for two-generated JB-algebras**:
for any unital JB-algebra `A : Type u`, elements `a, b : A`, and nonzero element
`x : ClosedJordanSubalgebra.adjoinTwo ℝ a b`, there exist a unital complex $C^*$-algebra
`B : Type u` and a unital Jordan homomorphism
`ρ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B`
with `ρ x ≠ 0`. -/
theorem exists_cstar_rep_ne_zero.{u} {A : Type u} [JBAlgebra A] (a b : A)
    {x : ClosedJordanSubalgebra.adjoinTwo ℝ a b} (hx : x ≠ 0) :
    ∃ (B : Type u) (_ : CStarAlgebra B)
      (ρ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B),
      ρ x ≠ 0 := by
  let J := ClosedJordanSubalgebra.adjoinTwo ℝ a b
  obtain ⟨z, hz, e₀, he₀_idem, he₀_ne, he₀_min, hfac, hπx⟩ :=
    exists_typeI_factor_rep_ne_zero a b hx
  let M := FactorCompress J z hz
  let π : J →ⱼ[ℝ] M := FactorCompress.factorHom J hz
  obtain ⟨F, he₀F, hF_min, hF_orth, hF_max, hF_conn⟩ :=
    exists_maximal_orthogonal_minimal_projs ⟨he₀_idem, he₀_ne, he₀_min⟩ hfac
  -- Case 1: `|F| = 1` (`e₀ = 1`).
  by_cases h1 : ∀ f ∈ F, f = e₀
  · have he₀_one : e₀ = 1 := by
      have hsub : 1 - e₀ = 0 := hF_max (1 - e₀) fun f hf ↦ by
        rw [h1 f hf, mul_sub, mul_one, he₀_idem, sub_self]
      exact (sub_eq_zero.mp hsub).symm
    obtain ⟨B, instB, ψ, hψ_inj⟩ :=
      exists_injective_cstar_of_rank_one ⟨he₀_idem, he₀_ne, he₀_min⟩ he₀_one
    refine ⟨B, instB, ψ.comp π, fun h0 ↦ hπx ?_⟩
    exact hψ_inj (by simpa only [JordanAlgHom.comp_apply, map_zero] using h0)
  -- Otherwise there exists `e₁ ∈ F` with `e₁ ≠ e₀`.
  push Not at h1
  obtain ⟨e₁, he₁F, he₁0⟩ := h1
  have h01 : e₀ * e₁ = 0 := hF_orth e₀ he₀F e₁ he₁F he₁0.symm
  -- Case 2: `|F| = 2` (`e₀ + e₁ = 1`).
  by_cases h2 : ∀ f ∈ F, f = e₀ ∨ f = e₁
  · have hsum2 : e₀ + e₁ = 1 := by
      have hsub : 1 - (e₀ + e₁) = 0 := hF_max (1 - (e₀ + e₁)) fun f hf ↦ by
        rcases h2 f hf with hf0 | hf1
        · rw [hf0, mul_sub, mul_one, mul_add, he₀_idem, h01, add_zero, sub_self]
        · rw [hf1, mul_sub, mul_one, mul_add, mul_comm e₁ e₀, h01, (hF_min e₁ he₁F).1,
            zero_add, sub_self]
      exact (sub_eq_zero.mp hsub).symm
    exact exists_cstar_rep_ne_zero_of_rank_two a b π hπx
      (hF_min e₀ he₀F) (hF_min e₁ he₁F) h01 hsum2
  -- Otherwise there exists `e₂ ∈ F` distinct from `e₀, e₁`.
  push Not at h2
  obtain ⟨e₂, he₂F, he₂0, he₂1⟩ := h2
  have h02 : e₀ * e₂ = 0 := hF_orth e₀ he₀F e₂ he₂F he₂0.symm
  have h12 : e₁ * e₂ = 0 := hF_orth e₁ he₁F e₂ he₂F he₂1.symm
  -- Case 3: `|F| = 3` (`e₀ + e₁ + e₂ = 1`).
  by_cases h3 : ∀ f ∈ F, f = e₀ ∨ f = e₁ ∨ f = e₂
  · have hsum3 : e₀ + e₁ + e₂ = 1 := by
      have hsub : 1 - (e₀ + e₁ + e₂) = 0 := hF_max (1 - (e₀ + e₁ + e₂)) fun f hf ↦ by
        rcases h3 f hf with hf0 | hf1 | hf2
        · rw [hf0, mul_sub, mul_one, mul_add, mul_add, he₀_idem, h01, h02, add_zero, add_zero,
            sub_self]
        · rw [hf1, mul_sub, mul_one, mul_add, mul_add, mul_comm e₁ e₀, h01, (hF_min e₁ he₁F).1, h12,
            zero_add, add_zero, sub_self]
        · rw [hf2, mul_sub, mul_one, mul_add, mul_add, mul_comm e₂ e₀, h02, mul_comm e₂ e₁, h12,
            (hF_min e₂ he₂F).1, zero_add, zero_add, sub_self]
      exact (sub_eq_zero.mp hsub).symm
    exact exists_cstar_rep_ne_zero_of_rank_three a b hπx
      (hF_min e₀ he₀F) (hF_min e₁ he₁F) (hF_min e₂ he₂F) h01 h02 h12 hsum3 hfac
  -- Case 4: `|F| ≥ 4` (Hilbert-space coordinatization via `CoordFrame` + `coordHom`).
  push Not at h3
  obtain ⟨e₃, he₃F, he₃0, he₃1, he₃2⟩ := h3
  let fr : CoordFrame M :=
    { F := F
      hF_min := hF_min
      hF_orth := hF_orth
      hF_conn := hF_conn
      e₀ := ⟨e₀, he₀F⟩
      e₁ := ⟨e₁, he₁F⟩
      e₂ := ⟨e₂, he₂F⟩
      e₃ := ⟨e₃, he₃F⟩
      h01 := fun h ↦ he₁0 (congrArg Subtype.val h).symm
      h02 := fun h ↦ he₂0 (congrArg Subtype.val h).symm
      h03 := fun h ↦ he₃0 (congrArg Subtype.val h).symm
      h12 := fun h ↦ he₂1 (congrArg Subtype.val h).symm
      h13 := fun h ↦ he₃1 (congrArg Subtype.val h).symm
      h23 := fun h ↦ he₃2 (congrArg Subtype.val h).symm }
  let ψ := @coordHom M _ fr (Classical.decEq ↥fr.F) hF_max
  have hψ_inj : Function.Injective ψ :=
    @coordHom_injective M _ fr (Classical.decEq ↥fr.F) hF_max
  refine ⟨Complexify (CoordHilbert fr) →L[ℂ] Complexify (CoordHilbert fr), inferInstance,
    ψ.comp π, fun h0 ↦ hπx ?_⟩
  exact hψ_inj (h0.trans ψ.map_zero'.symm)

end Dispatch


end PaperLib.JBAlgebra.TypeIFactorCoord

end

end
