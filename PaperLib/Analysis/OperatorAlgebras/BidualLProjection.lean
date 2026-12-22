/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.EnvelopingVNA
public import PaperLib.Analysis.Normed.MStructure
public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.Normed.Algebra.Arens.ApproximateUnit

import PaperLib.Analysis.CStarAlgebra.BidualMultiplier
import PaperLib.Analysis.CStarAlgebra.PureState
import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Nonarchimedean

/-!
# Arens Regularity, Enveloping Embedding, and Bidual $L$-Projection Centrality

This module establishes Arens regularity for unital subalgebras `A` of unital complex $C^*$-algebras
`C`, constructs the canonical isometric algebra embedding `Subalgebra.bidualToVNA` of `A**` into the
enveloping von Neumann algebra `C**`, proves weak-$\ast$ continuity and convergence properties of
Arens multiplication, and proves that the bidual image of any $L$-projection on `A*` equals Arens
multiplication by a central idempotent in `A**`.

## Main declarations

* `Subalgebra.arensMul_eq_arensMulRev`, `Subalgebra.continuous_toWeakDual_arensMul_right`
* `Subalgebra.bidualToVNA`, `Subalgebra.norm_bidualToVNA`, `Subalgebra.isometry_bidualToVNA`
* `Subalgebra.bidualToVNA_inclusion`, `Subalgebra.bidualToVNA_one`, `Subalgebra.bidualToVNA_mul`
* `Subalgebra.norm_inclusionInDoubleDual_one`
* `Subalgebra.tendsto_weakDual_arensMul_left`, `Subalgebra.tendsto_weakDual_arensMul_right`
* `Subalgebra.precomp_lProj_eq_arensMul`

## References

* Charalampos Magiatis, *Ideals with approximate unit in semicrossed products*, arXiv:2301.04380
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ComplexOrder InnerProductSpace

section AmbientHelpers

private noncomputable def vectorStateAmbient (C : Type*) [CStarAlgebra C]
    (ξ : CStarAlgebra.EnvelopingHilbert C) : StrongDual ℂ C :=
  LinearMap.mkContinuous
    { toFun c := ⟪ξ, CStarAlgebra.envelopingRep C c ξ⟫_ℂ
      map_add' _ _ := by simp [inner_add_right]
      map_smul' _ _ := by simp [inner_smul_right] }
    (‖ξ‖ * ‖ξ‖) fun c ↦ by
      change ‖⟪ξ, CStarAlgebra.envelopingRep C c ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖ξ‖ * ‖c‖
      exact (norm_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left ((CStarAlgebra.envelopingRep C c).le_opNorm ξ)
          (norm_nonneg _)).trans_eq (by rw [CStarAlgebra.norm_envelopingRep]; ring)

private abbrev EnvH (C : Type*) [CStarAlgebra C] := CStarAlgebra.EnvelopingHilbert C

private abbrev vnaOp {C : Type*} [CStarAlgebra C] (x : CStarAlgebra.envelopingVonNeumann C) :
    EnvH C →L[ℂ] EnvH C := x

private lemma real_quad_le_zero {A B : ℝ} (h : ∀ t : ℝ, t ^ 2 * A + t * B ≤ 0) : B = 0 := by
  let D : ℝ := |A| + 1
  have hD0 : D ≠ 0 := by positivity
  have ht := h (B / (2 * D))
  have hcomb : (B / (2 * D)) ^ 2 * A + B / (2 * D) * B =
      B ^ 2 * ((A + 2 * D) / (4 * D ^ 2)) := by field_simp; ring
  have hpos : 0 < (A + 2 * D) / (4 * D ^ 2) := by
    have : 0 < A + 2 * D := by dsimp [D]; linarith [neg_abs_le A, abs_nonneg A]
    positivity
  rw [hcomb] at ht
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left ht hpos) (sq_nonneg B))

private lemma normalize_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ξ : H} (hξ : ξ ≠ 0) :
    let u : H := (‖ξ‖ : ℂ)⁻¹ • ξ
    ‖u‖ = 1 ∧ ξ = (‖ξ‖ : ℂ) • u := by
  intro u
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  exact ⟨by dsimp [u]; rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg ξ), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)],
    by dsimp [u]; rw [← Complex.coe_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]⟩

end AmbientHelpers

/-! ### Arens regularity and enveloping embedding for unital operator algebras -/

section SubalgebraBidual

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

variable {C : Type*} [CStarAlgebra C]

private noncomputable def subalgebraValLI (A : Subalgebra ℂ C) : ↥A →ₗᵢ[ℂ] C where
  toLinearMap := A.val.toLinearMap
  norm_map' _ := rfl

private noncomputable def bidualIncl (A : Subalgebra ℂ C) :
    StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ C) :=
  ContinuousLinearMap.precomp ℂ
    (ContinuousLinearMap.precomp ℂ (subalgebraValLI A).toContinuousLinearMap)

private lemma bidualIncl_apply (A : Subalgebra ℂ C) (Φ : StrongDual ℂ (StrongDual ℂ ↥A))
    (g : StrongDual ℂ C) :
    bidualIncl A Φ g = Φ (g.comp (subalgebraValLI A).toContinuousLinearMap) := rfl

private lemma norm_bidualIncl (A : Subalgebra ℂ C) (Φ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    ‖bidualIncl A Φ‖ = ‖Φ‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun g ↦
    (Φ.le_opNorm _).trans <| by
      gcongr; exact (g.opNorm_comp_le _).trans <| mul_le_of_le_one_right (norm_nonneg g)
        (subalgebraValLI A).norm_toContinuousLinearMap_le)
    (Φ.opNorm_le_bound (norm_nonneg (bidualIncl A Φ)) fun f ↦ by
      obtain ⟨g, hg, hnorm⟩ := (subalgebraValLI A).exists_extension_norm_eq f
      rw [← hnorm, ← hg]; exact (bidualIncl A Φ).le_opNorm g)

private lemma isometry_bidualIncl (A : Subalgebra ℂ C) : Isometry (bidualIncl A) :=
  AddMonoidHomClass.isometry_of_norm (bidualIncl A) (norm_bidualIncl A)

private lemma bidualIncl_arensMul (A : Subalgebra ℂ C)
    (Φ Ψ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    bidualIncl A (TauCeti.arensMul ℂ ↥A Φ Ψ) =
      TauCeti.arensMul ℂ C (bidualIncl A Φ) (bidualIncl A Ψ) :=
  ContinuousLinearMap.precomp_precomp_arensMul
    (subalgebraValLI A).toContinuousLinearMap (fun _ _ ↦ rfl) Φ Ψ

private lemma bidualIncl_arensMulRev (A : Subalgebra ℂ C)
    (Φ Ψ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    bidualIncl A (TauCeti.arensMulRev ℂ ↥A Φ Ψ) =
      TauCeti.arensMulRev ℂ C (bidualIncl A Φ) (bidualIncl A Ψ) :=
  ContinuousLinearMap.precomp_precomp_arensMulRev
    (subalgebraValLI A).toContinuousLinearMap (fun _ _ ↦ rfl) Φ Ψ

/-- **Arens regularity for unital operator algebras**: the first and second Arens products agree
on the bidual of any unital subalgebra `A` of a unital complex $C^*$-algebra `C`. -/
theorem Subalgebra.arensMul_eq_arensMulRev (A : Subalgebra ℂ C) :
    TauCeti.arensMul ℂ ↥A = TauCeti.arensMulRev ℂ ↥A := by
  refine ContinuousLinearMap.ext fun Φ ↦ ContinuousLinearMap.ext fun Ψ ↦ ?_
  apply (isometry_bidualIncl A).injective
  rw [bidualIncl_arensMul, bidualIncl_arensMulRev, CStarAlgebra.arensMul_eq_arensMulRev C]

/-- For any unital subalgebra `A` of a unital complex $C^*$-algebra `C`, multiplication on the
left by a fixed bidual element is weak-$\ast$ continuous in the right factor. -/
theorem Subalgebra.continuous_toWeakDual_arensMul_right (A : Subalgebra ℂ C)
    (F : StrongDual ℂ (StrongDual ℂ ↥A)) :
    Continuous fun G : WeakDual ℂ (StrongDual ℂ ↥A) ↦
      StrongDual.toWeakDual (TauCeti.arensMul ℂ ↥A F G.toStrongDual) := by
  rw [Subalgebra.arensMul_eq_arensMulRev A]
  exact TauCeti.continuous_toWeakDual_arensMulRev_right F

/-- Weak-$\ast$ convergence of a net `(u i)` in `A**` implies weak-$\ast$ convergence of right
products `u i * b` against any element `b : A`. -/
theorem Subalgebra.tendsto_weakDual_arensMul_left {A : Subalgebra ℂ C} {α : Type*}
    {l : Filter α} {u : α → ↥A} {e : StrongDual ℂ (StrongDual ℂ ↥A)}
    (hl : Tendsto (fun i ↦ StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ ↥A (u i))) l (𝓝 (StrongDual.toWeakDual e)))
    (b : ↥A) (f : StrongDual ℂ ↥A) :
    Tendsto (fun i ↦ f (u i * b)) l
      (𝓝 (TauCeti.arensMul ℂ ↥A e (NormedSpace.inclusionInDoubleDual ℂ ↥A b) f)) := by
  have hcont := (WeakDual.continuous_eval
    (TauCeti.continuous_toWeakDual_arensMul_left
      (NormedSpace.inclusionInDoubleDual ℂ ↥A b)) f).tendsto (StrongDual.toWeakDual e)
  refine (hcont.comp hl).congr' (Eventually.of_forall fun i ↦ ?_)
  change (TauCeti.arensMul ℂ ↥A (NormedSpace.inclusionInDoubleDual ℂ ↥A (u i))
    (NormedSpace.inclusionInDoubleDual ℂ ↥A b)) f = f (u i * b)
  rw [TauCeti.arensMul_inclusionInDoubleDual]; rfl

/-- Weak-$\ast$ convergence of a net `(u i)` in `A**` implies weak-$\ast$ convergence of left
products `b * u i` against any element `b : A`. -/
theorem Subalgebra.tendsto_weakDual_arensMul_right {A : Subalgebra ℂ C} {α : Type*}
    {l : Filter α} {u : α → ↥A} {e : StrongDual ℂ (StrongDual ℂ ↥A)}
    (hl : Tendsto (fun i ↦ StrongDual.toWeakDual
      (NormedSpace.inclusionInDoubleDual ℂ ↥A (u i))) l (𝓝 (StrongDual.toWeakDual e)))
    (b : ↥A) (f : StrongDual ℂ ↥A) :
    Tendsto (fun i ↦ f (b * u i)) l
      (𝓝 (TauCeti.arensMul ℂ ↥A (NormedSpace.inclusionInDoubleDual ℂ ↥A b) e f)) := by
  have hcont := (WeakDual.continuous_eval
    (Subalgebra.continuous_toWeakDual_arensMul_right A
      (NormedSpace.inclusionInDoubleDual ℂ ↥A b)) f).tendsto (StrongDual.toWeakDual e)
  refine (hcont.comp hl).congr' (Eventually.of_forall fun i ↦ ?_)
  change (TauCeti.arensMul ℂ ↥A (NormedSpace.inclusionInDoubleDual ℂ ↥A b)
    (NormedSpace.inclusionInDoubleDual ℂ ↥A (u i))) f = f (b * u i)
  rw [TauCeti.arensMul_inclusionInDoubleDual]; rfl

/-- Canonical isometric linear embedding of the bidual `A**` of a unital subalgebra `A ⊆ C` into
the enveloping von Neumann algebra `C**`. -/
noncomputable def Subalgebra.bidualToVNA (A : Subalgebra ℂ C) :
    StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] CStarAlgebra.envelopingVonNeumann C :=
  (CStarAlgebra.shermanTakedaEquiv C).symm.toLinearIsometry.toContinuousLinearMap.comp
    (bidualIncl A)

/-- `Subalgebra.bidualToVNA` is norm-preserving. -/
theorem Subalgebra.norm_bidualToVNA (A : Subalgebra ℂ C)
    (Φ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    ‖Subalgebra.bidualToVNA A Φ‖ = ‖Φ‖ := by
  change ‖(CStarAlgebra.shermanTakedaEquiv C).symm (bidualIncl A Φ)‖ = ‖Φ‖
  rw [(CStarAlgebra.shermanTakedaEquiv C).symm.norm_map, norm_bidualIncl]

/-- `Subalgebra.bidualToVNA` is an isometry. -/
theorem Subalgebra.isometry_bidualToVNA (A : Subalgebra ℂ C) :
    Isometry (Subalgebra.bidualToVNA A) :=
  AddMonoidHomClass.isometry_of_norm (Subalgebra.bidualToVNA A) (Subalgebra.norm_bidualToVNA A)

private lemma shermanTakedaEquiv_bidualToVNA (A : Subalgebra ℂ C)
    (Φ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    CStarAlgebra.shermanTakedaEquiv C (Subalgebra.bidualToVNA A Φ) = bidualIncl A Φ :=
  (CStarAlgebra.shermanTakedaEquiv C).apply_symm_apply _

/-- Compatibility of `Subalgebra.bidualToVNA` with the canonical double-dual inclusion. -/
theorem Subalgebra.bidualToVNA_inclusion (A : Subalgebra ℂ C) (a : ↥A) :
    Subalgebra.bidualToVNA A (NormedSpace.inclusionInDoubleDual ℂ ↥A a) =
      CStarAlgebra.toEnveloping C (a : C) := by
  apply (CStarAlgebra.shermanTakedaEquiv C).injective
  rw [shermanTakedaEquiv_bidualToVNA, CStarAlgebra.shermanTakedaEquiv_toEnveloping]
  exact ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual
    (subalgebraValLI A).toContinuousLinearMap a

/-- `Subalgebra.bidualToVNA` maps the canonical image of `1 : A` to `1 : C**`. -/
theorem Subalgebra.bidualToVNA_one (A : Subalgebra ℂ C) :
    Subalgebra.bidualToVNA A (NormedSpace.inclusionInDoubleDual ℂ ↥A 1) = 1 := by
  simpa only [OneMemClass.coe_one, CStarAlgebra.toEnveloping_one] using
    Subalgebra.bidualToVNA_inclusion A 1

/-- `Subalgebra.bidualToVNA` intertwines Arens multiplication on `A**` with operator
multiplication in the enveloping von Neumann algebra `C**`. -/
theorem Subalgebra.bidualToVNA_mul (A : Subalgebra ℂ C)
    (Φ Ψ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    Subalgebra.bidualToVNA A (TauCeti.arensMul ℂ ↥A Φ Ψ) =
      Subalgebra.bidualToVNA A Φ * Subalgebra.bidualToVNA A Ψ := by
  apply (CStarAlgebra.shermanTakedaEquiv C).injective
  rw [shermanTakedaEquiv_bidualToVNA, CStarAlgebra.shermanTakedaEquiv_mul,
    shermanTakedaEquiv_bidualToVNA, shermanTakedaEquiv_bidualToVNA]
  exact bidualIncl_arensMul A Φ Ψ

/-- Norm of the double-dual image of `1 : A` when `C` is nontrivial. -/
theorem Subalgebra.norm_inclusionInDoubleDual_one (A : Subalgebra ℂ C) [Nontrivial C] :
    ‖NormedSpace.inclusionInDoubleDual ℂ ↥A 1‖ = 1 := by
  have h := (NormedSpace.inclusionInDoubleDualLi ℂ (E := ↥A)).norm_map 1
  change ‖NormedSpace.inclusionInDoubleDual ℂ ↥A 1‖ = ‖(1 : C)‖ at h; exact h.trans norm_one

/-! ### Central idempotent realization of bidual $L$-projections -/

private noncomputable def vectorStateSub (A : Subalgebra ℂ C) (ξ : EnvH C) : StrongDual ℂ ↥A :=
  (vectorStateAmbient C ξ).comp (subalgebraValLI A).toContinuousLinearMap

private lemma vectorStateSub_one (A : Subalgebra ℂ C) (ξ : EnvH C) :
    vectorStateSub A ξ 1 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  change ⟪ξ, CStarAlgebra.envelopingRep C ((1 : ↥A) : C) ξ⟫_ℂ = _
  rw [OneMemClass.coe_one, ← CStarAlgebra.coe_toEnveloping, CStarAlgebra.toEnveloping_one]
  change ⟪ξ, ξ⟫_ℂ = _; rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma norm_vectorStateSub_le (A : Subalgebra ℂ C) (ξ : EnvH C) :
    ‖vectorStateSub A ξ‖ ≤ ‖ξ‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun a ↦ ?_
  change ‖⟪ξ, CStarAlgebra.envelopingRep C (a : C) ξ⟫_ℂ‖ ≤ ‖ξ‖ ^ 2 * ‖a‖
  exact (norm_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_left ((CStarAlgebra.envelopingRep C (a : C)).le_opNorm ξ)
      (norm_nonneg _)).trans_eq
      (by rw [CStarAlgebra.norm_envelopingRep]; change _ = ‖ξ‖ ^ 2 * ‖(a : C)‖; ring)

private lemma bidualToVNA_inner (A : Subalgebra ℂ C) (Φ : StrongDual ℂ (StrongDual ℂ ↥A))
    (ξ : EnvH C) :
    ⟪ξ, ((Subalgebra.bidualToVNA A Φ : CStarAlgebra.envelopingVonNeumann C) :
        EnvH C →L[ℂ] EnvH C) ξ⟫_ℂ =
      Φ (vectorStateSub A ξ) := by
  have hext :
      CStarAlgebra.envelopingDualExt (vectorStateAmbient C ξ) (Subalgebra.bidualToVNA A Φ) =
        ⟪ξ, ((Subalgebra.bidualToVNA A Φ : CStarAlgebra.envelopingVonNeumann C) :
          EnvH C →L[ℂ] EnvH C) ξ⟫_ℂ := by
    simpa only [Fin.sum_univ_one, Matrix.cons_val_zero] using
      CStarAlgebra.envelopingDualExt_eq_sum_of_forall_apply_eq
        (f := vectorStateAmbient C ξ) (N := 1) (ξ := ![ξ]) (η := ![ξ])
        (fun c ↦ by simp [vectorStateAmbient]) (Subalgebra.bidualToVNA A Φ)
  rw [← hext, ← CStarAlgebra.shermanTakedaEquiv_apply, shermanTakedaEquiv_bidualToVNA]
  rfl

private lemma vna_isSymmetric_of_star_eq (p : CStarAlgebra.envelopingVonNeumann C)
    (hp : star p = p) : (vnaOp p).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (congrArg Subtype.val hp)

private lemma bidualToVNA_mProj_comb_norm_le (A : Subalgebra ℂ C)
    {Q₀ : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A}
    (hQ₀ : IsLprojection (StrongDual ℂ ↥A) Q₀)
    (c : ℂ) (Ψ₁ Ψ₂ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    let Pi₀ : StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
      ContinuousLinearMap.precomp ℂ Q₀
    ‖c • Subalgebra.bidualToVNA A (Pi₀ Ψ₁) + Subalgebra.bidualToVNA A ((1 - Pi₀) Ψ₂)‖ =
      max (‖c‖ * ‖Pi₀ Ψ₁‖) ‖(1 - Pi₀) Ψ₂‖ := by
  intro Pi₀
  have hPi₀ : IsMprojection (StrongDual ℂ (StrongDual ℂ ↥A)) Pi₀ := hQ₀.precomp
  let Φ : StrongDual ℂ (StrongDual ℂ ↥A) := c • Pi₀ Ψ₁ + (1 - Pi₀) Ψ₂
  have hPiΦ : Pi₀ Φ = c • Pi₀ Ψ₁ := by
    change Pi₀ (c • Pi₀ Ψ₁ + (1 - Pi₀) Ψ₂) = c • Pi₀ Ψ₁
    have h1 : Pi₀ (Pi₀ Ψ₁) = Pi₀ Ψ₁ := DFunLike.congr_fun hPi₀.proj.eq Ψ₁
    have h2 : Pi₀ ((1 - Pi₀) Ψ₂) = 0 :=
      DFunLike.congr_fun hPi₀.proj.mul_one_sub_self Ψ₂
    rw [map_add, map_smul, h1, h2, add_zero]
  have h1PiΦ : (1 - Pi₀) Φ = (1 - Pi₀) Ψ₂ := by
    change (1 - Pi₀) (c • Pi₀ Ψ₁ + (1 - Pi₀) Ψ₂) = (1 - Pi₀) Ψ₂
    have h1 : (1 - Pi₀) (Pi₀ Ψ₁) = 0 :=
      DFunLike.congr_fun hPi₀.proj.one_sub_mul_self Ψ₁
    have h2 : (1 - Pi₀) ((1 - Pi₀) Ψ₂) = (1 - Pi₀) Ψ₂ :=
      DFunLike.congr_fun hPi₀.proj.one_sub.eq Ψ₂
    rw [map_add, map_smul, h1, h2, smul_zero, zero_add]
  have hnorm := hPi₀.Mnorm Φ; change ‖Φ‖ = max ‖Pi₀ Φ‖ ‖(1 - Pi₀) Φ‖ at hnorm
  rw [← map_smul, ← map_add, Subalgebra.norm_bidualToVNA, hnorm, hPiΦ, h1PiΦ, norm_smul]

private lemma bidualToVNA_lProj_M_bound (A : Subalgebra ℂ C) [Nontrivial C]
    {Q₀ : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A}
    (hQ₀ : IsLprojection (StrongDual ℂ ↥A) Q₀)
    (Ψ : StrongDual ℂ (StrongDual ℂ ↥A)) (c : ℂ)
    (hc : ‖c‖ * ‖Subalgebra.bidualToVNA A (ContinuousLinearMap.precomp ℂ Q₀ Ψ)‖ ≤ 1) :
    let Pi₀ : StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
      ContinuousLinearMap.precomp ℂ Q₀
    ‖(1 - Subalgebra.bidualToVNA A (Pi₀ (NormedSpace.inclusionInDoubleDual ℂ ↥A 1))) +
      c • Subalgebra.bidualToVNA A (Pi₀ Ψ)‖ ≤ 1 := by
  intro Pi₀
  let ι1 := NormedSpace.inclusionInDoubleDual ℂ ↥A 1
  have h1 : Subalgebra.bidualToVNA A ((1 - Pi₀) ι1) = 1 - Subalgebra.bidualToVNA A (Pi₀ ι1) := by
    change Subalgebra.bidualToVNA A (ι1 - Pi₀ ι1) = _
    rw [map_sub, Subalgebra.bidualToVNA_one]
  have hPiΨ : Pi₀ (Pi₀ Ψ) = Pi₀ Ψ := DFunLike.congr_fun hQ₀.precomp.proj.eq Ψ
  rw [add_comm, ← h1]; nth_rw 1 [← hPiΨ]
  rw [bidualToVNA_mProj_comb_norm_le A hQ₀ c (Pi₀ Ψ) ι1, hPiΨ]
  rw [Subalgebra.norm_bidualToVNA] at hc
  exact max_le hc
    ((hQ₀.precomp.norm_one_sub_smul_le ι1).trans_eq (Subalgebra.norm_inclusionInDoubleDual_one A))

private lemma vna_norm_apply_le {x : CStarAlgebra.envelopingVonNeumann C} (hx : ‖x‖ ≤ 1)
    (ξ : EnvH C) : ‖vnaOp x ξ‖ ≤ ‖ξ‖ :=
  ((vnaOp x).le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg ξ) hx)

private lemma bidualToVNA_lProj_selfAdjoint_and_sq_le (A : Subalgebra ℂ C) [Nontrivial C]
    {Q₀ : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A}
    (hQ₀ : IsLprojection (StrongDual ℂ ↥A) Q₀) :
    let p₀ := Subalgebra.bidualToVNA A (ContinuousLinearMap.precomp ℂ Q₀
      (NormedSpace.inclusionInDoubleDual ℂ ↥A 1))
    star p₀ = p₀ ∧ ∀ ξ : EnvH C, ‖vnaOp p₀ ξ‖ ^ 2 ≤ (⟪ξ, vnaOp p₀ ξ⟫_ℂ).re := by
  intro p₀
  let ι1 := NormedSpace.inclusionInDoubleDual ℂ ↥A 1
  let pOp : EnvH C →L[ℂ] EnvH C := p₀
  have hcomb {z : ℂ} (hz : ‖z‖ = 1) : ‖z • p₀ + (1 - p₀)‖ ≤ 1 := by
    rw [add_comm]; refine bidualToVNA_lProj_M_bound A hQ₀ ι1 z ?_
    rw [hz, one_mul, Subalgebra.norm_bidualToVNA]
    exact (hQ₀.precomp.norm_smul_le ι1).trans_eq (Subalgebra.norm_inclusionInDoubleDual_one A)
  have hsymm : pOp.toLinearMap.IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]; intro ξ
    have hIm0 : (⟪ξ, pOp ξ⟫_ℂ).im = 0 := by
      let w : EnvH C := (2 : ℂ) • pOp ξ - ξ
      have hquad : -4 * (⟪ξ, pOp ξ⟫_ℂ).im = 0 :=
        real_quad_le_zero (A := ‖w‖ ^ 2 - ‖ξ‖ ^ 2) fun t ↦ by
          let tc : ℂ := t; let d : ℂ := 1 - Complex.I * tc
          have hd_ne : d ≠ 0 := fun hd ↦ by simpa [d, tc] using congrArg Complex.re hd
          let z : ℂ := (1 + Complex.I * tc) / d
          have hdn : ‖1 + Complex.I * tc‖ = ‖d‖ := by
            have hconj : star (1 + Complex.I * tc) = d := by apply Complex.ext <;> simp [d, tc]
            rw [← norm_star, hconj]
          have hz : ‖z‖ = 1 := by rw [norm_div, hdn, div_self (norm_ne_zero_iff.mpr hd_ne)]
          have hscale : ‖d • ((z • pOp + (1 - pOp)) ξ)‖ ≤ ‖d‖ * ‖ξ‖ := by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (vna_norm_apply_le (hcomb hz) ξ) (norm_nonneg d)
          have hvec_eq : d • ((z • pOp + (1 - pOp)) ξ) = ξ + (Complex.I * tc) • w := by
            have h1 : (z • pOp + (1 - pOp)) ξ = z • pOp ξ + (ξ - pOp ξ) := by simp
            rw [h1, smul_add, smul_smul, mul_div_cancel₀ _ hd_ne, smul_sub]
            dsimp [d, w]; module
          rw [hvec_eq] at hscale
          have hsq : ‖ξ + (Complex.I * tc) • w‖ ^ 2 ≤ (‖d‖ * ‖ξ‖) ^ 2 := by gcongr
          have hd_sq : ‖d‖ ^ 2 = 1 + t ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq]; simp [d, tc, Complex.normSq_apply]; ring
          have htn : ‖Complex.I * tc‖ = |t| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hleft : ‖ξ + (Complex.I * tc) • w‖ ^ 2 =
              ‖ξ‖ ^ 2 + 2 * (⟪ξ, (Complex.I * tc) • w⟫_ℂ).re + t ^ 2 * ‖w‖ ^ 2 := by
            rw [norm_add_sq (𝕜 := ℂ), norm_smul, htn, mul_pow, sq_abs]; rfl
          have him : (⟪ξ, (Complex.I * tc) • w⟫_ℂ).re = -2 * t * (⟪ξ, pOp ξ⟫_ℂ).im := by
            rw [inner_smul_right, Complex.mul_re, Complex.mul_re, Complex.mul_im]
            simp only [Complex.I_re, Complex.I_im, tc, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, one_mul, sub_zero, zero_sub, neg_mul]
            have hw_im : (⟪ξ, w⟫_ℂ).im = 2 * (⟪ξ, pOp ξ⟫_ℂ).im := by
              dsimp [w]; rw [inner_sub_right, inner_smul_right]
              have hself : (⟪ξ, ξ⟫_ℂ).im = 0 := by rw [inner_self_eq_norm_sq_to_K, sq]; simp
              rw [Complex.sub_im, hself, sub_zero, Complex.mul_im]; simp
            rw [hw_im]; ring
          rw [hleft, him, mul_pow, hd_sq] at hsq; linarith
      linarith
    have h0 : (starRingEnd ℂ) ⟪ξ, pOp ξ⟫_ℂ = ⟪ξ, pOp ξ⟫_ℂ := Complex.conj_eq_iff_im.mpr hIm0
    rw [inner_conj_symm] at h0
    have hconj : (starRingEnd ℂ) ⟪pOp ξ, ξ⟫_ℂ = ⟪pOp ξ, ξ⟫_ℂ := by
      rw [inner_conj_symm]; exact h0.symm
    exact hconj
  refine ⟨Subtype.ext (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsymm).star_eq,
    fun ξ ↦ ?_⟩
  have hvec : ‖((-1 : ℂ) • pOp + (1 - pOp)) ξ‖ ≤ ‖ξ‖ :=
    vna_norm_apply_le (hcomb (by simp : ‖(-1 : ℂ)‖ = 1)) ξ
  have heq : ((-1 : ℂ) • pOp + (1 - pOp)) ξ = ξ + (-2 : ℂ) • pOp ξ := by
    change (-1 : ℂ) • pOp ξ + (ξ - pOp ξ) = _; module
  rw [heq] at hvec
  have hsq : ‖ξ + (-2 : ℂ) • pOp ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by gcongr
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul] at hsq
  have hre : RCLike.re ((-2 : ℂ) * ⟪ξ, pOp ξ⟫_ℂ) = -2 * (⟪ξ, pOp ξ⟫_ℂ).re := by
    change ((-2 : ℂ) * ⟪ξ, pOp ξ⟫_ℂ).re = _; simp
  rw [hre, show ‖(-2 : ℂ)‖ = 2 by norm_num] at hsq; linarith

private lemma lProj_vectorStateSub_norms (A : Subalgebra ℂ C) [Nontrivial C]
    {Q₀ : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A}
    (hQ₀ : IsLprojection (StrongDual ℂ ↥A) Q₀)
    {ξ : EnvH C} (hξ : ‖ξ‖ = 1)
    (him : (⟪ξ, vnaOp (Subalgebra.bidualToVNA A (ContinuousLinearMap.precomp ℂ Q₀
      (NormedSpace.inclusionInDoubleDual ℂ ↥A 1))) ξ⟫_ℂ).im = 0) :
    let e₀ := ContinuousLinearMap.precomp ℂ Q₀ (NormedSpace.inclusionInDoubleDual ℂ ↥A 1)
    let α := (⟪ξ, vnaOp (Subalgebra.bidualToVNA A e₀) ξ⟫_ℂ).re
    let f := vectorStateSub A ξ
    (Q₀ f) 1 = (α : ℂ) ∧ ((1 - Q₀) f) 1 = ((1 - α : ℝ) : ℂ) ∧
      ‖Q₀ f‖ = α ∧ ‖(1 - Q₀) f‖ = 1 - α := by
  intro e₀ α f
  have hf1 : f 1 = 1 := by simp [f, vectorStateSub_one, hξ]
  have hn1 : ‖(1 : ↥A)‖ = 1 := by change ‖(1 : C)‖ = 1; exact norm_one
  have hf_norm : ‖f‖ = 1 := le_antisymm ((norm_vectorStateSub_le A ξ).trans_eq (by simp [hξ]))
    (by have hle := f.le_opNorm (1 : ↥A); rwa [hf1, hn1, mul_one, norm_one] at hle)
  have hQ0_1 : (Q₀ f) 1 = (α : ℂ) := by
    change e₀ f = _; rw [← bidualToVNA_inner A e₀ ξ]; exact Complex.ext rfl him
  have h1Q0_1 : ((1 - Q₀) f) 1 = ((1 - α : ℝ) : ℂ) := by
    have hsplit : (Q₀ f) 1 + ((1 - Q₀) f) 1 = f 1 := by simp
    rw [hQ0_1, hf1] at hsplit; push_cast; exact eq_sub_of_add_eq' hsplit
  have hsum : ‖Q₀ f‖ + ‖(1 - Q₀) f‖ = 1 := by simpa [← hf_norm] using (hQ₀.Lnorm f).symm
  have hQ_ge : α ≤ ‖Q₀ f‖ := (Complex.re_le_norm (α : ℂ)).trans <|
    (congrArg norm hQ0_1.symm).trans_le <| ((Q₀ f).le_opNorm 1).trans_eq (by rw [hn1, mul_one])
  have h1Q_ge : 1 - α ≤ ‖(1 - Q₀) f‖ := (Complex.re_le_norm ((1 - α : ℝ) : ℂ)).trans <|
    (congrArg norm h1Q0_1.symm).trans_le <|
      (((1 - Q₀) f).le_opNorm 1).trans_eq (by rw [hn1, mul_one])
  exact ⟨hQ0_1, h1Q0_1, by linarith, by linarith⟩

private lemma exists_envelopingDualExt_of_state_scaled (A : Subalgebra ℂ C)
    (g : StrongDual ℂ ↥A) {r : ℝ} (hr : 0 ≤ r) (hgn : ‖g‖ = r) (hg1 : g 1 = (r : ℂ)) :
    ∃ Φ : StrongDual ℂ (CStarAlgebra.envelopingVonNeumann C),
      (∀ Ψ : StrongDual ℂ (StrongDual ℂ ↥A), Φ (Subalgebra.bidualToVNA A Ψ) = Ψ g) ∧
      (∀ x : CStarAlgebra.envelopingVonNeumann C, star x = x →
        0 ≤ Φ (x * x) ∧ (0 < r → ‖Φ x‖ ^ 2 ≤ r * ‖Φ (x * x)‖)) := by
  obtain ⟨g_ext, hg_comp, hg_norm⟩ := (subalgebraValLI A).exists_extension_norm_eq g
  let Φ := CStarAlgebra.envelopingDualExt g_ext
  refine ⟨Φ, fun Ψ ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp [Φ]
    rw [← CStarAlgebra.shermanTakedaEquiv_apply, shermanTakedaEquiv_bidualToVNA,
      bidualIncl_apply, hg_comp]
  · rcases hr.eq_or_lt with rfl | hr_pos
    · have hΦ0 : Φ = 0 :=
        norm_eq_zero.mp (by rw [CStarAlgebra.norm_envelopingDualExt, hg_norm, hgn])
      rw [hΦ0]; simp
    · let rinv : ℂ := ((r⁻¹ : ℝ) : ℂ); let ω := rinv • Φ
      have hω_norm : ‖ω‖ = 1 := by
        dsimp [ω, rinv]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr),
          CStarAlgebra.norm_envelopingDualExt, hg_norm, hgn, inv_mul_cancel₀ hr_pos.ne']
      have hω_1 : ω 1 = 1 := by
        dsimp [ω]
        rw [smul_apply, ← CStarAlgebra.toEnveloping_one,
          CStarAlgebra.envelopingDualExt_toEnveloping]
        change rinv • (g_ext.comp (subalgebraValLI A).toContinuousLinearMap) 1 = 1
        rw [hg_comp, hg1, smul_eq_mul]; dsimp [rinv]; norm_cast; exact inv_mul_cancel₀ hr_pos.ne'
      obtain ⟨φ_map, hφ_norm, hφ_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp
        (TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨hω_norm, hω_1⟩)
      let φ : CStarAlgebra.envelopingVonNeumann C →P[ℂ] ℂ :=
        PositiveContinuousLinearMap.ofClass φ_map
      have hφ_clm : (φ : CStarAlgebra.envelopingVonNeumann C →L[ℂ] ℂ) = ω :=
        StrongDual.toWeakDual.injective hφ_eq
      have hω_nn : 0 ≤ ω (x * x) := by
        rw [← hφ_clm]; exact φ.map_nonneg (by nth_rw 1 [← hx]; exact star_mul_self_nonneg x)
      have hscaled (z : CStarAlgebra.envelopingVonNeumann C) : Φ z = (r : ℂ) • ω z := by
        dsimp [ω]
        rw [smul_apply, smul_eq_mul, ← mul_assoc]
        dsimp [rinv]; norm_cast; rw [mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_mul]
      refine ⟨hscaled _ ▸ smul_nonneg (Complex.zero_le_real.mpr hr) hω_nn, fun _ ↦ ?_⟩
      have hcs : ‖ω x‖ ^ 2 ≤ 1 * ‖ω (x * x)‖ := by
        have h0 := PositiveContinuousLinearMap.norm_map_sq_le_opNorm_mul φ x
        change ‖φ.toContinuousLinearMap x‖ ^ 2 ≤
          ‖φ.toContinuousLinearMap‖ * ‖φ.toContinuousLinearMap (star x * x)‖ at h0
        rwa [hφ_norm, hφ_clm, hx] at h0
      rw [hscaled x, hscaled (x * x), norm_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr, mul_pow]
      nlinarith [sq_nonneg r]

private lemma bidualToVNA_lProj_mul_self (A : Subalgebra ℂ C) [Nontrivial C]
    {Q₀ : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A}
    (hQ₀ : IsLprojection (StrongDual ℂ ↥A) Q₀) :
    let p₀ := Subalgebra.bidualToVNA A (ContinuousLinearMap.precomp ℂ Q₀
      (NormedSpace.inclusionInDoubleDual ℂ ↥A 1))
    p₀ * p₀ = p₀ := by
  intro p₀
  let e₀ := ContinuousLinearMap.precomp ℂ Q₀ (NormedSpace.inclusionInDoubleDual ℂ ↥A 1)
  let pOp : EnvH C →L[ℂ] EnvH C := p₀
  obtain ⟨hpstar, hpsq_le⟩ := bidualToVNA_lProj_selfAdjoint_and_sq_le A hQ₀
  have hpOp_symm : pOp.toLinearMap.IsSymmetric := vna_isSymmetric_of_star_eq p₀ hpstar
  have him_zero (ξ : EnvH C) : (⟪ξ, pOp ξ⟫_ℂ).im = 0 := by
    have hsym : (starRingEnd ℂ) ⟪pOp ξ, ξ⟫_ℂ = ⟪pOp ξ, ξ⟫_ℂ :=
      (LinearMap.isSymmetric_iff_inner_map_self_real _).mp hpOp_symm ξ
    have hconj : ⟪ξ, pOp ξ⟫_ℂ = (starRingEnd ℂ) ⟪pOp ξ, ξ⟫_ℂ := (inner_conj_symm _ _).symm
    have heq : ⟪ξ, pOp ξ⟫_ℂ = ⟪pOp ξ, ξ⟫_ℂ := hconj.trans hsym
    have hself_conj : (starRingEnd ℂ) ⟪ξ, pOp ξ⟫_ℂ = ⟪ξ, pOp ξ⟫_ℂ := by
      rw [inner_conj_symm]; exact heq.symm
    exact Complex.conj_eq_iff_im.mp hself_conj
  have hinner_eq (ξ : EnvH C) (hξ : ‖ξ‖ = 1) : ‖pOp ξ‖ ^ 2 = (⟪ξ, pOp ξ⟫_ℂ).re := by
    let α : ℝ := (⟪ξ, pOp ξ⟫_ℂ).re
    have hα_nn : 0 ≤ α := (sq_nonneg _).trans (hpsq_le ξ)
    rcases hα_nn.eq_or_lt with hα0 | hα_pos
    · exact le_antisymm (hpsq_le ξ) (by linarith [sq_nonneg (‖pOp ξ‖)])
    · let f := vectorStateSub A ξ
      obtain ⟨hQ0_1, h1Q0_1, hQ_eq, h1Q_eq⟩ := lProj_vectorStateSub_norms A hQ₀ hξ (him_zero ξ)
      obtain ⟨Φ₁, hΦ₁_eval, hΦ₁_pos⟩ :=
        exists_envelopingDualExt_of_state_scaled A (Q₀ f) hα_nn hQ_eq hQ0_1
      obtain ⟨Φ₂, hΦ₂_eval, hΦ₂_pos⟩ := exists_envelopingDualExt_of_state_scaled A ((1 - Q₀) f)
        (by linarith [norm_nonneg ((1 - Q₀) f)]) h1Q_eq h1Q0_1
      have hΦ₁_p0 : Φ₁ p₀ = (α : ℂ) := by
        have h0 := hΦ₁_eval e₀
        have hself : ContinuousLinearMap.precomp ℂ Q₀ e₀ f = e₀ f :=
          DFunLike.congr_fun (DFunLike.congr_fun hQ₀.precomp.proj.eq _) f
        change Φ₁ p₀ = ContinuousLinearMap.precomp ℂ Q₀ e₀ f at h0
        rw [hself, ← bidualToVNA_inner A e₀ ξ] at h0
        exact h0.trans (Complex.ext rfl (him_zero ξ))
      have hΦ₁_pp := hΦ₁_pos p₀ hpstar; have hΦ₂_pp := hΦ₂_pos p₀ hpstar
      have hsum_p2 : Φ₁ (p₀ * p₀) + Φ₂ (p₀ * p₀) = ((‖pOp ξ‖ ^ 2 : ℝ) : ℂ) := by
        have hm := Subalgebra.bidualToVNA_mul A e₀ e₀
        have h1 : Φ₁ (p₀ * p₀) + Φ₂ (p₀ * p₀) = (TauCeti.arensMul ℂ ↥A e₀ e₀) f := by
          rw [← hm, hΦ₁_eval, hΦ₂_eval]; simp
        rw [h1, ← bidualToVNA_inner, hm]
        change ⟪ξ, pOp.toLinearMap (pOp ξ)⟫_ℂ = _
        rw [← hpOp_symm ξ (pOp ξ)]
        change ⟪pOp ξ, pOp ξ⟫_ℂ = _
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hΦ₁_p2_re : ‖Φ₁ (p₀ * p₀)‖ ≤ ‖pOp ξ‖ ^ 2 := by
        have h1re := Complex.nonneg_iff.mp hΦ₁_pp.1; have h2re := Complex.nonneg_iff.mp hΦ₂_pp.1
        have hre_sum := congrArg Complex.re hsum_p2
        simp only [Complex.add_re, Complex.ofReal_re] at hre_sum
        have h1eq : Φ₁ (p₀ * p₀) = ((Φ₁ (p₀ * p₀)).re : ℂ) := Complex.ext rfl h1re.2.symm
        rw [h1eq, Complex.norm_real, Real.norm_of_nonneg h1re.1]; linarith
      have hcs := hΦ₁_pp.2 hα_pos
      rw [hΦ₁_p0, Complex.norm_real, Real.norm_of_nonneg hα_nn] at hcs
      exact le_antisymm (hpsq_le ξ) ((by nlinarith : α ≤ ‖Φ₁ (p₀ * p₀)‖).trans hΦ₁_p2_re)
  have hzero : ∀ ξ : EnvH C, ⟪(pOp - pOp * pOp).toLinearMap ξ, ξ⟫_ℂ = 0 := by
    intro ξ; rcases eq_or_ne ξ 0 with rfl | hξ0
    · simp
    · obtain ⟨hu, hscale⟩ := normalize_hilbert hξ0
      let u : EnvH C := (‖ξ‖ : ℂ)⁻¹ • ξ
      have hu_inner : ⟪u, (pOp - pOp * pOp) u⟫_ℂ = 0 := by
        have hpp : ⟪u, (pOp * pOp) u⟫_ℂ = ((‖pOp u‖ ^ 2 : ℝ) : ℂ) := by
          change ⟪u, pOp.toLinearMap (pOp u)⟫_ℂ = _
          rw [← hpOp_symm u (pOp u)]
          change ⟪pOp u, pOp u⟫_ℂ = _
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have hup : ⟪u, pOp u⟫_ℂ = ((⟪u, pOp u⟫_ℂ).re : ℂ) := Complex.ext rfl (him_zero u)
        rw [sub_apply, inner_sub_right, hup, hpp, hinner_eq u hu, sub_self]
      have hu_inner' : ⟪(pOp - pOp * pOp) u, u⟫_ℂ = 0 := by
        have hconj : (starRingEnd ℂ) ⟪u, (pOp - pOp * pOp) u⟫_ℂ = ⟪(pOp - pOp * pOp) u, u⟫_ℂ :=
          inner_conj_symm _ _
        rw [hu_inner, map_zero] at hconj; exact hconj.symm
      change ⟪(pOp - pOp * pOp) ξ, ξ⟫_ℂ = 0
      rw [hscale, map_smul, inner_smul_left, inner_smul_right, hu_inner', mul_zero, mul_zero]
  exact Subtype.ext (sub_eq_zero.mp (ContinuousLinearMap.coe_inj.mp
    ((inner_map_self_eq_zero _).mp hzero))).symm

private lemma bidualToVNA_lProj_ker_inner (A : Subalgebra ℂ C) [Nontrivial C]
    {Q₀ : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A}
    (hQ₀ : IsLprojection (StrongDual ℂ ↥A) Q₀)
    (Ψ : StrongDual ℂ (StrongDual ℂ ↥A)) (ξ : EnvH C)
    (hξ : vnaOp (Subalgebra.bidualToVNA A (ContinuousLinearMap.precomp ℂ Q₀
      (NormedSpace.inclusionInDoubleDual ℂ ↥A 1))) ξ = 0) :
    ⟪ξ, vnaOp (Subalgebra.bidualToVNA A (ContinuousLinearMap.precomp ℂ Q₀ Ψ)) ξ⟫_ℂ = 0 := by
  let Pi₀ : StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
    ContinuousLinearMap.precomp ℂ Q₀
  let pOp : EnvH C →L[ℂ] EnvH C :=
    Subalgebra.bidualToVNA A (Pi₀ (NormedSpace.inclusionInDoubleDual ℂ ↥A 1))
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp
  · obtain ⟨hu_norm, hscale⟩ := normalize_hilbert hξ0
    let u : EnvH C := (‖ξ‖ : ℂ)⁻¹ • ξ
    have hpu : pOp u = 0 := by dsimp [u, pOp]; rw [map_smul, hξ, smul_zero]
    have him : (⟪u, pOp u⟫_ℂ).im = 0 := by rw [hpu, inner_zero_right, Complex.zero_im]
    have hre : (⟪u, pOp u⟫_ℂ).re = 0 := by rw [hpu, inner_zero_right, Complex.zero_re]
    have hQ_eq := (lProj_vectorStateSub_norms A hQ₀ hu_norm him).2.2.1; rw [hre] at hQ_eq
    have hQf0 : Q₀ (vectorStateSub A u) = 0 := norm_eq_zero.mp hQ_eq
    have hu_inner : ⟪u, vnaOp (Subalgebra.bidualToVNA A (Pi₀ Ψ)) u⟫_ℂ = 0 := by
      rw [bidualToVNA_inner]; change Ψ (Q₀ (vectorStateSub A u)) = 0; rw [hQf0, map_zero]
    rw [hscale, map_smul, inner_smul_left, inner_smul_right, hu_inner, mul_zero, mul_zero]

private lemma bidualToVNA_lProj_mul_eq (A : Subalgebra ℂ C) [Nontrivial C]
    {Q₀ : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A}
    (hQ₀ : IsLprojection (StrongDual ℂ ↥A) Q₀)
    (Ψ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    let Pi₀ : StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
      ContinuousLinearMap.precomp ℂ Q₀
    let p₀ := Subalgebra.bidualToVNA A (Pi₀ (NormedSpace.inclusionInDoubleDual ℂ ↥A 1))
    let y := Subalgebra.bidualToVNA A (Pi₀ Ψ)
    p₀ * y = y ∧ y * p₀ = y := by
  intro Pi₀ p₀ y
  let pOp : EnvH C →L[ℂ] EnvH C := p₀; let yOp : EnvH C →L[ℂ] EnvH C := y
  obtain ⟨hpstar, _⟩ := bidualToVNA_lProj_selfAdjoint_and_sq_le A hQ₀
  have hpp : p₀ * p₀ = p₀ := bidualToVNA_lProj_mul_self A hQ₀
  have hpOp_symm' (a b : EnvH C) : ⟪pOp a, b⟫_ℂ = ⟪a, pOp b⟫_ℂ :=
    vna_isSymmetric_of_star_eq p₀ hpstar a b
  have hp1p : pOp * (1 - pOp) = 0 :=
    congrArg Subtype.val (show p₀ * (1 - p₀) = 0 by rw [mul_sub, mul_one, hpp, sub_self])
  have hz0 : (1 - pOp) * yOp * (1 - pOp) = 0 := by
    apply ContinuousLinearMap.coe_inj.mp
    change ((1 - pOp) * yOp * (1 - pOp)).toLinearMap = 0
    rw [← inner_map_self_eq_zero]; intro v
    let ξ : EnvH C := (1 - pOp) v
    have hpξ : pOp ξ = 0 := DFunLike.congr_fun hp1p v
    have hsym1 : (1 - pOp).toLinearMap.IsSymmetric := fun a b ↦ by
      change ⟪(1 - pOp) a, b⟫_ℂ = ⟪a, (1 - pOp) b⟫_ℂ
      simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right, hpOp_symm' a b]
    change ⟪(1 - pOp).toLinearMap (yOp ξ), v⟫_ℂ = 0; rw [hsym1 (yOp ξ) v]
    have hconj : (starRingEnd ℂ) ⟪ξ, yOp ξ⟫_ℂ = ⟪yOp ξ, ξ⟫_ℂ := inner_conj_symm _ _
    rw [bidualToVNA_lProj_ker_inner A hQ₀ Ψ ξ hpξ, map_zero] at hconj; exact hconj.symm
  let c : ℝ := (‖y‖ + 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  let cc : ℂ := c
  have hcn : ‖cc‖ = c := by dsimp [cc]; rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  have hM : ‖(1 - p₀) + cc • y‖ ≤ 1 := by
    refine bidualToVNA_lProj_M_bound A hQ₀ Ψ cc ?_
    rw [hcn]; dsimp [c]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have hyp : y * p₀ = y := by
    suffices h : y * (1 - p₀) = 0 from
      (sub_eq_zero.mp (by rw [mul_sub, mul_one] at h; exact h)).symm
    apply Subtype.ext; ext v
    let ξ := (1 - pOp) v; have hξ : pOp ξ = 0 := DFunLike.congr_fun hp1p v
    have hop : ‖((1 - pOp) + cc • yOp) ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      have h1 := vna_norm_apply_le hM ξ; change ‖((1 - pOp) + cc • yOp) ξ‖ ≤ ‖ξ‖ at h1; gcongr
    have h1pξ : (1 - pOp) ξ = ξ := by simp [hξ]
    have horth : ⟪ξ, yOp ξ⟫_ℂ = 0 := by
      have h1p_y : (1 - pOp) (yOp ξ) = 0 := by
        have h1 : ((1 - pOp) * yOp * (1 - pOp)) ξ = 0 := by rw [hz0, zero_apply]
        change (1 - pOp) (yOp ((1 - pOp) ξ)) = 0 at h1; rwa [h1pξ] at h1
      have hy_fix : yOp ξ = pOp (yOp ξ) := sub_eq_zero.mp (by simpa [sub_apply] using h1p_y)
      rw [hy_fix, ← hpOp_symm' ξ (yOp ξ), hξ, inner_zero_left]
    have hvec : ((1 - pOp) + cc • yOp) ξ = ξ + cc • yOp ξ := by simp [h1pξ]
    rw [hvec, norm_add_sq (𝕜 := ℂ), inner_smul_right, horth, mul_zero, map_zero, mul_zero,
      add_zero, norm_smul, hcn] at hop
    have hsq0 : (c * ‖yOp ξ‖) ^ 2 = 0 := by nlinarith [sq_nonneg (c * ‖yOp ξ‖)]
    exact norm_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).resolve_left hc_pos.ne')
  refine ⟨?_, hyp⟩
  suffices h : (1 - p₀) * y = 0 from
    (sub_eq_zero.mp (by rw [sub_mul, one_mul] at h; exact h)).symm
  apply Subtype.ext; ext v; change (1 - pOp) (yOp v) = 0
  let u : EnvH C := pOp v; let w : EnvH C := (1 - pOp) (yOp v)
  have h1pu : (1 - pOp) u = 0 := by
    have hpu : pOp u = u := DFunLike.congr_fun (congrArg Subtype.val hpp) v
    change u - pOp u = 0; rw [hpu, sub_self]
  have hpw : pOp w = 0 := DFunLike.congr_fun hp1p (yOp v)
  have huw : ⟪u, w⟫_ℂ = 0 := by
    dsimp [u, w]; rw [hpOp_symm' v _]; change ⟪v, pOp w⟫_ℂ = 0; rw [hpw, inner_zero_right]
  have hyu : yOp u = yOp v := DFunLike.congr_fun (congrArg Subtype.val hyp) v
  have hyw : yOp w = 0 := DFunLike.congr_fun (congrArg Subtype.val
    (show y * (1 - p₀) = 0 by rw [mul_sub, mul_one, hyp, sub_self])) (yOp v)
  let py : EnvH C := pOp (yOp v)
  have hpyw : ⟪py, w⟫_ℂ = 0 := by
    dsimp [py, w]; rw [hpOp_symm' (yOp v) _]; change ⟪yOp v, pOp w⟫_ℂ = 0
    rw [hpw, inner_zero_right]
  have hquad : 2 * c * ‖w‖ ^ 2 = 0 :=
    real_quad_le_zero (A := c ^ 2 * ‖py‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 - ‖u‖ ^ 2) fun s ↦ by
      let sc : ℂ := s; let ξ : EnvH C := sc • u + w
      have hop : ‖((1 - pOp) + cc • yOp) ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        have h1 := vna_norm_apply_le hM ξ; change ‖((1 - pOp) + cc • yOp) ξ‖ ≤ ‖ξ‖ at h1; gcongr
      have hsn : ‖sc‖ ^ 2 = s ^ 2 := by
        dsimp [sc]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hξ_norm : ‖ξ‖ ^ 2 = s ^ 2 * ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
        dsimp [ξ]; rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, huw, mul_zero, map_zero, mul_zero,
          add_zero, norm_smul, mul_pow, hsn]
      have h1pξ : (1 - pOp) ξ = w := by
        dsimp [ξ]; rw [map_add, map_smul, h1pu, smul_zero, zero_add]; simp [hpw]
      have hyξ : yOp ξ = sc • yOp v := by dsimp [ξ]; rw [map_add, map_smul, hyu, hyw, add_zero]
      have hlhs_eq : ((1 - pOp) + cc • yOp) ξ = (cc * sc) • py + (1 + cc * sc) • w := by
        have hy_split : yOp v = py + w := by dsimp [py, w]; simp
        change (1 - pOp) ξ + cc • yOp ξ = _; rw [h1pξ, hyξ, hy_split, smul_smul, smul_add]; module
      have hcsn : ‖cc * sc‖ ^ 2 = (c * s) ^ 2 := by
        dsimp [cc, sc]; rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h1csn : ‖1 + cc * sc‖ ^ 2 = (1 + c * s) ^ 2 := by
        dsimp [cc, sc]; rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlhs_norm : ‖((1 - pOp) + cc • yOp) ξ‖ ^ 2 =
          (c * s) ^ 2 * ‖py‖ ^ 2 + (1 + c * s) ^ 2 * ‖w‖ ^ 2 := by
        rw [hlhs_eq, norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, hpyw, mul_zero,
          mul_zero, map_zero, mul_zero, add_zero, norm_smul, norm_smul, mul_pow, mul_pow,
          hcsn, h1csn]
      rw [hξ_norm, hlhs_norm] at hop; linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hquad).resolve_left (by positivity)))

/-- **Central idempotent realization of dual $L$-projections**: for any $L$-projection `Q₀` on
`A*`, the dual $M$-projection `ContinuousLinearMap.precomp ℂ Q₀` on `A**` acts as both left and
right Arens multiplication by `ContinuousLinearMap.precomp ℂ Q₀ (inclusionInDoubleDual ℂ A 1)`. -/
theorem Subalgebra.precomp_lProj_eq_arensMul (A : Subalgebra ℂ C) [Nontrivial C]
    {Q₀ : StrongDual ℂ ↥A →L[ℂ] StrongDual ℂ ↥A}
    (hQ₀ : IsLprojection (StrongDual ℂ ↥A) Q₀)
    (Ψ : StrongDual ℂ (StrongDual ℂ ↥A)) :
    let Pi₀ : StrongDual ℂ (StrongDual ℂ ↥A) →L[ℂ] StrongDual ℂ (StrongDual ℂ ↥A) :=
      ContinuousLinearMap.precomp ℂ Q₀
    let e₀ := Pi₀ (NormedSpace.inclusionInDoubleDual ℂ ↥A 1)
    Pi₀ Ψ = TauCeti.arensMul ℂ ↥A e₀ Ψ ∧ Pi₀ Ψ = TauCeti.arensMul ℂ ↥A Ψ e₀ := by
  intro Pi₀ e₀
  let ι1 := NormedSpace.inclusionInDoubleDual ℂ ↥A 1
  let p₀ := Subalgebra.bidualToVNA A e₀
  let y := Subalgebra.bidualToVNA A (Pi₀ Ψ)
  let w := Subalgebra.bidualToVNA A ((1 - Pi₀) Ψ)
  obtain ⟨hpy, hyp⟩ := bidualToVNA_lProj_mul_eq A hQ₀ Ψ
  have h1Pi_eq : (1 - Pi₀) = ContinuousLinearMap.precomp ℂ (1 - Q₀) := by ext Φ f; simp [Pi₀]
  have h1p_eq : 1 - p₀ = Subalgebra.bidualToVNA A (ContinuousLinearMap.precomp ℂ (1 - Q₀) ι1) := by
    rw [← h1Pi_eq]
    change 1 - Subalgebra.bidualToVNA A (Pi₀ ι1) = Subalgebra.bidualToVNA A (ι1 - Pi₀ ι1)
    rw [map_sub, Subalgebra.bidualToVNA_one]
  have hw_eq : w = Subalgebra.bidualToVNA A (ContinuousLinearMap.precomp ℂ (1 - Q₀) Ψ) := by
    dsimp [w]; rw [h1Pi_eq]
  obtain ⟨h1pw, hw1p⟩ := bidualToVNA_lProj_mul_eq A hQ₀.Lcomplement Ψ
  rw [← h1p_eq, ← hw_eq] at h1pw hw1p
  have hpp : p₀ * p₀ = p₀ := bidualToVNA_lProj_mul_self A hQ₀
  have hpw0 : p₀ * w = 0 := by rw [← h1pw, ← mul_assoc, mul_sub, mul_one, hpp, sub_self, zero_mul]
  have hwp0 : w * p₀ = 0 := by rw [← hw1p, mul_assoc, sub_mul, one_mul, hpp, sub_self, mul_zero]
  have hyw : y + w = Subalgebra.bidualToVNA A Ψ := by dsimp [y, w]; rw [← map_add]; congr 1; simp
  have hpΨ : p₀ * Subalgebra.bidualToVNA A Ψ = y := by rw [← hyw, mul_add, hpy, hpw0, add_zero]
  have hΨp : Subalgebra.bidualToVNA A Ψ * p₀ = y := by rw [← hyw, add_mul, hyp, hwp0, add_zero]
  refine ⟨(Subalgebra.isometry_bidualToVNA A).injective ?_,
      (Subalgebra.isometry_bidualToVNA A).injective ?_⟩
  · change y = Subalgebra.bidualToVNA A (TauCeti.arensMul ℂ ↥A e₀ Ψ)
    rw [Subalgebra.bidualToVNA_mul, ← hpΨ]
  · change y = Subalgebra.bidualToVNA A (TauCeti.arensMul ℂ ↥A Ψ e₀)
    rw [Subalgebra.bidualToVNA_mul, ← hΨp]

end SubalgebraBidual
