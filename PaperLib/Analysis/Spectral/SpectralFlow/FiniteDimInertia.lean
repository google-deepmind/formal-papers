/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.SpectralFlow.Hilbertable
public import PaperLib.Analysis.Spectral.HilbertInertia
public import PaperLib.Analysis.Spectral.VariationalInertia

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Finite-Dimensional Ballmann--Thorbergsson--Ziller Inertia Restriction

Develops Sylvester's additive decomposition, isotropic half-space inertia, and the
Ballmann--Thorbergsson--Ziller finite-dimensional inertia restriction identity for symmetric
bilinear forms and their Hilbert space Riesz representations.

## Main declarations

* `LinearMap.BilinForm.negInertiaIndex_sub_restrict_eq`: for a symmetric bilinear form `Q` on a
  finite-dimensional real vector space `V` and any subspace `W ≤ V`,
  `n_-(Q) - n_-(Q|_W) = n_-(Q|_{W^{\perp_Q}}) + dim(W ∩ W^{\perp_Q}) - dim(W ∩ ker Q)`.
* `ContinuousLinearMap.negInertia_sub_restrictBilin_eq`: Hilbert-space Riesz-operator counterpart
  using `ContinuousLinearMap.negInertia`.

## References

* Henrique Vitório, *The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in
  a Symplectic Reduction*, arXiv:2410.06930 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Module Submodule SpectralFlow
open LinearMap (BilinForm)

/-! ## Finite-Dimensional Ballmann--Thorbergsson--Ziller Inertia Restriction -/

namespace LinearMap.BilinForm

section FiniteDimRestriction

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma disjoint_of_mem_eq_zero {A B : Submodule ℝ V} (h : ∀ x, x ∈ A → x ∈ B → x = 0) :
    Disjoint A B :=
  disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x hx ↦ h x hx.1 hx.2)

private lemma finrank_sup_of_disjoint [FiniteDimensional ℝ V] {A B : Submodule ℝ V}
    (h : Disjoint A B) : Module.finrank ℝ ↥(A ⊔ B) = Module.finrank ℝ A + Module.finrank ℝ B := by
  have m := A.finrank_sup_add_finrank_inf_eq B; rwa [disjoint_iff.mp h, finrank_bot, add_zero] at m

private lemma finrank_comap_subtype_of_le {U W : Submodule ℝ V} (h : W ≤ U) :
    Module.finrank ℝ ↥(W.comap U.subtype) = Module.finrank ℝ W := by
  rw [← Submodule.finrank_map_subtype_eq U (W.comap U.subtype),
    Submodule.map_comap_eq_of_le (U.range_subtype.symm ▸ h)]

private lemma exists_add_of_isCompl {A B : Submodule ℝ V} (h : IsCompl A B) (x : V) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = x :=
  Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top (x := x))

private lemma negInertiaIndex_restrict_top (Q : BilinForm ℝ V) (U : Submodule ℝ V) :
    (Q.restrict U).negInertiaIndex ⊤ = Q.negInertiaIndex U := by
  have hsets : (Q.restrict U).negDefDims ⊤ = Q.negDefDims U := by
    ext d; simp only [mem_negDefDims_iff, le_top, true_and]
    refine ⟨fun ⟨W', _, hNeg, hdim⟩ ↦ ⟨W'.map U.subtype, Submodule.map_subtype_le U W',
        Module.Finite.map W' U.subtype,
        fun _ ⟨u, hu, hux⟩ hne ↦ hux ▸ hNeg u hu fun h ↦ hne (hux ▸ congrArg U.subtype h),
        hdim ▸ Submodule.finrank_map_subtype_eq U W'⟩,
      fun ⟨W, hWU, _, hNeg, hdim⟩ ↦ ⟨W.comap U.subtype, Module.Finite.of_injective
        ({ toFun := fun u ↦ ⟨u.val.val, u.property⟩, map_add' := fun _ _ ↦ rfl,
           map_smul' := fun _ _ ↦ rfl } : W.comap U.subtype →ₗ[ℝ] W)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun w : W ↦ (w : V)) h))),
        fun u hu hne ↦ hNeg u.val hu fun h ↦ hne (Subtype.ext h),
        hdim ▸ finrank_comap_subtype_of_le hWU⟩⟩
  rw [negInertiaIndex_def, negInertiaIndex_def, hsets]

private lemma negInertiaIndex_top_le_of_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [Module.Finite ℝ V₂]
    (Q₁ : BilinForm ℝ V₁) (Q₂ : BilinForm ℝ V₂) (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ x y, Q₁ x y = Q₂ (e x) (e y)) :
    Q₁.negInertiaIndex ⊤ ≤ Q₂.negInertiaIndex ⊤ :=
  Q₁.negInertiaIndex_le_of_forall_le _ fun W _ _ hNeg ↦ by
    rw [(W.equivMapOfInjective e.toLinearMap e.injective).finrank_eq]
    exact Q₂.finrank_le_negInertiaIndex (Q₂.negDefDims_bddAbove_of_finite ⊤) le_top
      fun _ ⟨x, hx, hxe⟩ hne ↦ by
        subst hxe; change Q₂ (e x) (e x) < 0; rw [← he x x]
        exact hNeg x hx fun h ↦ hne (by simp [h])

private lemma negInertiaIndex_top_congr {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [Module.Finite ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [Module.Finite ℝ V₂]
    (Q₁ : BilinForm ℝ V₁) (Q₂ : BilinForm ℝ V₂) (e : V₁ ≃ₗ[ℝ] V₂)
    (he : ∀ x y, Q₁ x y = Q₂ (e x) (e y)) :
    Q₁.negInertiaIndex ⊤ = Q₂.negInertiaIndex ⊤ :=
  le_antisymm (negInertiaIndex_top_le_of_equiv Q₁ Q₂ e he)
    (negInertiaIndex_top_le_of_equiv Q₂ Q₁ e.symm fun x y ↦ by
      rw [he, e.apply_symm_apply, e.apply_symm_apply])

private lemma negInertiaIndex_restrict_map_subtype {V₁ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [Module.Finite ℝ V₁] (Q : BilinForm ℝ V₁) (U : Submodule ℝ V₁) (W : Submodule ℝ U) :
    ((Q.restrict U).restrict W).negInertiaIndex ⊤ =
      (Q.restrict (W.map U.subtype)).negInertiaIndex ⊤ :=
  negInertiaIndex_top_congr _ _
    { toFun := fun w ↦ ⟨w.val.val, ⟨w.val, w.property, rfl⟩⟩
      invFun := fun x ↦ ⟨⟨x.val, by obtain ⟨u, _, hux⟩ := x.property; exact hux ▸ u.property⟩, by
        obtain ⟨u, hu, hux⟩ := x.property
        rwa [show (⟨x.val, hux ▸ u.property⟩ : U) = u from Subtype.ext hux.symm]⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl, map_smul' := fun _ _ ↦ Subtype.ext rfl }
    fun _ _ ↦ rfl

private lemma isNegDefOn_sup_of_ortho {Q : BilinForm ℝ V} {A B : Submodule ℝ V}
    (hOrtho : Q.IsSubmoduleOrtho A B) (hA : Q.IsNegDefOn A) (hB : Q.IsNegDefOn B) :
    Q.IsNegDefOn (A ⊔ B) := by
  intro x hx hxne; obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [hOrtho.apply_add_self ha hb]
  by_cases ha0 : a = 0
  · subst ha0; simp only [map_zero, zero_add] at hxne ⊢; exact hB b hb hxne
  · by_cases hb0 : b = 0
    · subst hb0; simp only [map_zero, add_zero]; exact hA a ha ha0
    · linarith [hA a ha ha0, hB b hb hb0]

private lemma negInertiaIndex_eq_of_isCompl_of_forall_self_eq_zero
    {Q : BilinForm ℝ V} {U Y Z : Submodule ℝ V} (hYU : Y ≤ U) (hZU : Z ≤ U)
    (hDisj : Disjoint Y Z) (hSup : Y ⊔ Z = U) (hOrtho : Q.IsSubmoduleOrtho Y Z)
    (hZ0 : ∀ z ∈ Z, Q z z = 0) : Q.negInertiaIndex U = Q.negInertiaIndex Y := by
  let Y' : Submodule ℝ U := Y.comap U.subtype; let Z' : Submodule ℝ U := Z.comap U.subtype
  have hComp' : IsCompl Y' Z' := ⟨disjoint_of_mem_eq_zero fun u hu1 hu2 ↦
        Subtype.ext (Submodule.disjoint_def.mp hDisj u.val hu1 hu2),
     codisjoint_iff.mpr (eq_top_iff.mpr fun u _ ↦ by
       obtain ⟨y, hy, z, hz, hyz⟩ :=
         Submodule.mem_sup.mp (hSup.symm ▸ u.property : (u : V) ∈ Y ⊔ Z)
       rw [show u = ⟨y, hYU hy⟩ + ⟨z, hZU hz⟩ from Subtype.ext hyz.symm]
       exact Submodule.add_mem_sup hy hz)⟩
  obtain ⟨U', hCompU'⟩ := Submodule.exists_isCompl U
  let P : V →ₗ[ℝ] V := (U.subtype.comp (Y'.subtype.comp (Y'.projectionOnto Z' hComp'))).comp
    (U.projectionOnto U' hCompU')
  have hP_app {w : V} (hw : w ∈ U) : P w = (Y'.projectionOnto Z' hComp' ⟨w, hw⟩ : V) := by
    dsimp only [P]; rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hCompU' ⟨w, hw⟩]
    rfl
  refine Q.negInertiaIndex_eq_of_orthogonal_proj
    (fun w hw ↦ by rw [hP_app hw]; exact (Y'.projectionOnto Z' hComp' ⟨w, hw⟩).property)
    (fun w hw ↦ ?_) hOrtho hYU fun z hz ↦ le_of_eq (hZ0 z hz).symm
  have hsub : (⟨w, hw⟩ : U) - Y'.subtype (Y'.projectionOnto Z' hComp' ⟨w, hw⟩) =
      Z'.subtype (Z'.projectionOnto Y' hComp'.symm ⟨w, hw⟩) := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (Submodule.projection_add_projection_eq_self hComp' _).symm
  rw [hP_app hw, show w - (Y'.projectionOnto Z' hComp' ⟨w, hw⟩ : V) =
      (Z'.projectionOnto Y' hComp'.symm ⟨w, hw⟩ : V) from congrArg Subtype.val hsub]
  exact (Z'.projectionOnto Y' hComp'.symm ⟨w, hw⟩).property

private lemma isNegDefOn_span_singleton {Q : BilinForm ℝ V} {w : V} (hw : Q w w < 0) :
    Q.IsNegDefOn (ℝ ∙ w) := fun u hu hune ↦ by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  nlinarith [sq_pos_of_ne_zero (show c ≠ 0 from fun h ↦ hune (by simp [h]))]

private lemma isCompl_orthogonal_of_disjoint [FiniteDimensional ℝ V] {Q : BilinForm ℝ V}
    (hQ_nd : Q.Nondegenerate) (Z : Submodule ℝ V) (hDisj : Disjoint Z (Q.orthogonal Z)) :
    IsCompl Z (Q.orthogonal Z) := ⟨hDisj, codisjoint_iff.mpr (eq_top_iff.mpr fun _ _ ↦ by
  have h1 := finrank_sup_of_disjoint hDisj; have h2 := Submodule.finrank_le Z
  have h3 := Submodule.finrank_le (Z ⊔ Q.orthogonal Z); have h4 := Q.finrank_orthogonal hQ_nd Z
  rw [Submodule.eq_of_le_of_finrank_eq (le_top : Z ⊔ Q.orthogonal Z ≤ ⊤)
    (by rw [finrank_top]; omega)]; trivial)⟩

private lemma negInertiaIndex_top_eq_succ_of_span_singleton [FiniteDimensional ℝ V]
    {Q : BilinForm ℝ V} (hQ : Q.IsSymm) {v : V} (hv : Q v v < 0) :
    Q.negInertiaIndex ⊤ = Q.negInertiaIndex (Q.orthogonal (ℝ ∙ v)) + 1 := by
  let L : Submodule ℝ V := ℝ ∙ v; let H : Submodule ℝ V := Q.orthogonal L
  have hCompl := Q.isCompl_span_singleton_orthogonal (ne_of_lt hv)
  have hOrtho : Q.IsSubmoduleOrtho L H :=
    hQ.isSubmoduleOrtho_of_left fun a ha _ hb ↦ show Q a _ = 0 from hb a ha
  have hfinL : Module.finrank ℝ L = 1 :=
    finrank_span_singleton (Q.ne_zero_of_not_isOrtho_self v (ne_of_lt hv))
  refine le_antisymm (Q.negInertiaIndex_le_of_forall_le _ fun N _ _ hN_neg ↦ ?_) ?_
  · have h1 := Q.finrank_le_negInertiaIndex (Q.negDefDims_bddAbove_of_finite H)
      (inf_le_right : N ⊓ H ≤ H) (hN_neg.mono inf_le_left)
    have h2 := N.finrank_sup_add_finrank_inf_eq H; have h3 := Submodule.finrank_le (N ⊔ H)
    have hdimH := finrank_sup_of_disjoint hCompl.disjoint
    rw [hCompl.sup_eq_top, finrank_top, hfinL] at hdimH; dsimp only [H, L] at *; omega
  · obtain ⟨N_H, hNH_H, _, hNH_neg, hNH_dim⟩ :=
      Nat.sSup_mem (Q.negDefDims_nonempty H) (Q.negDefDims_bddAbove_of_finite H)
    have hmod := finrank_sup_of_disjoint (disjoint_of_mem_eq_zero fun x hx1 hx2 ↦
      Submodule.disjoint_def.mp hCompl.disjoint.symm x (hNH_H hx1) hx2)
    rw [hNH_dim, ← negInertiaIndex_def, hfinL] at hmod; rw [← hmod]
    exact Q.finrank_le_negInertiaIndex (Q.negDefDims_bddAbove_of_finite ⊤) le_top
      (isNegDefOn_sup_of_ortho ⟨fun a ha b hb ↦ hOrtho.symm.1 a (hNH_H ha) b hb,
        fun b hb a ha ↦ hOrtho.symm.2 b hb a (hNH_H ha)⟩ hNH_neg (isNegDefOn_span_singleton hv))

lemma negInertiaIndex_add_neg_add_finrank_ker [FiniteDimensional ℝ V]
    {Q : BilinForm ℝ V} (hQ : Q.IsSymm) :
    Q.negInertiaIndex ⊤ + (-Q).negInertiaIndex ⊤ + Module.finrank ℝ (LinearMap.ker Q) =
      Module.finrank ℝ V := by
  induction hn : Module.finrank ℝ V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases hzero : ∀ v : V, Q v v = 0
    · have hQ0 : Q = 0 := by
        ext x y; rw [hQ.polarization x y, hzero (x + y), hzero x, hzero y]; simp
      have hz0 (S : BilinForm ℝ V) (hS : S = 0) : S.negInertiaIndex ⊤ = 0 := by
        subst hS; refine le_antisymm (LinearMap.BilinForm.negInertiaIndex_le_of_forall_le 0
          fun W _ _ hN ↦ ?_) (Nat.zero_le _)
        rw [(Submodule.eq_bot_iff W).mpr fun w hw ↦ by
          by_contra hne; have := hN w hw hne; simp at this, finrank_bot]
      rw [hz0 Q hQ0, hz0 (-Q) (by rw [hQ0, neg_zero]), hQ0, LinearMap.ker_zero, finrank_top]
      omega
    · push Not at hzero; obtain ⟨v, hv⟩ := hzero
      let L : Submodule ℝ V := ℝ ∙ v; let H : Submodule ℝ V := Q.orthogonal L
      have hCompl := Q.isCompl_span_singleton_orthogonal hv
      have hOrtho : Q.IsSubmoduleOrtho L H :=
        hQ.isSubmoduleOrtho_of_left fun a ha _ hb ↦ show Q a _ = 0 from hb a ha
      have hdimH : Module.finrank ℝ H + 1 = n := by
        have hsum := finrank_sup_of_disjoint hCompl.disjoint
        have hL1 : Module.finrank ℝ L = 1 :=
          finrank_span_singleton (Q.ne_zero_of_not_isOrtho_self v hv)
        rw [hCompl.sup_eq_top, finrank_top, hL1, hn] at hsum; dsimp only [H, L] at *; omega
      have hker_dim :
          Module.finrank ℝ (LinearMap.ker (Q.restrict H)) = Module.finrank ℝ (LinearMap.ker Q) := by
        rw [Q.ker_restrict_eq_of_codisjoint hCompl.symm.codisjoint hOrtho.symm.1]
        exact finrank_comap_subtype_of_le fun x hx l _ ↦ by
          rw [hQ.eq l x]; exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) l
      have hih := ih (Module.finrank ℝ H) (by omega) (hQ := hQ.restrict H) rfl
      rw [negInertiaIndex_restrict_top, show -(Q.restrict H) = (-Q).restrict H by ext; rfl,
        negInertiaIndex_restrict_top, hker_dim] at hih
      have hdecomp (w : V) (_ : w ∈ (⊤ : Submodule ℝ V)) : ∃ h ∈ H, w - h ∈ L := by
        obtain ⟨l, hl, h, hh, rfl⟩ := exists_add_of_isCompl hCompl w
        exact ⟨h, hh, by rw [add_sub_cancel_right]; exact hl⟩
      have hneg_ortho : (-Q).IsSubmoduleOrtho H L :=
        ⟨fun a ha b hb ↦ by simp [hOrtho.symm.1 a ha b hb],
         fun b hb a ha ↦ by simp [hOrtho.symm.2 b hb a ha]⟩
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · have hneg1 := negInertiaIndex_top_eq_succ_of_span_singleton hQ hlt
        have hpos0 := (-Q).negInertiaIndex_eq_of_exists_ortho_decomp
          (le_top : H ≤ (⊤ : Submodule ℝ V)) hdecomp hneg_ortho
          ((isPosDefOn_neg_iff Q L).mpr (isNegDefOn_span_singleton hlt))
        change Q.negInertiaIndex ⊤ = Q.negInertiaIndex H + 1 at hneg1; omega
      · have hposL : Q.IsPosDefOn L :=
          (isNegDefOn_neg_iff Q L).mp (isNegDefOn_span_singleton (show (-Q) v v < 0 by simp [hgt]))
        have hneg0 := Q.negInertiaIndex_eq_of_exists_ortho_decomp (le_top : H ≤ (⊤ : Submodule ℝ V))
          hdecomp hOrtho.symm hposL
        have hpos1 :=
          negInertiaIndex_top_eq_succ_of_span_singleton hQ.neg (show (-Q) v v < 0 by simp [hgt])
        rw [show (-Q).orthogonal L = H by ext x; simp [H, mem_orthogonal_iff]] at hpos1; omega

lemma negInertiaIndex_top_eq_add_of_isCompl_of_ortho [FiniteDimensional ℝ V]
    {Q : BilinForm ℝ V} (hQ : Q.IsSymm) {A B : Submodule ℝ V} (hCompl : IsCompl A B)
    (hOrtho : Q.IsSubmoduleOrtho A B) :
    Q.negInertiaIndex ⊤ = Q.negInertiaIndex A + Q.negInertiaIndex B := by
  have hle_sum (S : BilinForm ℝ V) (hSOrtho : S.IsSubmoduleOrtho A B) :
      S.negInertiaIndex A + S.negInertiaIndex B ≤ S.negInertiaIndex ⊤ := by
    obtain ⟨NA, hNA_A, _, hNA_neg, hNA_dim⟩ :=
      Nat.sSup_mem (S.negDefDims_nonempty A) (S.negDefDims_bddAbove_of_finite A)
    obtain ⟨NB, hNB_B, _, hNB_neg, hNB_dim⟩ :=
      Nat.sSup_mem (S.negDefDims_nonempty B) (S.negDefDims_bddAbove_of_finite B)
    have hmod := finrank_sup_of_disjoint (disjoint_of_mem_eq_zero fun x hx1 hx2 ↦
      Submodule.disjoint_def.mp hCompl.disjoint x (hNA_A hx1) (hNB_B hx2))
    rw [hNA_dim, hNB_dim, ← negInertiaIndex_def, ← negInertiaIndex_def] at hmod; rw [← hmod]
    exact S.finrank_le_negInertiaIndex (S.negDefDims_bddAbove_of_finite ⊤) le_top
      (isNegDefOn_sup_of_ortho ⟨fun a ha b hb ↦ hSOrtho.1 a (hNA_A ha) b (hNB_B hb),
        fun b hb a ha ↦ hSOrtho.2 b (hNB_B hb) a (hNA_A ha)⟩ hNA_neg hNB_neg)
  have hneg_le := hle_sum Q hOrtho; have hpos_le := hle_sum (-Q)
    ⟨fun a ha b hb ↦ by simp [hOrtho.1 a ha b hb], fun b hb a ha ↦ by simp [hOrtho.2 b hb a ha]⟩
  have hkerA := Q.ker_restrict_eq_of_codisjoint hCompl.codisjoint hOrtho.1
  have hkerB := Q.ker_restrict_eq_of_codisjoint hCompl.symm.codisjoint hOrtho.symm.1
  have hker_sup : LinearMap.ker Q = (LinearMap.ker (Q.restrict A)).map A.subtype ⊔
        (LinearMap.ker (Q.restrict B)).map B.subtype := by
    rw [hkerA, hkerB, Submodule.map_comap_eq, Submodule.map_comap_eq,
      A.range_subtype, B.range_subtype]
    ext x; simp only [Submodule.mem_inf, Submodule.mem_sup]; refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_isCompl hCompl x
      have haK : a ∈ LinearMap.ker Q := by
        ext y; obtain ⟨ya, hya, yb, hyb, rfl⟩ := exists_add_of_isCompl hCompl y
        have hxy' := DFunLike.congr_fun hx ya
        simp only [map_add, LinearMap.add_apply, LinearMap.zero_apply,
          hOrtho.2 b hb ya hya, add_zero] at hxy'
        simp only [map_add, LinearMap.zero_apply, hxy', hOrtho.1 a ha yb hyb, add_zero]
      exact ⟨a, ⟨ha, haK⟩, b, ⟨hb, by simpa using (LinearMap.ker Q).sub_mem hx haK⟩, rfl⟩
    · rintro ⟨a, ⟨_, haK⟩, b, ⟨_, hbK⟩, rfl⟩; exact (LinearMap.ker Q).add_mem haK hbK
  have hker_dim : Module.finrank ℝ (LinearMap.ker Q) =
      Module.finrank ℝ (LinearMap.ker (Q.restrict A)) +
        Module.finrank ℝ (LinearMap.ker (Q.restrict B)) := by
    have hdisj : Disjoint ((LinearMap.ker (Q.restrict A)).map A.subtype)
        ((LinearMap.ker (Q.restrict B)).map B.subtype) := by
      rw [hkerA, hkerB, Submodule.map_comap_eq, Submodule.map_comap_eq,
        A.range_subtype, B.range_subtype]
      exact hCompl.disjoint.mono inf_le_left inf_le_left
    have hmod := finrank_sup_of_disjoint hdisj
    rwa [← hker_sup, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq] at hmod
  have hSylV := negInertiaIndex_add_neg_add_finrank_ker hQ
  have hSylA := negInertiaIndex_add_neg_add_finrank_ker (hQ.restrict A)
  have hSylB := negInertiaIndex_add_neg_add_finrank_ker (hQ.restrict B)
  rw [negInertiaIndex_restrict_top, show -(Q.restrict A) = (-Q).restrict A by ext; rfl,
    negInertiaIndex_restrict_top] at hSylA
  rw [negInertiaIndex_restrict_top, show -(Q.restrict B) = (-Q).restrict B by ext; rfl,
    negInertiaIndex_restrict_top] at hSylB
  have hdimV := finrank_sup_of_disjoint hCompl.disjoint
  rw [hCompl.sup_eq_top, finrank_top] at hdimV; omega

private lemma exists_compl_map_subtype {W : Submodule ℝ V} (R : Submodule ℝ V) (hRW : R ≤ W) :
    ∃ W₀ : Submodule ℝ V, W₀ ≤ W ∧ R ⊔ W₀ = W ∧ Disjoint R W₀ := by
  obtain ⟨W₀', hComp⟩ := Submodule.exists_isCompl (R.comap W.subtype)
  refine ⟨W₀'.map W.subtype, Submodule.map_subtype_le W W₀', ?_, ?_⟩
  · ext x; refine ⟨fun hx ↦ sup_le hRW (Submodule.map_subtype_le W W₀') hx, fun hx ↦ ?_⟩
    obtain ⟨r, hr, w, hw, hrw⟩ := exists_add_of_isCompl hComp (⟨x, hx⟩ : W)
    rw [show x = (r : V) + (w : V) from congrArg Subtype.val hrw.symm]
    exact Submodule.add_mem_sup hr ⟨w, hw, rfl⟩
  · exact disjoint_of_mem_eq_zero fun x hxR ⟨w, hw, hwx⟩ ↦ by
      subst hwx; simp [Submodule.disjoint_def.mp hComp.disjoint w hxR hw]

private lemma negInertiaIndex_top_eq_of_le_orthogonal [FiniteDimensional ℝ V]
    {Q : BilinForm ℝ V} (hQ : Q.IsSymm) {R : Submodule ℝ V} (hR : R ≤ Q.orthogonal R) :
    (Q.negInertiaIndex ⊤ : ℤ) =
      (Q.negInertiaIndex (Q.orthogonal R) : ℤ) + (Module.finrank ℝ R : ℤ) -
        (Module.finrank ℝ ↥(R ⊓ LinearMap.ker Q) : ℤ) := by
  let K : Submodule ℝ V := LinearMap.ker Q; let K₀ : Submodule ℝ V := R ⊓ K
  obtain ⟨R₂, hR₂_le, hR_decomp, hR_disj⟩ := exists_compl_map_subtype K₀ inf_le_left
  have hKR₂_disj : Disjoint K R₂ := disjoint_of_mem_eq_zero fun x hxK hxR₂ ↦
    Submodule.disjoint_def.mp hR_disj x ⟨hR₂_le hxR₂, hxK⟩ hxR₂
  obtain ⟨U', hCompKU⟩ := Submodule.exists_isCompl (K ⊔ R₂); let U : Submodule ℝ V := R₂ ⊔ U'
  have hCompU : IsCompl K U := ⟨disjoint_of_mem_eq_zero fun x hxK hxU ↦ by
      obtain ⟨r, hr, u, hu, rfl⟩ := Submodule.mem_sup.mp hxU
      have hu0 : u = 0 := Submodule.disjoint_def.mp hCompKU.disjoint u
        (by rw [show u = (r + u) + (-r) by abel]
            exact Submodule.add_mem_sup hxK (R₂.neg_mem hr)) hu
      subst hu0; rw [add_zero] at hxK ⊢; exact Submodule.disjoint_def.mp hKR₂_disj r hxK hr,
    codisjoint_iff.mpr (by rw [← sup_assoc, hCompKU.sup_eq_top])⟩
  have hdimR₂ : Module.finrank ℝ R₂ + Module.finrank ℝ K₀ = Module.finrank ℝ R := by
    have hmod := finrank_sup_of_disjoint hR_disj; rw [hR_decomp] at hmod; omega
  have hOrth_eq : Q.orthogonal R = Q.orthogonal R₂ := by
    refine le_antisymm (Q.orthogonal_le hR₂_le) fun x hx r hr ↦ ?_
    rw [← hR_decomp] at hr; obtain ⟨k, hk, r₂, hr₂, rfl⟩ := Submodule.mem_sup.mp hr
    rw [map_add, LinearMap.add_apply, hx r₂ hr₂, add_zero]
    simpa [hQ.eq k x] using DFunLike.congr_fun hk.2 x
  have hK_le_orth : K ≤ Q.orthogonal R₂ := fun k hk r₂ _ ↦ by
    rw [hQ.eq r₂ k]; exact DFunLike.congr_fun hk r₂
  have hOrth_mod : Q.orthogonal R₂ = K ⊔ (Q.orthogonal R₂ ⊓ U) := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ sup_le hK_le_orth inf_le_left hx⟩
    obtain ⟨k, hk, u, hu, rfl⟩ := exists_add_of_isCompl hCompU x; exact Submodule.add_mem_sup hk
      ⟨by rw [← add_sub_cancel_left k u]; exact (Q.orthogonal R₂).sub_mem hx (hK_le_orth hk), hu⟩
  have hKerOrtho : Q.IsSubmoduleOrtho U K :=
    hQ.isSubmoduleOrtho_of_left fun _ _ k hk ↦ by rw [hQ.eq]; exact DFunLike.congr_fun hk _
  have hQ_top : Q.negInertiaIndex ⊤ = Q.negInertiaIndex U :=
    negInertiaIndex_eq_of_isCompl_of_forall_self_eq_zero le_top le_top hCompU.disjoint.symm
      (by rw [sup_comm]; exact hCompU.sup_eq_top) hKerOrtho fun k hk ↦ DFunLike.congr_fun hk k
  have hQ_orth :
      Q.negInertiaIndex (Q.orthogonal R) = Q.negInertiaIndex (Q.orthogonal R₂ ⊓ U) := by
    rw [hOrth_eq]; exact negInertiaIndex_eq_of_isCompl_of_forall_self_eq_zero inf_le_left hK_le_orth
      (hCompU.disjoint.symm.mono inf_le_right le_rfl) (by rw [sup_comm]; exact hOrth_mod.symm)
      ⟨fun a ha b hb ↦ hKerOrtho.1 a ha.2 b hb, fun b hb a ha ↦ hKerOrtho.2 b hb a ha.2⟩
      fun k hk ↦ DFunLike.congr_fun hk k
  let Q₂ : BilinForm ℝ U := Q.restrict U; have hQ₂ : Q₂.IsSymm := hQ.restrict U
  have hQ₂_nd : Q₂.Nondegenerate := Q.nondegenerate_restrict_of_disjoint_orthogonal hQ.isRefl
      (disjoint_of_mem_eq_zero fun u huU huO ↦ by
      have huK : u ∈ LinearMap.ker Q := by
        ext v; obtain ⟨k, hk, y, hy, rfl⟩ := exists_add_of_isCompl hCompU v
        simp only [map_add, LinearMap.zero_apply]
        rw [hQ.eq u k, DFunLike.congr_fun hk u, hQ.eq u y, huO y hy, LinearMap.zero_apply, add_zero]
      exact Submodule.disjoint_def.mp hCompU.disjoint u huK huU)
  let R₂U : Submodule ℝ U := R₂.comap U.subtype; have hR₂_le_U : R₂ ≤ U := le_sup_left
  have hOrth_R₂U_map : (Q₂.orthogonal R₂U).map U.subtype = Q.orthogonal R₂ ⊓ U := by
    ext x; simp only [Submodule.mem_map, Submodule.mem_inf, mem_orthogonal_iff]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ ⟨fun r hr ↦ hu ⟨r, hR₂_le_U hr⟩ hr, u.property⟩,
      fun ⟨hxO, hxU⟩ ↦ ⟨⟨x, hxU⟩, fun ru hru ↦ hxO ru.val hru, rfl⟩⟩
  have hR₂U_iso : R₂U ≤ Q₂.orthogonal R₂U := fun _ hru _ hru' ↦ hR (hR₂_le hru) _ (hR₂_le hru')
  obtain ⟨Z', hZ'_le, hRZ_sup, hRZ_disj⟩ := exists_compl_map_subtype R₂U hR₂U_iso
  have hZ'_nd : Disjoint Z' (Q₂.orthogonal Z') := disjoint_of_mem_eq_zero fun z hzZ hzOZ ↦ by
    have hz_orth_all : z ∈ Q₂.orthogonal (Q₂.orthogonal R₂U) := by
      rw [← hRZ_sup]; intro w hw; obtain ⟨r, hr, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add, LinearMap.add_apply, hZ'_le hzZ r hr, zero_add]; exact hzOZ y hy
    rw [Q₂.orthogonal_orthogonal hQ₂_nd hQ₂.isRefl R₂U] at hz_orth_all
    exact Submodule.disjoint_def.mp hRZ_disj z hz_orth_all hzZ
  let H₀ : Submodule ℝ U := Q₂.orthogonal Z'
  have hComplH : IsCompl Z' H₀ := isCompl_orthogonal_of_disjoint hQ₂_nd Z' hZ'_nd
  have hQ₂_split : Q₂.negInertiaIndex ⊤ = Q₂.negInertiaIndex Z' + Q₂.negInertiaIndex H₀ :=
    negInertiaIndex_top_eq_add_of_isCompl_of_ortho hQ₂ hComplH
      (hQ₂.isSubmoduleOrtho_of_left fun a ha _ hb ↦ hb a ha)
  have hQ₂_orthR : Q₂.negInertiaIndex (Q₂.orthogonal R₂U) = Q₂.negInertiaIndex Z' :=
    negInertiaIndex_eq_of_isCompl_of_forall_self_eq_zero (hRZ_sup ▸ le_sup_right)
      (hRZ_sup ▸ le_sup_left) hRZ_disj.symm (by rw [sup_comm]; exact hRZ_sup)
      (hQ₂.isSubmoduleOrtho_of_left fun a ha _ hb ↦ hZ'_le hb a ha).symm
      fun r hr ↦ hR₂U_iso hr r hr
  let L : Submodule ℝ H₀ := R₂U.comap H₀.subtype
  have hdimL : Module.finrank ℝ L = Module.finrank ℝ R₂U :=
    finrank_comap_subtype_of_le fun r hr z hz ↦ by rw [hQ₂.eq z r]; exact hZ'_le hz r hr
  have hdimH : Module.finrank ℝ H₀ = 2 * Module.finrank ℝ L := by
    have h1 := finrank_sup_of_disjoint hRZ_disj; rw [hRZ_sup] at h1
    have h2 := Q₂.finrank_orthogonal hQ₂_nd R₂U; have h3 := Q₂.finrank_orthogonal hQ₂_nd Z'
    have h4 := Submodule.finrank_le R₂U; have h5 := Submodule.finrank_le Z'
    rw [hdimL]; dsimp only [H₀]; omega
  have hQH_nd : (Q₂.restrict H₀).Nondegenerate := Q₂.nondegenerate_restrict_of_disjoint_orthogonal
    hQ₂.isRefl (by rw [Q₂.orthogonal_orthogonal hQ₂_nd hQ₂.isRefl Z']; exact hZ'_nd.symm)
  have hL_iso : L ≤ (Q₂.restrict H₀).orthogonal L := fun x hx y hy ↦ by
    simp only [Q₂, restrict_apply, LinearMap.domRestrict_apply]; rw [hQ.eq]; exact hR₂U_iso hy _ hx
  have hQ₂_H : Q₂.negInertiaIndex H₀ = Module.finrank ℝ L := by
    rw [← negInertiaIndex_restrict_top]
    have hle_for (S : BilinForm ℝ H₀) (hS0 : ∀ x ∈ L, S x x = 0) :
        S.negInertiaIndex ⊤ ≤ Module.finrank ℝ L :=
      S.negInertiaIndex_le_of_forall_le (Module.finrank ℝ L) fun N _ _ hN_neg ↦ by
        have hDisj : Disjoint N L := disjoint_of_mem_eq_zero fun x hxN hxL ↦ by
          by_contra hne; have hlt := hN_neg x hxN hne; rw [hS0 x hxL] at hlt; exact lt_irrefl 0 hlt
        have h1 := finrank_sup_of_disjoint hDisj; have h2 := Submodule.finrank_le (N ⊔ L); omega
    have hpos_le := hle_for (Q₂.restrict H₀) fun x hx ↦ hL_iso hx x hx
    have hneg_le := hle_for (-(Q₂.restrict H₀)) fun x hx ↦ by
      dsimp only [LinearMap.neg_apply]; rw [hL_iso hx x hx, neg_zero]
    have hSyl := negInertiaIndex_add_neg_add_finrank_ker (hQ₂.restrict H₀)
    rw [hQH_nd.ker_eq_bot, finrank_bot, add_zero, hdimH] at hSyl; omega
  have htop_eq : Q.negInertiaIndex ⊤ = Q₂.negInertiaIndex ⊤ := by
    rw [hQ_top, ← negInertiaIndex_restrict_top]
  have horth_eq :
      Q.negInertiaIndex (Q.orthogonal R) = Q₂.negInertiaIndex (Q₂.orthogonal R₂U) := by
    rw [hQ_orth, ← hOrth_R₂U_map, ← negInertiaIndex_restrict_top,
      ← negInertiaIndex_restrict_map_subtype Q U (Q₂.orthogonal R₂U), negInertiaIndex_restrict_top]
  have hdimR_eq :
      Module.finrank ℝ L + Module.finrank ℝ ↥(R ⊓ LinearMap.ker Q) = Module.finrank ℝ R := by
    rw [hdimL, finrank_comap_subtype_of_le hR₂_le_U, hdimR₂]
  zify [htop_eq, horth_eq, hQ₂_split, hQ₂_orthR, hQ₂_H, ← hdimR_eq]; ring

/-- **Ballmann--Thorbergsson--Ziller finite-dimensional inertia restriction formula.**
For a symmetric bilinear form `Q` on a finite-dimensional real vector space `V` and any subspace
`W ≤ V`, the difference between the negative inertia index of `Q` on `V` and on `W` equals the
negative inertia index of `Q` restricted to `W^{\perp_Q}` plus `dim(W ∩ W^{\perp_Q}) -
dim(W ∩ ker Q)`. -/
theorem negInertiaIndex_sub_restrict_eq [FiniteDimensional ℝ V] {Q : BilinForm ℝ V}
    (hQ : Q.IsSymm) (W : Submodule ℝ V) :
    (Q.negInertiaIndex ⊤ : ℤ) - ((Q.restrict W).negInertiaIndex ⊤ : ℤ) =
      ((Q.restrict (Q.orthogonal W)).negInertiaIndex ⊤ : ℤ) +
        (Module.finrank ℝ ↥(W ⊓ Q.orthogonal W) : ℤ) -
        (Module.finrank ℝ ↥(W ⊓ LinearMap.ker Q) : ℤ) := by
  let R : Submodule ℝ V := W ⊓ Q.orthogonal W
  obtain ⟨W₀, hW₀_le, hRW₀_sup, hRW₀_disj⟩ := exists_compl_map_subtype R inf_le_left
  have hW_inertia : Q.negInertiaIndex W = Q.negInertiaIndex W₀ :=
    negInertiaIndex_eq_of_isCompl_of_forall_self_eq_zero hW₀_le inf_le_left hRW₀_disj.symm
      (by rw [sup_comm]; exact hRW₀_sup)
      (hQ.isSubmoduleOrtho_of_left fun a ha _ hb ↦ Q.orthogonal_le hW₀_le hb.2 a ha)
      fun r hr ↦ hr.2 r hr.1
  let V₁ : Submodule ℝ V := Q.orthogonal W₀
  have hW₀_nd : Disjoint W₀ V₁ := disjoint_of_mem_eq_zero fun x hxW₀ hxV₁ ↦ by
    have hxOW : x ∈ Q.orthogonal W := by
      rw [← hRW₀_sup]; intro w hw; obtain ⟨r, hr, w₀, hw₀, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add, LinearMap.add_apply, hQ.eq r x, hr.2 x (hW₀_le hxW₀), zero_add]
      exact hxV₁ w₀ hw₀
    exact Submodule.disjoint_def.mp hRW₀_disj x ⟨hW₀_le hxW₀, hxOW⟩ hxW₀
  have hComplV₁ : IsCompl W₀ V₁ := ⟨hW₀_nd, codisjoint_iff.mpr (eq_top_iff.mpr fun _ _ ↦ by
    have hkerW₀ : W₀ ⊓ LinearMap.ker Q = ⊥ := (Submodule.eq_bot_iff _).mpr fun z ⟨hzW₀, hzK⟩ ↦
      Submodule.disjoint_def.mp hW₀_nd z hzW₀ fun w₀ _ ↦ by
        rw [hQ.eq w₀ z]; exact DFunLike.congr_fun hzK w₀
    have h := Q.finrank_add_finrank_orthogonal' W₀; rw [hkerW₀, finrank_bot, add_zero] at h
    have h1 := finrank_sup_of_disjoint hW₀_nd; have h2 := Submodule.finrank_le (W₀ ⊔ V₁)
    rw [Submodule.eq_of_le_of_finrank_eq (le_top : W₀ ⊔ V₁ ≤ ⊤)
      (by rw [finrank_top]; dsimp only [V₁] at *; omega)]; trivial)⟩
  have hV_split : Q.negInertiaIndex ⊤ = Q.negInertiaIndex W₀ + Q.negInertiaIndex V₁ :=
    negInertiaIndex_top_eq_add_of_isCompl_of_ortho hQ hComplV₁
      (hQ.isSubmoduleOrtho_of_left fun a ha _ hb ↦ hb a ha)
  let Q₁ : BilinForm ℝ V₁ := Q.restrict V₁; have hQ₁ : Q₁.IsSymm := hQ.restrict V₁
  have hR_le_V₁ : R ≤ V₁ := inf_le_right.trans (Q.orthogonal_le hW₀_le)
  let R₁ : Submodule ℝ V₁ := R.comap V₁.subtype
  have hR₁_iso : R₁ ≤ Q₁.orthogonal R₁ := fun r hr r' hr' ↦ by
    simp only [Q₁, restrict_apply, LinearMap.domRestrict_apply]; rw [hQ.eq]; exact hr'.2 r.val hr.1
  have hOrth_R₁_map : (Q₁.orthogonal R₁).map V₁.subtype = Q.orthogonal W := by
    ext x; simp only [Submodule.mem_map, mem_orthogonal_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨v₁, hv₁, rfl⟩; rw [← hRW₀_sup]; intro w hw
      obtain ⟨r, hr, w₀, hw₀, rfl⟩ := Submodule.mem_sup.mp hw
      change Q (r + w₀) v₁.val = 0
      rw [map_add, LinearMap.add_apply, v₁.property w₀ hw₀, add_zero]
      exact hv₁ ⟨r, hR_le_V₁ hr⟩ hr
    · intro hxOW; exact ⟨⟨x, Q.orthogonal_le hW₀_le hxOW⟩, fun r₁ hr₁ ↦ hxOW r₁.val hr₁.1, rfl⟩
  have hKer_R₁_map : (R₁ ⊓ LinearMap.ker Q₁).map V₁.subtype = W ⊓ LinearMap.ker Q := by
    ext x; simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.ext_iff,
      LinearMap.zero_apply]; refine ⟨?_, ?_⟩
    · rintro ⟨v₁, ⟨hv₁R, hv₁K⟩, rfl⟩; refine ⟨hv₁R.1, fun y ↦ ?_⟩
      obtain ⟨w₀, hw₀, u₁, hu₁, rfl⟩ := exists_add_of_isCompl hComplV₁ y
      change Q v₁.val (w₀ + u₁) = 0
      rw [map_add, hQ.eq v₁.val w₀, v₁.property w₀ hw₀, zero_add]
      exact hv₁K ⟨u₁, hu₁⟩
    · rintro ⟨hxW, hxK⟩
      have hxR : x ∈ R := ⟨hxW, fun w _ ↦ by rw [hQ.eq w x]; exact hxK w⟩
      exact ⟨⟨x, hR_le_V₁ hxR⟩, ⟨hxR, fun u₁ ↦ hxK u₁.val⟩, rfl⟩
  have hQ₁_iso := negInertiaIndex_top_eq_of_le_orthogonal hQ₁ hR₁_iso
  rw [negInertiaIndex_restrict_top] at hQ₁_iso; have hQ₁_orth :
      Q₁.negInertiaIndex (Q₁.orthogonal R₁) = (Q.restrict (Q.orthogonal W)).negInertiaIndex ⊤ := by
    rw [← negInertiaIndex_restrict_top Q₁ (Q₁.orthogonal R₁),
      negInertiaIndex_restrict_map_subtype Q V₁ (Q₁.orthogonal R₁), hOrth_R₁_map]
  rw [hQ₁_orth, negInertiaIndex_restrict_top,
    ← Submodule.finrank_map_subtype_eq V₁ (R₁ ⊓ LinearMap.ker Q₁),
    hKer_R₁_map, finrank_comap_subtype_of_le hR_le_V₁] at hQ₁_iso
  rw [negInertiaIndex_restrict_top, hW_inertia, hV_split, negInertiaIndex_restrict_top]
  dsimp only [R] at hQ₁_iso; zify [hQ₁_iso]; ring

end FiniteDimRestriction

end LinearMap.BilinForm

namespace ContinuousLinearMap

section FiniteDimHilbertRestriction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Equivalence between `A.negInertia.toNat` and `A.innerBilinForm.negInertiaIndex ⊤` on any
finite-dimensional real inner product space `H`. -/
lemma negInertia_toNat_eq_innerBilinForm_negInertiaIndex (A : H →L[ℝ] H) :
    A.negInertia.toNat = A.innerBilinForm.negInertiaIndex ⊤ := by
  have hcast : A.negInertia = (A.innerBilinForm.negInertiaIndex ⊤ : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · rw [negInertia_eq_iSup, LinearMap.BilinForm.negInertiaIndex_def]
      exact iSup₂_le fun V _ ↦ iSup_le fun hNeg ↦ Nat.cast_le.mpr
        (A.innerBilinForm.finrank_le_negInertiaIndex
          (A.innerBilinForm.negDefDims_bddAbove_of_finite ⊤)
          (le_top : V ≤ (⊤ : Submodule ℝ H)) hNeg)
    · obtain ⟨W, _, _, hNeg, hdim⟩ := Nat.sSup_mem
        (A.innerBilinForm.negDefDims_nonempty ⊤) (A.innerBilinForm.negDefDims_bddAbove_of_finite ⊤)
      rw [← LinearMap.BilinForm.negInertiaIndex_def] at hdim; rw [← hdim]
      exact le_negInertia_of_isNegDefOn inferInstance hNeg
  rw [hcast, ENat.toNat_natCast]

/-- **Ballmann--Thorbergsson--Ziller finite-dimensional inertia restriction on Hilbert spaces.**
For a symmetric continuous bilinear form `Q` on a finite-dimensional real inner product space `H`
and any subspace `W ≤ H`, the negative inertia difference between `Q` and `Q|_W` equals the
negative inertia of `Q|_{W^{\perp_Q}}` plus `dim(W ∩ W^{\perp_Q}) - dim(W ∩ ker Q)`. -/
theorem negInertia_sub_restrictBilin_eq {Q : H →L[ℝ] H →L[ℝ] ℝ}
    (hQ : Q.toBilinForm.IsSymm) (W : Submodule ℝ H) :
    (Q.rieszOp.negInertia.toNat : ℤ) - ((Q.restrictBilin W).rieszOp.negInertia.toNat : ℤ) =
      ((Q.restrictBilin (Q.toBilinForm.orthogonal W)).rieszOp.negInertia.toNat : ℤ) +
        (Module.finrank ℝ ↥(W ⊓ Q.toBilinForm.orthogonal W) : ℤ) -
        (Module.finrank ℝ ↥(W ⊓ LinearMap.ker Q.toBilinForm) : ℤ) := by
  have h1 : Q.rieszOp.innerBilinForm = Q.toBilinForm := by
    ext x y; rw [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left]; exact hQ.eq y x
  have h2 (U : Submodule ℝ H) :
      (Q.restrictBilin U).rieszOp.innerBilinForm = Q.toBilinForm.restrict U := by
    ext u v; rw [innerBilinForm_apply, real_inner_comm, inner_rieszOp_left, restrictBilin_apply]
    exact hQ.eq v.val u.val
  rw [negInertia_toNat_eq_innerBilinForm_negInertiaIndex, h1,
    negInertia_toNat_eq_innerBilinForm_negInertiaIndex, h2,
    negInertia_toNat_eq_innerBilinForm_negInertiaIndex, h2]
  exact LinearMap.BilinForm.negInertiaIndex_sub_restrict_eq hQ W

end FiniteDimHilbertRestriction

end ContinuousLinearMap
