/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TracialAFD

import PaperLib.Analysis.OperatorAlgebraClassification.TracialSlice

/-!
# Approximate Finite-Dimensionality of Finite Tracial and Semifinite Injective Algebras

This module proves approximate finite-dimensionality (`VonNeumannAlgebra.IsAFD`) for separable
injective von Neumann algebras admitting a faithful ultraweak-norm-limit tracial state:
* `VonNeumannAlgebra.IsAFD.of_finite_tracial_no_abelian`
* `VonNeumannAlgebra.IsAFD.of_finite_tracial`
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section TracialRefinement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma blockUnitInr_diag_trace {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (D : MatrixBundle M) (f : D.ι) (l : Fin D.L) (hrem : D.rem f l ≠ 0)
    (r : Fin (D.blockSize (Sum.inr ⟨(f, l), hrem⟩))) :
    (τ (D.blockUnit (Sum.inr ⟨(f, l), hrem⟩) r r)).re = (τ (D.rem f l)).re := by
  let r' : Fin (D.k l) := ⟨r.val, r.isLt⟩
  have hr_eq : D.blockUnit (Sum.inr ⟨(f, l), hrem⟩) r r = D.blockUnitInr f l r' r' := rfl
  rw [hr_eq]
  rw [MatrixBundle.blockUnitInr_def]
  rw [hτ.map_mul_comm _ (D.e l ⟨0, D.hk l⟩ r'), ← mul_assoc, D.he_mul, ite_eq_left rfl]
  change (τ (D.e0 l * D.rem f l)).re = _
  rw [(D.e0_mul_rem f l).1]

private noncomputable def matrixBundleProj (D : MatrixBundle M) : M :=
  ∑ f : D.ι, ∑ l' : Fin (D.L' f),
    ∑ r' : Fin (D.blockSize (Sum.inl ⟨f, l'⟩)), D.blockUnit (Sum.inl ⟨f, l'⟩) r' r'

private lemma matrixBundle_proj_inl (D : MatrixBundle M) :
    IsStarProjection (matrixBundleProj D) := by
  dsimp only [matrixBundleProj]
  let J1 := (f : D.ι) × Fin (D.L' f)
  let J := (b : J1) × Fin (D.blockSize (Sum.inl b))
  have hP1 : (∑ f : D.ι, ∑ l' : Fin (D.L' f),
      ∑ r' : Fin (D.blockSize (Sum.inl ⟨f, l'⟩)),
        D.blockUnit (Sum.inl ⟨f, l'⟩) r' r') =
      ∑ b : J1, ∑ r' : Fin (D.blockSize (Sum.inl b)),
        D.blockUnit (Sum.inl b) r' r' :=
    (Fintype.sum_sigma (fun b : J1 ↦
      ∑ r' : Fin (D.blockSize (Sum.inl b)), D.blockUnit (Sum.inl b) r' r')).symm
  have hP2 : (∑ b : J1, ∑ r' : Fin (D.blockSize (Sum.inl b)),
      D.blockUnit (Sum.inl b) r' r') =
      ∑ z : J, D.blockUnit (Sum.inl z.1) z.2 z.2 :=
    (Fintype.sum_sigma (fun z : J ↦ D.blockUnit (Sum.inl z.1) z.2 z.2)).symm
  rw [hP1, hP2]
  refine isStarProjection_finset_sum Finset.univ
    (fun z : J ↦ D.blockUnit (Sum.inl z.1) z.2 z.2) ?_ ?_
  · intro z _
    exact ⟨by rw [IsIdempotentElem, D.blockUnit_mul]; simp, D.blockUnit_star _ _ _⟩
  · intro z₁ _ z₂ _ hne
    rcases z₁ with ⟨b₁, r₁⟩; rcases z₂ with ⟨b₂, r₂⟩
    by_cases hb : b₁ = b₂
    · subst hb
      have hr : r₁ ≠ r₂ := fun h ↦ hne (congrArg (Sigma.mk b₁) h)
      rw [D.blockUnit_mul]; simp [hr]
    · exact D.blockUnit_orth (fun h ↦ hb (Sum.inl.inj h)) _ _ _ _

private lemma matrixBundle_proj_eq_u (D : MatrixBundle M) :
    matrixBundleProj D = ∑ f : D.ι, ∑ i : D.I f, D.u f i * star (D.u f i) := by
  dsimp only [matrixBundleProj]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have h1 : ∀ l' : Fin (D.L' f),
      ∑ r' : Fin (D.blockSize (Sum.inl ⟨f, l'⟩)),
        D.blockUnit (Sum.inl ⟨f, l'⟩) r' r' =
      ∑ i : D.I f, ∑ r'' : Fin (D.k' f l'),
        D.u f i * D.e' f l' r'' r'' * star (D.u f i) := fun l' ↦ by
    change ∑ r' : Fin (Fintype.card (D.I f) * D.k' f l'),
      D.blockUnitInl f l' r' r' = _
    simp_rw [MatrixBundle.blockUnitInl_def]
    set eqI := (Fintype.equivFin (D.I f)).symm
    set eqP := (finProdFinEquiv (m := Fintype.card (D.I f)) (n := D.k' f l')).symm
    rw [Equiv.sum_comp eqP (fun pq : Fin (Fintype.card (D.I f)) × Fin (D.k' f l') ↦
      D.u f (eqI pq.1) * D.e' f l' pq.2 pq.2 * star (D.u f (eqI pq.1))),
      Fintype.sum_prod_type]
    exact Equiv.sum_comp eqI (fun i : D.I f ↦ ∑ r'' : Fin (D.k' f l'),
      D.u f i * D.e' f l' r'' r'' * star (D.u f i))
  calc ∑ l' : Fin (D.L' f), ∑ r' : Fin (D.blockSize (Sum.inl ⟨f, l'⟩)),
          D.blockUnit (Sum.inl ⟨f, l'⟩) r' r'
      = ∑ l' : Fin (D.L' f), ∑ i : D.I f, ∑ r'' : Fin (D.k' f l'),
          D.u f i * D.e' f l' r'' r'' * star (D.u f i) :=
          Finset.sum_congr rfl fun l' _ ↦ h1 l'
    _ = ∑ i : D.I f, D.u f i * (∑ l' : Fin (D.L' f), ∑ r'' : Fin (D.k' f l'),
          D.e' f l' r'' r'') * star (D.u f i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : D.I f, D.u f i * D.g₀ f * star (D.u f i) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [D.he'_sum f]
    _ = ∑ i : D.I f, D.u f i * star (D.u f i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [(D.u_mul_props f i).2.2.1]

private lemma matrixBundle_pxp_eq (D : MatrixBundle M)
    (hwg : ∀ f : D.ι, D.w f * D.g₀ f = D.g₀ f) (x : M) :
    matrixBundleProj D * x * matrixBundleProj D =
    ∑ f : D.ι, ∑ i₁ : D.I f, ∑ i₂ : D.I f,
      D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂) * star (D.u f i₂) := by
  have hu_w : ∀ (f : D.ι) (i : D.I f), D.u f i * D.w f = D.u f i := fun f i ↦ by
    calc D.u f i * D.w f = (D.u f i * D.g₀ f) * D.w f := by rw [(D.u_mul_props f i).2.2.1]
      _ = D.u f i * (D.w f * D.g₀ f) := by
          rw [mul_assoc, ((D.hw_cent f).2 (D.g₀ f)).symm]
      _ = D.u f i * D.g₀ f := by rw [hwg f]
      _ = D.u f i := (D.u_mul_props f i).2.2.1
  rw [matrixBundle_proj_eq_u D, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single f₁]
  · simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  · intro f₂ _ hf
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
    calc (D.u f₁ i₁ * star (D.u f₁ i₁)) * x * (D.u f₂ i₂ * star (D.u f₂ i₂))
        = ((D.u f₁ i₁ * D.w f₁) * star (D.u f₁ i₁)) * x *
            ((D.u f₂ i₂ * D.w f₂) * star (D.u f₂ i₂)) := by rw [hu_w f₁ i₁, hu_w f₂ i₂]
      _ = D.w f₁ * (D.u f₁ i₁ * star (D.u f₁ i₁) * x) *
            (D.w f₂ * (D.u f₂ i₂ * star (D.u f₂ i₂))) := by
            rw [(D.hw_cent f₁).2 (D.u f₁ i₁), (D.hw_cent f₂).2 (D.u f₂ i₂)]
            simp only [mul_assoc]
      _ = (D.w f₁ * D.w f₂) *
            ((D.u f₁ i₁ * star (D.u f₁ i₁) * x) * (D.u f₂ i₂ * star (D.u f₂ i₂))) := by
            have h2 : (D.u f₁ i₁ * star (D.u f₁ i₁) * x) * D.w f₂ =
                D.w f₂ * (D.u f₁ i₁ * star (D.u f₁ i₁) * x) := (D.hw_cent f₂).2 _
            calc D.w f₁ * (D.u f₁ i₁ * star (D.u f₁ i₁) * x) *
                    (D.w f₂ * (D.u f₂ i₂ * star (D.u f₂ i₂)))
                = D.w f₁ * ((D.u f₁ i₁ * star (D.u f₁ i₁) * x) * D.w f₂) *
                    (D.u f₂ i₂ * star (D.u f₂ i₂)) := by simp only [mul_assoc]
              _ = D.w f₁ * (D.w f₂ * (D.u f₁ i₁ * star (D.u f₁ i₁) * x)) *
                    (D.u f₂ i₂ * star (D.u f₂ i₂)) := by rw [h2]
              _ = (D.w f₁ * D.w f₂) *
                    ((D.u f₁ i₁ * star (D.u f₁ i₁) * x) *
                      (D.u f₂ i₂ * star (D.u f₂ i₂))) := by simp only [mul_assoc]
      _ = 0 := by rw [D.hw_orth f₁ f₂ hf.symm, zero_mul]
  · intro hf₁; exact absurd (Finset.mem_univ f₁) hf₁

private lemma stage_unit_mem {τ : M →ₚ[ℂ] ℂ} (S' : MatrixSumStage M τ)
    (l : Fin S'.L) (r s : Fin (S'.k l)) : S'.e l r s ∈ S'.subalgM := by
  refine ⟨fun l' r' s' ↦
    if h : l' = l then if r' = h ▸ r ∧ s' = h ▸ s then 1 else 0 else 0, ?_⟩
  rw [MatrixSumStage.eval_def]
  rw [Finset.sum_eq_single l]
  · simp only [↓reduceDIte]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro w' _ hw'; simp [hw']
      · intro hs'; exact absurd (Finset.mem_univ s) hs'
    · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ht']
    · intro hr'; exact absurd (Finset.mem_univ r) hr'
  · intro l'' _ hl''
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [hl'', ↓reduceDIte, zero_smul]
  · intro hl; exact absurd (Finset.mem_univ l) hl

private lemma blockUnit_diag_trace_pos {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hfaith : τ.IsFaithful) (D : MatrixBundle M)
    (hdiag' : ∀ (f : D.ι) (l' : Fin (D.L' f)) (r' : Fin (D.k' f l')),
      0 < (τ (D.e' f l' r' r')).re)
    (b : D.Block) (r : Fin (D.blockSize b)) :
    0 < (τ (D.blockUnit b r r)).re := by
  rcases b with ⟨f, l'⟩ | ⟨⟨f, l₀⟩, hrem⟩
  · change Fin (Fintype.card (D.I f) * D.k' f l') at r
    dsimp only [MatrixBundle.blockUnit_inl]; rw [MatrixBundle.blockUnitInl_def]; dsimp only
    set eqI := (Fintype.equivFin (D.I f)).symm
    set eqP := (finProdFinEquiv (m := Fintype.card (D.I f)) (n := D.k' f l')).symm
    set i := eqI (eqP r).1; set r' := (eqP r).2
    have hg_mul : D.g₀ f * D.e' f l' r' r' = D.e' f l' r' r' :=
      (sum_mul_unit_eq (D.he'_mul f) (D.he'_orth f) (D.he'_sum f) l' r' r').1
    have htr : τ (D.u f i * D.e' f l' r' r' * star (D.u f i)) = τ (D.e' f l' r' r') := by
      rw [hτ.map_mul_comm _ (star (D.u f i)), ← mul_assoc, D.star_u_mul_u,
        ite_eq_left rfl, hg_mul]
    rw [htr]; exact hdiag' f l' r'
  · rw [blockUnitInr_diag_trace hτ D f l₀ hrem]
    have hp := D.rem_isStarProjection f l₀
    have hre_nn := (positiveLinearMap_map_proj_nonneg_im_zero τ hp).1
    have him := (positiveLinearMap_map_proj_nonneg_im_zero τ hp).2
    have hne0 : (τ (D.rem f l₀)).re ≠ 0 := fun h0 ↦ hrem <| hfaith (D.rem f l₀) <| by
      rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
      exact Complex.ext h0 him
    exact lt_of_le_of_ne hre_nn hne0.symm

private lemma matrixBundle_rem_norm {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (D : MatrixBundle M) {K : ℕ}
    (hrem_bd : ∑ f : D.ι, ∑ l : Fin D.L, (D.k l : ℝ) * (τ (D.rem f l)).re ≤
      ((∑ l : Fin D.L, D.k l : ℕ) : ℝ) / K) :
    ‖τ.toGNS (1 - matrixBundleProj D)‖ ≤
      Real.sqrt (((∑ l : Fin D.L, D.k l : ℕ) : ℝ) / K) := by
  have hP_proj : IsStarProjection (matrixBundleProj D) := matrixBundle_proj_inl D
  have h1_sub_P : 1 - matrixBundleProj D =
      ∑ x : { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 },
        ∑ r : Fin (D.blockSize (Sum.inr x)), D.blockUnit (Sum.inr x) r r := by
    have hsum1 := D.blockUnit_sum
    rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hsum1
    change matrixBundleProj D +
      ∑ x : { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 },
        ∑ r : Fin (D.blockSize (Sum.inr x)), D.blockUnit (Sum.inr x) r r = 1 at hsum1
    exact sub_eq_of_eq_add' hsum1.symm
  have hsq : ‖τ.toGNS (1 - matrixBundleProj D)‖ ^ 2 ≤
      ((∑ l : Fin D.L, D.k l : ℕ) : ℝ) / K := by
    rw [norm_toGNS_sq_eq_re, hP_proj.one_sub.isSelfAdjoint.star_eq,
      hP_proj.one_sub.isIdempotentElem.eq, h1_sub_P, map_sum, Complex.re_sum]
    have hterm : ∀ x : { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 },
        (τ (∑ r : Fin (D.blockSize (Sum.inr x)),
          D.blockUnit (Sum.inr x) r r)).re =
        (D.k x.val.2 : ℝ) * (τ (D.rem x.val.1 x.val.2)).re := fun ⟨⟨f, l⟩, hx⟩ ↦ by
      rw [map_sum, Complex.re_sum]
      simp_rw [blockUnitInr_diag_trace hτ D f l hx, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rfl
    simp_rw [hterm]
    let g : D.ι × Fin D.L → ℝ := fun fl ↦ (D.k fl.2 : ℝ) * (τ (D.rem fl.1 fl.2)).re
    have hg_nn : ∀ fl, 0 ≤ g fl := fun fl ↦
      mul_nonneg (Nat.cast_nonneg _)
        (positiveLinearMap_map_proj_nonneg_im_zero τ (D.rem_isStarProjection fl.1 fl.2)).1
    have hsub : ∑ x : { fl : D.ι × Fin D.L // D.rem fl.1 fl.2 ≠ 0 }, g x.val ≤
        ∑ fl : D.ι × Fin D.L, g fl := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun fl : D.ι × Fin D.L ↦
        D.rem fl.1 fl.2 ≠ 0) (by simp) g]
      exact Finset.sum_le_univ_sum_of_nonneg hg_nn
    refine hsub.trans ?_
    rw [Fintype.sum_prod_type]
    exact hrem_bd
  calc ‖τ.toGNS (1 - matrixBundleProj D)‖
      = Real.sqrt (‖τ.toGNS (1 - matrixBundleProj D)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((∑ l : Fin D.L, D.k l : ℕ) : ℝ) / K) := Real.sqrt_le_sqrt hsq

private lemma matrixBundle_approx_bound {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (D : MatrixBundle M) (f₀ : D.ι)
    (hI_ne : ∀ f : D.ι, Nonempty (D.I f)) (x : M)
    (a_f : (f : D.ι) → D.I f → D.I f → M)
    (ha_g : ∀ f i₁ i₂,
      D.g₀ f * a_f f i₁ i₂ = a_f f i₁ i₂ ∧ a_f f i₁ i₂ * D.g₀ f = a_f f i₁ i₂)
    {ε : ℝ} (hε : 0 < ε)
    (herr : ∀ f i₁ i₂,
      ‖τ.toGNS (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂)‖ <
        ε / (2 * (Fintype.card D.ι : ℝ) * ((Fintype.card (D.I f) : ℝ) ^ 2)))
    (y : M) (hwg : ∀ f : D.ι, D.w f * D.g₀ f = D.g₀ f)
    (hy : y = ∑ f : D.ι, ∑ i₁ : D.I f, ∑ i₂ : D.I f,
      D.u f i₁ * a_f f i₁ i₂ * star (D.u f i₂)) :
    ‖τ.toGNS (matrixBundleProj D * x * matrixBundleProj D - y)‖ < ε / 2 := by
  have _ := hε
  have hPxP : matrixBundleProj D * x * matrixBundleProj D =
      ∑ f : D.ι, ∑ i₁ : D.I f, ∑ i₂ : D.I f,
        D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂) * star (D.u f i₂) :=
    matrixBundle_pxp_eq D hwg x
  have hdiff_eq : matrixBundleProj D * x * matrixBundleProj D - y =
      ∑ f : D.ι, ∑ i₁ : D.I f, ∑ i₂ : D.I f,
        D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) * star (D.u f i₂) := by
    rw [hPxP, hy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [mul_sub, sub_mul]
  rw [hdiff_eq, map_sum]
  have htri := norm_sum_le (Finset.univ : Finset D.ι) fun f ↦
    ∑ i₁ : D.I f, ∑ i₂ : D.I f,
      τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) * star (D.u f i₂))
  have hterm_lt : ∀ f : D.ι,
      ‖∑ i₁ : D.I f, ∑ i₂ : D.I f,
        τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) *
          star (D.u f i₂))‖ < ε / (2 * (Fintype.card D.ι : ℝ)) := fun f ↦ by
    have _ := hI_ne f
    have hIf_pos : (0 : ℝ) < Fintype.card (D.I f) := Nat.cast_pos.mpr Fintype.card_pos
    have htri_f : ‖∑ i₁ : D.I f, ∑ i₂ : D.I f,
        τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) *
          star (D.u f i₂))‖ ≤
        ∑ i₁ : D.I f, ∑ i₂ : D.I f,
          ‖τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) *
            star (D.u f i₂))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i₁ _ ↦ norm_sum_le _ _)
    have hbound : ∀ i₁ i₂ : D.I f,
        ‖τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) *
          star (D.u f i₂))‖ <
        ε / (2 * (Fintype.card D.ι : ℝ) * ((Fintype.card (D.I f) : ℝ) ^ 2)) := fun i₁ i₂ ↦ by
      have hu1 : D.g₀ f * star (D.u f i₁) = star (D.u f i₁) := by
        have hst := congrArg star (D.u_mul_props f i₁).2.2.1
        rwa [star_mul, (D.hg₀_p f).isSelfAdjoint.star_eq] at hst
      have hu2 : D.u f i₂ * D.g₀ f = D.u f i₂ := (D.u_mul_props f i₂).2.2.1
      have hg1 : D.g₀ f * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) =
          star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂ := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, hu1, (ha_g f i₁ i₂).1]
      have hg2 : (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) * D.g₀ f =
          star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂ := by
        rw [sub_mul, mul_assoc, hu2, (ha_g f i₁ i₂).2]
      have hnorm_eq := norm_toGNS_partialIso_sandwich_eq hτ (D.hg₀_p f)
        (by simpa using D.star_u_mul_u f i₁ i₁)
        (by simpa using D.star_u_mul_u f i₂ i₂) hg1 hg2
      rw [hnorm_eq]
      exact herr f i₁ i₂
    have hsum_lt : ∑ i₁ : D.I f, ∑ i₂ : D.I f,
        ‖τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) *
          star (D.u f i₂))‖ <
        ∑ _i₁ : D.I f, ∑ _i₂ : D.I f,
          (ε / (2 * (Fintype.card D.ι : ℝ) * ((Fintype.card (D.I f) : ℝ) ^ 2))) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i₁ _ ↦
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i₂ _ ↦ hbound i₁ i₂
    have hcalc : ∑ _i₁ : D.I f, ∑ _i₂ : D.I f,
        (ε / (2 * (Fintype.card D.ι : ℝ) * ((Fintype.card (D.I f) : ℝ) ^ 2))) =
        ε / (2 * (Fintype.card D.ι : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    exact htri_f.trans_lt (hsum_lt.trans_eq hcalc)
  have hmap_sum : ∀ f : D.ι,
      τ.toGNS (∑ i₁ : D.I f, ∑ i₂ : D.I f,
        D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) * star (D.u f i₂)) =
      ∑ i₁ : D.I f, ∑ i₂ : D.I f,
        τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) * star (D.u f i₂)) :=
    fun f ↦ by simp only [map_sum]
  simp_rw [hmap_sum] at htri ⊢
  calc ‖∑ f : D.ι, ∑ i₁ : D.I f, ∑ i₂ : D.I f,
          τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) *
            star (D.u f i₂))‖
      ≤ ∑ f : D.ι, ‖∑ i₁ : D.I f, ∑ i₂ : D.I f,
          τ.toGNS (D.u f i₁ * (star (D.u f i₁) * x * D.u f i₂ - a_f f i₁ i₂) *
            star (D.u f i₂))‖ := htri
    _ < ∑ _f : D.ι, (ε / (2 * (Fintype.card D.ι : ℝ))) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨f₀⟩) fun f _ ↦ hterm_lt f
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hι_pos : (0 : ℝ) < Fintype.card D.ι :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨f₀⟩)
        field_simp

private lemma matrixBundle_refine_of_data
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (D : MatrixBundle M)
    (hwg : ∀ f : D.ι, D.w f * D.g₀ f = D.g₀ f)
    (hI_ne : ∀ f : D.ι, Nonempty (D.I f))
    (hdiag' : ∀ (f : D.ι) (l' : Fin (D.L' f)) (r' : Fin (D.k' f l')),
      0 < (τ (D.e' f l' r' r')).re)
    (f₀ : D.ι) (hg0_pos : 0 < (τ (D.g₀ f₀)).re)
    {K : ℕ} (hrem_bd : ∑ f : D.ι, ∑ l : Fin D.L, (D.k l : ℝ) * (τ (D.rem f l)).re ≤
      ((∑ l : Fin D.L, D.k l : ℕ) : ℝ) / K)
    {n : ℕ} (x : Fin n → M) {ε : ℝ} (hε : 0 < ε) (X_sum : ℝ)
    (hx_le : ∀ j : Fin n, ‖x j‖ ≤ X_sum) (hX_pos : 0 < X_sum)
    (hsqrt_bd : 2 * X_sum * Real.sqrt (((∑ l : Fin D.L, D.k l : ℕ) : ℝ) / K) < ε / 2)
    (c_coeff : ∀ f : D.ι, Fin n × D.I f × D.I f →
      (l' : Fin (D.L' f)) → Fin (D.k' f l') → Fin (D.k' f l') → ℂ)
    (herr' : ∀ (f : D.ι) (j : Fin n) (i₁ i₂ : D.I f),
      ‖τ.toGNS (star (D.u f i₁) * x j * D.u f i₂ -
        ∑ l' : Fin (D.L' f), ∑ r' : Fin (D.k' f l'), ∑ s' : Fin (D.k' f l'),
          c_coeff f (j, i₁, i₂) l' r' s' • D.e' f l' r' s')‖ <
        ε / (2 * (Fintype.card D.ι : ℝ) * ((Fintype.card (D.I f) : ℝ) ^ 2))) :
    ∃ S' : MatrixSumStage M τ, 0 < S'.L ∧ (∀ l r s, D.e l r s ∈ S'.subalgM) ∧
      ∀ i : Fin n, ∃ y ∈ S'.subalgM, ‖τ.toGNS (x i - y)‖ < ε := by
  have hBlock_ne : Nonempty D.Block := by
    have hL' : 0 < D.L' f₀ := by
      by_contra h0
      have hL0 : D.L' f₀ = 0 := Nat.eq_zero_of_not_pos h0
      have hg0 : D.g₀ f₀ = 0 := by simpa [hL0] using (D.he'_sum f₀).symm
      rw [hg0, map_zero, Complex.zero_re] at hg0_pos
      exact lt_irrefl _ hg0_pos
    exact ⟨Sum.inl ⟨f₀, ⟨0, hL'⟩⟩⟩
  let eqB : Fin (Fintype.card D.Block) ≃ D.Block := (Fintype.equivFin D.Block).symm
  let S' : MatrixSumStage M τ :=
    { L := Fintype.card D.Block
      k := fun l ↦ D.blockSize (eqB l)
      e := fun l r s ↦ D.blockUnit (eqB l) r s
      hk := fun l ↦ D.blockSize_pos (eqB l)
      he_star := fun l r s ↦ D.blockUnit_star (eqB l) r s
      he_mul := fun l r s t z ↦ D.blockUnit_mul (eqB l) r s t z
      he_orth := fun l₁ l₂ hne ↦ D.blockUnit_orth (fun h ↦ hne (eqB.injective h))
      he_sum := by
        rw [Equiv.sum_comp eqB
          (fun b : D.Block ↦ ∑ r : Fin (D.blockSize b), D.blockUnit b r r)]
        exact D.blockUnit_sum
      hdiag_pos := fun l r ↦ blockUnit_diag_trace_pos hτ hfaith D hdiag' (eqB l) r }
  have hblock_mem : ∀ b r' s', D.blockUnit b r' s' ∈ S'.subalgM := fun b r' s' ↦ by
    let lB := eqB.symm b
    have hb_eq : eqB lB = b := Equiv.apply_symm_apply eqB b
    have hunit_stage : ∀ b' (_ : eqB lB = b') r'' s'',
        D.blockUnit b' r'' s'' ∈ S'.subalgM := by
      rintro _ rfl r'' s''
      exact stage_unit_mem S' lB r'' s''
    exact hunit_stage b hb_eq r' s'
  refine ⟨S', Fintype.card_pos, fun l r s ↦ D.orig_unit_in_span S'.subalgM hblock_mem l r s,
    fun j ↦ ?_⟩
  · let P : M := matrixBundleProj D
    have hP_proj : IsStarProjection P := matrixBundle_proj_inl D
    have hrem_norm := matrixBundle_rem_norm hτ D hrem_bd
    have herr_proj : ‖τ.toGNS (x j - P * x j * P)‖ < ε / 2 := by
      have _ := hX_pos
      calc ‖τ.toGNS (x j - P * x j * P)‖
          ≤ 2 * ‖x j‖ * ‖τ.toGNS (1 - P)‖ := norm_toGNS_sub_proj_sandwich_le hτ hP_proj (x j)
        _ ≤ 2 * X_sum * Real.sqrt (((∑ l : Fin D.L, D.k l : ℕ) : ℝ) / K) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hx_le j) (by norm_num)) hrem_norm
              (norm_nonneg _) (by positivity)
        _ < ε / 2 := hsqrt_bd
    let a_f : (f : D.ι) → D.I f → D.I f → M := fun f i₁ i₂ ↦
      ∑ l' : Fin (D.L' f), ∑ r' : Fin (D.k' f l'), ∑ s' : Fin (D.k' f l'),
        c_coeff f (j, i₁, i₂) l' r' s' • D.e' f l' r' s'
    let y : M := ∑ f : D.ι, ∑ i₁ : D.I f, ∑ i₂ : D.I f,
      D.u f i₁ * a_f f i₁ i₂ * star (D.u f i₂)
    refine ⟨y, ?_, ?_⟩
    · refine S'.subalgM.sum_mem fun f _ ↦ S'.subalgM.sum_mem fun i₁ _ ↦
        S'.subalgM.sum_mem fun i₂ _ ↦ ?_
      dsimp only [a_f]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      refine S'.subalgM.sum_mem fun l' _ ↦ S'.subalgM.sum_mem fun r' _ ↦
        S'.subalgM.sum_mem fun s' _ ↦ S'.subalgM.smul_mem ?_ _
      set eqI := Fintype.equivFin (D.I f)
      set eqP := finProdFinEquiv (m := Fintype.card (D.I f)) (n := D.k' f l')
      let idx1 := eqP (eqI i₁, r')
      let idx2 := eqP (eqI i₂, s')
      have hunit : D.blockUnit (Sum.inl ⟨f, l'⟩) idx1 idx2 =
          D.u f i₁ * D.e' f l' r' s' * star (D.u f i₂) := by
        change D.blockUnitInl f l' idx1 idx2 = _
        dsimp only [idx1, idx2]; rw [MatrixBundle.blockUnitInl_def]; dsimp only
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
      rw [← hunit]
      exact hblock_mem (Sum.inl ⟨f, l'⟩) idx1 idx2
    · have ha_g : ∀ f i₁ i₂,
          D.g₀ f * a_f f i₁ i₂ = a_f f i₁ i₂ ∧ a_f f i₁ i₂ * D.g₀ f = a_f f i₁ i₂ :=
        fun f i₁ i₂ ↦ by
        refine ⟨?_, ?_⟩
        · dsimp only [a_f]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [mul_smul_comm,
            (sum_mul_unit_eq (D.he'_mul f) (D.he'_orth f) (D.he'_sum f) l' r' s').1]
        · dsimp only [a_f]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [smul_mul_assoc,
            (sum_mul_unit_eq (D.he'_mul f) (D.he'_orth f) (D.he'_sum f) l' r' s').2]
      have herr_approx : ‖τ.toGNS (P * x j * P - y)‖ < ε / 2 :=
        matrixBundle_approx_bound hτ D f₀ hI_ne (x j) a_f ha_g hε
          (fun f i₁ i₂ ↦ herr' f j i₁ i₂) y hwg rfl
      calc ‖τ.toGNS (x j - y)‖
          = ‖τ.toGNS (x j - P * x j * P) + τ.toGNS (P * x j * P - y)‖ := by
            rw [← map_add]; congr 2; abel
        _ ≤ ‖τ.toGNS (x j - P * x j * P)‖ + ‖τ.toGNS (P * x j * P - y)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add herr_proj herr_approx
        _ = ε := add_halves ε

private lemma corner_approx_gns_bound {τ : M →ₚ[ℂ] ℂ}
    {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (ι : C →⋆ₙₐ[ℂ] M) (τf : C →ₚ[ℂ] ℂ) {c₀ : ℝ}
    (hτf_norm : ∀ d : C, ‖τf.toGNS d‖ ^ 2 = c₀ * ‖τ.toGNS (ι d)‖ ^ 2)
    {g : M} (hg_pos : 0 < (τ g).re) (hc₀_eq : (τ g).re * c₀ = 1)
    {u₁ u₂ x : M} {xf : C} (hxι : ι xf = star u₁ * x * u₂)
    {L' : ℕ} {k' : Fin L' → ℕ} {e'₀ : (l' : Fin L') → Fin (k' l') → Fin (k' l') → C}
    {c_m : (l' : Fin L') → Fin (k' l') → Fin (k' l') → ℂ}
    {δ err_bd : ℝ}
    (herr : ‖τf.toGNS
      (xf - ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'), c_m l' r s • e'₀ l' r s)‖ < δ)
    (hδ_eq : Real.sqrt (τ g).re * δ = err_bd) :
    ‖τ.toGNS (star u₁ * x * u₂ -
      ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'),
        c_m l' r s • ι (e'₀ l' r s))‖ < err_bd := by
  let d_f := xf - ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'), c_m l' r s • e'₀ l' r s
  have hι_d : ι d_f = star u₁ * x * u₂ -
      ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'), c_m l' r s • ι (e'₀ l' r s) := by
    dsimp only [d_f]
    rw [map_sub, hxι]
    congr 1
    rw [map_sum]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ map_smul ι _ _
  have hnorm_gns : ‖τ.toGNS (ι d_f)‖ = Real.sqrt (τ g).re * ‖τf.toGNS d_f‖ := by
    have hsq := hτf_norm d_f
    have hsq' : ‖τ.toGNS (ι d_f)‖ ^ 2 = (Real.sqrt (τ g).re * ‖τf.toGNS d_f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hg_pos.le, hsq, ← mul_assoc, hc₀_eq, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq'
  calc ‖τ.toGNS (star u₁ * x * u₂ -
          ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'), c_m l' r s • ι (e'₀ l' r s))‖
      = ‖τ.toGNS (ι d_f)‖ := congrArg (fun z ↦ ‖τ.toGNS z‖) hι_d.symm
    _ = Real.sqrt (τ g).re * ‖τf.toGNS d_f‖ := hnorm_gns
    _ < Real.sqrt (τ g).re * δ := mul_lt_mul_of_pos_left herr (Real.sqrt_pos.mpr hg_pos)
    _ = err_bd := hδ_eq

private lemma matrixBundle_corner_approx_abstract
    {Hf : Type*} [NormedAddCommGroup Hf] [InnerProductSpace ℂ Hf] [CompleteSpace Hf]
    (Mf : VonNeumannAlgebra Hf) (ιf : Mf →⋆ₙₐ[ℂ] M)
    (hMf_inj : Mf.IsInjective)
    (hMf_noab : ∀ q : Mf, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} {g : M} (hg_pos : 0 < (τ g).re) (hι1 : ιf 1 = g)
    (hτf_tr : (scaledPullbackState τ ιf (inv_pos.mpr hg_pos).le).IsTracialState)
    (hτf_fa : (scaledPullbackState τ ιf (inv_pos.mpr hg_pos).le).IsFaithful)
    (hτf_ul : IsUltraweakNormLimit (scaledPullbackState τ ιf (inv_pos.mpr hg_pos).le))
    {n : ℕ} (x : Fin n → M) {If : Type*} [Finite If] (uf : If → M)
    (xf : Fin n × If × If → Mf)
    (hxι : ∀ j i₁ i₂, ιf (xf (j, i₁, i₂)) = star (uf i₁) * x j * uf i₂)
    {η : ℝ} (hη : 0 < η) :
    ∃ (L' : ℕ) (k' : Fin L' → ℕ) (e' : (l' : Fin L') → Fin (k' l') → Fin (k' l') → M)
      (c : Fin n × If × If → (l' : Fin L') → Fin (k' l') → Fin (k' l') → ℂ),
      (∀ l', 0 < k' l') ∧
      (∀ l' r s, star (e' l' r s) = e' l' s r) ∧
      (∀ l' r s t z, e' l' r s * e' l' t z = if s = t then e' l' r z else 0) ∧
      (∀ l'₁ l'₂, l'₁ ≠ l'₂ → ∀ r s t z, e' l'₁ r s * e' l'₂ t z = 0) ∧
      (∑ l' : Fin L', ∑ r : Fin (k' l'), e' l' r r = g) ∧
      (∀ l' r, 0 < (τ (e' l' r r)).re) ∧
      (∀ j i₁ i₂,
        ‖τ.toGNS (star (uf i₁) * x j * uf i₂ -
          ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'),
            c (j, i₁, i₂) l' r s • e' l' r s)‖ < η) := by
  let _ := Fintype.ofFinite If
  let c₀ : ℝ := (τ g).re⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hg_pos
  let τf : Mf →ₚ[ℂ] ℂ := scaledPullbackState τ ιf hc₀_pos.le
  let idxEquiv := (Fintype.equivFin (Fin n × If × If)).symm
  let δ : ℝ := η / Real.sqrt (τ g).re
  have hδ_pos : 0 < δ := div_pos hη (Real.sqrt_pos.mpr hg_pos)
  obtain ⟨L', k', e'₀, c₀_f, hk', he'_star, he'_mul, he'_orth, he'_sum, hdiag', herr⟩ :=
    exists_finDim_matrixSum_approx_tracial hMf_inj hMf_noab hτf_tr hτf_fa hτf_ul
      (fun m ↦ xf (idxEquiv m)) hδ_pos
  have hτf_norm : ∀ d : Mf, ‖τf.toGNS d‖ ^ 2 = c₀ * ‖τ.toGNS (ιf d)‖ ^ 2 :=
    scaledPullbackState_norm_sq τ ιf hc₀_pos.le
  refine ⟨L', k', fun l' r s ↦ ιf (e'₀ l' r s),
    fun q ↦ c₀_f (idxEquiv.symm q), hk',
    fun l' r s ↦ (map_star ιf (e'₀ l' r s)).symm.trans (congrArg ιf (he'_star l' r s)),
    fun l' r s t z ↦ by
      rw [← map_mul ιf, he'_mul]; split_ifs <;> simp,
    fun l'₁ l'₂ hne r s t z ↦ by
      rw [← map_mul ιf, he'_orth l'₁ l'₂ hne r s t z, map_zero], ?_, ?_, ?_⟩
  · simp only [← map_sum, he'_sum, hι1]
  · intro l' r
    have hτ_eq : (τ (ιf (e'₀ l' r r))).re = (τ g).re * (τf (e'₀ l' r r)).re := by
      change (τ (ιf (e'₀ l' r r))).re = (τ g).re * ((c₀ : ℂ) * τ (ιf (e'₀ l' r r))).re
      rw [Complex.re_ofReal_mul]
      dsimp only [c₀]
      rw [← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul]
    rw [hτ_eq]
    exact mul_pos hg_pos (hdiag' l' r)
  · intro j i₁ i₂
    let m := idxEquiv.symm (j, i₁, i₂)
    have hm_eq : idxEquiv m = (j, i₁, i₂) := Equiv.apply_symm_apply _ _
    have hxf_eq : xf (idxEquiv m) = xf (j, i₁, i₂) := by rw [hm_eq]
    have herr_m : ‖τf.toGNS (xf (j, i₁, i₂) -
        ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'), c₀_f m l' r s • e'₀ l' r s)‖ <
        δ := by
      simpa only [hxf_eq] using herr m
    exact corner_approx_gns_bound ιf τf hτf_norm hg_pos (mul_inv_cancel₀ hg_pos.ne')
      (hxι j i₁ i₂) herr_m (by dsimp only [δ]; field_simp)

private lemma matrixBundle_corner_approx_step
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) {n : ℕ} (x : Fin n → M)
    {If : Type*} [Finite If] (uf : If → M) {g : M}
    (hg_p : IsStarProjection g) (hg_pos : 0 < (τ g).re) (hu_g : ∀ i : If, uf i * g = uf i)
    {η : ℝ} (hη : 0 < η) :
    ∃ (L' : ℕ) (k' : Fin L' → ℕ) (e' : (l' : Fin L') → Fin (k' l') → Fin (k' l') → M)
      (c : Fin n × If × If → (l' : Fin L') → Fin (k' l') → Fin (k' l') → ℂ),
      (∀ l', 0 < k' l') ∧
      (∀ l' r s, star (e' l' r s) = e' l' s r) ∧
      (∀ l' r s t z, e' l' r s * e' l' t z = if s = t then e' l' r z else 0) ∧
      (∀ l'₁ l'₂, l'₁ ≠ l'₂ → ∀ r s t z, e' l'₁ r s * e' l'₂ t z = 0) ∧
      (∑ l' : Fin L', ∑ r : Fin (k' l'), e' l' r r = g) ∧
      (∀ l' r, 0 < (τ (e' l' r r)).re) ∧
      (∀ j i₁ i₂,
        ‖τ.toGNS (star (uf i₁) * x j * uf i₂ -
          ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'),
            c (j, i₁, i₂) l' r s • e' l' r s)‖ < η) := by
  let gp := isStarProjection_coe hg_p
  let Mf := cornerVonNeumannAlgebra M g.property gp
  let ιf := cornerEmbed M g.property gp
  have hc₀_pos : 0 < (τ g).re⁻¹ := inv_pos.mpr hg_pos
  let xf : Fin n × If × If → Mf := fun q ↦
    ⟨compressOp g.val (star (uf q.2.1) * x q.1 * uf q.2.2).val,
      compressOp_mem_cornerVonNeumannAlgebra g.property gp (star
          (uf q.2.1) * x q.1 * uf q.2.2).property⟩
  have hxι : ∀ j i₁ i₂, ιf (xf (j, i₁, i₂)) = star (uf i₁) * x j * uf i₂ := fun j i₁ i₂ ↦ by
    have hug₁ : g * star (uf i₁) = star (uf i₁) := by
      have hst := congrArg star (hu_g i₁)
      rwa [star_mul, hg_p.isSelfAdjoint.star_eq] at hst
    apply Subtype.ext
    change liftCornerOp g.val (compressOp g.val (star (uf i₁) * x j * uf i₂).val) = _
    rw [liftCornerOp_compressOp gp]
    change (g * (star (uf i₁) * x j * uf i₂) * g : M).val = _
    congr 1
    calc g * (star (uf i₁) * x j * uf i₂) * g
        = ((g * star (uf i₁)) * x j) * (uf i₂ * g) := by simp only [mul_assoc]
      _ = star (uf i₁) * x j * uf i₂ := by rw [hug₁, hu_g i₂]
  exact matrixBundle_corner_approx_abstract Mf ιf
    (hM.cornerVonNeumannAlgebra g.property gp) (no_abelian_corner hno_ab g.property gp) hg_pos
    (cornerEmbed_one_eq g.property gp)
    (isTracialState_scaledPullback_corner hτ hg_p hg_pos)
    (isFaithful_scaledPullback_corner hfaith g.property gp hc₀_pos)
    (isUltraweakNormLimit_scaledPullback_corner hτ_ul g.property gp hc₀_pos.le)
    x uf xf hxι hη

private lemma MatrixSumStage.refine
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) (S : MatrixSumStage M τ) (hSL : 0 < S.L)
    {n : ℕ} (x : Fin n → M) {ε : ℝ} (hε : 0 < ε) :
    ∃ S' : MatrixSumStage M τ, 0 < S'.L ∧ S.subalgM ≤ S'.subalgM ∧
      ∀ i : Fin n, ∃ y ∈ S'.subalgM, ‖τ.toGNS (x i - y)‖ < ε := by
  let X_sum : ℝ := 1 + ∑ j : Fin n, ‖x j‖
  have hX_pos : 0 < X_sum := by
    have hnn : 0 ≤ ∑ j : Fin n, ‖x j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [X_sum]; linarith
  let k_tot : ℕ := ∑ l : Fin S.L, S.k l
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((4 * X_sum / ε) ^ 2 * (k_tot : ℝ))
  let K : ℕ := max (k_tot + 1) K₀
  have hK_gt : k_tot < K := lt_of_lt_of_le (Nat.lt_succ_self k_tot) (le_max_left _ _)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hK_gt)
  have hsqrt_bd : 2 * X_sum * Real.sqrt ((k_tot : ℝ) / K) < ε / 2 := by
    by_cases hk0 : (k_tot : ℝ) = 0
    · rw [hk0, zero_div, Real.sqrt_zero, mul_zero]; positivity
    · have _ : (0 : ℝ) < k_tot := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hk0)
      have hdiv_lt : (k_tot : ℝ) / K < (ε / (4 * X_sum)) ^ 2 := by
        have hK₀_le : (4 * X_sum / ε) ^ 2 * (k_tot : ℝ) < (K : ℝ) :=
          hK₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
        rw [div_lt_iff₀ hK_pos]
        calc (k_tot : ℝ) = (ε / (4 * X_sum)) ^ 2 * ((4 * X_sum / ε) ^ 2 * (k_tot : ℝ)) := by
              field_simp
          _ < (ε / (4 * X_sum)) ^ 2 * (K : ℝ) := mul_lt_mul_of_pos_left hK₀_le (by positivity)
      have hsq_lt : Real.sqrt ((k_tot : ℝ) / K) < ε / (4 * X_sum) := by
        calc Real.sqrt ((k_tot : ℝ) / K)
            < Real.sqrt ((ε / (4 * X_sum)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hdiv_lt
          _ = ε / (4 * X_sum) := Real.sqrt_sq (by positivity)
      calc 2 * X_sum * Real.sqrt ((k_tot : ℝ) / K)
          < 2 * X_sum * (ε / (4 * X_sum)) := mul_lt_mul_of_pos_left hsq_lt (by positivity)
        _ = ε / 2 := by field_simp; norm_num
  obtain ⟨w, F_nz, g₀, p, v, hw_cent, hw_orth, hsum_F_nz, hF_ne, hw_pos, hg₀, hf_pos_coord,
    hp_le, hp_o, hv, hrem_bd⟩ :=
    S.exists_central_slice_carving hno_ab hτ hfaith hτ_ul hSL hK_gt
  have _ : (0 : ℝ) < F_nz.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hF_ne)
  have happrox_f : ∀ f : F_nz, ∃ (L' : ℕ) (k' : Fin L' → ℕ)
      (e' : (l' : Fin L') → Fin (k' l') → Fin (k' l') → M)
      (c : Fin n × (Σ l : Fin S.L, Fin (f.val l).val × Fin (S.k l)) ×
          (Σ l : Fin S.L, Fin (f.val l).val × Fin (S.k l)) →
        (l' : Fin L') → Fin (k' l') → Fin (k' l') → ℂ),
      (∀ l', 0 < k' l') ∧
      (∀ l' r s, star (e' l' r s) = e' l' s r) ∧
      (∀ l' r s t z, e' l' r s * e' l' t z = if s = t then e' l' r z else 0) ∧
      (∀ l'₁ l'₂, l'₁ ≠ l'₂ → ∀ r s t z, e' l'₁ r s * e' l'₂ t z = 0) ∧
      (∑ l' : Fin L', ∑ r : Fin (k' l'), e' l' r r = g₀ f) ∧
      (∀ l' r, 0 < (τ (e' l' r r)).re) ∧
      (∀ j i₁ i₂,
        ‖τ.toGNS (star (S.e i₁.1 i₁.2.2 ⟨0, S.hk i₁.1⟩ * v f i₁.1 i₁.2.1) * x j *
          (S.e i₂.1 i₂.2.2 ⟨0, S.hk i₂.1⟩ * v f i₂.1 i₂.2.1) -
          ∑ l' : Fin L', ∑ r : Fin (k' l'), ∑ s : Fin (k' l'),
            c (j, i₁, i₂) l' r s • e' l' r s)‖ <
          ε / (2 * (F_nz.card : ℝ) *
            ((Fintype.card (Σ l : Fin S.L, Fin (f.val l).val × Fin (S.k l)) : ℝ) ^ 2))) := by
    intro f
    let If := Σ l : Fin S.L, Fin (f.val l).val × Fin (S.k l)
    let uf : If → M := fun i ↦ S.e i.1 i.2.2 ⟨0, S.hk i.1⟩ * v f i.1 i.2.1
    have _ : Nonempty If := by
      obtain ⟨l, hl⟩ := hf_pos_coord f; exact ⟨⟨l, ⟨0, hl⟩, ⟨0, S.hk l⟩⟩⟩
    have _ : (0 : ℝ) < Fintype.card If := Nat.cast_pos.mpr Fintype.card_pos
    exact matrixBundle_corner_approx_step hno_ab hM hτ hfaith hτ_ul x uf
      (hg₀ f).1 (hg₀ f).2.2 (fun i ↦ by dsimp only [uf]; rw [mul_assoc, (hv f i.1 i.2.1).2.2.1])
      (by positivity)
  choose L' k' e' c' hk' he'_star he'_mul he'_orth he'_sum hdiag' herr' using happrox_f
  let D : MatrixBundle M :=
    { ι := F_nz
      L := S.L, k := S.k, e := S.e, hk := S.hk, he_star := S.he_star,
      he_mul := S.he_mul, he_orth := S.he_orth, he_sum := S.he_sum
      w := fun f ↦ w f.val, hw_cent := fun f ↦ hw_cent f.val,
      hw_orth := fun f₁ f₂ hf ↦ hw_orth f₁.val f₂.val (Subtype.coe_ne_coe.mpr hf),
      hw_sum := by simpa only [Finset.sum_coe_sort] using hsum_F_nz
      g₀ := g₀, hg₀_p := fun f ↦ (hg₀ f).1, hwg₀ := fun f ↦ (hg₀ f).2.1
      m := fun f l ↦ (f.val l).val, hm_pos := hf_pos_coord
      p := p, hp_p := fun f l t ↦ (hp_le f l t).1,
      hp_le := fun f l t ↦ (hp_le f l t).2, hp_orth := hp_o
      v := v, hv := hv
      L' := L', k' := k', e' := e', hk' := hk',
      he'_star := he'_star, he'_mul := he'_mul, he'_orth := he'_orth, he'_sum := he'_sum }
  obtain ⟨f₀, hf₀⟩ := hF_ne
  obtain ⟨S', hS'L, hDe_mem, happrox⟩ := matrixBundle_refine_of_data hτ hfaith D
    (fun f ↦ (hg₀ f).2.1)
    (fun f ↦ by obtain ⟨l, hl⟩ := hf_pos_coord f; exact ⟨⟨l, ⟨0, hl⟩, ⟨0, S.hk l⟩⟩⟩)
    hdiag' ⟨f₀, hf₀⟩ (hg₀ ⟨f₀, hf₀⟩).2.2
    (by
      change (∑ f : F_nz, ∑ l : Fin S.L,
          (S.k l : ℝ) * (τ (w f.val * S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩ - ∑ t, p f l t)).re) ≤
        ((∑ l : Fin S.L, S.k l : ℕ) : ℝ) / K
      rw [Nat.cast_sum]; exact hrem_bd)
    x hε X_sum
    (fun j ↦ by
      have hmem : ‖x j‖ ≤ ∑ j' : Fin n, ‖x j'‖ :=
        Finset.single_le_sum (fun j' _ ↦ norm_nonneg (x j')) (Finset.mem_univ j)
      dsimp only [X_sum]; linarith)
    hX_pos hsqrt_bd c'
    (fun f j i₁ i₂ ↦ by
      rw [MatrixBundle.u_def]
      rw [Fintype.card_coe]
      exact herr' f j i₁ i₂)
  refine ⟨S', hS'L, ?_, happrox⟩
  rintro _ ⟨c, rfl⟩
  rw [MatrixSumStage.eval_def]
  exact S'.subalgM.sum_mem fun l _ ↦ S'.subalgM.sum_mem fun r _ ↦
    S'.subalgM.sum_mem fun s _ ↦ S'.subalgM.smul_mem (hDe_mem l r s) _

lemma exists_matrixStageSeq
    {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) (seq : ℕ → M) :
    ∃ S : ℕ → MatrixSumStage M τ,
      (∀ n, 0 < (S n).L) ∧
      (∀ n, (S n).subalgM ≤ (S (n + 1)).subalgM ∧
        ∀ i : Fin (n + 1), ∃ y ∈ (S (n + 1)).subalgM,
          ‖τ.toGNS (seq i.val - y)‖ < (n + 1 : ℝ)⁻¹) := by
  let S₀ : MatrixSumStage M τ :=
    { L := 1
      k := fun _ ↦ 1
      e := fun _ _ _ ↦ 1
      hk := fun _ ↦ Nat.zero_lt_one
      he_star := fun _ _ _ ↦ star_one _
      he_mul := fun _ _ s t _ ↦ by simp [Subsingleton.elim s t]
      he_orth := fun l₁ l₂ hne ↦ absurd (Fin.ext (by omega)) hne
      he_sum := by simp
      hdiag_pos := fun _ _ ↦ by rw [hτ.map_one, Complex.one_re]; norm_num }
  let step : ∀ (n : ℕ) (prev : { S : MatrixSumStage M τ // 0 < S.L }),
      { S' : MatrixSumStage M τ //
        0 < S'.L ∧ prev.val.subalgM ≤ S'.subalgM ∧
        ∀ i : Fin (n + 1), ∃ y ∈ S'.subalgM, ‖τ.toGNS (seq i.val - y)‖ < (n + 1 : ℝ)⁻¹ } :=
    fun n prev ↦
      let h := prev.val.refine hno_ab hM hτ hfaith hτ_ul prev.property
        (fun i : Fin (n + 1) ↦ seq i.val) (ε := (n + 1 : ℝ)⁻¹) (by positivity)
      ⟨h.choose, h.choose_spec⟩
  let P : ℕ → { S : MatrixSumStage M τ // 0 < S.L } :=
    Nat.rec ⟨S₀, Nat.zero_lt_one⟩ fun n prev ↦
      ⟨(step n prev).val, (step n prev).property.1⟩
  refine ⟨fun n ↦ (P n).val, fun n ↦ (P n).property, fun n ↦ ?_⟩
  exact (step n (P n)).property.2

private lemma subalg_le_of_subalgM_le {τ : M →ₚ[ℂ] ℂ} {S₁ S₂ : MatrixSumStage M τ}
    (h : S₁.subalgM ≤ S₂.subalgM) : S₁.subalg ≤ S₂.subalg := by
  rintro T ⟨c, rfl⟩
  obtain ⟨c', hc'⟩ := h ⟨c, rfl⟩
  exact ⟨c', congrArg τ.gnsStarAlgHom hc'⟩

end TracialRefinement

section FiniteAndSemifiniteAFD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every separable diffuse injective von Neumann algebra equipped with a faithful
ultraweak-norm-limit tracial state is approximately finite-dimensional. -/
theorem IsAFD.of_finite_tracial_no_abelian [SeparableSpace H]
    {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) :
    M.IsAFD := by
  classical
  have _ : SeparableSpace τ.GNS := separableSpace_gns_of_isUltraweakNormLimit hτ_ul
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense τ.GNS
  have _ : Countable D := hD_cnt.to_subtype
  choose a ha using fun (p : D × ℕ) ↦
    Metric.denseRange_iff.mp τ.denseRange_toGNS p.1.val ((p.2 + 1 : ℝ)⁻¹) (by positivity)
  let seq0 : Option (D × ℕ) → M := fun o ↦ match o with
    | none => 0
    | some p => a p
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Option (D × ℕ))
  let seq : ℕ → M := fun n ↦ seq0 (enum n)
  obtain ⟨S, _, hS_step⟩ := exists_matrixStageSeq hno_ab hM hτ hfaith hτ_ul seq
  have hmono_alg : Monotone fun n ↦ (S n).subalg :=
    monotone_nat_of_le_succ fun n ↦ subalg_le_of_subalgM_le (hS_step n).1
  have hdense_S : Dense (⋃ n : ℕ, τ.toGNS '' ((S n).subalgM : Set M)) := by
    rw [Metric.dense_iff]
    intro ξ δ hδ
    obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense ξ (δ / 3) (by linarith)
    obtain ⟨m, hm⟩ := exists_nat_gt (3 / δ)
    have hm_lt : (m + 1 : ℝ)⁻¹ < δ / 3 := by
      have hpos : 0 < (m : ℝ) + 1 := by positivity
      rw [← one_div, div_lt_div_iff₀ hpos (by positivity : (0 : ℝ) < 3)]
      have h1 := (div_lt_iff₀ hδ).mp hm
      nlinarith
    obtain ⟨n, hn⟩ := henum (some (⟨d, hdD⟩, m))
    let N := max n m
    have hNn : n ≤ N := le_max_left _ _
    have hNm : m ≤ N := le_max_right _ _
    have hlt_N : n < N + 1 := Nat.lt_succ_of_le hNn
    obtain ⟨y, hyM, hy_bd⟩ := (hS_step N).2 ⟨n, hlt_N⟩
    have hseq_n : seq n = a (⟨d, hdD⟩, m) := by dsimp only [seq, seq0]; rw [hn]
    have hy_dist : dist (τ.toGNS y) ξ < δ := by
      have h1 : dist (τ.toGNS (seq n)) d < (m + 1 : ℝ)⁻¹ := by
        rw [hseq_n, dist_comm]; exact ha (⟨d, hdD⟩, m)
      have h2 : dist (τ.toGNS y) (τ.toGNS (seq n)) < (N + 1 : ℝ)⁻¹ := by
        rw [dist_eq_norm, norm_sub_rev, ← map_sub]; exact hy_bd
      have hN_le : (N + 1 : ℝ)⁻¹ ≤ (m + 1 : ℝ)⁻¹ := by gcongr
      calc dist (τ.toGNS y) ξ
          ≤ dist (τ.toGNS y) (τ.toGNS (seq n)) + dist (τ.toGNS (seq n)) d + dist d ξ :=
            (dist_triangle _ d _).trans (add_le_add (dist_triangle _ _ _) le_rfl)
        _ < (N + 1 : ℝ)⁻¹ + (m + 1 : ℝ)⁻¹ + δ / 3 := add_lt_add (add_lt_add h2 h1) hdB
        _ < δ / 3 + δ / 3 + δ / 3 := by linarith
        _ = δ := by ring
    exact ⟨τ.toGNS y, by rwa [Metric.mem_ball], Set.mem_iUnion.mpr ⟨N + 1, y, hyM, rfl⟩⟩
  have hcomm := commutant_matrixSum_eq_commutant_rep hτ hfaith S hdense_S
  have hAFD_gns : (gnsRangeVNAOfUw hτ hfaith hτ_ul).IsAFD := by
    refine ⟨fun n ↦ (S n).subalg, hmono_alg, fun n ↦ finiteDimensional_stage_subalg (S n),
      SetLike.coe_injective ?_⟩
    rw [coe_adjoin_iUnion_starSubalgebra, hcomm]
    exact gnsRange_cc_of_uw hτ hfaith hτ_ul
  exact hAFD_gns.of_starAlgEquiv (gnsRangeEquivOfUw hτ hfaith hτ_ul).symm

lemma isAbelianProjection_cornerEmbed {M : VonNeumannAlgebra H}
    {p : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p)
    {q : cornerVonNeumannAlgebra M hpM hp} (hq : StarProjection.IsAbelianProjection q) :
    StarProjection.IsAbelianProjection (cornerEmbed M hpM hp q) := by
  let ι := cornerEmbed M hpM hp
  refine ⟨isStarProjection_cornerEmbed hq.1, fun x y ↦ ?_⟩
  let cx : cornerVonNeumannAlgebra M hpM hp :=
    ⟨compressOp p x.val, compressOp_mem_cornerVonNeumannAlgebra hpM hp x.property⟩
  let cy : cornerVonNeumannAlgebra M hpM hp :=
    ⟨compressOp p y.val, compressOp_mem_cornerVonNeumannAlgebra hpM hp y.property⟩
  have hmul : ∀ z : M, ι q * z * ι q =
      ι (q * ⟨compressOp p z.val,
        compressOp_mem_cornerVonNeumannAlgebra hpM hp z.property⟩ * q) := by
    intro z
    have hqp1 : ι q * ⟨p, hpM⟩ = ι q := by
      rw [← cornerEmbed_one_eq hpM hp, ← nu_map_mul, mul_one]
    have h1pq : ⟨p, hpM⟩ * ι q = ι q := by
      rw [← cornerEmbed_one_eq hpM hp, ← nu_map_mul, one_mul]
    have hcomp : ⟨p, hpM⟩ * z * ⟨p, hpM⟩ =
        ι ⟨compressOp p z.val, compressOp_mem_cornerVonNeumannAlgebra hpM hp z.property⟩ := by
      apply Subtype.ext
      exact (liftCornerOp_compressOp hp z.val).symm
    rw [nu_map_mul, nu_map_mul, ← hcomp]
    calc ι q * z * ι q = (ι q * ⟨p, hpM⟩) * z * (⟨p, hpM⟩ * ι q) := by rw [hqp1, h1pq]
      _ = ι q * (⟨p, hpM⟩ * z * ⟨p, hpM⟩) * ι q := by simp only [mul_assoc]
  rw [hmul x, hmul y, ← nu_map_mul, hq.2 cx cy, nu_map_mul]

/-- Every separable injective von Neumann algebra equipped with a faithful ultraweak-norm-limit
tracial state is approximately finite-dimensional. -/
theorem IsAFD.of_finite_tracial [SeparableSpace H]
    {M : VonNeumannAlgebra H}
    (hM : M.IsInjective) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) :
    M.IsAFD := by
  classical
  refine isAFD_of_forall_corner_exists_central_isAFD fun z hz0 hz ↦ ?_
  by_cases hAb :
      ∃ q : M, StarProjection.IsAbelianProjection q ∧ q ≠ 0 ∧ StarProjection.ProjLe q z
  · obtain ⟨q₀, hq₀_ab, hq₀0, hq₀_le⟩ := hAb
    obtain ⟨w, hw_cent, hw0, hw_le_c0, hw_afd⟩ :=
      exists_central_isAFD_of_abelian_proj hq₀_ab hq₀0
    have
      hc0_le_z
      : StarProjection.ProjLe
      (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀) z :=
      projLe_central_of_mul_eq_self M hz
        (hq₀_le.mul_eq_right hq₀_ab.isStarProjection hz.isStarProjection)
    exact ⟨w, hw_cent, hw0, hw_le_c0.trans hc0_le_z, hw_afd⟩
  · push Not at hAb
    let zp := isStarProjection_coe hz.isStarProjection
    let Mz := cornerVonNeumannAlgebra M z.property zp
    let ιz := cornerEmbed M z.property zp
    have _ : SeparableSpace (cornerSubspace z.val) := separableSpace_cornerSubspace z.val
    have hMz_inj : Mz.IsInjective := hM.cornerVonNeumannAlgebra z.property zp
    have hz_pos : 0 < (τ z).re := by
      have hre_nn := (positiveLinearMap_map_proj_nonneg_im_zero τ hz.isStarProjection).1
      have him := (positiveLinearMap_map_proj_nonneg_im_zero τ hz.isStarProjection).2
      have hne0 : (τ z).re ≠ 0 := fun h0 ↦ hz0 <| hfaith z <| by
        rw [hz.isStarProjection.isSelfAdjoint.star_eq, hz.isStarProjection.isIdempotentElem.eq]
        exact Complex.ext h0 him
      exact lt_of_le_of_ne hre_nn hne0.symm
    let c₀ : ℝ := (τ z).re⁻¹
    have hc₀_pos : 0 < c₀ := inv_pos.mpr hz_pos
    let τz : Mz →ₚ[ℂ] ℂ := scaledPullbackState τ ιz hc₀_pos.le
    have hτz_tr : τz.IsTracialState :=
      isTracialState_scaledPullback_corner hτ hz.isStarProjection hz_pos
    have hτz_fa : τz.IsFaithful := isFaithful_scaledPullback_corner hfaith z.property zp hc₀_pos
    have hτz_ul : IsUltraweakNormLimit τz :=
      isUltraweakNormLimit_scaledPullback_corner hτ_ul z.property zp hc₀_pos.le
    have hMz_noab : ∀ q : Mz, StarProjection.IsAbelianProjection q → q = 0 := fun q hq ↦ by
      by_contra hq0
      have hq_ab : StarProjection.IsAbelianProjection (ιz q) :=
        isAbelianProjection_cornerEmbed z.property zp hq
      have hq_le : StarProjection.ProjLe (ιz q) z := by
        rw [StarProjection.projLe_iff]
        have h1 := congrArg ιz (mul_one q)
        rw [nu_map_mul, cornerEmbed_one_eq z.property zp] at h1
        exact h1
      exact hAb (ιz q) hq_ab
        (fun h0 ↦ hq0 (cornerEmbed_injective M z.property zp (h0.trans (map_zero ιz).symm))) hq_le
    exact ⟨z, hz, hz0, StarProjection.projLe_refl hz.isStarProjection,
      IsAFD.of_finite_tracial_no_abelian hMz_noab hMz_inj hτz_tr hτz_fa hτz_ul⟩

end FiniteAndSemifiniteAFD

end VonNeumannAlgebra
