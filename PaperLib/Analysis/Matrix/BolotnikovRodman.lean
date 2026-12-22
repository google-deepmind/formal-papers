/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.MaximalNumericalRange
public import PaperLib.Analysis.Matrix.JointNumericalRange
public import PaperLib.Analysis.Matrix.TensorSlotMatrix
public import PaperLib.Analysis.Matrix.TensorSlotRange
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Bolotnikov–Rodman Normal Form and Joint Numerical Ranges of Doubly Commuting Matrices

This module proves the Bolotnikov–Rodman tensor-slot normal form for finite doubly commuting
families of complex matrices and finite-dimensional Hilbert-space operators, and deduces convexity
of their joint numerical ranges under standard Lean axioms.

Decomposing a single operator into $*$-irreducible orthogonal blocks, grouping unitarily
equivalent blocks via Schur's lemma for $*$-intertwiners, and inducting on tuple length yields the
Bolotnikov–Rodman normal form (`ContinuousLinearMap.exists_bolotnikovRodman_normalForm` and
`Matrix.exists_bolotnikovRodman_normalForm`): every doubly commuting tuple is unitarily equivalent
to a direct sum of tensor-slot matrix tuples with positive factor dimensions, and therefore has
convex joint numerical range (`Matrix.convex_jointNumericalRange_of_isDoublyCommuting`,
`Matrix.IsDoublyCommuting.convex_jointNumericalRange`, and
`ContinuousLinearMap.convex_jointNumericalRange_of_isDoublyCommuting`).

## Main declarations

* `ContinuousLinearMap.exists_bolotnikovRodman_normalForm`,
  `Matrix.exists_bolotnikovRodman_normalForm`: the Bolotnikov–Rodman tensor-slot normal form for
  doubly commuting operator and matrix tuples.
* `Matrix.convex_jointNumericalRange_of_isDoublyCommuting`,
  `Matrix.IsDoublyCommuting.convex_jointNumericalRange`,
  `ContinuousLinearMap.convex_jointNumericalRange_of_isDoublyCommuting`: convexity of the joint
  numerical range for finite doubly commuting matrix and finite-dimensional operator families.

## References

* Priyanka Grover, Sushil Singla, *A distance formula for tuples of operators*, arXiv:2206.01503
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate

/-! ### Bolotnikov–Rodman Tensor-Slot Normal Form and Doubly Commuting Convexity -/

namespace ContinuousLinearMap

private noncomputable def piLpPullback {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (E : ι₂ → Type*) [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℂ (E b)]
    (e : ι₁ ≃ ι₂) : PiLp 2 E ≃ₗᵢ[ℂ] PiLp 2 (fun a ↦ E (e a)) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := fun y ↦ WithLp.toLp 2 fun a ↦ y (e a)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      norm_map' := fun y ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [PiLp.norm_sq_eq_of_L2]
        exact Equiv.sum_comp e fun b ↦ ‖y b‖ ^ 2 }
    fun x ↦
      ⟨WithLp.toLp 2 fun b ↦ cast (congrArg E (e.apply_symm_apply b)) (x (e.symm b)), by
        ext a
        change cast (congrArg E (e.apply_symm_apply (e a))) (x.ofLp (e.symm (e a))) = x.ofLp a
        have hEq : ∀ a', a' = a → HEq (x.ofLp a') (x.ofLp a) := by rintro _ rfl; rfl
        exact cast_eq_iff_heq.mpr (hEq _ (e.symm_apply_apply a))⟩

private lemma piLpPullback_symm_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {E : ι₂ → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℂ (E b)]
    (e : ι₁ ≃ ι₂) (x : PiLp 2 (fun a ↦ E (e a))) (a : ι₁) :
    ((piLpPullback E e).symm x) (e a) = x a :=
  congrFun (congrArg WithLp.ofLp ((piLpPullback E e).apply_symm_apply x)) a

private noncomputable def conjCLM {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (Φ : V₁ ≃ₗᵢ[ℂ] V₂) (Y : V₂ →L[ℂ] V₂) : V₁ →L[ℂ] V₁ :=
  Φ.symm.toLinearIsometry.toContinuousLinearMap ∘L Y ∘L
    Φ.toLinearIsometry.toContinuousLinearMap

private lemma conjCLM_apply {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] (Φ : V₁ ≃ₗᵢ[ℂ] V₂)
    (Y : V₂ →L[ℂ] V₂) (x : V₁) : conjCLM Φ Y x = Φ.symm (Y (Φ x)) :=
  rfl

private lemma conjCLM_comp {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] (Φ : V₁ ≃ₗᵢ[ℂ] V₂)
    (A₁ A₂ : V₂ →L[ℂ] V₂) : conjCLM Φ (A₁ ∘L A₂) = conjCLM Φ A₁ ∘L conjCLM Φ A₂ := by
  ext x
  change Φ.symm (A₁ (A₂ (Φ x))) = Φ.symm (A₁ (Φ (Φ.symm (A₂ (Φ x)))))
  rw [Φ.apply_symm_apply]

private lemma adjoint_conjCLM {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [CompleteSpace V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
    (Φ : V₁ ≃ₗᵢ[ℂ] V₂) (Y : V₂ →L[ℂ] V₂) :
    (conjCLM Φ Y).adjoint = conjCLM Φ Y.adjoint := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  calc ⟪u, (conjCLM Φ Y).adjoint v⟫_ℂ
      = ⟪Φ.symm (Y (Φ u)), v⟫_ℂ := adjoint_inner_right _ u v
    _ = ⟪Φ (Φ.symm (Y (Φ u))), Φ v⟫_ℂ := (Φ.inner_map_map _ v).symm
    _ = ⟪Φ u, Y.adjoint (Φ v)⟫_ℂ := by rw [Φ.apply_symm_apply, Y.adjoint_inner_right]
    _ = ⟪Φ u, Φ (Φ.symm (Y.adjoint (Φ v)))⟫_ℂ := by rw [Φ.apply_symm_apply]
    _ = ⟪u, conjCLM Φ Y.adjoint v⟫_ℂ := Φ.inner_map_map u _

private lemma isDoublyCommuting_conjCLM {ι V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℂ V₂] [CompleteSpace V₂] (Φ : V₁ ≃ₗᵢ[ℂ] V₂) {T : ι → V₂ →L[ℂ] V₂}
    (hT : OperatorDilation.IsDoublyCommuting T) :
    OperatorDilation.IsDoublyCommuting (fun i ↦ conjCLM Φ (T i)) := by
  rw [OperatorDilation.isDoublyCommuting_iff] at hT ⊢
  refine ⟨fun i j ↦ by rw [← conjCLM_comp, ← conjCLM_comp, hT.1 i j], fun i j hij ↦ ?_⟩
  rw [adjoint_conjCLM, ← conjCLM_comp, ← conjCLM_comp, hT.2 i j hij]

private def IsStarIrreducible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (Y : V →L[ℂ] V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V,
    (∀ w ∈ W, Y w ∈ W) → (∀ w ∈ W, Y.adjoint w ∈ W) → W = ⊥ ∨ W = ⊤

private lemma isStarIrreducible_conjCLM {V₁ V₂ : Type*} [NormedAddCommGroup V₁]
    [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂]
    [InnerProductSpace ℂ V₂] [CompleteSpace V₂] (Φ : V₁ ≃ₗᵢ[ℂ] V₂) {Y : V₂ →L[ℂ] V₂}
    (hY : IsStarIrreducible Y) :
    IsStarIrreducible (conjCLM Φ Y) := by
  have : Nontrivial V₂ := hY.1
  refine ⟨Φ.toEquiv.nontrivial, fun W hW hWadj ↦ ?_⟩
  rw [adjoint_conjCLM] at hWadj
  let W₂ : Submodule ℂ V₂ := W.map Φ.toLinearEquiv.toLinearMap
  have hW₂_Y : ∀ y ∈ W₂, Y y ∈ W₂ := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨Φ.symm (Y (Φ w)), hW w hw, Φ.apply_symm_apply _⟩
  have hW₂_Yadj : ∀ y ∈ W₂, Y.adjoint y ∈ W₂ := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨Φ.symm (Y.adjoint (Φ w)), hWadj w hw, Φ.apply_symm_apply _⟩
  rcases hY.2 W₂ hW₂_Y hW₂_Yadj with hbot | htop
  · left
    rw [eq_bot_iff]
    intro w hw
    have hmem : Φ w ∈ W₂ := ⟨w, hw, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact (map_eq_zero_iff Φ Φ.injective).mp hmem
  · right
    rw [eq_top_iff]
    intro x _
    have hx : Φ x ∈ W₂ := by rw [htop]; trivial
    rcases hx with ⟨w, hw, hw_eq⟩
    exact Φ.injective hw_eq ▸ hw

private noncomputable def subspaceRestrict {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (Y : V →L[ℂ] V)
    (W : Submodule ℂ V) : W →L[ℂ] W :=
  W.orthogonalProjectionOnto ∘L Y ∘L W.subtypeL

private lemma coe_subspaceRestrict_apply {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {Y : V →L[ℂ] V}
    {W : Submodule ℂ V} (hW : ∀ w ∈ W, Y w ∈ W) (w : W) :
    (subspaceRestrict Y W w : V) = Y (w : V) :=
  congrArg Subtype.val (W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨Y
      (w : V), hW w w.property⟩)

private lemma starInvariant_orthogonal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {Y : V →L[ℂ] V} {W : Submodule ℂ V}
    (hY : ∀ w ∈ W, Y w ∈ W) (hYadj : ∀ w ∈ W, Y.adjoint w ∈ W) :
    (∀ u ∈ Wᗮ, Y u ∈ Wᗮ) ∧ (∀ u ∈ Wᗮ, Y.adjoint u ∈ Wᗮ) := by
  refine ⟨fun u hu ↦ (W.mem_orthogonal (Y u)).mpr fun w hw ↦ ?_,
    fun u hu ↦ (W.mem_orthogonal (Y.adjoint u)).mpr fun w hw ↦ ?_⟩
  · rw [← Y.adjoint_inner_left, (W.mem_orthogonal u).mp hu _ (hYadj w hw)]
  · rw [Y.adjoint_inner_right, (W.mem_orthogonal u).mp hu _ (hY w hw)]

private lemma exists_starIrreducible_orthog_decomp :
    ∀ (n : ℕ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [FiniteDimensional ℂ H], Module.finrank ℂ H = n → ∀ (Y : H →L[ℂ] H),
      ∃ (κ : Type) (_ : Fintype κ) (m : κ → ℕ)
        (Z : ∀ a : κ, Matrix (Fin (m a)) (Fin (m a)) ℂ)
        (Ψ : PiLp 2 (fun a : κ ↦ EuclideanSpace ℂ (Fin (m a))) ≃ₗᵢ[ℂ] H),
        (∀ a, 0 < m a) ∧
        (∀ a, IsStarIrreducible (Matrix.toEuclideanCLM (𝕜 := ℂ) (Z a))) ∧
        ∀ x, Y (Ψ x) = Ψ (WithLp.toLp 2
          (fun a ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Z a) (x a))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ _ _ hn Y
    by_cases hnt : Nontrivial H
    · by_cases hirr : IsStarIrreducible Y
      · have hn_pos : 0 < n := hn ▸ Module.finrank_pos
        let b : OrthonormalBasis (Fin n) ℂ H := (stdOrthonormalBasis ℂ H).reindex (finCongr hn)
        let Y₀ := conjCLM b.repr.symm Y
        let M₀ : Matrix (Fin n) (Fin n) ℂ :=
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm Y₀
        have hM₀ : Matrix.toEuclideanCLM (𝕜 := ℂ) M₀ = Y₀ :=
          (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply Y₀
        let g : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin n) :=
          { toFun := fun x ↦ x ()
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ by ext i; rfl }
        let f : PiLp 2 (fun _ : Unit ↦ EuclideanSpace ℂ (Fin n)) →ₗᵢ[ℂ] H :=
          { toLinearMap := b.repr.symm.toLinearIsometry.toLinearMap.comp g
            norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
              change ‖b.repr.symm (x ())‖ ^ 2 = ‖x‖ ^ 2
              simp [b.repr.symm.norm_map, PiLp.norm_sq_eq_of_L2] }
        have hf_surj : Function.Surjective f := fun v ↦
          ⟨WithLp.toLp 2 (fun _ ↦ b.repr v), b.repr.symm_apply_apply v⟩
        refine ⟨Unit, inferInstance, fun _ ↦ n, fun _ ↦ M₀,
          LinearIsometryEquiv.ofSurjective f hf_surj, fun _ ↦ hn_pos,
          fun _ ↦ hM₀.symm ▸ isStarIrreducible_conjCLM b.repr.symm hirr, fun x ↦ ?_⟩
        change Y (b.repr.symm (x ())) = b.repr.symm (Matrix.toEuclideanCLM (𝕜 := ℂ) M₀ (x ()))
        rw [hM₀, conjCLM_apply, LinearIsometryEquiv.symm_symm, b.repr.symm_apply_apply]
      · simp only [IsStarIrreducible, hnt, true_and, not_forall, not_or] at hirr
        obtain ⟨W, hW_Y, hW_Yadj, hW_ne_bot, hW_ne_top⟩ := hirr
        have hW_orth_inv := starInvariant_orthogonal hW_Y hW_Yadj
        have hW_orth_ne_bot : Wᗮ ≠ ⊥ := by rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
        have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne_bot
        have : Nontrivial Wᗮ := Submodule.nontrivial_iff_ne_bot.mpr hW_orth_ne_bot
        have hdim_sum : Module.finrank ℂ W + Module.finrank ℂ Wᗮ = n :=
          (Submodule.finrank_add_finrank_orthogonal W).trans hn
        have hdim₁ : Module.finrank ℂ W < n := by
          have : 0 < Module.finrank ℂ Wᗮ := Module.finrank_pos; omega
        have hdim₂ : Module.finrank ℂ Wᗮ < n := by
          have : 0 < Module.finrank ℂ W := Module.finrank_pos; omega
        obtain ⟨κ₁, _, m₁, Z₁, Ψ₁, hm₁, hZ₁, hΨ₁⟩ :=
          ih (Module.finrank ℂ W) hdim₁ rfl (subspaceRestrict Y W)
        obtain ⟨κ₂, _, m₂, Z₂, Ψ₂, hm₂, hZ₂, hΨ₂⟩ :=
          ih (Module.finrank ℂ Wᗮ) hdim₂ rfl (subspaceRestrict Y Wᗮ)
        let m : κ₁ ⊕ κ₂ → ℕ := Sum.elim m₁ m₂
        let Z : ∀ c : κ₁ ⊕ κ₂, Matrix (Fin (m c)) (Fin (m c)) ℂ :=
          fun | .inl a => Z₁ a | .inr b => Z₂ b
        let proj₁ : PiLp 2 (fun c : κ₁ ⊕ κ₂ ↦ EuclideanSpace ℂ (Fin (m c))) →ₗ[ℂ]
            PiLp 2 (fun a : κ₁ ↦ EuclideanSpace ℂ (Fin (m₁ a))) :=
          { toFun := fun x ↦ WithLp.toLp 2 (fun a ↦ x (.inl a))
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let proj₂ : PiLp 2 (fun c : κ₁ ⊕ κ₂ ↦ EuclideanSpace ℂ (Fin (m c))) →ₗ[ℂ]
            PiLp 2 (fun b : κ₂ ↦ EuclideanSpace ℂ (Fin (m₂ b))) :=
          { toFun := fun x ↦ WithLp.toLp 2 (fun b ↦ x (.inr b))
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let f : PiLp 2 (fun c : κ₁ ⊕ κ₂ ↦ EuclideanSpace ℂ (Fin (m c))) →ₗᵢ[ℂ] H :=
          { toLinearMap := (W.subtype.comp (Ψ₁.toLinearEquiv.toLinearMap.comp proj₁)) +
              (Wᗮ.subtype.comp (Ψ₂.toLinearEquiv.toLinearMap.comp proj₂))
            norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
              let w₁ := Ψ₁ (proj₁ x)
              let w₂ := Ψ₂ (proj₂ x)
              have horth : ⟪(w₁ : H), (w₂ : H)⟫_ℂ = 0 :=
                (W.mem_orthogonal w₂.val).mp w₂.property w₁.val w₁.property
              change ‖(w₁ : H) + (w₂ : H)‖ ^ 2 = ‖x‖ ^ 2
              rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
                Submodule.norm_coe, Submodule.norm_coe, Ψ₁.norm_map, Ψ₂.norm_map,
                PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
                Fintype.sum_sum_type]
              rfl }
        have hf_surj : Function.Surjective f := fun v ↦ by
          let u₁ := Ψ₁.symm (W.orthogonalProjectionOnto v)
          let u₂ := Ψ₂.symm (Wᗮ.orthogonalProjectionOnto v)
          refine ⟨WithLp.toLp 2 fun | .inl a => u₁ a | .inr b => u₂ b, ?_⟩
          change (Ψ₁ u₁ : H) + (Ψ₂ u₂ : H) = v
          rw [Ψ₁.apply_symm_apply, Ψ₂.apply_symm_apply, ← Submodule.starProjection_apply,
            ← Submodule.starProjection_apply,
            Submodule.starProjection_add_starProjection_orthogonal]
        refine ⟨κ₁ ⊕ κ₂, inferInstance, m, Z, LinearIsometryEquiv.ofSurjective f hf_surj,
          fun | .inl a => hm₁ a | .inr b => hm₂ b,
          fun | .inl a => hZ₁ a | .inr b => hZ₂ b, fun x ↦ ?_⟩
        change Y ((Ψ₁ (proj₁ x) : H) + (Ψ₂ (proj₂ x) : H)) = _
        rw [map_add, ← coe_subspaceRestrict_apply hW_Y,
          ← coe_subspaceRestrict_apply hW_orth_inv.1, hΨ₁, hΨ₂]
        rfl
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
      let f : PiLp 2 (fun a : Empty ↦ EuclideanSpace ℂ (Fin a.elim)) →ₗᵢ[ℂ] H :=
        { toLinearMap := 0, norm_map' := fun x ↦ by simp [Subsingleton.elim x 0] }
      exact ⟨Empty, inferInstance, fun a ↦ a.elim, fun a ↦ a.elim,
        LinearIsometryEquiv.ofSurjective f fun v ↦ ⟨0, Subsingleton.elim _ v⟩,
        fun a ↦ a.elim, fun a ↦ a.elim, fun _ ↦ Subsingleton.elim _ _⟩

private lemma schur_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [FiniteDimensional ℂ V] {Y : V →L[ℂ] V} (hY : IsStarIrreducible Y)
    (L : V →L[ℂ] V) (hLY : L ∘L Y = Y ∘L L) (hLYadj : L ∘L Y.adjoint = Y.adjoint ∘L L) :
    ∃ μ : ℂ, L = μ • ContinuousLinearMap.id ℂ V := by
  have : Nontrivial V := hY.1
  let f : Module.End ℂ V := L.toLinearMap
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  let E : Submodule ℂ V := f.eigenspace μ
  have hE_inv : ∀ S : V →L[ℂ] V, L ∘L S = S ∘L L → ∀ w ∈ E, S w ∈ E := fun S hLS w hw ↦ by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    calc L (S w) = (S ∘L L) w := by rw [← hLS]; rfl
      _ = μ • S w := by rw [comp_apply, show L w = μ • w from hw, map_smul]
  have hE_top : E = ⊤ := (hY.2 E (hE_inv Y hLY) (hE_inv Y.adjoint hLYadj)).resolve_left
    (Module.End.hasEigenvalue_iff.mp hμ)
  exact ⟨μ, ext fun x ↦ Module.End.mem_eigenspace_iff.mp (by rw [hE_top]; trivial : x ∈ E)⟩

private lemma schur_dichotomy {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [CompleteSpace V₁] [FiniteDimensional ℂ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    [CompleteSpace V₂] {Y₁ : V₁ →L[ℂ] V₁} {Y₂ : V₂ →L[ℂ] V₂}
    (hY₁ : IsStarIrreducible Y₁) (hY₂ : IsStarIrreducible Y₂) (L : V₁ →L[ℂ] V₂)
    (hLY : L ∘L Y₁ = Y₂ ∘L L) (hLYadj : L ∘L Y₁.adjoint = Y₂.adjoint ∘L L) :
    L = 0 ∨ ∃ U : V₁ ≃ₗᵢ[ℂ] V₂, ∀ x, U (Y₁ x) = Y₂ (U x) := by
  by_cases hL0 : L = 0
  · exact Or.inl hL0
  · right
    have hLad_Y : L.adjoint ∘L Y₂ = Y₁ ∘L L.adjoint := by
      simpa [adjoint_comp, adjoint_adjoint] using (congrArg ContinuousLinearMap.adjoint hLYadj).symm
    have hLad_Yadj : L.adjoint ∘L Y₂.adjoint = Y₁.adjoint ∘L L.adjoint := by
      simpa [adjoint_comp] using (congrArg ContinuousLinearMap.adjoint hLY).symm
    obtain ⟨μ, hμ⟩ := schur_self hY₁ (L.adjoint ∘L L)
      (by rw [comp_assoc, hLY, ← comp_assoc, hLad_Y, comp_assoc])
      (by rw [comp_assoc, hLYadj, ← comp_assoc, hLad_Yadj, comp_assoc])
    obtain ⟨v₀, hv₀⟩ := DFunLike.ne_iff.mp hL0
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv₀ (by simp [h])
    have hnorm_eq : ∀ x : V₁, ((‖L x‖ : ℂ) ^ 2) = μ * ((‖x‖ : ℂ) ^ 2) := fun x ↦ by
      calc ((‖L x‖ : ℂ) ^ 2) = ⟪L x, L x⟫_ℂ := (inner_self_eq_norm_sq_to_K (L x)).symm
        _ = ⟪x, (L.adjoint ∘L L) x⟫_ℂ := (L.adjoint_inner_right x (L x)).symm
        _ = ⟪x, μ • x⟫_ℂ := by rw [hμ]; rfl
        _ = μ * ((‖x‖ : ℂ) ^ 2) := by
            rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; rfl
    set c : ℝ := ‖L v₀‖ ^ 2 / ‖v₀‖ ^ 2
    have hc_pos : 0 < c := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv₀))
      (sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne))
    have hμ_eq : μ = (c : ℂ) := by
      have hv₀C : ((‖v₀‖ : ℂ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv₀_ne))
      apply mul_right_cancel₀ hv₀C
      rw [← hnorm_eq v₀]; dsimp only [c]; push_cast
      exact (div_mul_cancel₀ _ hv₀C).symm
    have hnorm_L : ∀ x : V₁, ‖L x‖ = Real.sqrt c * ‖x‖ := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _))).mp ?_
      have hC := hnorm_eq x; rw [hμ_eq] at hC
      have hR : ‖L x‖ ^ 2 = c * ‖x‖ ^ 2 := by exact_mod_cast hC
      rw [hR, mul_pow, Real.sq_sqrt hc_pos.le]
    have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    let S_iso : V₁ →ₗᵢ[ℂ] V₂ :=
      { toLinearMap := (((Real.sqrt c : ℂ)⁻¹) • L).toLinearMap
        norm_map' := fun x ↦ by
          change ‖((Real.sqrt c : ℂ)⁻¹) • L x‖ = ‖x‖
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
            hnorm_L x, inv_mul_cancel_left₀ hsqrt_pos.ne'] }
    let R : Submodule ℂ V₂ := LinearMap.range S_iso.toLinearMap
    have hR_ne_bot : R ≠ ⊥ := fun hbot ↦ hv₀_ne <| norm_eq_zero.mp <| by
      have hmem : S_iso v₀ ∈ R := ⟨v₀, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      rw [← S_iso.norm_map, hmem, norm_zero]
    have hS_Y : ∀ x : V₁, Y₂ (S_iso x) = S_iso (Y₁ x) := fun x ↦ by
      change Y₂ (((Real.sqrt c : ℂ)⁻¹) • L x) = ((Real.sqrt c : ℂ)⁻¹) • L (Y₁ x)
      rw [map_smul, ← comp_apply Y₂ L, ← hLY, comp_apply]
    have hS_Yadj : ∀ x : V₁, Y₂.adjoint (S_iso x) = S_iso (Y₁.adjoint x) := fun x ↦ by
      change Y₂.adjoint (((Real.sqrt c : ℂ)⁻¹) • L x) = ((Real.sqrt c : ℂ)⁻¹) • L (Y₁.adjoint x)
      rw [map_smul, ← comp_apply Y₂.adjoint L, ← hLYadj, comp_apply]
    have hR_top : R = ⊤ := (hY₂.2 R
      (by rintro _ ⟨x, rfl⟩; exact ⟨Y₁ x, (hS_Y x).symm⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨Y₁.adjoint x, (hS_Yadj x).symm⟩)).resolve_left hR_ne_bot
    exact ⟨LinearIsometryEquiv.ofSurjective S_iso fun y ↦ (by rw [hR_top]; trivial : y ∈ R),
      fun x ↦ (hS_Y x).symm⟩

private def IntertwinesMat {m₁ m₂ : ℕ} (M₁ : Matrix (Fin m₁) (Fin m₁) ℂ)
    (M₂ : Matrix (Fin m₂) (Fin m₂) ℂ) : Prop :=
  ∃ U : EuclideanSpace ℂ (Fin m₁) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m₂),
    ∀ v, U (Matrix.toEuclideanCLM (𝕜 := ℂ) M₁ v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) M₂ (U v)

private lemma exists_grouped_starIrreducible_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] (Y : H →L[ℂ] H) :
    ∃ (Q : Type) (_ : Fintype Q) (q : Q → ℕ) (m' : Q → ℕ)
      (W_mat : ∀ α : Q, Matrix (Fin (m' α)) (Fin (m' α)) ℂ)
      (Ξ : PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦ EuclideanSpace ℂ (Fin (m' α))))
        ≃ₗᵢ[ℂ] H),
      (∀ α, 0 < q α) ∧ (∀ α, 0 < m' α) ∧
      (∀ α, IsStarIrreducible (Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat α))) ∧
      (∀ α β, α ≠ β → ¬ IntertwinesMat (W_mat α) (W_mat β)) ∧
      ∀ x, Y (Ξ x) = Ξ (WithLp.toLp 2 fun α ↦ WithLp.toLp 2 fun u ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat α) (x α u)) := by
  classical
  obtain ⟨κ, _, m, Z, Ψ, hm, hZ, hΨ⟩ :=
    exists_starIrreducible_orthog_decomp (Module.finrank ℂ H) rfl Y
  let s_rel : Setoid κ :=
    { r := fun a b ↦ IntertwinesMat (Z a) (Z b)
      iseqv :=
        { refl := fun a ↦ ⟨LinearIsometryEquiv.refl ℂ _, fun _ ↦ rfl⟩
          symm := fun ⟨U, hU⟩ ↦ ⟨U.symm, fun w ↦ U.injective (by
            rw [U.apply_symm_apply, hU, U.apply_symm_apply])⟩
          trans := fun ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ ↦ ⟨U₁.trans U₂, fun v ↦ by
            simp only [LinearIsometryEquiv.trans_apply]; rw [hU₁, hU₂]⟩ } }
  let Q := Quotient s_rel
  let F : Q → Type := fun α ↦ {a : κ // Quotient.mk s_rel a = α}
  have hF_nonempty : ∀ α : Q, Nonempty (F α) := fun α ↦
    let ⟨a, ha⟩ := Quotient.exists_rep α; ⟨⟨a, ha⟩⟩
  let rep : ∀ α : Q, F α := fun α ↦ Classical.arbitrary (F α)
  let m' : Q → ℕ := fun α ↦ m (rep α).val
  let W_mat : ∀ α : Q, Matrix (Fin (m' α)) (Fin (m' α)) ℂ := fun α ↦ Z (rep α).val
  let q : Q → ℕ := fun α ↦ Fintype.card (F α)
  have hq_pos : ∀ α : Q, 0 < q α := fun α ↦ @Fintype.card_pos (F α) _ (hF_nonempty α)
  let eF : ∀ α : Q, Fin (q α) ≃ F α := fun α ↦ (Fintype.equivFin (F α)).symm
  choose U_inter hU_inter using fun (α : Q) (u : Fin (q α)) ↦
    (Quotient.exact ((eF α u).property.trans (rep α).property.symm) : IntertwinesMat (Z
        (eF α u).val) (W_mat α))
  let e_fib : (Σ α : Q, Fin (q α)) ≃ κ :=
    (Equiv.sigmaCongrRight eF).trans (Equiv.sigmaFiberEquiv (Quotient.mk s_rel))
  let G_cur : PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦ EuclideanSpace ℂ (Fin (m' α))))
      ≃ₗᵢ[ℂ] PiLp 2 (fun p : Σ α : Q, Fin (q α) ↦ EuclideanSpace ℂ (Fin (m (e_fib p)))) :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap :=
          { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ (U_inter p.1 p.2).symm (x p.1 p.2)
            map_add' := fun x₁ x₂ ↦ by
              ext p i
              change (U_inter p.1 p.2).symm (x₁ p.1 p.2 + x₂ p.1 p.2) i = _
              rw [map_add]; rfl
            map_smul' := fun c x ↦ by
              ext p i
              change (U_inter p.1 p.2).symm (c • x p.1 p.2) i = _
              rw [map_smul]; rfl }
        norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          simp only [PiLp.norm_sq_eq_of_L2]
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← PiLp.norm_sq_eq_of_L2, ← PiLp.norm_sq_eq_of_L2]
          change ‖(U_inter α u).symm (x α u)‖ ^ 2 = ‖x α u‖ ^ 2
          rw [(U_inter α u).symm.norm_map] }
      fun y ↦ ⟨WithLp.toLp 2 fun α ↦ WithLp.toLp 2 fun u ↦ U_inter α u (y ⟨α, u⟩),
        by ext ⟨α, u⟩ i; exact congrFun (congrArg WithLp.ofLp ((U_inter α u).symm_apply_apply _)) i⟩
  let P_fib := (piLpPullback (fun a : κ ↦ EuclideanSpace ℂ (Fin (m a))) e_fib).symm
  let Ξ := (G_cur.trans P_fib).trans Ψ
  refine ⟨Q, inferInstance, q, m', W_mat, Ξ, hq_pos, fun α ↦ hm (rep α).val,
    fun α ↦ hZ (rep α).val, fun α β hne h_int ↦
      hne ((rep α).property.symm.trans ((Quotient.sound h_int).trans (rep β).property)), fun x ↦ ?_⟩
  change Y (Ψ (P_fib (G_cur x))) = Ψ (P_fib (G_cur _))
  rw [hΨ]
  congr 1
  apply (piLpPullback (fun a : κ ↦ EuclideanSpace ℂ (Fin (m a))) e_fib).injective
  ext ⟨α, u⟩ i
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (Z (e_fib ⟨α, u⟩))
      (P_fib (G_cur x) (e_fib ⟨α, u⟩)) i =
    (P_fib (G_cur _) (e_fib ⟨α, u⟩)) i
  rw [piLpPullback_symm_apply, piLpPullback_symm_apply]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (Z (eF α u).val) ((U_inter α u).symm (x α u)) i =
    (U_inter α u).symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat α) (x α u)) i
  have hsymm := (U_inter α u).injective (by
    rw [(U_inter α u).apply_symm_apply, hU_inter, (U_inter α u).apply_symm_apply] :
    U_inter α u ((U_inter α u).symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat α) (x α u))) =
      U_inter α u (Matrix.toEuclideanCLM (𝕜 := ℂ) (Z (eF α u).val) ((U_inter α u).symm (x α u))))
  rw [hsymm]

private noncomputable def embedGrouped {Q : Type*} [Fintype Q] [DecidableEq Q] {q m' : Q → ℕ}
    (α : Q) (u : Fin (q α)) : EuclideanSpace ℂ (Fin (m' α)) →L[ℂ]
      PiLp 2 (fun β : Q ↦ PiLp 2 (fun _ : Fin (q β) ↦ EuclideanSpace ℂ (Fin (m' β)))) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ PiLp.single 2 α (PiLp.single 2 u w)
      map_add' := fun _ _ ↦ by simp [PiLp.single_add]
      map_smul' := fun c w ↦ by
        ext β v i
        simp only [RingHom.id_apply, PiLp.smul_apply]
        by_cases hβα : β = α
        · subst hβα
          by_cases hvu : v = u
          · subst hvu; simp [smul_eq_mul]
          · simp [hvu]
        · simp [hβα] }
    1 fun w ↦ by
      let z : PiLp 2 (fun β : Q ↦ PiLp 2 (fun _ : Fin (q β) ↦ EuclideanSpace ℂ (Fin (m' β)))) :=
        PiLp.single 2 α (PiLp.single 2 u w)
      change ‖z‖ ≤ 1 * ‖w‖
      dsimp only [z]
      rw [PiLp.norm_single, PiLp.norm_single, one_mul]

private noncomputable def projGrouped {Q : Type*} [Fintype Q] {q m' : Q → ℕ}
    (β : Q) (v : Fin (q β)) :
    PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦ EuclideanSpace ℂ (Fin (m' α)))) →L[ℂ]
      EuclideanSpace ℂ (Fin (m' β)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x β v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ (one_mul ‖x‖).symm ▸ (PiLp.norm_apply_le (x β) v).trans (PiLp.norm_apply_le x β)

private lemma sum_embedGrouped_projGrouped {Q : Type*} [Fintype Q] [DecidableEq Q] {q m' : Q → ℕ}
    (x : PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦ EuclideanSpace ℂ (Fin (m' α))))) :
    (∑ α : Q, ∑ u : Fin (q α), embedGrouped α u (projGrouped α u x)) = x := by
  ext β v i
  change (WithLp.ofLp (∑ α : Q, ∑ u : Fin (q α), embedGrouped α u (x α u)) β).ofLp v i = x β v i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, embedGrouped, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single β]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [huv.symm]
    · exact fun h ↦ (h (Finset.mem_univ v)).elim
  · intro α _ hαβ
    exact Finset.sum_eq_zero fun u _ ↦ by simp [hαβ.symm]
  · exact fun h ↦ (h (Finset.mem_univ β)).elim

private lemma block_scalar_of_comm_grouped {Q : Type*} [Fintype Q]
    {q m' : Q → ℕ} {W_mat : ∀ α : Q, Matrix (Fin (m' α)) (Fin (m' α)) ℂ}
    (hW_irr : ∀ α, IsStarIrreducible (Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat α)))
    (hW_no_int : ∀ α β, α ≠ β → ¬ IntertwinesMat (W_mat α) (W_mat β))
    {Y' S : PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦ EuclideanSpace ℂ (Fin (m' α)))) →L[ℂ]
      PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦ EuclideanSpace ℂ (Fin (m' α))))}
    (hY'_apply : ∀ x α u, Y' x α u = Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat α) (x α u))
    (hSY : S ∘L Y' = Y' ∘L S) (hSYadj : S ∘L Y'.adjoint = Y'.adjoint ∘L S) :
    ∃ M : ∀ α : Q, Matrix (Fin (q α)) (Fin (q α)) ℂ,
      ∀ x β v, S x β v = ∑ u : Fin (q β), M β v u • x β u := by
  classical
  have hY'adj_apply : ∀ x α u,
      Y'.adjoint x α u = (Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat α)).adjoint (x α u) := by
    intro x α u
    let z : PiLp 2 (fun β : Q ↦ PiLp 2 (fun _ : Fin (q β) ↦ EuclideanSpace ℂ (Fin (m' β)))) :=
      WithLp.toLp 2 fun β ↦ WithLp.toLp 2 fun v ↦
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat β)).adjoint (x β v)
    suffices h : Y'.adjoint x = z by rw [h]
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [hY'_apply, ContinuousLinearMap.adjoint_inner_right]
  have h_inter : ∀ {D : PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦
        EuclideanSpace ℂ (Fin (m' α)))) →L[ℂ]
        PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦ EuclideanSpace ℂ (Fin (m' α))))}
      {D_blk : ∀ α : Q, EuclideanSpace ℂ (Fin (m' α)) →L[ℂ] EuclideanSpace ℂ (Fin (m' α))},
      (∀ x α u, D x α u = D_blk α (x α u)) → S ∘L D = D ∘L S →
      ∀ α β u v, (projGrouped β v ∘L S ∘L embedGrouped α u) ∘L D_blk α =
        D_blk β ∘L (projGrouped β v ∘L S ∘L embedGrouped α u) := by
    intro D D_blk hD hSD α β u v
    have hemb : D ∘L embedGrouped (q := q) (m' := m') α u = embedGrouped α u ∘L D_blk α := by
      ext w γ t i
      rw [comp_apply, comp_apply, hD]
      dsimp only [embedGrouped, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hγα : γ = α
      · subst hγα
        by_cases htu : t = u
        · subst htu; simp
        · simp [htu]
      · simp [hγα]
    have hproj : projGrouped (q := q) (m' := m') β v ∘L D = D_blk β ∘L projGrouped β v := by
      ext x i; exact congrFun (congrArg WithLp.ofLp (hD x β v)) i
    rw [comp_assoc, comp_assoc, ← hemb, ← comp_assoc S, hSD, comp_assoc D, ← comp_assoc, hproj,
      comp_assoc]
  have h_off : ∀ α β, α ≠ β → ∀ u v, projGrouped β v ∘L S ∘L embedGrouped α u = 0 :=
    fun α β hne u v ↦ (schur_dichotomy (hW_irr α) (hW_irr β) _
      (h_inter hY'_apply hSY α β u v) (h_inter hY'adj_apply hSYadj α β u v)).resolve_right
      fun ⟨U, hU⟩ ↦ hW_no_int α β hne ⟨U, hU⟩
  choose c hc using fun β v u ↦ schur_self (hW_irr β) (projGrouped β v ∘L S ∘L embedGrouped β u)
    (h_inter hY'_apply hSY β β u v) (h_inter hY'adj_apply hSYadj β β u v)
  refine ⟨fun β ↦ Matrix.of (c β), fun x β v ↦ ?_⟩
  change projGrouped β v (S x) = _
  conv_lhs => rw [← sum_embedGrouped_projGrouped x, map_sum, map_sum]
  simp_rw [map_sum]
  rw [Finset.sum_eq_single β]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (projGrouped β v ∘L S ∘L embedGrouped β u) (x β u) = c β v u • x β u
    rw [hc β v u, smul_apply, id_apply]
  · intro α _ hαβ
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    change (projGrouped β v ∘L S ∘L embedGrouped α u) (x α u) = 0
    rw [h_off α β hαβ u v, zero_apply]
  · exact fun h ↦ (h (Finset.mem_univ β)).elim

private lemma tensor_slot_step_iso {d q m₀ : ℕ} {κ₀ : Type*} [Fintype κ₀]
    {p₀ : κ₀ → Fin d → ℕ} {X₀ : ∀ k : κ₀, ∀ j : Fin d, Matrix (Fin (p₀ k j)) (Fin (p₀ k j)) ℂ}
    {W₀ : Matrix (Fin m₀) (Fin m₀) ℂ} {B₀ : Fin d → Matrix (Fin q) (Fin q) ℂ}
    (Φ₀ : PiLp 2 (fun k : κ₀ ↦ EuclideanSpace ℂ (∀ j : Fin d, Fin (p₀ k j))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin q))
    (hΦ₀ : ∀ j y, Matrix.toEuclideanCLM (𝕜 := ℂ) (B₀ j) (Φ₀ y) =
      Φ₀ (WithLp.toLp 2 fun k ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p₀ k) (X₀ k) j) (y k))) :
    let p' : κ₀ → Fin (d + 1) → ℕ := fun k ↦ Fin.cases m₀ (p₀ k)
    let X' : ∀ k : κ₀, ∀ j : Fin (d + 1), Matrix (Fin (p' k j)) (Fin (p' k j)) ℂ :=
      fun k ↦ Fin.cases W₀ (X₀ k)
    ∃ Θ : PiLp 2 (fun k : κ₀ ↦ EuclideanSpace ℂ (∀ j : Fin (d + 1), Fin (p' k j))) ≃ₗᵢ[ℂ]
        PiLp 2 (fun _ : Fin q ↦ EuclideanSpace ℂ (Fin m₀)),
      (∀ x u, Matrix.toEuclideanCLM (𝕜 := ℂ) W₀ (Θ x u) =
        Θ (WithLp.toLp 2 fun k ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p' k) (X' k) 0) (x k)) u) ∧
      (∀ (j : Fin d) x v, (∑ u : Fin q, B₀ j v u • Θ x u) =
        Θ (WithLp.toLp 2 fun k ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p' k) (X' k) j.succ) (x k))
            v) := by
  intro p' X'
  let sliceR : PiLp 2 (fun k : κ₀ ↦ EuclideanSpace ℂ (∀ j : Fin (d + 1), Fin (p' k j))) →
      Fin m₀ → PiLp 2 (fun k : κ₀ ↦ EuclideanSpace ℂ (∀ j : Fin d, Fin (p₀ k j))) :=
    fun x r ↦ WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun ω ↦ x k (Fin.cases r ω)
  let θ_lin : PiLp 2 (fun k : κ₀ ↦ EuclideanSpace ℂ (∀ j : Fin (d + 1), Fin (p' k j))) →ₗ[ℂ]
      PiLp 2 (fun _ : Fin q ↦ EuclideanSpace ℂ (Fin m₀)) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun u ↦ WithLp.toLp 2 fun r ↦ Φ₀ (sliceR x r) u
      map_add' := fun x₁ x₂ ↦ by
        ext u r
        have hsr : sliceR (x₁ + x₂) r = sliceR x₁ r + sliceR x₂ r := rfl
        change Φ₀ (sliceR (x₁ + x₂) r) u = Φ₀ (sliceR x₁ r) u + Φ₀ (sliceR x₂ r) u
        rw [hsr, map_add]; rfl
      map_smul' := fun c x ↦ by
        ext u r
        have hsr : sliceR (c • x) r = c • sliceR x r := rfl
        change Φ₀ (sliceR (c • x) r) u = c * Φ₀ (sliceR x r) u
        rw [hsr, map_smul]; rfl }
  let hequiv : ∀ k : κ₀, Fin m₀ × (∀ j : Fin d, Fin (p₀ k j)) ≃
      (∀ j : Fin (d + 1), Fin (p' k j)) := fun k ↦
    { toFun := fun rw ↦ Fin.cases rw.1 rw.2
      invFun := fun β ↦ (β 0, fun j ↦ β j.succ)
      left_inv := fun _ ↦ rfl
      right_inv := fun β ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  let θ_iso : PiLp 2 (fun k : κ₀ ↦ EuclideanSpace ℂ (∀ j : Fin (d + 1), Fin (p' k j))) →ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin q ↦ EuclideanSpace ℂ (Fin m₀)) :=
    { toLinearMap := θ_lin
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [PiLp.norm_sq_eq_of_L2]
        dsimp only [θ_lin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_comm]
        have h1 : ∀ r : Fin m₀, (∑ u : Fin q, ‖(Φ₀ (sliceR x r)).ofLp u‖ ^ 2) =
            ∑ k : κ₀, ∑ ω : ∀ j : Fin d, Fin (p₀ k j),
              ‖(x.ofLp k).ofLp (Fin.cases r ω : ∀ i : Fin (d + 1), Fin (p' k i))‖ ^ 2 := fun r ↦ by
          rw [← PiLp.norm_sq_eq_of_L2, Φ₀.norm_map, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change ‖WithLp.toLp 2 (fun ω ↦ x.ofLp k (Fin.cases r ω))‖ ^ 2 = _
          rw [PiLp.norm_sq_eq_of_L2]; rfl
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Fintype.sum_prod_type']
        exact Equiv.sum_comp (hequiv k) fun β ↦ ‖(x.ofLp k).ofLp β‖ ^ 2 }
  have hθ_surj : Function.Surjective θ_iso := fun z ↦ by
    let y := fun r : Fin m₀ ↦ Φ₀.symm (WithLp.toLp 2 fun u ↦ z u r)
    refine ⟨WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun β ↦ y (β 0) k (fun j ↦ β j.succ), ?_⟩
    ext u r
    change Φ₀ (WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun ω ↦ y r k ω) u = z u r
    have hy : (WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun ω ↦ y r k ω) = y r := rfl
    rw [hy, Φ₀.apply_symm_apply]
  let Θ := LinearIsometryEquiv.ofSurjective θ_iso hθ_surj
  refine ⟨Θ, fun x u ↦ ?_, fun j x v ↦ ?_⟩
  · ext r
    rw [Matrix.toEuclideanCLM_apply_apply]
    change (∑ r' : Fin m₀, W₀ r r' * Φ₀ (sliceR x r') u) =
      Φ₀ (sliceR (WithLp.toLp 2 fun k ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p' k) (X' k) 0) (x k)) r) u
    have hslice0 : sliceR (WithLp.toLp 2 fun k ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p' k) (X' k) 0) (x k)) r =
        ∑ r' : Fin m₀, W₀ r r' • sliceR x r' := by
      ext k ω
      simp only [sliceR, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.toEuclideanCLM_apply_apply]
      rw [Matrix.sum_tensorSlotMatrix_mul_fn]
      refine Finset.sum_congr rfl fun (r' : Fin (p' k 0)) _ ↦ ?_
      have hupd : Function.update (Fin.cases r ω : ∀ i : Fin (d + 1), Fin (p' k i)) 0 r' =
          Fin.cases r' ω := by
        funext i
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · rw [Function.update_self]; rfl
        · rw [Function.update_of_ne (Fin.succ_ne_zero i')]; rfl
      rw [hupd]; rfl
    rw [hslice0, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
  · ext r
    have hlhs : (∑ u : Fin q, B₀ j v u • Θ x u) r =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (B₀ j) (Φ₀ (sliceR x r)) v := by
      rw [Matrix.toEuclideanCLM_apply_apply]
      simp [WithLp.ofLp_sum, Finset.sum_apply, Θ, θ_iso, θ_lin]
    rw [hlhs, hΦ₀ j (sliceR x r)]
    suffices harg : (WithLp.toLp 2 fun k ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p₀ k) (X₀ k) j) (sliceR x r k)) =
        sliceR (WithLp.toLp 2 fun k ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p' k) (X' k) j.succ) (x k)) r by
      change (Φ₀ _).ofLp v = (Φ₀ _).ofLp v
      rw [harg]
    ext k ω
    simp only [sliceR, Matrix.toEuclideanCLM_apply_apply]
    rw [Matrix.sum_tensorSlotMatrix_mul_fn, Matrix.sum_tensorSlotMatrix_mul_fn]
    refine Finset.sum_congr rfl fun (q' : Fin (p' k j.succ)) _ ↦ ?_
    have hupd : Function.update (Fin.cases r ω : ∀ i : Fin (d + 1), Fin (p' k i)) j.succ q' =
        Fin.cases r (Function.update ω j q') := by
      funext i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · exact Function.update_of_ne (Fin.succ_ne_zero j).symm q' _
      · by_cases h : i' = j
        · subst h
          have hl : Function.update (Fin.cases r ω : ∀ i : Fin (d + 1), Fin (p' k i))
              i'.succ q' i'.succ = q' := Function.update_self _ _ _
          have hr : Function.update ω i' (q' : Fin (p₀ k i')) i' = q' :=
            Function.update_self _ _ _
          exact hl.trans hr.symm
        · have hl := Function.update_of_ne ((Fin.succ_injective _).ne h) q'
            (Fin.cases r ω : ∀ i : Fin (d + 1), Fin (p' k i))
          have hr := Function.update_of_ne h (q' : Fin (p₀ k j)) ω
          exact hl.trans hr.symm
    rw [hupd]; rfl

private lemma exists_bolotnikovRodman_hilbert_aux :
    ∀ (d : ℕ) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [FiniteDimensional ℂ H] {T : Fin d → H →L[ℂ] H},
      OperatorDilation.IsDoublyCommuting T →
      ∃ (κ : Type) (_ : Fintype κ) (p : κ → Fin d → ℕ)
        (X : ∀ k : κ, ∀ j : Fin d, Matrix (Fin (p k j)) (Fin (p k j)) ℂ)
        (Φ : PiLp 2 (fun k : κ ↦ EuclideanSpace ℂ (∀ j : Fin d, Fin (p k j))) ≃ₗᵢ[ℂ] H),
        (∀ k j, 0 < p k j) ∧
        ∀ j x, T j (Φ x) = Φ (WithLp.toLp 2
          (fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p k) (X k) j) (x k)))
  | 0, H, _, _, _, _, _, _ => by
    let m := Module.finrank ℂ H
    let b : OrthonormalBasis (Fin m) ℂ H := stdOrthonormalBasis ℂ H
    let e0 : ∀ j : Fin 0, Fin (Fin.elim0 j) := fun j ↦ j.elim0
    let g : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℂ (∀ j : Fin 0, Fin (Fin.elim0 j))) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin m) :=
      { toFun := fun x ↦ WithLp.toLp 2 (fun k ↦ x k e0)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ by ext k; rfl }
    let f : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℂ (∀ j : Fin 0, Fin (Fin.elim0 j))) →ₗᵢ[ℂ] H :=
      { toLinearMap := b.repr.symm.toLinearIsometry.toLinearMap.comp g
        norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          change ‖b.repr.symm (WithLp.toLp 2 fun k ↦ x k e0)‖ ^ 2 = ‖x‖ ^ 2
          rw [b.repr.symm.norm_map, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]
          rfl }
    exact ⟨Fin m, inferInstance, fun _ ↦ Fin.elim0, fun _ j ↦ j.elim0,
      LinearIsometryEquiv.ofSurjective f fun v ↦
        ⟨WithLp.toLp 2 (fun k ↦ WithLp.toLp 2 (fun _ ↦ b.repr v k)), b.repr.symm_apply_apply v⟩,
      fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
  | d + 1, H, _, _, _, _, T, hT => by
    classical
    obtain ⟨Q, _, q, m', W_mat, Ξ, hq_pos, hm'_pos, hW_irr, hW_no_int, hΞ_Y⟩ :=
      exists_grouped_starIrreducible_decomp (T 0)
    let E_tot := PiLp 2 (fun α : Q ↦ PiLp 2 (fun _ : Fin (q α) ↦ EuclideanSpace ℂ (Fin (m' α))))
    let Y' : E_tot →L[ℂ] E_tot := conjCLM Ξ (T 0)
    let T' : Fin d → E_tot →L[ℂ] E_tot := fun j ↦ conjCLM Ξ (T j.succ)
    have hY'_apply : ∀ (x : E_tot) (α : Q) (u : Fin (q α)),
        Y' x α u = Matrix.toEuclideanCLM (𝕜 := ℂ) (W_mat α) (x α u) := fun x α u ↦ by
      have h := congrArg Ξ.symm (hΞ_Y x)
      rw [Ξ.symm_apply_apply] at h
      exact congrFun (congrArg WithLp.ofLp (congrFun (congrArg WithLp.ofLp h) α)) u
    have hconj_dc := isDoublyCommuting_conjCLM Ξ hT
    rw [OperatorDilation.isDoublyCommuting_iff] at hconj_dc
    choose B hB using fun j : Fin d ↦ block_scalar_of_comm_grouped hW_irr hW_no_int hY'_apply
      (hconj_dc.1 j.succ 0) (hconj_dc.2 j.succ 0 (Fin.succ_ne_zero j)).symm
    have hT'_adj_apply : ∀ (j : Fin d) (x : E_tot) (α : Q) (v : Fin (q α)),
        (T' j).adjoint x α v = ∑ u : Fin (q α), (B j α)ᴴ v u • x α u := by
      intro j x α v
      let z : E_tot := WithLp.toLp 2 fun β ↦ WithLp.toLp 2 fun w ↦
        ∑ u : Fin (q β), (B j β)ᴴ w u • x β u
      suffices h : (T' j).adjoint x = z by rw [h]
      refine ext_inner_left ℂ fun y ↦ ?_
      rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [PiLp.inner_apply, PiLp.inner_apply]
      calc ∑ w : Fin (q β), ⟪T' j y β w, x β w⟫_ℂ
          = ∑ w : Fin (q β), ∑ u : Fin (q β), ⟪B j β w u • y β u, x β w⟫_ℂ :=
              Finset.sum_congr rfl fun w _ ↦ by rw [hB j y β w, sum_inner]
        _ = ∑ u : Fin (q β), ∑ w : Fin (q β), ⟪y β u, (B j β)ᴴ u w • x β w⟫_ℂ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by
                rw [inner_smul_left, inner_smul_right]; rfl
        _ = ∑ u : Fin (q β), ⟪y β u, z β u⟫_ℂ := Finset.sum_congr rfl fun u _ ↦ by
              dsimp only [z]; rw [inner_sum]
    have hB_dc : ∀ α : Q, Matrix.IsDoublyCommuting (fun j ↦ B j α) := fun α ↦ by
      let e₀ : EuclideanSpace ℂ (Fin (m' α)) := EuclideanSpace.single ⟨0, hm'_pos α⟩ 1
      have he₀ : ∀ c₁ c₂ : ℂ, c₁ • e₀ = c₂ • e₀ → c₁ = c₂ := fun c₁ c₂ h ↦ by
        simpa [e₀] using congrFun (congrArg WithLp.ofLp h) ⟨0, hm'_pos α⟩
      have hop_eq : ∀ {M₁ M₂ N₁ N₂ : Matrix (Fin (q α)) (Fin (q α)) ℂ}
          {S₁ S₂ R₁ R₂ : E_tot →L[ℂ] E_tot},
          (∀ x v, S₁ x α v = ∑ u, M₁ v u • x α u) → (∀ x v, S₂ x α v = ∑ u, M₂ v u • x α u) →
          (∀ x v, R₁ x α v = ∑ u, N₁ v u • x α u) → (∀ x v, R₂ x α v = ∑ u, N₂ v u • x α u) →
          S₁ ∘L R₁ = S₂ ∘L R₂ → M₁ * N₁ = M₂ * N₂ := by
        intro M₁ M₂ N₁ N₂ S₁ S₂ R₁ R₂ hS₁ hS₂ hR₁ hR₂ heq
        ext v w; apply he₀
        let x : E_tot := embedGrouped α w e₀
        have hx : ∀ u : Fin (q α), x α u = if u = w then e₀ else 0 := fun u ↦ by
          dsimp only [x, embedGrouped, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          by_cases huw : u = w
          · subst huw; simp
          · simp [huw]
        have hcalc : ∀ (M N : Matrix (Fin (q α)) (Fin (q α)) ℂ) (S R : E_tot →L[ℂ] E_tot),
            (∀ y v', S y α v' = ∑ u, M v' u • y α u) →
            (∀ y v', R y α v' = ∑ u, N v' u • y α u) →
            (S ∘L R) x α v = (M * N) v w • e₀ := fun M N S R hS hR ↦ by
          rw [comp_apply, hS (R x) v]
          have hRx : ∀ u, R x α u = N u w • e₀ := fun u ↦ by
            rw [hR x u, Finset.sum_eq_single w]
            · simp [hx w]
            · intro u' _ hu'; simp [hx u', hu']
            · exact fun h ↦ (h (Finset.mem_univ w)).elim
          simp_rw [hRx, smul_smul, ← Finset.sum_smul, ← Matrix.mul_apply]
        have h12 : (S₁ ∘L R₁) x α v = (S₂ ∘L R₂) x α v := by rw [heq]
        rwa [hcalc M₁ N₁ S₁ R₁ hS₁ hR₁, hcalc M₂ N₂ S₂ R₂ hS₂ hR₂] at h12
      rw [Matrix.isDoublyCommuting_iff]
      exact ⟨fun i j ↦ hop_eq (hB i · α) (hB j · α) (hB j · α) (hB i · α)
          (hconj_dc.1 i.succ j.succ),
        fun i j hij ↦ hop_eq (hT'_adj_apply j · α) (hB i · α) (hB i · α) (hT'_adj_apply j · α)
          (hconj_dc.2 i.succ j.succ ((Fin.succ_injective _).ne hij))⟩
    have hex_α := fun α : Q ↦ exists_bolotnikovRodman_hilbert_aux d
      (T := fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (B j α))
      (Matrix.isDoublyCommuting_toEuclideanCLM_iff.mpr (hB_dc α))
    choose κ_α inst_α p_α X_α Φ_α hp_α hΦ_α using hex_α
    choose Θ_α hΘ_0 hΘ_succ using fun α : Q ↦
      tensor_slot_step_iso (W₀ := W_mat α) (Φ_α α) (hΦ_α α)
    let κ_tot := Σ α : Q, κ_α α
    let p_tot : κ_tot → Fin (d + 1) → ℕ := fun ⟨α, k⟩ ↦ Fin.cases (m' α) (p_α α k)
    let X_tot : ∀ c : κ_tot, ∀ j : Fin (d + 1), Matrix (Fin (p_tot c j)) (Fin (p_tot c j)) ℂ :=
      fun ⟨α, k⟩ ↦ Fin.cases (W_mat α) (X_α α k)
    let f_iso : PiLp 2 (fun c : κ_tot ↦
          EuclideanSpace ℂ (∀ j : Fin (d + 1), Fin (p_tot c j))) →ₗᵢ[ℂ] E_tot :=
      { toLinearMap :=
          { toFun := fun x ↦ WithLp.toLp 2 fun α ↦ Θ_α α (WithLp.toLp 2 fun k ↦ x ⟨α, k⟩)
            map_add' := fun x₁ x₂ ↦ by
              ext α u r
              change Θ_α α ((WithLp.toLp 2 fun k ↦ x₁ ⟨α, k⟩) +
                (WithLp.toLp 2 fun k ↦ x₂ ⟨α, k⟩)) u r = _
              rw [map_add]; rfl
            map_smul' := fun c x ↦ by
              ext α u r
              change Θ_α α (c • WithLp.toLp 2 fun k ↦ x ⟨α, k⟩) u r = _
              rw [map_smul]; rfl }
        norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          change ‖WithLp.toLp 2 (fun α : Q ↦ Θ_α α (WithLp.toLp 2 fun k ↦ x ⟨α, k⟩))‖ ^ 2 =
            ‖x‖ ^ 2
          rw [PiLp.norm_sq_eq_of_L2 (x := WithLp.toLp 2 (fun α : Q ↦
            Θ_α α (WithLp.toLp 2 fun k ↦ x ⟨α, k⟩)))]
          rw [PiLp.norm_sq_eq_of_L2 (x := x), Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [(Θ_α α).norm_map, PiLp.norm_sq_eq_of_L2] }
    have hf_surj : Function.Surjective f_iso := fun y ↦
      ⟨WithLp.toLp 2 fun ⟨α, k⟩ ↦ (Θ_α α).symm (y α) k, by
        ext α u r
        change Θ_α α ((Θ_α α).symm (y α)) u r = y α u r
        rw [(Θ_α α).apply_symm_apply]⟩
    refine ⟨κ_tot, inferInstance, p_tot, X_tot,
      (LinearIsometryEquiv.ofSurjective f_iso hf_surj).trans Ξ,
      fun ⟨α, k⟩ j ↦ Fin.cases (hm'_pos α) (hp_α α k) j, fun j x ↦ ?_⟩
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · change T 0 (Ξ (f_iso x)) = Ξ (f_iso _)
      rw [hΞ_Y]; congr 1; ext α u r
      exact congrFun (congrArg WithLp.ofLp (hΘ_0 α (WithLp.toLp 2 fun k ↦ x ⟨α, k⟩) u)) r
    · change T i.succ (Ξ (f_iso x)) = Ξ (f_iso _)
      apply Ξ.symm.injective
      rw [Ξ.symm_apply_apply]
      change T' i (f_iso x) = f_iso _
      ext α v r
      rw [hB i (f_iso x) α v]
      exact congrFun (congrArg WithLp.ofLp (hΘ_succ α i (WithLp.toLp 2 fun k ↦ x ⟨α, k⟩) v)) r

/-- **Hilbert-space Bolotnikov–Rodman normal form**: every doubly commuting tuple
`T : Fin d → H →L[ℂ] H` on a finite-dimensional complex Hilbert space `H` is unitarily equivalent
to an `ℓ²`-direct sum of tensor-slot matrix tuples with positive factor dimensions. -/
theorem exists_bolotnikovRodman_normalForm {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] {T : Fin d → H →L[ℂ] H}
    (hT : OperatorDilation.IsDoublyCommuting T) :
    ∃ (ℓ : ℕ) (p : Fin ℓ → Fin d → ℕ)
      (X : ∀ k : Fin ℓ, ∀ j : Fin d, Matrix (Fin (p k j)) (Fin (p k j)) ℂ)
      (Φ : PiLp 2 (fun k : Fin ℓ ↦ EuclideanSpace ℂ (∀ j : Fin d, Fin (p k j))) ≃ₗᵢ[ℂ] H),
      (∀ k j, 0 < p k j) ∧
      ∀ j x k, (Φ.symm (T j (Φ x))) k =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p k) (X k) j) (x k) := by
  classical
  let m := Module.finrank ℂ H
  let b : OrthonormalBasis (Fin m) ℂ H := stdOrthonormalBasis ℂ H
  obtain ⟨κ, _, p₀, X₀, Φ₀, hp₀, hΦ₀⟩ :=
    exists_bolotnikovRodman_hilbert_aux d (isDoublyCommuting_conjCLM b.repr.symm hT)
  let ℓ := Fintype.card κ
  let e : Fin ℓ ≃ κ := (Fintype.equivFin κ).symm
  let p : Fin ℓ → Fin d → ℕ := fun k ↦ p₀ (e k)
  let X : ∀ k : Fin ℓ, ∀ j : Fin d, Matrix (Fin (p k j)) (Fin (p k j)) ℂ := fun k ↦ X₀ (e k)
  let R := (piLpPullback (fun a : κ ↦ EuclideanSpace ℂ (∀ j : Fin d, Fin (p₀ a j))) e).symm
  let Φ := (R.trans Φ₀).trans b.repr.symm
  refine ⟨ℓ, p, X, Φ, fun k j ↦ hp₀ (e k) j, fun j x k ↦ ?_⟩
  have hfwd : T j (Φ x) = Φ (WithLp.toLp 2 fun k' ↦
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p k') (X k') j) (x k')) := by
    change T j (b.repr.symm (Φ₀ (R x))) = b.repr.symm (Φ₀ (R _))
    apply b.repr.injective
    have h0 := hΦ₀ j (R x)
    rw [conjCLM_apply, LinearIsometryEquiv.symm_symm] at h0
    rw [h0, b.repr.apply_symm_apply]
    apply congrArg Φ₀
    apply (piLpPullback (fun a : κ ↦ EuclideanSpace ℂ (∀ j : Fin d, Fin (p₀ a j))) e).injective
    ext k' α
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.tensorSlotMatrix (p₀ (e k')) (X₀ (e k')) j)
        (R x (e k')) α = (R _ (e k')) α
    rw [piLpPullback_symm_apply, piLpPullback_symm_apply]
  rw [hfwd, Φ.symm_apply_apply]

end ContinuousLinearMap

namespace Matrix

/-- **Bolotnikov–Rodman Theorem 1.1**: every doubly commuting tuple `A : Fin d → Matrix n n ℂ` of
complex square matrices is unitarily conjugate (`U * A j * Uᴴ` with `U ∈ Matrix.unitaryGroup n ℂ`)
to a simultaneously reindexed block-diagonal direct sum of tensor-slot matrix tuples with positive
factor dimensions. -/
theorem exists_bolotnikovRodman_normalForm {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {A : Fin d → Matrix n n ℂ} (hA : IsDoublyCommuting A) :
    ∃ (ℓ : ℕ) (p : Fin ℓ → Fin d → ℕ)
      (X : ∀ k : Fin ℓ, ∀ j : Fin d, Matrix (Fin (p k j)) (Fin (p k j)) ℂ)
      (e : (Σ k : Fin ℓ, ∀ j : Fin d, Fin (p k j)) ≃ n)
      (U : Matrix n n ℂ),
      U ∈ Matrix.unitaryGroup n ℂ ∧ (∀ k j, 0 < p k j) ∧
      ∀ j : Fin d, U * A j * Uᴴ =
        Matrix.reindex e e (Matrix.blockDiagonal' (fun k ↦ tensorSlotMatrix (p k) (X k) j)) := by
  obtain ⟨ℓ, p, X, Φ, hp, hΦ⟩ := ContinuousLinearMap.exists_bolotnikovRodman_normalForm
    (H := EuclideanSpace ℂ n) (isDoublyCommuting_toEuclideanCLM_iff.mpr hA)
  let S := Σ k : Fin ℓ, ∀ j : Fin d, Fin (p k j)
  let flat_iso : EuclideanSpace ℂ S →ₗᵢ[ℂ]
      PiLp 2 (fun k : Fin ℓ ↦ EuclideanSpace ℂ (∀ j : Fin d, Fin (p k j))) :=
    { toLinearMap :=
        { toFun := fun y ↦ WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun α ↦ y ⟨k, α⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      norm_map' := fun y ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [PiLp.norm_sq_eq_of_L2]
        exact (Fintype.sum_sigma (f := fun s : S ↦ ‖y.ofLp s‖ ^ 2)).symm }
  have hflat_surj : Function.Surjective flat_iso := fun x ↦
    ⟨WithLp.toLp 2 fun s ↦ x s.1 s.2, rfl⟩
  let Ψ_S : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    (LinearIsometryEquiv.ofSurjective flat_iso hflat_surj).trans Φ
  have hcard : Fintype.card S = Fintype.card n := by
    simpa [finrank_euclideanSpace] using Ψ_S.toLinearEquiv.finrank_eq
  let e : S ≃ n := Fintype.equivOfCardEq hcard
  let R_e : EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ n :=
    ContinuousLinearMap.piLpPullback (fun _ : n ↦ ℂ) e |>.symm
  have hR_e_symm : ∀ (z : EuclideanSpace ℂ n) (s : S), R_e.symm z s = z (e s) :=
    fun _ _ ↦ rfl
  let W : EuclideanSpace ℂ n ≃ₗᵢ[ℂ] EuclideanSpace ℂ n := Ψ_S.symm.trans R_e
  let U : Matrix n n ℂ :=
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm W.toLinearIsometry.toContinuousLinearMap
  have hU_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) U = W.toLinearIsometry.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply _
  have hUh_clm : Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ =
      W.symm.toLinearIsometry.toContinuousLinearMap := by
    rw [← Matrix.adjoint_toEuclideanCLM, hU_clm]
    ext z : 1
    refine ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪W v, z⟫_ℂ = ⟪v, W.symm z⟫_ℂ
    rw [← W.inner_map_map v (W.symm z), W.apply_symm_apply]
  have hU_unit : U ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    apply (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (star U * U) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (star U) * Matrix.toEuclideanCLM (𝕜 := ℂ) U :=
      map_mul (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) _ _
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (star U * U) = Matrix.toEuclideanCLM (𝕜 := ℂ) 1
    rw [hmul, map_one, show star U = Uᴴ from rfl, hUh_clm, hU_clm]
    ext v : 1
    exact W.symm_apply_apply v
  refine ⟨ℓ, p, X, e, U, hU_unit, hp, fun j ↦ ?_⟩
  apply (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).injective
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A j * Uᴴ) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) U * Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ := by
    rw [map_mul, map_mul]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A j * Uᴴ) = _
  rw [hmul]
  ext z b
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) U * Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ) z b =
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.reindex e e (Matrix.blockDiagonal' (fun k ↦ tensorSlotMatrix (p k) (X k) j))) z b
  rw [hU_clm, hUh_clm]
  change R_e (Ψ_S.symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) (Ψ_S (R_e.symm z)))) b = _
  have hΨ_S : Ψ_S.symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) (Ψ_S (R_e.symm z))) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.blockDiagonal' (fun k ↦ tensorSlotMatrix (p k) (X k) j)) (R_e.symm z) := by
    ext ⟨k, α⟩
    have h1 := congrFun (congrArg WithLp.ofLp (hΦ j (flat_iso (R_e.symm z)) k)) α
    change (Φ.symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) (Φ (flat_iso (R_e.symm z))))) k α = _
      at h1
    have h2 : Ψ_S.symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) (Ψ_S (R_e.symm z))) ⟨k, α⟩ =
        (Φ.symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) (Φ (flat_iso (R_e.symm z))))) k α := by
      let w := Φ.symm (Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) (Φ (flat_iso (R_e.symm z))))
      let y₀ : EuclideanSpace ℂ S := WithLp.toLp 2 fun s : S ↦ w s.1 s.2
      have hw : (LinearIsometryEquiv.ofSurjective flat_iso hflat_surj) y₀ = w := rfl
      change ((LinearIsometryEquiv.ofSurjective flat_iso hflat_surj).symm w) ⟨k, α⟩ = w k α
      rw [← hw, (LinearIsometryEquiv.ofSurjective flat_iso hflat_surj).symm_apply_apply]
      rfl
    rw [h2, h1, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
      Fintype.sum_sigma, Finset.sum_eq_single k]
    · refine (Finset.sum_congr rfl fun β _ ↦ ?_).symm
      rw [Matrix.blockDiagonal'_apply_eq]; rfl
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun β _ ↦ by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk'.symm, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ k)).elim
  rw [hΨ_S]
  have hR_b : ∀ y : EuclideanSpace ℂ S, R_e y b = y (e.symm b) := fun y ↦ by
    have h := ContinuousLinearMap.piLpPullback_symm_apply (E := fun _ : n ↦ ℂ) e y (e.symm b)
    rwa [e.apply_symm_apply] at h
  rw [hR_b, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hR_e_symm, Equiv.symm_apply_apply]

/-- **Bolotnikov–Rodman Theorem 3.1**: for any finite doubly commuting family
`A : ι → Matrix n n ℂ` of complex square matrices, `ContinuousLinearMap.jointNumericalRange` of
the induced operators on `EuclideanSpace ℂ n` is convex. -/
theorem convex_jointNumericalRange_of_isDoublyCommuting {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] {A : ι → Matrix n n ℂ} (hA : IsDoublyCommuting A) :
    Convex ℝ (ContinuousLinearMap.jointNumericalRange
      (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i))) := by
  cases nonempty_fintype ι
  let d := Fintype.card ι
  let eι : ι ≃ Fin d := Fintype.equivFin ι
  let A' : Fin d → Matrix n n ℂ := fun j ↦ A (eι.symm j)
  have hA' : IsDoublyCommuting A' := by
    rw [isDoublyCommuting_iff] at hA ⊢
    exact ⟨fun j₁ j₂ ↦ hA.1 _ _, fun j₁ j₂ hj ↦ hA.2 _ _ (eι.symm.injective.ne hj)⟩
  obtain ⟨ℓ, p, X, e, U, hU, -, hnorm_eq⟩ := exists_bolotnikovRodman_normalForm hA'
  have hconv_fin : Convex ℝ (ContinuousLinearMap.jointNumericalRange
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A' j))) := by
    rw [← jointNumericalRange_toEuclideanCLM_conj_unitary hU A']
    have hfun : (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A' j * Uᴴ)) =
        fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Matrix.reindex e e (Matrix.blockDiagonal' (fun k ↦ tensorSlotMatrix (p k) (X k) j))) :=
      funext fun j ↦ congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (hnorm_eq j)
    rw [hfun, jointNumericalRange_toEuclideanCLM_reindex]
    exact convex_jointNumericalRange_toEuclideanCLM_blockDiagonal' fun k ↦
      convex_jointNumericalRange_tensorSlotMatrix (p k) (X k)
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  obtain ⟨x₁, hx₁, hw₁_eq⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp hw₁
  obtain ⟨x₂, hx₂, hw₂_eq⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp hw₂
  have hw₁' : WithLp.toLp 2 (fun j ↦ w₁ (eι.symm j)) ∈ ContinuousLinearMap.jointNumericalRange
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A' j)) :=
    ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨x₁, hx₁, fun j ↦ hw₁_eq (eι.symm j)⟩
  have hw₂' : WithLp.toLp 2 (fun j ↦ w₂ (eι.symm j)) ∈ ContinuousLinearMap.jointNumericalRange
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A' j)) :=
    ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨x₂, hx₂, fun j ↦ hw₂_eq (eι.symm j)⟩
  obtain ⟨x, hx, hx_eq⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp
    (hconv_fin hw₁' hw₂' ha hb hab)
  refine ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨x, hx, fun i ↦ ?_⟩
  simpa [A'] using hx_eq (eι i)

/-- `Matrix.jointNumericalRange` of any finite doubly commuting family of complex square matrices
is convex. -/
theorem IsDoublyCommuting.convex_jointNumericalRange {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] {A : ι → Matrix n n ℂ} (hA : IsDoublyCommuting A) :
    Convex ℝ (Matrix.jointNumericalRange A) := by
  rw [← image_ofLp_jointNumericalRange_toEuclideanCLM]
  exact (convex_jointNumericalRange_of_isDoublyCommuting hA).linear_image
    (WithLp.linearEquiv 2 ℝ (ι → ℂ)).toLinearMap

end Matrix

namespace ContinuousLinearMap

/-- On any finite-dimensional complex Hilbert space `H`, the joint numerical range of a finite
doubly commuting operator family `T : ι → H →L[ℂ] H` is convex. -/
theorem convex_jointNumericalRange_of_isDoublyCommuting {ι H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {T : ι → H →L[ℂ] H} (hT : OperatorDilation.IsDoublyCommuting T) :
    Convex ℝ (ContinuousLinearMap.jointNumericalRange T) := by
  let m := Module.finrank ℂ H
  let b : OrthonormalBasis (Fin m) ℂ H := stdOrthonormalBasis ℂ H
  let T₀ : ι → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    fun i ↦ conjCLM b.repr.symm (T i)
  let A : ι → Matrix (Fin m) (Fin m) ℂ :=
    fun i ↦ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).symm (T₀ i)
  have hAT₀ : (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i)) = T₀ :=
    funext fun i ↦ (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)).apply_symm_apply (T₀ i)
  have hA_dc : Matrix.IsDoublyCommuting A :=
    Matrix.isDoublyCommuting_toEuclideanCLM_iff.mp
      (hAT₀.symm ▸ isDoublyCommuting_conjCLM b.repr.symm hT)
  rw [← ContinuousLinearMap.jointNumericalRange_linearIsometryEquiv_conj b.repr.symm T]
  change Convex ℝ (ContinuousLinearMap.jointNumericalRange T₀)
  rw [← hAT₀]
  exact Matrix.convex_jointNumericalRange_of_isDoublyCommuting hA_dc

end ContinuousLinearMap
