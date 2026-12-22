/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.IndexTheory.HodgeRegularity
import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility

/-!
# The Hodge Decomposition and Hodge Isomorphism Theorem

This module proves the Hodge theorem on a compact oriented boundaryless smooth Riemannian manifold
`(M, g, o)` modelled on `Euc m` (`m ≥ 1`):

* `TauCeti.HodgeSobolev.finiteDimensional_harmonicForms`: the space `harmonicForms o hkl` of
  harmonic `k`-forms is finite-dimensional.
* `TauCeti.HodgeSobolev.hodge_decomposition`: every smooth `k`-form decomposes into
  `harmonicForms o hkl ⊔ exactForms (𝓡 m) M k ⊔ coexactForms o hkl`.
* `TauCeti.HodgeSobolev.hodge_theorem_model`: `harmonicForms o hkl` is finite-dimensional and maps
  bijectively onto `deRhamCohomology (𝓡 m) M k` via `harmonicForms.toDeRhamCohomology o hkl`.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace TauCeti

namespace HodgeSobolev

open HodgeLocal

section HodgeTheorem

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc m) M]
  [IsManifold (𝓡 m) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M]
  [RiemannianBundle (TangentSpace (M := M) (𝓡 m))]
  [IsContMDiffRiemannianBundle (𝓡 m) ∞ (Euc m) (TangentSpace (M := M) (𝓡 m))]
  [NeZero m]

omit [CompactSpace M] [BoundarylessManifold (𝓡 m) M] [T2Space M] [NeZero m] in
private theorem hodgeLaplacian_mem_exact_sup_coexact (o : Manifold.Orientation (𝓡 m) M (Fin m))
    {k l : ℕ} (hkl : k + l = m) (β : SmoothForm (𝓡 m) M ℝ k) :
    SmoothForm.hodgeLaplacian o hkl β ∈ exactForms (𝓡 m) M k ⊔ coexactForms o hkl := by
  rcases k with _ | k <;> rcases l with _ | l
  · rw [SmoothForm.hodgeLaplacian_zero_zero]
    exact zero_mem _
  · rw [SmoothForm.hodgeLaplacian_zero_add_one o hkl (by omega)]
    exact Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).mpr ⟨_, rfl⟩)
  · rw [SmoothForm.hodgeLaplacian_add_one_zero]
    exact Submodule.mem_sup_left (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ _)
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one o hkl (by omega)]
    exact add_mem
      (Submodule.mem_sup_right ((mem_coexactForms_add_one o hkl _).mpr ⟨_, rfl⟩))
      (Submodule.mem_sup_left (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ _))

/-- **Finite-dimensionality of harmonic forms**: on a compact oriented boundaryless smooth
Riemannian manifold `(M, g, o)` modelled on `Euc m` (`m ≥ 1`), the space of harmonic `k`-forms is
finite-dimensional. -/
theorem finiteDimensional_harmonicForms (o : Manifold.Orientation (𝓡 m) M (Fin m))
    {k l : ℕ} (hkl : k + l = m) :
    FiniteDimensional ℝ (harmonicForms o hkl) := by
  have hG : ∀ w : FormH1 o hkl,
      (1 : ℝ) * ‖w‖ ^ 2 ≤ dirichletForm o hkl w w + (1 : ℝ) * ‖toL2 o hkl w‖ ^ 2 := fun w ↦ by
    rw [one_mul, one_mul, norm_sq_eq_dirichletForm_add]
  have hker_fin : FiniteDimensional ℝ (dirichletForm o hkl).ker :=
    (isCompactOperator_toL2 o hkl).finiteDimensional_ker_of_garding zero_lt_one hG
  let ι : harmonicForms o hkl →ₗ[ℝ] (dirichletForm o hkl).ker :=
    { toFun := fun α ↦ ⟨ofSmoothH1 o hkl α.val, by
        rw [LinearMap.mem_ker]
        ext v
        rw [zero_apply]
        change dirichletForm o hkl (ofSmoothH1 o hkl α.val) v = 0
        rw [dirichletForm_comm, dirichletForm_ofSmoothH1_right,
          (mem_harmonicForms o hkl α.val).mp α.property, map_zero, inner_zero_right]⟩
      map_add' := fun α β ↦ Subtype.ext (map_add (ofSmoothH1 o hkl) α.val β.val)
      map_smul' := fun r α ↦ Subtype.ext (map_smul (ofSmoothH1 o hkl) r α.val) }
  have hι_inj : Function.Injective ι := by
    intro α β h
    have hH1 : ofSmoothH1 o hkl α.val = ofSmoothH1 o hkl β.val := congrArg Subtype.val h
    have hL2 : ofSmoothL2 o hkl α.val = ofSmoothL2 o hkl β.val := by
      rw [← toL2_ofSmoothH1 o hkl α.val, ← toL2_ofSmoothH1 o hkl β.val, hH1]
    exact Subtype.ext (ofSmoothL2_injective o hkl hL2)
  let _ := hker_fin
  exact FiniteDimensional.of_injective ι hι_inj

/-- **Hodge decomposition**: every smooth `k`-form on a compact oriented boundaryless smooth
Riemannian manifold `(M, g, o)` modelled on `Euc m` (`m ≥ 1`) lies in
`harmonicForms o hkl ⊔ exactForms (𝓡 m) M k ⊔ coexactForms o hkl`. -/
theorem hodge_decomposition (o : Manifold.Orientation (𝓡 m) M (Fin m))
    {k l : ℕ} (hkl : k + l = m) (α : SmoothForm (𝓡 m) M ℝ k) :
    α ∈ harmonicForms o hkl ⊔ exactForms (𝓡 m) M k ⊔ coexactForms o hkl := by
  let _ : FiniteDimensional ℝ (harmonicForms o hkl) := finiteDimensional_harmonicForms o hkl
  let H_L2 : Submodule ℝ (FormL2 o hkl) := (harmonicForms o hkl).map (ofSmoothL2 o hkl)
  let ιH : harmonicForms o hkl →ₗ[ℝ] H_L2 :=
    { toFun := fun γ ↦ ⟨ofSmoothL2 o hkl γ.val, Submodule.mem_map_of_mem γ.property⟩
      map_add' := fun a b ↦ Subtype.ext (map_add (ofSmoothL2 o hkl) a.val b.val)
      map_smul' := fun r a ↦ Subtype.ext (map_smul (ofSmoothL2 o hkl) r a.val) }
  have hιH_surj : Function.Surjective ιH := by
    rintro ⟨y, hy⟩
    obtain ⟨γ, hγ, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨γ, hγ⟩, rfl⟩
  let _ : FiniteDimensional ℝ H_L2 := Module.Finite.of_surjective ιH hιH_surj
  let _ : CompleteSpace H_L2 := FiniteDimensional.completeSpace ℝ H_L2
  -- Project `ofSmoothL2 o hkl α` orthogonally onto `H_L2`.
  have hp_mem : H_L2.starProjection (ofSmoothL2 o hkl α) ∈ H_L2 :=
    H_L2.starProjection_apply_mem (ofSmoothL2 o hkl α)
  obtain ⟨αH, hαH_mem, hαH_eq⟩ := Submodule.mem_map.mp hp_mem
  let η : SmoothForm (𝓡 m) M ℝ k := α - αH
  have hη_orth : ∀ γ ∈ harmonicForms o hkl, ⟪ofSmoothL2 o hkl η, ofSmoothL2 o hkl γ⟫_ℝ = 0 := by
    intro γ hγ
    have hmem : ofSmoothL2 o hkl γ ∈ H_L2 := Submodule.mem_map_of_mem hγ
    have heq : ofSmoothL2 o hkl η =
        ofSmoothL2 o hkl α - H_L2.starProjection (ofSmoothL2 o hkl α) := by
      rw [map_sub, hαH_eq]
    rw [heq]
    exact H_L2.starProjection_inner_eq_zero (ofSmoothL2 o hkl α) (ofSmoothL2 o hkl γ) hmem
  -- Solve `dirichletForm w v = ⟪ofSmoothL2 η, toL2 v⟫` using the Gårding Fredholm alternative.
  have hG : ∀ w : FormH1 o hkl,
      (1 : ℝ) * ‖w‖ ^ 2 ≤ dirichletForm o hkl w w + (1 : ℝ) * ‖toL2 o hkl w‖ ^ 2 := fun w ↦ by
    rw [one_mul, one_mul, norm_sq_eq_dirichletForm_add]
  let ℓ : StrongDual ℝ (FormH1 o hkl) := (innerSL ℝ (ofSmoothL2 o hkl η)).comp (toL2 o hkl)
  have hcompat : ∀ u : FormH1 o hkl, (∀ v : FormH1 o hkl, dirichletForm o hkl v u = 0) →
      ℓ u = 0 := by
    intro u hu
    have hu_weak : ∀ v : FormH1 o hkl,
        dirichletForm o hkl u v = ⟪ofSmoothL2 o hkl 0, toL2 o hkl v⟫_ℝ := fun v ↦ by
      rw [dirichletForm_comm, hu v, map_zero, inner_zero_left]
    obtain ⟨γ, rfl, hΔγ⟩ := exists_smooth_of_weak_laplacian o hkl u 0 hu_weak
    have hγ_harm : γ ∈ harmonicForms o hkl := (mem_harmonicForms o hkl γ).mpr hΔγ
    change ⟪ofSmoothL2 o hkl η, toL2 o hkl (ofSmoothH1 o hkl γ)⟫_ℝ = 0
    rw [toL2_ofSmoothH1]
    exact hη_orth γ hγ_harm
  obtain ⟨w, hw⟩ :=
    ((isCompactOperator_toL2 o hkl).exists_forall_apply_eq_iff_of_garding zero_lt_one hG ℓ).mpr
      hcompat
  obtain ⟨β, _, hΔβ⟩ := exists_smooth_of_weak_laplacian o hkl w η hw
  have hα_eq : α = αH + SmoothForm.hodgeLaplacian o hkl β := by
    rw [hΔβ]
    simp [η]
  rw [hα_eq, sup_assoc]
  exact Submodule.add_mem_sup hαH_mem (hodgeLaplacian_mem_exact_sup_coexact o hkl β)

/-- **Hodge theorem on a Euclidean-modelled closed oriented smooth Riemannian manifold**:
`harmonicForms o hkl` is finite-dimensional and maps bijectively onto
`deRhamCohomology (𝓡 m) M k`. -/
theorem hodge_theorem_model (o : Manifold.Orientation (𝓡 m) M (Fin m))
    {k l : ℕ} (hkl : k + l = m) :
    FiniteDimensional ℝ (harmonicForms o hkl) ∧
      Function.Bijective (harmonicForms.toDeRhamCohomology o hkl) := by
  refine ⟨finiteDimensional_harmonicForms o hkl,
    harmonicForms.toDeRhamCohomology_injective o hkl, fun c ↦ ?_⟩
  obtain ⟨⟨α, hα_closed⟩, rfl⟩ := deRhamCohomology.mk_surjective (I := 𝓡 m) k c
  have hmem : α ∈ closedForms (𝓡 m) M k ⊓
      (harmonicForms o hkl ⊔ exactForms (𝓡 m) M k ⊔ coexactForms o hkl) :=
    ⟨hα_closed, hodge_decomposition o hkl α⟩
  rw [closedForms_inf_sup_coexactForms o hkl] at hmem
  obtain ⟨αH, hαH, αE, hαE, hsum⟩ := Submodule.mem_sup.mp hmem
  refine ⟨⟨αH, hαH⟩, ?_⟩
  rw [harmonicForms.toDeRhamCohomology_apply, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  have hdiff : αH - α = -αE := by
    rw [← hsum]
    abel
  change αH - α ∈ exactForms (𝓡 m) M k
  rw [hdiff]
  exact neg_mem hαE

end HodgeTheorem

end HodgeSobolev

end TauCeti
