/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.ComplexGroup.RadicalLinearizer
public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.TopologicalMonoid

import PaperLib.Geometry.Lie.ComplexGroup.MorimotoAbelian
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Geometry.Lie.Adjoint.Compact
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Exponential.Units.Compatibility
import TauCeti.Geometry.Lie.Subgroup.Differential

/-!
# Solvable Complex Lie Groups, Compact Subgroups, and Linearizer Reductions

This module develops standard-Lean-axioms structural results for finite-dimensional complex
analytic Lie groups `[LieGroup 𝓘(ℂ, E) ω G]`:

1. **Compact connected subgroups of solvable complex Lie groups**: every compact connected subgroup
   `K ≤ G` of a finite-dimensional complex Lie group whose complex Lie algebra is solvable is
   commutative (`PaperLib.ComplexLieGroup.isMulCommutative_of_isCompact_connected_isSolvable`).
2. **Representations with discrete central kernel**: every connected finite-dimensional complex Lie
   group with trivial complex linearizer admits a finite-dimensional holomorphic representation
   whose kernel is discrete and central
   (`PaperLib.ComplexLieGroup.exists_holomorphic_rep_discrete_ker`).
3. **Covering projections and finite generation of discrete normal subgroups**: the quotient
   projection `G → G ⧸ D` by a closed discrete normal subgroup is a covering map
   (`PaperLib.ComplexLieGroup.isCoveringMap_quotientMk_of_discrete`), so finite generation of
   `FundamentalGroup (G ⧸ D) 1` implies `Group.FG D`
   (`PaperLib.ComplexLieGroup.group_fg_of_discrete_normal_of_fg_fundamentalGroup`).
4. **Lie's theorem and solvable linearizer criterion**: on a connected solvable complex Lie group
   `R`, every holomorphic representation is unipotent on the holomorphic character kernel
   (`PaperLib.ComplexLieGroup.isUnipotent_of_mem_characterKer_of_isSolvable`), and if `R` has
   trivial complex linearizer and a holomorphic representation with finitely generated discrete
   kernel, then `R` is complex-linear
   (`PaperLib.ComplexLieGroup.isComplexLinearLieGroup_of_exists_fg_discrete_ker`).

## References

* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (CC BY 4.0). -/

public section

open Filter Function LieGroup Manifold Set Topology TauCeti.Lie
open scoped ContDiff LieGroup Manifold Pointwise Topology

noncomputable section

namespace PaperLib.ComplexLieGroup

/-! ### 1. Compact connected subgroups of solvable complex Lie groups -/

section CompactSolvable

private lemma isSolvable_restrictScalars {L : Type*} [LieRing L]
    [LieAlgebra.IsSolvable L] : LieAlgebra.IsSolvable (RestrictScalars ℝ ℂ L) := by
  let a := RestrictScalars.addEquiv ℝ ℂ L
  let e : RestrictScalars ℝ ℂ L ≃ₗ⁅ℤ⁆ L :=
    { toFun := a
      invFun := a.symm
      left_inv := a.left_inv
      right_inv := a.right_inv
      map_add' := a.map_add
      map_smul' := fun n x ↦ by simp [a]
      map_lie' := fun {_ _} ↦ rfl }
  exact (LieAlgebra.solvable_iff_equiv_solvable e).mpr inferInstance

private lemma isSolvable_of_injective_lieHom {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁]
    [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] [LieAlgebra.IsSolvable L₂]
    (f : L₁ →ₗ⁅R⁆ L₂) (hf : Function.Injective f) : LieAlgebra.IsSolvable L₁ := by
  let fZ : L₁ →ₗ⁅ℤ⁆ L₂ :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun n a ↦ map_zsmul f n a,
      map_lie' := fun {a b} ↦ f.map_lie a b }
  have hle : ∀ k : ℕ, ∀ x ∈ LieAlgebra.derivedSeries ℤ L₁ k,
      fZ x ∈ LieAlgebra.derivedSeries ℤ L₂ k := by
    intro k
    induction k with
    | zero => intro _ _; trivial
    | succ k ih =>
      let target : LieIdeal ℤ L₁ :=
        { carrier := { x | fZ x ∈ LieAlgebra.derivedSeries ℤ L₂ (k + 1) }
          zero_mem' := by simp [zero_mem]
          add_mem' := fun ha hb ↦ by
            change fZ (_ + _) ∈ LieAlgebra.derivedSeries ℤ L₂ (k + 1)
            rw [map_add]; exact add_mem ha hb
          smul_mem' := fun n x hx ↦ by
            change fZ (n • x) ∈ LieAlgebra.derivedSeries ℤ L₂ (k + 1)
            rw [map_zsmul]; exact Submodule.smul_mem _ n hx
          lie_mem := fun {x y} hy ↦ by
            change fZ ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℤ L₂ (k + 1)
            rw [fZ.map_lie]
            exact (LieAlgebra.derivedSeries ℤ L₂ (k + 1)).lie_mem hy }
      have hsub : LieAlgebra.derivedSeries ℤ L₁ (k + 1) ≤ target := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def, LieSubmodule.lie_le_iff]
        intro a ha b hb
        change fZ ⁅a, b⁆ ∈ LieAlgebra.derivedSeries ℤ L₂ (k + 1)
        rw [fZ.map_lie, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def]
        exact LieSubmodule.lie_mem_lie (ih a ha) (ih b hb)
      exact fun x hx ↦ hsub hx
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := ℤ) (L := L₂)
  refine ⟨k, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hx' := hle k x hx
  rw [hk, LieSubmodule.mem_bot] at hx'
  exact hf (hx'.trans (map_zero f).symm)

private lemma isMulCommutative_of_connected_isLieAbelian {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ConnectedSpace G] [IsLieAbelian (LeftInvariantDerivation 𝓘(ℝ, E) G)] :
    IsMulCommutative G := by
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : T2Space G := 𝓘(ℝ, E).t2Space_of_lieGroup ∞
  have hcomm_exp : ∀ X Y : LeftInvariantDerivation 𝓘(ℝ, E) G,
      Commute (lieExp (I := 𝓘(ℝ, E)) X) (lieExp (I := 𝓘(ℝ, E)) Y) := fun X Y ↦
    TauCeti.Lie.commute_lieExp_of_lie_eq_zero
      (trivial_lie_zero (L := LeftInvariantDerivation 𝓘(ℝ, E) G)
        (M := LeftInvariantDerivation 𝓘(ℝ, E) G) X Y)
  have hgen : Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G))) = ⊤ :=
    TauCeti.closure_range_lieExp_eq_top
  have hcomm : ∀ a b : G, a * b = b * a := by
    intro a b
    have ha : a ∈ Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G))) :=
      hgen ▸ Subgroup.mem_top a
    have hb : b ∈ Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G))) :=
      hgen ▸ Subgroup.mem_top b
    refine Subgroup.closure_induction
      (p := fun x _ ↦ ∀ y ∈ Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G))),
        Commute x y) ?_ ?_ ?_ ?_ ha b hb
    · rintro _ ⟨X, rfl⟩ y hy
      refine Subgroup.closure_induction (p := fun y _ ↦ Commute (lieExp X) y) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨Y, rfl⟩; exact hcomm_exp X Y
      · exact Commute.one_right _
      · intro u v _ _ hu hv; exact hu.mul_right hv
      · intro u _ hu; exact hu.inv_right
    · intro y _; exact Commute.one_left y
    · intro u v _ _ hu hv y hy; exact (hu y hy).mul_left (hv y hy)
    · intro u _ hu y hy; exact (hu y hy).inv_left
  exact ⟨⟨hcomm⟩⟩

/-- Every compact connected subgroup `K ≤ G` of a finite-dimensional complex analytic Lie group
whose complex Lie algebra is solvable is commutative (`IsMulCommutative K`). -/
theorem isMulCommutative_of_isCompact_connected_isSolvable {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, E) G)]
    {K : Subgroup G} (hK : IsCompact (K : Set G)) [ConnectedSpace K] :
    IsMulCommutative K := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : T2Space G := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) G := LieGroup.of_le le_top
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let d := EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, E)) hK.isClosed
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let EK := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) K).toSubmodule
  let _ : BoundarylessManifold 𝓘(ℝ, EK) K := ContMDiffMul.boundarylessManifold
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) K) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have _ : IsNoetherian ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) K) := inferInstance
  have _ : LieAlgebra.IsSolvable (RestrictScalars ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)) :=
    isSolvable_restrictScalars
  have _ : LieAlgebra.IsSolvable (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    (LieAlgebra.solvable_iff_equiv_solvable (realificationDerivationLieEquiv (E := E) (G := G))).mp
      inferInstance
  have _ : LieAlgebra.IsSolvable (LeftInvariantDerivation 𝓘(ℝ, EK) K) :=
    isSolvable_of_injective_lieHom d.lieMapSubtypeVal d.injective_lieMapSubtypeVal
  have hcr := TauCeti.Lie.hasCentralRadical_of_compactSpace (I := 𝓘(ℝ, EK)) (G := K)
  have hrad_top : LieAlgebra.radical ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) K) = ⊤ :=
    eq_top_iff.mpr ((LieAlgebra.LieIdeal.solvable_iff_le_radical ℝ _ ⊤).mp inferInstance)
  have hcent_top : LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) K) = ⊤ :=
    hcr.radical_eq_center.symm.trans hrad_top
  have _ : IsLieAbelian (LeftInvariantDerivation 𝓘(ℝ, EK) K) := by
    refine ⟨fun X Y ↦ ?_⟩
    have hY : Y ∈ LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, EK) K) :=
      hcent_top ▸ trivial
    exact hY X
  exact isMulCommutative_of_connected_isLieAbelian (E := EK)

end CompactSolvable

/-! ### 2. Direct sums of representations and discrete central kernels -/

section DiscreteKernel

private lemma mdifferentiable_units_val_iff_loc {E₀ H₀ M R : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {f : M → Rˣ} :
    MDifferentiable J 𝓘(ℂ, R) f ↔ MDifferentiable J 𝓘(ℂ, R) (fun x ↦ (f x : R)) := by
  refine ⟨fun hf ↦ ((Units.contMDiff_val (𝕜 := ℂ) (R := R) (n := ω)).mdifferentiable
    (by simp)).comp hf, fun hf x ↦ ?_⟩
  have hfx := hf x
  rw [mdifferentiableAt_iff] at hfx ⊢
  refine ⟨Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr hfx.1, ?_⟩
  have heq : writtenInExtChartAt J 𝓘(ℂ, R) x f =
      writtenInExtChartAt J 𝓘(ℂ, R) x (fun z ↦ (f z : R)) := by
    ext1 y; simp [writtenInExtChartAt, extChartAt]
  exact heq ▸ hfx.2

private def conjCLMUnitsLoc {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : V ≃L[ℂ] W) :
    (V →L[ℂ] V)ˣ →* (W →L[ℂ] W)ˣ where
  toFun u :=
    { val := (e : V →L[ℂ] W) ∘L (u : V →L[ℂ] V) ∘L (e.symm : W →L[ℂ] V)
      inv := (e : V →L[ℂ] W) ∘L (↑u⁻¹ : V →L[ℂ] V) ∘L (e.symm : W →L[ℂ] V)
      val_inv := ContinuousLinearMap.ext fun w ↦ by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, one_apply_eq_self]
        have h := DFunLike.congr_fun u.val_inv (e.symm w)
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          one_apply_eq_self] at h
        change e (((u : V →L[ℂ] V) (u.inv (e.symm w)))) = w
        rw [h, e.apply_symm_apply]
      inv_val := ContinuousLinearMap.ext fun w ↦ by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, one_apply_eq_self]
        have h := DFunLike.congr_fun u.inv_val (e.symm w)
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          one_apply_eq_self] at h
        change e ((u.inv ((u : V →L[ℂ] V) (e.symm w)))) = w
        rw [h, e.apply_symm_apply] }
  map_one' := Units.ext <| ContinuousLinearMap.ext fun w ↦ by simp
  map_mul' _ _ := Units.ext <| ContinuousLinearMap.ext fun w ↦ by simp

private lemma conjCLMUnitsLoc_injective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : V ≃L[ℂ] W) :
    Function.Injective (conjCLMUnitsLoc e) := by
  intro u₁ u₂ h
  refine Units.ext <| ContinuousLinearMap.ext fun v ↦ e.injective ?_
  simpa [conjCLMUnitsLoc] using DFunLike.congr_fun (congrArg Units.val h) (e v)

private lemma mdifferentiable_conjCLMUnitsLoc {E₀ H₀ M V W : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : V ≃L[ℂ] W) {f : M → (V →L[ℂ] V)ˣ}
    (hf : MDifferentiable J 𝓘(ℂ, V →L[ℂ] V) (fun x ↦ (f x : V →L[ℂ] V))) :
    MDifferentiable J 𝓘(ℂ, W →L[ℂ] W) (fun x ↦ (conjCLMUnitsLoc e (f x) : W →L[ℂ] W)) := by
  let L : (V →L[ℂ] V) →ₗ[ℂ] (W →L[ℂ] W) :=
    { toFun := fun T ↦ (e : V →L[ℂ] W) ∘L T ∘L (e.symm : W →L[ℂ] V)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }
  exact L.toContinuousLinearMap.differentiable.mdifferentiable.comp hf

private lemma exists_directSum_holomorphic_rep {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G]
    {n₁ n₂ : ℕ}
    (ρ₁ : G →* ((Fin n₁ → ℂ) →L[ℂ] (Fin n₁ → ℂ))ˣ)
    (hρ₁ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n₁ → ℂ) →L[ℂ] (Fin n₁ → ℂ))
      (fun g ↦ (ρ₁ g : (Fin n₁ → ℂ) →L[ℂ] (Fin n₁ → ℂ))))
    (ρ₂ : G →* ((Fin n₂ → ℂ) →L[ℂ] (Fin n₂ → ℂ))ˣ)
    (hρ₂ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n₂ → ℂ) →L[ℂ] (Fin n₂ → ℂ))
      (fun g ↦ (ρ₂ g : (Fin n₂ → ℂ) →L[ℂ] (Fin n₂ → ℂ)))) :
    ∃ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
        (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧
      ρ.ker = ρ₁.ker ⊓ ρ₂.ker := by
  let V := (Fin n₁ → ℂ) × (Fin n₂ → ℂ)
  let blockL : (((Fin n₁ → ℂ) →L[ℂ] (Fin n₁ → ℂ)) × ((Fin n₂ → ℂ) →L[ℂ] (Fin n₂ → ℂ))) →ₗ[ℂ]
      (V →L[ℂ] V) :=
    { toFun := fun p ↦ p.1.prodMap p.2
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp }
  let σ : G →* (V →L[ℂ] V)ˣ :=
    { toFun := fun g ↦
        { val := ContinuousLinearMap.prodMap (ρ₁ g : (Fin n₁ → ℂ) →L[ℂ] (Fin n₁ → ℂ))
            (ρ₂ g : (Fin n₂ → ℂ) →L[ℂ] (Fin n₂ → ℂ))
          inv := ContinuousLinearMap.prodMap (↑(ρ₁ g)⁻¹ : (Fin n₁ → ℂ) →L[ℂ] (Fin n₁ → ℂ))
            (↑(ρ₂ g)⁻¹ : (Fin n₂ → ℂ) →L[ℂ] (Fin n₂ → ℂ))
          val_inv := ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
            (DFunLike.congr_fun (ρ₁ g).val_inv x)
            (DFunLike.congr_fun (ρ₂ g).val_inv y)
          inv_val := ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
            (DFunLike.congr_fun (ρ₁ g).inv_mul x)
            (DFunLike.congr_fun (ρ₂ g).inv_mul y) }
      map_one' := Units.ext <| ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
        (DFunLike.congr_fun (congrArg Units.val (map_one ρ₁)) x)
        (DFunLike.congr_fun (congrArg Units.val (map_one ρ₂)) y)
      map_mul' := fun g₁ g₂ ↦ Units.ext <| ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
        (DFunLike.congr_fun (congrArg Units.val (map_mul ρ₁ g₁ g₂)) x)
        (DFunLike.congr_fun (congrArg Units.val (map_mul ρ₂ g₁ g₂)) y) }
  have hσ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, V →L[ℂ] V) (fun g ↦ (σ g : V →L[ℂ] V)) :=
    blockL.toContinuousLinearMap.differentiable.mdifferentiable.comp (hρ₁.prodMk_space hρ₂)
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  refine ⟨Module.finrank ℂ V, (conjCLMUnitsLoc e).comp σ, mdifferentiable_conjCLMUnitsLoc e hσ, ?_⟩
  ext g
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_inf]
  constructor
  · intro h
    have hσ1 : σ g = 1 := conjCLMUnitsLoc_injective e (by simpa using h)
    have hval := congrArg Units.val hσ1
    exact ⟨Units.ext <| ContinuousLinearMap.ext fun x ↦
        congrArg Prod.fst (DFunLike.congr_fun hval (x, 0)),
      Units.ext <| ContinuousLinearMap.ext fun y ↦
        congrArg Prod.snd (DFunLike.congr_fun hval (0, y))⟩
  · rintro ⟨h1, h2⟩
    have hσ1 : σ g = 1 := Units.ext <| ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
      (DFunLike.congr_fun (congrArg Units.val h1) x)
      (DFunLike.congr_fun (congrArg Units.val h2) y)
    simp [hσ1]

private lemma isComplexLieSubgroup_ker_rep {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {n : ℕ} (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ)
    (hρ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
      (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))) :
    IsComplexLieSubgroup E ρ.ker :=
  isComplexLieSubgroup_ker ρ (mdifferentiable_units_val_iff_loc.mpr hρ)

private lemma discreteTopology_of_modelSubmodule_eq_bot {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H : Subgroup G} (hH : IsComplexLieSubgroup E H) (hbot : hH.modelSubmodule = ⊥) :
    DiscreteTopology H := by
  let _ := hH.chartedSpace
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hsub : Subsingleton hH.modelSubmodule := by
    rw [hbot]; infer_instance
  let c := chartAt hH.modelSubmodule x
  have hsrc_eq : c.source = {x} := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact mem_chart_source _ x⟩
    exact c.injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
  rw [← hsrc_eq]
  exact c.open_source

private lemma le_center_of_discrete_normal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] {D : Subgroup G} [hN : D.Normal]
    [DiscreteTopology D] : D ≤ Subgroup.center G := by
  intro d hd
  rw [Subgroup.mem_center_iff]
  intro g
  let f : G → D := fun x ↦ ⟨x * d * x⁻¹, hN.conj_mem d hd x⟩
  have hf_cont : Continuous f :=
    ((continuous_id.mul continuous_const).mul continuous_inv).subtype_mk _
  have hconst : f g = f 1 := by
    have hclopen : IsClopen (f ⁻¹' {f 1}) :=
      ⟨(isClosed_discrete _).preimage hf_cont, (isOpen_discrete _).preimage hf_cont⟩
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exact absurd (show (1 : G) ∈ f ⁻¹' {f 1} from rfl) (hemp ▸ Set.notMem_empty 1)
    · have hmem : g ∈ f ⁻¹' {f 1} := by rw [huniv]; trivial
      exact Set.mem_singleton_iff.mp hmem
  have hval : g * d * g⁻¹ = d := by simpa [f] using congrArg Subtype.val hconst
  calc g * d = g * d * g⁻¹ * g := by group
    _ = d * g := by rw [hval]

/-- Every connected finite-dimensional complex analytic Lie group with trivial complex linearizer
admits a finite-dimensional holomorphic representation whose kernel is discrete and central. -/
theorem exists_holomorphic_rep_discrete_ker {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] (hlin : complexLinearizer E G = ⊥) :
    ∃ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
        (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧
      DiscreteTopology ρ.ker ∧ ρ.ker ≤ Subgroup.center G := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω
  let P : ℕ → Prop := fun d ↦
    ∃ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ)
      (hρ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
        (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))),
      Module.finrank ℂ (isComplexLieSubgroup_ker_rep ρ hρ).modelSubmodule = d
  have hP_nonempty : ∃ d, P d := by
    let ρ₀ : G →* ((Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ))ˣ := 1
    have hρ₀ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ))
        (fun g ↦ (ρ₀ g : (Fin 0 → ℂ) →L[ℂ] (Fin 0 → ℂ))) := mdifferentiable_const
    exact ⟨_, 0, ρ₀, hρ₀, rfl⟩
  classical
  let d₀ := Nat.find hP_nonempty
  obtain ⟨n₀, ρ₀, hρ₀, hd₀⟩ := Nat.find_spec hP_nonempty
  have hmin : ∀ d, P d → d₀ ≤ d := fun d hd ↦ Nat.find_min' hP_nonempty hd
  let hD₀ := isComplexLieSubgroup_ker_rep ρ₀ hρ₀
  have hbot_alg : complexLieSubalgebra E ρ₀.ker hD₀ = ⊥ := by
    rw [eq_bot_iff]
    intro X hX
    have hexp_one : ∀ z : ℂ, complexLieExp (E := E) (G := G) (z • X) = 1 := by
      intro z
      have hmem : complexLieExp (E := E) (G := G) (z • X) ∈ complexLinearizer E G := by
        rw [mem_complexLinearizer_iff]
        intro m ρ hρ
        obtain ⟨k, σ, hσ, hker⟩ := exists_directSum_holomorphic_rep ρ₀ hρ₀ ρ hρ
        let hK := isComplexLieSubgroup_ker_rep σ hσ
        have hle_sub : hK.modelSubmodule ≤ hD₀.modelSubmodule := by
          intro v hv
          rw [IsComplexLieSubgroup.mem_modelSubmodule_iff, mem_complexLieSubalgebra_iff] at hv ⊢
          intro w
          have hw := hv w
          rw [hker] at hw
          exact hw.1
        have hle_rank : d₀ ≤ Module.finrank ℂ hK.modelSubmodule := hmin _ ⟨k, σ, hσ, rfl⟩
        have heq_sub : hK.modelSubmodule = hD₀.modelSubmodule :=
          Submodule.eq_of_le_of_finrank_eq hle_sub
            (le_antisymm (Submodule.finrank_mono hle_sub) (hd₀ ▸ hle_rank))
        have hv_mem : tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) X ∈ hK.modelSubmodule := by
          rw [heq_sub, IsComplexLieSubgroup.mem_modelSubmodule_iff]
          simpa using hX
        rw [IsComplexLieSubgroup.mem_modelSubmodule_iff, mem_complexLieSubalgebra_iff] at hv_mem
        have hz_mem := hv_mem z
        simp only [ContinuousLinearEquiv.symm_apply_apply] at hz_mem
        rw [hker] at hz_mem
        exact MonoidHom.mem_ker.mp hz_mem.2
      rw [hlin, Subgroup.mem_bot] at hmem
      exact hmem
    have hderiv0 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E)
        (fun z : ℂ ↦ complexLieExp (E := E) (G := G) (z • X)) 0 = 0 := by
      have hconst : (fun z : ℂ ↦ complexLieExp (E := E) (G := G) (z • X)) =
          fun _ ↦ complexLieExp (E := E) (G := G) ((0 : ℂ) • X) :=
        funext fun z ↦ (hexp_one z).trans (hexp_one 0).symm
      rw [hconst, mfderiv_const]
    have h0 := mfderiv_complexLieExp_smul_zero (E := E) (G := G) X
    rw [hderiv0] at h0
    simp only [zero_apply, map_zero] at h0
    exact h0.symm
  have hbot_mod : hD₀.modelSubmodule = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [IsComplexLieSubgroup.mem_modelSubmodule_iff, hbot_alg, LieSubalgebra.mem_bot] at hv
    exact (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm.injective (hv.trans (map_zero _).symm)
  have _ : DiscreteTopology ρ₀.ker := discreteTopology_of_modelSubmodule_eq_bot hD₀ hbot_mod
  exact ⟨n₀, ρ₀, hρ₀, inferInstance, le_center_of_discrete_normal⟩

end DiscreteKernel

/-! ### 3. Covering projections and finite generation of discrete normal subgroups -/

section CoveringFG

open scoped unitInterval

/-- The quotient projection `G → G ⧸ D` by a discrete normal subgroup of a topological group is a
covering map. -/
theorem isCoveringMap_quotientMk_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (D : Subgroup G) [D.Normal] [DiscreteTopology D] :
    IsCoveringMap (QuotientGroup.mk' D) := by
  classical
  have h1_open : IsOpen ({(1 : D)} : Set D) := isOpen_discrete _
  rw [isOpen_induced_iff] at h1_open
  obtain ⟨U, hU_open, hU_eq⟩ := h1_open
  have h1U : (1 : G) ∈ U := by
    have : (1 : D) ∈ Subtype.val ⁻¹' U := hU_eq.symm ▸ Set.mem_singleton (1 : D)
    exact this
  have hmul_cont : ContinuousAt (fun p : G × G ↦ p.1⁻¹ * p.2) (1, 1) :=
    ((continuous_inv.comp continuous_fst).mul continuous_snd).continuousAt
  have hpre : (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) :=
    hmul_cont.preimage_mem_nhds (by simpa using hU_open.mem_nhds h1U)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := hpre
  obtain ⟨W, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp (Filter.inter_mem hW₁ hW₂)
  have hWW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁⁻¹ * w₂ ∈ U := fun w₁ hw₁ w₂ hw₂ ↦
    hW₁₂ (Set.mk_mem_prod (hW_sub hw₁).1 (hW_sub hw₂).2)
  have hdisj : ∀ (g₀ w₁ w₂ : G), w₁ ∈ W → w₂ ∈ W → ∀ d₁ d₂ : D,
      g₀ * w₁ * (d₁ : G) = g₀ * w₂ * (d₂ : G) → w₁ = w₂ ∧ d₁ = d₂ := by
    intro g₀ w₁ w₂ hw₁ hw₂ d₁ d₂ heq
    have h1 : w₁ * (d₁ : G) = w₂ * (d₂ : G) := by
      apply mul_left_cancel (a := g₀)
      simpa [mul_assoc] using heq
    have heq' : w₂⁻¹ * w₁ = (d₂ : G) * (d₁ : G)⁻¹ := by
      calc w₂⁻¹ * w₁ = w₂⁻¹ * (w₁ * (d₁ : G)) * (d₁ : G)⁻¹ := by group
        _ = w₂⁻¹ * (w₂ * (d₂ : G)) * (d₁ : G)⁻¹ := by rw [h1]
        _ = (d₂ : G) * (d₁ : G)⁻¹ := by group
    have hmem : d₂ * d₁⁻¹ ∈ Subtype.val ⁻¹' U := by
      change ((d₂ * d₁⁻¹ : D) : G) ∈ U
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← heq']
      exact hWW w₂ hw₂ w₁ hw₁
    rw [hU_eq, Set.mem_singleton_iff] at hmem
    have hd : d₁ = d₂ := (mul_inv_eq_one.mp hmem).symm
    subst hd
    exact ⟨mul_right_cancel h1, rfl⟩
  let q := QuotientGroup.mk' D
  have hq_open : IsOpenMap q := QuotientGroup.isOpenQuotientMap_mk.isOpenMap
  have hq_mul_d : ∀ (a : G) (d : D), q (a * (d : G)) = q a := fun a d ↦ by
    have hd1 : q (d : G) = 1 := (QuotientGroup.eq_one_iff _).mpr d.property
    rw [map_mul, hd1, mul_one]
  let triv : (x : G ⧸ D) → Bundle.Trivialization D q := fun x ↦ by
    let g₀ : G := Quotient.out x
    let V : Set (G ⧸ D) := q '' ((fun w ↦ g₀ * w) '' W)
    have hV_open : IsOpen V := hq_open _ ((isOpenMap_mul_left g₀) _ hW_open)
    have hpre_eq : q ⁻¹' V = ⋃ d : D, (fun w ↦ g₀ * w * (d : G)) '' W := by
      ext y
      simp only [Set.mem_preimage, V, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, hqy⟩
        have hmemD : (g₀ * w)⁻¹ * y ∈ D := (QuotientGroup.eq).mp hqy
        refine ⟨⟨(g₀ * w)⁻¹ * y, hmemD⟩, w, hw, ?_⟩
        simp [mul_assoc]
      · rintro ⟨d, w, hw, rfl⟩
        exact ⟨g₀ * w, ⟨w, hw, rfl⟩, (hq_mul_d (g₀ * w) d).symm⟩
    have hslice_open : ∀ d : D, IsOpen ((fun w ↦ g₀ * w * (d : G)) '' W) := fun d ↦ by
      have h : (fun w ↦ g₀ * w * (d : G)) '' W = (fun z ↦ z * (d : G)) '' ((fun w ↦ g₀ * w) '' W) :=
        by ext z; simp only [Set.mem_image, exists_exists_and_eq_and]
      rw [h]
      exact (isOpenMap_mul_right (d : G)) _ ((isOpenMap_mul_left g₀) _ hW_open)
    have hchoose_y : ∀ y ∈ q ⁻¹' V, ∃ w ∈ W, ∃ d : D, g₀ * w * (d : G) = y := fun y hy ↦ by
      rw [hpre_eq, Set.mem_iUnion] at hy
      rcases hy with ⟨d, w, hw, rfl⟩
      exact ⟨w, hw, d, rfl⟩
    have hchoose_v : ∀ v ∈ V, ∃ w ∈ W, q (g₀ * w) = v := fun v hv ↦ by
      rcases hv with ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    let toF : G → D := fun y ↦
      if hy : y ∈ q ⁻¹' V then (hchoose_y y hy).choose_spec.2.choose else 1
    have htoF_eq : ∀ w ∈ W, ∀ d : D, toF (g₀ * w * (d : G)) = d := fun w hw d ↦ by
      have hy : g₀ * w * (d : G) ∈ q ⁻¹' V := by
        rw [hpre_eq, Set.mem_iUnion]; exact ⟨d, w, hw, rfl⟩
      simp only [toF, hy, ↓reduceDIte]
      have hspec := (hchoose_y _ hy).choose_spec.2.choose_spec
      exact (hdisj g₀ _ w (hchoose_y _ hy).choose_spec.1 hw _ d hspec).2
    let invF : (G ⧸ D) × D → G := fun p ↦
      if hp : p.1 ∈ V then g₀ * (hchoose_v p.1 hp).choose * (p.2 : G) else 1
    have hinvF_eq : ∀ w ∈ W, ∀ d : D, invF (q (g₀ * w), d) = g₀ * w * (d : G) := fun w hw d ↦ by
      have hv : q (g₀ * w) ∈ V := ⟨g₀ * w, ⟨w, hw, rfl⟩, rfl⟩
      simp only [invF, hv, ↓reduceDIte]
      have hw' : (hchoose_v (q (g₀ * w)) hv).choose ∈ W :=
        (hchoose_v (q (g₀ * w)) hv).choose_spec.1
      have hq' : q (g₀ * (hchoose_v (q (g₀ * w)) hv).choose) = q (g₀ * w) :=
        (hchoose_v (q (g₀ * w)) hv).choose_spec.2
      have hmemD : (g₀ * (hchoose_v (q (g₀ * w)) hv).choose)⁻¹ * (g₀ * w) ∈ D :=
        (QuotientGroup.eq).mp hq'
      have heq_prod : g₀ * (hchoose_v (q (g₀ * w)) hv).choose *
          (⟨(g₀ * (hchoose_v (q (g₀ * w)) hv).choose)⁻¹ * (g₀ * w), hmemD⟩ : D).val =
          g₀ * w * (1 : D).val := by
        simp [mul_assoc]
      rw [(hdisj g₀ _ w hw' hw _ 1 heq_prod).1]
    have hcont_to : ContinuousOn (fun y ↦ (q y, toF y)) (q ⁻¹' V) := by
      refine ContinuousOn.prodMk continuous_quotient_mk'.continuousOn ?_
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
      rintro ⟨y, hy⟩
      obtain ⟨w, hw, d, rfl⟩ := hchoose_y y hy
      have hsub_open : IsOpen ((Subtype.val : ↥(q ⁻¹' V) → G) ⁻¹'
          ((fun u ↦ g₀ * u * (d : G)) '' W)) :=
        (hslice_open d).preimage continuous_subtypeVal
      have hmem : (⟨g₀ * w * (d : G), hy⟩ : ↥(q ⁻¹' V)) ∈
          (Subtype.val : ↥(q ⁻¹' V) → G) ⁻¹' ((fun u ↦ g₀ * u * (d : G)) '' W) :=
        ⟨w, hw, rfl⟩
      refine (continuousAt_const (y := d)).congr ?_
      filter_upwards [hsub_open.mem_nhds hmem] with z hz
      rcases hz with ⟨u, hu, hzu⟩
      change d = toF z.val
      rw [← hzu, htoF_eq u hu d]
    have hcont_inv : ContinuousOn invF (V ×ˢ Set.univ) := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
      rintro ⟨⟨v, d⟩, hv, _⟩
      obtain ⟨w, hw, rfl⟩ := hchoose_v v hv
      rw [ContinuousAt, tendsto_nhds]
      intro O hO_open hO_mem
      have hO_mem' : g₀ * w * (d : G) ∈ O := by
        simpa only [Set.domRestrict_apply, hinvF_eq w hw d] using hO_mem
      let W' : Set G := ((fun u ↦ g₀ * u * (d : G)) ⁻¹' O) ∩ W
      have hW'_open : IsOpen W' :=
        (hO_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)).inter hW_open
      have hw_W' : w ∈ W' := ⟨hO_mem', hw⟩
      let V' : Set (G ⧸ D) := q '' ((fun u ↦ g₀ * u) '' W')
      have hV'_open : IsOpen V' := hq_open _ ((isOpenMap_mul_left g₀) _ hW'_open)
      have hopen_nbhd : IsOpen ((Subtype.val : ↥(V ×ˢ (Set.univ : Set D)) → (G ⧸ D) × D) ⁻¹'
          (V' ×ˢ ({d} : Set D))) :=
        (hV'_open.prod (isOpen_discrete {d})).preimage continuous_subtypeVal
      have hmem_nbhd : (⟨(q (g₀ * w), d), hv, trivial⟩ : ↥(V ×ˢ (Set.univ : Set D))) ∈
          (Subtype.val ⁻¹' (V' ×ˢ ({d} : Set D))) :=
        ⟨⟨g₀ * w, ⟨w, hw_W', rfl⟩, rfl⟩, rfl⟩
      filter_upwards [hopen_nbhd.mem_nhds hmem_nbhd] with z hz
      rcases hz with ⟨⟨_, ⟨u, hu, rfl⟩, hqz⟩, hdz⟩
      have hdz' : z.val.2 = d := hdz
      have hz_eq : z.val = (q (g₀ * u), d) := Prod.ext hqz.symm hdz'
      change invF z.val ∈ O
      rw [hz_eq, hinvF_eq u hu.2 d]
      exact hu.1
    exact
      { toFun := fun y ↦ (q y, toF y)
        invFun := invF
        source := q ⁻¹' V
        target := V ×ˢ Set.univ
        map_source' := fun y hy ↦ ⟨hy, trivial⟩
        map_target' := fun ⟨v, d⟩ ⟨hv, _⟩ ↦ by
          obtain ⟨w, hw, rfl⟩ := hchoose_v v hv
          rw [hinvF_eq w hw d, hpre_eq, Set.mem_iUnion]
          exact ⟨d, w, hw, rfl⟩
        left_inv' := fun y hy ↦ by
          obtain ⟨w, hw, d, rfl⟩ := hchoose_y y hy
          rw [htoF_eq w hw d, hq_mul_d, hinvF_eq w hw d]
        right_inv' := fun ⟨v, d⟩ ⟨hv, _⟩ ↦ by
          obtain ⟨w, hw, rfl⟩ := hchoose_v v hv
          rw [hinvF_eq w hw d, htoF_eq w hw d]
          exact Prod.ext (hq_mul_d (g₀ * w) d) rfl
        open_source := hV_open.preimage continuous_quotient_mk'
        open_target := hV_open.prod isOpen_univ
        continuousOn_toFun := hcont_to
        continuousOn_invFun := hcont_inv
        baseSet := V
        open_baseSet := hV_open
        source_eq := rfl
        target_eq := rfl
        proj_toFun := fun _ _ ↦ rfl }
  refine IsCoveringMap.mk q (fun _ ↦ D) triv fun x ↦ ?_
  change x ∈ q '' ((fun w ↦ Quotient.out x * w) '' W)
  refine ⟨Quotient.out x * 1, ⟨1, h1W, rfl⟩, ?_⟩
  simp [q, mul_one]

/-- If `D` is a discrete normal subgroup of a connected complex analytic Lie group `G` modeled on a
complex normed space `E` and `FundamentalGroup (G ⧸ D) 1` is finitely generated, then `D` is
finitely generated. -/
theorem group_fg_of_discrete_normal_of_fg_fundamentalGroup {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [ConnectedSpace G] (D : Subgroup G) [D.Normal] [DiscreteTopology D]
    [Group.FG (FundamentalGroup (G ⧸ D) 1)] :
    Group.FG D := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω
  have hcov : IsCoveringMap (QuotientGroup.mk' D) := isCoveringMap_quotientMk_of_discrete D
  have hcent : D ≤ Subgroup.center G := le_center_of_discrete_normal
  have hq1 : (QuotientGroup.mk' D) (1 : G) = 1 := map_one _
  let endpoint : Path (1 : G ⧸ D) 1 → D := fun γ ↦
    ⟨(hcov.liftPath γ.toContinuousMap 1 (by simp [hq1])) 1, by
      rw [← QuotientGroup.eq_one_iff]
      have hl := congrFun (hcov.liftPath_lifts γ.toContinuousMap 1 (by simp [hq1])) 1
      simpa using hl⟩
  have hend_hom : ∀ {γ₁ γ₂ : Path (1 : G ⧸ D) 1}, Path.Homotopic γ₁ γ₂ →
      endpoint γ₁ = endpoint γ₂ := fun hH ↦ by
    apply Subtype.ext
    exact hcov.liftPath_apply_one_eq_of_homotopicRel hH 1 (by simp [hq1]) (by simp [hq1])
  let φFun : FundamentalGroup (G ⧸ D) 1 → D := fun x ↦
    Quotient.liftOn (FundamentalGroup.toPath x) endpoint (fun _ _ h ↦ hend_hom h)
  have hφ_mul : ∀ x y : FundamentalGroup (G ⧸ D) 1, φFun (x * y) = φFun x * φFun y := by
    intro x y
    obtain ⟨px, hx⟩ : ∃ px : Path.Homotopic.Quotient (1 : G ⧸ D) 1,
        x = FundamentalGroup.fromPath px := ⟨FundamentalGroup.toPath x, rfl⟩
    obtain ⟨py, hy⟩ : ∃ py : Path.Homotopic.Quotient (1 : G ⧸ D) 1,
        y = FundamentalGroup.fromPath py := ⟨FundamentalGroup.toPath y, rfl⟩
    subst hx; subst hy
    induction px using Quotient.inductionOn with
    | h γ₁ =>
      induction py using Quotient.inductionOn with
      | h γ₂ =>
        change endpoint (γ₂.trans γ₁) = endpoint γ₁ * endpoint γ₂
        apply Subtype.ext
        let d₁ := endpoint γ₁
        let d₂ := endpoint γ₂
        let L₂ := hcov.liftPath γ₂.toContinuousMap 1 (by simp [hq1])
        let L₁ := hcov.liftPath γ₁.toContinuousMap 1 (by simp [hq1])
        have htrans := hcov.liftPath_trans (e := 1) hq1.symm γ₂ γ₁
        have hγ₁_L2 : γ₁.toContinuousMap 0 = QuotientGroup.mk' D (L₂ 1) := by
          have hl := congrFun (hcov.liftPath_lifts γ₂.toContinuousMap 1 (by simp)) 1
          simpa [L₂] using hl.symm
        have hshift : (fun t ↦ (d₂ : G) * L₁ t) =
            ⇑(hcov.liftPath γ₁.toContinuousMap (L₂ 1) hγ₁_L2) := by
          rw [hcov.eq_liftPath_iff]
          refine ⟨continuous_const.mul L₁.continuous, ?_, by
            dsimp only [L₁, L₂, d₂, endpoint]; rw [hcov.liftPath_zero, mul_one]⟩
          ext t
          simp only [Function.comp_apply, map_mul, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff _).mpr d₂.property, one_mul]
          exact congrFun (hcov.liftPath_lifts γ₁.toContinuousMap 1 (by simp)) t
        have h1 : (hcov.liftPath (γ₂.trans γ₁).toContinuousMap 1 (by simp [hq1])) 1 =
            (hcov.liftPath γ₁.toContinuousMap (L₂ 1) hγ₁_L2) 1 :=
          (congrFun (congrArg DFunLike.coe htrans) 1).trans (Path.target _)
        have h2 : (hcov.liftPath γ₁.toContinuousMap (L₂ 1) hγ₁_L2) 1 = (d₂ : G) * (d₁ : G) := by
          simpa [L₁, d₁, endpoint] using (congrFun hshift 1).symm
        calc (hcov.liftPath (γ₂.trans γ₁).toContinuousMap 1 _) 1
            = (hcov.liftPath γ₁.toContinuousMap (L₂ 1) hγ₁_L2) 1 := h1
          _ = (d₂ : G) * (d₁ : G) := h2
          _ = (d₁ : G) * (d₂ : G) := Subgroup.mem_center_iff.mp (hcent d₁.property) d₂.val
  let φ : FundamentalGroup (G ⧸ D) 1 →* D :=
    { toFun := φFun
      map_one' := by
        change endpoint (Path.refl 1) = 1
        apply Subtype.ext
        have h0 : (Path.refl (1 : G ⧸ D)).toContinuousMap 0 = QuotientGroup.mk' D 1 := hq1.symm
        have hconst : (fun _ : I ↦ (1 : G)) =
            ⇑(hcov.liftPath (Path.refl (1 : G ⧸ D)).toContinuousMap 1 h0) :=
          (hcov.eq_liftPath_iff h0).mpr ⟨continuous_const, by ext t; simp, rfl⟩
        exact (congrFun hconst 1).symm
      map_mul' := hφ_mul }
  have hφ_surj : Function.Surjective φ := by
    have _ : LocallyPathConnectedSpace G := ChartedSpace.locallyPathConnectedSpace E G
    have _ : PathConnectedSpace G := PathConnectedSpace.of_locallyPathConnectedSpace
    intro d
    let p : Path (1 : G) d.val := (PathConnectedSpace.joined (1 : G) d.val).some
    let γ : Path (1 : G ⧸ D) 1 :=
      { toFun := fun t ↦ QuotientGroup.mk' D (p t)
        continuous_toFun := continuous_quotient_mk'.comp p.continuous
        source' := by simp
        target' := by simp [(QuotientGroup.eq_one_iff _).mpr d.property] }
    refine ⟨FundamentalGroup.fromPath (Quotient.mk _ γ), ?_⟩
    change endpoint γ = d
    apply Subtype.ext
    have hγ0 : γ.toContinuousMap 0 = QuotientGroup.mk' D 1 := by simp [γ, p.source]
    have hlift : (p : I → G) = ⇑(hcov.liftPath γ.toContinuousMap 1 hγ0) :=
      (hcov.eq_liftPath_iff hγ0).mpr ⟨p.continuous, rfl, p.source⟩
    exact (congrFun hlift 1).symm.trans p.target
  exact Group.fg_of_surjective hφ_surj

end CoveringFG

/-! ### 4. Lie's theorem and unipotency on the holomorphic character kernel -/

section SolvableUnipotent

private def complexSpanSubalgebraOfReal {A : Type*} [LieRing A] [LieAlgebra ℝ A] [LieAlgebra ℂ A]
    [IsScalarTower ℝ ℂ A] (L₀ : LieSubalgebra ℝ A) : LieSubalgebra ℂ A where
  carrier := { T : A | ∃ X ∈ L₀, ∃ Y ∈ L₀, T = X + Complex.I • Y }
  zero_mem' := ⟨0, L₀.zero_mem, 0, L₀.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨X₁, hX₁, Y₁, hY₁, rfl⟩ ⟨X₂, hX₂, Y₂, hY₂, rfl⟩
    refine ⟨X₁ + X₂, L₀.add_mem hX₁ hX₂, Y₁ + Y₂, L₀.add_mem hY₁ hY₂, ?_⟩
    rw [smul_add]; abel
  smul_mem' := by
    rintro c _ ⟨X, hX, Y, hY, rfl⟩
    refine ⟨c.re • X - c.im • Y, L₀.sub_mem (L₀.smul_mem c.re hX) (L₀.smul_mem c.im hY),
      c.re • Y + c.im • X, L₀.add_mem (L₀.smul_mem c.re hY) (L₀.smul_mem c.im hX), ?_⟩
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    conv_lhs => rw [hc]
    rw [add_smul, smul_add, smul_add, ← algebraMap_smul ℂ c.re X, ← algebraMap_smul ℂ c.im Y,
      ← algebraMap_smul ℂ c.re Y, ← algebraMap_smul ℂ c.im X]
    change (c.re : ℂ) • X + (c.re : ℂ) • (Complex.I • Y) +
        (((c.im : ℂ) * Complex.I) • X + ((c.im : ℂ) * Complex.I) • (Complex.I • Y)) =
      (c.re : ℂ) • X - (c.im : ℂ) • Y + Complex.I • ((c.re : ℂ) • Y + (c.im : ℂ) • X)
    have hI2 : ((c.im : ℂ) * Complex.I) • (Complex.I • Y) = -((c.im : ℂ) • Y) := by
      rw [smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul]
    have h1 : (c.re : ℂ) • (Complex.I • Y) = Complex.I • ((c.re : ℂ) • Y) := smul_comm _ _ _
    have h2 : ((c.im : ℂ) * Complex.I) • X = Complex.I • ((c.im : ℂ) • X) := by
      rw [mul_comm, mul_smul]
    rw [hI2, h1, h2, smul_add]; abel
  lie_mem' := by
    rintro _ _ ⟨X₁, hX₁, Y₁, hY₁, rfl⟩ ⟨X₂, hX₂, Y₂, hY₂, rfl⟩
    refine ⟨⁅X₁, X₂⁆ - ⁅Y₁, Y₂⁆, L₀.sub_mem (L₀.lie_mem hX₁ hX₂) (L₀.lie_mem hY₁ hY₂),
      ⁅X₁, Y₂⁆ + ⁅Y₁, X₂⁆, L₀.add_mem (L₀.lie_mem hX₁ hY₂) (L₀.lie_mem hY₁ hX₂), ?_⟩
    rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, smul_lie, lie_smul, smul_smul,
      Complex.I_mul_I, neg_one_smul, smul_add]; abel

private lemma le_complexSpanSubalgebraOfReal {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    [LieAlgebra ℂ A] [IsScalarTower ℝ ℂ A] (L₀ : LieSubalgebra ℝ A) {X : A} (hX : X ∈ L₀) :
    X ∈ complexSpanSubalgebraOfReal L₀ :=
  ⟨X, hX, 0, L₀.zero_mem, by simp⟩

private lemma isSolvable_complexSpanSubalgebraOfReal {A : Type*} [LieRing A] [LieAlgebra ℝ A]
    [LieAlgebra ℂ A] [IsScalarTower ℝ ℂ A] (L₀ : LieSubalgebra ℝ A) [LieAlgebra.IsSolvable L₀] :
    LieAlgebra.IsSolvable (complexSpanSubalgebraOfReal L₀) := by
  let Lc := complexSpanSubalgebraOfReal L₀
  have hstep : ∀ k : ℕ, ∀ T ∈ LieAlgebra.derivedSeries ℤ Lc k,
      ∃ X ∈ LieAlgebra.derivedSeries ℤ L₀ k, ∃ Y ∈ LieAlgebra.derivedSeries ℤ L₀ k,
        (T : A) = (X : A) + Complex.I • (Y : A) := by
    intro k
    induction k with
    | zero =>
      rintro ⟨T, X, hX, Y, hY, rfl⟩ _
      exact ⟨⟨X, hX⟩, trivial, ⟨Y, hY⟩, trivial, rfl⟩
    | succ k ih =>
      let target : LieIdeal ℤ Lc :=
        { carrier := { T : Lc | ∃ X ∈ LieAlgebra.derivedSeries ℤ L₀ (k + 1),
            ∃ Y ∈ LieAlgebra.derivedSeries ℤ L₀ (k + 1),
              (T : A) = (X : A) + Complex.I • (Y : A) }
          zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
          add_mem' := by
            rintro _ _ ⟨X₁, hX₁, Y₁, hY₁, h1⟩ ⟨X₂, hX₂, Y₂, hY₂, h2⟩
            refine ⟨X₁ + X₂, add_mem hX₁ hX₂, Y₁ + Y₂, add_mem hY₁ hY₂, ?_⟩
            change (_ : A) + (_ : A) = _
            rw [h1, h2, L₀.coe_add, L₀.coe_add, smul_add]; abel
          smul_mem' := by
            rintro n _ ⟨X, hX, Y, hY, h1⟩
            refine ⟨n • X, Submodule.smul_mem _ n hX, n • Y, Submodule.smul_mem _ n hY, ?_⟩
            change n • (_ : A) = _
            rw [h1, smul_add, smul_comm n Complex.I (Y : A)]; rfl
          lie_mem := by
            rintro ⟨Z, U, hU, V, hV, rfl⟩ _ ⟨X, hX, Y, hY, h1⟩
            let U' : L₀ := ⟨U, hU⟩; let V' : L₀ := ⟨V, hV⟩
            refine ⟨⁅U', X⁆ - ⁅V', Y⁆,
              sub_mem ((LieAlgebra.derivedSeries ℤ L₀ (k + 1)).lie_mem hX)
                ((LieAlgebra.derivedSeries ℤ L₀ (k + 1)).lie_mem hY),
              ⁅U', Y⁆ + ⁅V', X⁆,
              add_mem ((LieAlgebra.derivedSeries ℤ L₀ (k + 1)).lie_mem hY)
                ((LieAlgebra.derivedSeries ℤ L₀ (k + 1)).lie_mem hX), ?_⟩
            change ⁅U + Complex.I • V, (_ : A)⁆ = _
            rw [h1, add_lie, lie_add, lie_add, smul_lie, lie_smul, smul_lie, lie_smul, smul_smul,
              Complex.I_mul_I, neg_one_smul, L₀.coe_sub, L₀.coe_add, L₀.coe_bracket, L₀.coe_bracket,
              L₀.coe_bracket, L₀.coe_bracket, smul_add]; abel }
      have hsub : LieAlgebra.derivedSeries ℤ Lc (k + 1) ≤ target := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def, LieSubmodule.lie_le_iff]
        intro a ha b hb
        obtain ⟨X₁, hX₁, Y₁, hY₁, h1⟩ := ih a ha
        obtain ⟨X₂, hX₂, Y₂, hY₂, h2⟩ := ih b hb
        have hbr : ∀ {u v : L₀}, u ∈ LieAlgebra.derivedSeries ℤ L₀ k →
            v ∈ LieAlgebra.derivedSeries ℤ L₀ k →
            ⁅u, v⁆ ∈ LieAlgebra.derivedSeries ℤ L₀ (k + 1) := fun hu hv ↦ by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            ← LieAlgebra.derivedSeries_def]
          exact LieSubmodule.lie_mem_lie hu hv
        refine ⟨⁅X₁, X₂⁆ - ⁅Y₁, Y₂⁆, sub_mem (hbr hX₁ hX₂) (hbr hY₁ hY₂),
          ⁅X₁, Y₂⁆ + ⁅Y₁, X₂⁆, add_mem (hbr hX₁ hY₂) (hbr hY₁ hX₂), ?_⟩
        change ⁅(a : A), (b : A)⁆ = _
        rw [h1, h2, add_lie, lie_add, lie_add, smul_lie, lie_smul, smul_lie, lie_smul, smul_smul,
          Complex.I_mul_I, neg_one_smul, L₀.coe_sub, L₀.coe_add, L₀.coe_bracket, L₀.coe_bracket,
          L₀.coe_bracket, L₀.coe_bracket, smul_add]; abel
      exact fun T hT ↦ hsub hT
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := ℤ) (L := L₀)
  refine ⟨k, eq_bot_iff.mpr fun T hT ↦ ?_⟩
  obtain ⟨X, hX, Y, hY, hXY⟩ := hstep k T hT
  rw [hk, LieSubmodule.mem_bot] at hX hY
  rw [LieSubmodule.mem_bot]; exact Subtype.ext (by simp [hXY, hX, hY])

private lemma exists_flag_of_isSolvable_complex {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSolvable L] :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [LieRingModule L V] [LieModule ℂ L V],
      Module.finrank ℂ V = d →
      ∃ (F : Fin (d + 1) → LieSubmodule ℂ L V),
        F 0 = ⊥ ∧ F (Fin.last d) = ⊤ ∧
        ∀ i : Fin d, F i.castSucc ≤ F i.succ ∧
          ∃ v ∈ F i.succ, v ∉ F i.castSucc ∧
            (F i.succ).toSubmodule = (F i.castSucc).toSubmodule ⊔ (ℂ ∙ v)
  | 0, V, _, _, _, _, _, hd => by
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hd
    refine ⟨fun _ ↦ ⊥, rfl, eq_top_iff.mpr fun v _ ↦ Subsingleton.elim v 0 ▸ zero_mem _,
      fun i ↦ Fin.elim0 i⟩
  | d + 1, V, _, _, _, _, _, hd => by
    have hpos : 0 < Module.finrank ℂ V := by omega
    have _ : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
    let _ : LieModule.IsTriangularizable ℂ L V :=
      LieModule.instIsTriangularizableOfIsAlgClosed ℂ L V
    obtain ⟨χ, hχ_nt⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ L V
    obtain ⟨⟨v₀, hv₀_mem⟩, hv₀_ne⟩ := exists_ne (0 : LieModule.weightSpace V χ)
    have hv₀ : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
    have hv₀_wt : ∀ X : L, ⁅X, v₀⁆ = χ X • v₀ := (LieModule.mem_weightSpace χ v₀).mp hv₀_mem
    let W₀ : LieSubmodule ℂ L V :=
      { (ℂ ∙ v₀) with
        lie_mem := fun {X w} hw ↦ by
          rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
          rw [lie_smul, hv₀_wt X]
          exact Submodule.mem_span_singleton.mpr ⟨c * χ X, by rw [mul_smul]⟩ }
    have hW₀_dim : Module.finrank ℂ W₀ = 1 := finrank_span_singleton hv₀
    have hQ_dim : Module.finrank ℂ (V ⧸ W₀) = d := by
      have hadd := Submodule.finrank_quotient_add_finrank W₀.toSubmodule
      change Module.finrank ℂ (V ⧸ W₀) + Module.finrank ℂ W₀ = Module.finrank ℂ V at hadd
      omega
    obtain ⟨FQ, hFQ0, hFQtop, hFQstep⟩ := exists_flag_of_isSolvable_complex (L := L) d hQ_dim
    let π : V →ₗ⁅ℂ,L⁆ (V ⧸ W₀) := LieSubmodule.Quotient.mk' W₀
    let F : Fin (d + 2) → LieSubmodule ℂ L V := Fin.cons ⊥ (fun j ↦ (FQ j).comap π)
    refine ⟨F, rfl, ?_, ?_⟩
    · have hlast : Fin.last (d + 1) = (Fin.last d).succ := rfl
      rw [hlast]; change (FQ (Fin.last d)).comap π = ⊤
      rw [hFQtop]; exact eq_top_iff.mpr fun _ _ ↦ trivial
    · refine Fin.cases ?_ (fun j ↦ ?_)
      · refine ⟨bot_le, v₀, ?_, by simpa [F] using hv₀, ?_⟩
        · change π v₀ ∈ FQ 0
          rw [hFQ0, LieSubmodule.mem_bot]
          exact LieSubmodule.Quotient.mk_eq_zero'.mpr (Submodule.subset_span rfl)
        · ext u
          simp only [F, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
            LieSubmodule.mem_toSubmodule, LieSubmodule.mem_comap]
          change π u ∈ FQ 0 ↔ u ∈ (⊥ : Submodule ℂ V) ⊔ (ℂ ∙ v₀)
          rw [bot_sup_eq, hFQ0, LieSubmodule.mem_bot]
          exact LieSubmodule.Quotient.mk_eq_zero'
      · obtain ⟨hle, q, hq_in, hq_notin, hq_span⟩ := hFQstep j
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W₀.toSubmodule q
        refine ⟨fun u hu ↦ hle hu, v, hq_in, hq_notin, ?_⟩
        ext u
        simp only [F, Fin.cons_succ, LieSubmodule.mem_toSubmodule, LieSubmodule.mem_comap,
          Submodule.mem_sup, Submodule.mem_span_singleton]
        constructor
        · intro hu
          have hu' : π u ∈ (FQ j.castSucc).toSubmodule ⊔ (ℂ ∙ Submodule.Quotient.mk v) := by
            rw [← hq_span]; exact hu
          rcases Submodule.mem_sup.mp hu' with ⟨q₁, hq₁, y, hy, hsum⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          have hsub_mem : π (u - c • v) ∈ FQ j.castSucc := by
            rw [map_sub, map_smul]
            change π u - c • Submodule.Quotient.mk v ∈ FQ j.castSucc
            rw [← eq_sub_of_add_eq hsum]; exact hq₁
          exact ⟨u - c • v, hsub_mem, c • v, ⟨c, rfl⟩, sub_add_cancel u (c • v)⟩
        · rintro ⟨w, hw, _, ⟨c, rfl⟩, rfl⟩
          change π (w + c • v) ∈ (FQ j.succ).toSubmodule
          rw [map_add, map_smul, hq_span]
          exact Submodule.add_mem_sup hw (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)

private lemma exp_mem_submodule_of_invariant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (T : V →L[ℂ] V) (W : Submodule ℂ V) (hinv : ∀ v ∈ W, T v ∈ W)
    {v : V} (hv : v ∈ W) : NormedSpace.exp T v ∈ W := by
  have hpow : ∀ k : ℕ, (T ^ k) v ∈ W := by
    intro k; induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ']; exact hinv _ ih
  have hseries : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (T ^ k)) (NormedSpace.exp T) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℝ) T).hasSum
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (T ^ k)) v) (NormedSpace.exp T v) :=
    hseries.map (ContinuousLinearMap.apply ℂ V v).toAddMonoidHom
      (ContinuousLinearMap.apply ℂ V v).continuous
  refine W.isClosed_of_finiteDimensional.mem_of_tendsto hsum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun n ↦ W.sum_mem fun k _ ↦ ?_)
  change (k.factorial : ℝ)⁻¹ • ((T ^ k) v) ∈ W
  rw [← algebraMap_smul ℂ (k.factorial : ℝ)⁻¹]; exact W.smul_mem _ (hpow k)

/-- On a connected finite-dimensional complex analytic Lie group `R` with solvable complex Lie
algebra, every finite-dimensional holomorphic representation `ρ : R →* GL_n(ℂ)` is unipotent on
the intersection of the kernels of all holomorphic characters `χ : R →* ℂˣ`. -/
theorem isUnipotent_of_mem_characterKer_of_isSolvable {E R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace R] [ChartedSpace E R] [Group R] [LieGroup 𝓘(ℂ, E) ω R]
    [ConnectedSpace R] [LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, E) R)]
    {n : ℕ} (ρ : R →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ)
    (hρ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
      (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))))
    {z : R}
    (hz : ∀ (χ : R →* ℂˣ), MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun g ↦ (χ g : ℂ)) → χ z = 1) :
    ((ρ z : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) - 1) ^ n = 0 := by
  let EndV := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)
  let _ : LieGroup 𝓘(ℝ, E) ∞ R := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ : T2Space R := t2Space_of_complexLieGroup (E := E) (n := ω) (G := R)
  let _ : BoundarylessManifold 𝓘(ℝ, E) R := ContMDiffMul.boundarylessManifold
  let _ : LieGroup 𝓘(ℂ, E) (minSmoothness ℂ 3) R := LieGroup.of_le le_top
  let _ : FiniteDimensional ℝ EndV := Module.Finite.trans ℂ EndV
  let _ : NormedAlgebra ℚ EndV := NormedAlgebra.restrictScalars ℚ ℝ EndV
  let _ : LieRing EndV := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ EndV := LieAlgebra.ofAssociativeAlgebra
  let _ : LieAlgebra ℂ EndV := LieAlgebra.ofAssociativeAlgebra
  have hρ_cont : Continuous ρ := (mdifferentiable_units_val_iff_loc.mpr hρ).continuous
  let φ : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, EndV) ∞ R EndVˣ :=
    ({ toMonoidHom := ρ, continuous_toFun := hρ_cont } : R →ₜ* EndVˣ).toContMDiffMonoidMorphism
      𝓘(ℝ, E) 𝓘(ℝ, EndV)
  let dρR : LeftInvariantDerivation 𝓘(ℝ, E) R →ₗ⁅ℝ⁆ EndV :=
    (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := EndV)).toLieHom.comp (lieMap φ)
  have _ : LieAlgebra.IsSolvable (RestrictScalars ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) R)) :=
    isSolvable_restrictScalars
  have _ : LieAlgebra.IsSolvable (LeftInvariantDerivation 𝓘(ℝ, E) R) :=
    (LieAlgebra.solvable_iff_equiv_solvable (realificationDerivationLieEquiv (E := E) (G := R))).mp
      inferInstance
  let L₀ : LieSubalgebra ℝ EndV := dρR.range
  have _ : LieAlgebra.IsSolvable L₀ := by
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := ℤ)
      (L := LeftInvariantDerivation 𝓘(ℝ, E) R)
    have hsurj : Function.Surjective dρR.rangeRestrict := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    have hle : ∀ m : ℕ, ∀ y ∈ LieAlgebra.derivedSeries ℤ L₀ m,
        ∃ x ∈ LieAlgebra.derivedSeries ℤ (LeftInvariantDerivation 𝓘(ℝ, E) R) m,
          dρR.rangeRestrict x = y := by
      intro m; induction m with
      | zero => intro y _; obtain ⟨x, rfl⟩ := hsurj y; exact ⟨x, trivial, rfl⟩
      | succ m ih =>
        let target : LieIdeal ℤ L₀ :=
          { carrier := { y : L₀ | ∃ x ∈ LieAlgebra.derivedSeries ℤ
                (LeftInvariantDerivation 𝓘(ℝ, E) R) (m + 1), dρR.rangeRestrict x = y }
            zero_mem' := ⟨0, zero_mem _, map_zero _⟩
            add_mem' := fun ⟨x₁, hx₁, h1⟩ ⟨x₂, hx₂, h2⟩ ↦
              ⟨x₁ + x₂, add_mem hx₁ hx₂, by rw [map_add, h1, h2]⟩
            smul_mem' := fun c _ ⟨x, hx, h1⟩ ↦
              ⟨c • x, Submodule.smul_mem _ c hx, by rw [map_zsmul, h1]⟩
            lie_mem := fun {z} _ ⟨x, hx, h1⟩ ↦ by
              obtain ⟨w, rfl⟩ := hsurj z
              exact ⟨⁅w, x⁆, (LieAlgebra.derivedSeries ℤ _ (m + 1)).lie_mem hx,
                by rw [dρR.rangeRestrict.map_lie, h1]⟩ }
        have hsub : LieAlgebra.derivedSeries ℤ L₀ (m + 1) ≤ target := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            ← LieAlgebra.derivedSeries_def, LieSubmodule.lie_le_iff]
          intro a ha b hb
          obtain ⟨x, hx, rfl⟩ := ih a ha; obtain ⟨y, hy, rfl⟩ := ih b hb
          refine ⟨⁅x, y⁆, ?_, dρR.rangeRestrict.map_lie x y⟩
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            ← LieAlgebra.derivedSeries_def]
          exact LieSubmodule.lie_mem_lie hx hy
        exact fun y hy ↦ hsub hy
    refine ⟨k, eq_bot_iff.mpr fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hle k y hy
    rw [hk, LieSubmodule.mem_bot] at hx
    rw [LieSubmodule.mem_bot, hx, map_zero]
  let Lc : LieSubalgebra ℂ EndV := complexSpanSubalgebraOfReal L₀
  have _ : LieAlgebra.IsSolvable Lc := isSolvable_complexSpanSubalgebraOfReal L₀
  let _ : LieRingModule Lc (Fin n → ℂ) :=
    { bracket := fun T v ↦ (T : EndV) v
      add_lie := fun _ _ _ ↦ rfl
      lie_add := fun T v w ↦ map_add (T : EndV) v w
      leibniz_lie := fun S T v ↦ by
        change (S : EndV) ((T : EndV) v) = ((S : EndV) * (T : EndV) - (T : EndV) * (S : EndV)) v +
          (T : EndV) ((S : EndV) v)
        simp }
  let _ : LieModule ℂ Lc (Fin n → ℂ) :=
    { smul_lie := fun _ _ _ ↦ rfl, lie_smul := fun c T v ↦ map_smul (T : EndV) c v }
  obtain ⟨F, hF0, hFtop, hFstep⟩ :=
    exists_flag_of_isSolvable_complex (L := Lc) n (Module.finrank_fin_fun ℂ)
  have hρ_inv : ∀ (i : Fin (n + 1)) (g : R) (v : Fin n → ℂ),
      v ∈ (F i).toSubmodule → (ρ g : EndV) v ∈ (F i).toSubmodule := by
    intro i
    let H_inv : Subgroup R :=
      { carrier := { g : R | (∀ v ∈ (F i).toSubmodule, (ρ g : EndV) v ∈ (F i).toSubmodule) ∧
          (∀ v ∈ (F i).toSubmodule, (↑(ρ g)⁻¹ : EndV) v ∈ (F i).toSubmodule) }
        one_mem' := ⟨fun v hv ↦ by simpa using hv, fun v hv ↦ by simpa using hv⟩
        mul_mem' := fun ha hb ↦
          ⟨fun v hv ↦ by
            rw [map_mul, Units.val_mul]; exact ha.1 _ (hb.1 v hv),
            fun v hv ↦ by
              rw [map_mul, mul_inv_rev, Units.val_mul]; exact hb.2 _ (ha.2 v hv)⟩
        inv_mem' := fun ha ↦
          ⟨fun v hv ↦ by simpa [map_inv] using ha.2 v hv,
            fun v hv ↦ by simpa [map_inv] using ha.1 v hv⟩ }
    have hexp_inv : ∀ X : LeftInvariantDerivation 𝓘(ℝ, E) R,
        ∀ v ∈ (F i).toSubmodule, (ρ (lieExp (I := 𝓘(ℝ, E)) X) : EndV) v ∈ (F i).toSubmodule := by
      intro X v hv
      have hφ_exp : ρ (lieExp (I := 𝓘(ℝ, E)) X) = TauCeti.expUnit (dρR X) := by
        have h1 := map_lieExp φ X
        dsimp only at h1
        rw [lieExp_eq_expUnit] at h1
        have hcoe : ∀ g : R, φ g = ρ g := fun g ↦ by simp [φ]; rfl
        have hd_eq : unitsLieAlgebraEquiv (lieMap φ X) = dρR X := by simp [dρR]; rfl
        rw [hcoe, hd_eq] at h1; exact h1
      rw [hφ_exp, TauCeti.expUnit_coe]
      refine exp_mem_submodule_of_invariant (dρR X) (F i).toSubmodule (fun w hw ↦ ?_) hv
      exact (F i).lie_mem (x := ⟨dρR X, le_complexSpanSubalgebraOfReal L₀ ⟨X, rfl⟩⟩) hw
    have htop_le : (⊤ : Subgroup R) ≤ H_inv := by
      rw [← TauCeti.closure_range_lieExp_eq_top (I := 𝓘(ℝ, E)) (G := R), Subgroup.closure_le]
      rintro _ ⟨X, rfl⟩
      refine ⟨hexp_inv X, fun v hv ↦ ?_⟩
      rw [show (ρ (lieExp (I := 𝓘(ℝ, E)) X))⁻¹ = ρ (lieExp (I := 𝓘(ℝ, E)) (-X)) by
        rw [← map_inv, lieExp_neg]]
      exact hexp_inv (-X) v hv
    exact fun g v hv ↦ (htop_le (Subgroup.mem_top g)).1 v hv
  have hstep_sub : ∀ (i : Fin n), ∀ u ∈ (F i.succ).toSubmodule,
      ((ρ z : EndV) - 1) u ∈ (F i.castSucc).toSubmodule := by
    intro i
    obtain ⟨_, v, hv_in, hv_notin, hspan⟩ := hFstep i
    let Q := (Fin n → ℂ) ⧸ (F i.castSucc).toSubmodule
    let qv : Q := Submodule.Quotient.mk (p := (F i.castSucc).toSubmodule) v
    have hv_ne_q : qv ≠ 0 := fun h0 ↦ hv_notin ((Submodule.Quotient.mk_eq_zero _).mp h0)
    let bQ := Module.finBasis ℂ Q
    have hex_j : ∃ j, bQ.repr qv j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv_ne_q (bQ.repr.injective (by ext j; rw [map_zero]; exact hall j))
    obtain ⟨j₀, hj₀⟩ := hex_j
    let fQ : Q →ₗ[ℂ] ℂ := (bQ.repr qv j₀)⁻¹ • bQ.coord j₀
    have hfQ : fQ qv = 1 := by
      change (bQ.repr qv j₀)⁻¹ * bQ.repr qv j₀ = 1
      exact inv_mul_cancel₀ hj₀
    let ℓ : (Fin n → ℂ) →L[ℂ] ℂ :=
      (fQ.comp (F i.castSucc).toSubmodule.mkQ).toContinuousLinearMap
    have hℓ_van : ∀ w ∈ (F i.castSucc).toSubmodule, ℓ w = 0 := fun w hw ↦ by
      change fQ ((F i.castSucc).toSubmodule.mkQ w) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hw, map_zero]
    have hℓ_v : ℓ v = 1 := hfQ
    have hdecomp : ∀ g : R,
        (ρ g : EndV) v - (ℓ ((ρ g : EndV) v)) • v ∈ (F i.castSucc).toSubmodule := fun g ↦ by
      have hgv : (ρ g : EndV) v ∈ (F i.succ).toSubmodule := hρ_inv i.succ g v hv_in
      rw [hspan] at hgv
      rcases Submodule.mem_sup.mp hgv with ⟨w, hw, y, hy, hsum⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hc : ℓ ((ρ g : EndV) v) = c := by
        rw [← hsum, map_add, hℓ_van w hw, zero_add, map_smul, hℓ_v, smul_eq_mul, mul_one]
      rw [hc, ← hsum, add_sub_cancel_right]; exact hw
    have hχ_mul : ∀ g₁ g₂ : R, ℓ ((ρ (g₁ * g₂) : EndV) v) =
        ℓ ((ρ g₁ : EndV) v) * ℓ ((ρ g₂ : EndV) v) := fun g₁ g₂ ↦ by
      have h0 := hℓ_van _ (hρ_inv i.castSucc g₁ _ (hdecomp g₂))
      rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul] at h0
      have heq : (ρ (g₁ * g₂) : EndV) v = (ρ g₁ : EndV) ((ρ g₂ : EndV) v) := by
        rw [map_mul, Units.val_mul]; rfl
      rw [heq, sub_eq_zero.mp h0, mul_comm]
    have hχ_one : ℓ ((ρ 1 : EndV) v) = 1 := by simp [hℓ_v]
    let χ : R →* ℂˣ :=
      { toFun := fun g ↦
          { val := ℓ ((ρ g : EndV) v), inv := ℓ ((ρ g⁻¹ : EndV) v)
            val_inv := by rw [← hχ_mul, mul_inv_cancel, hχ_one]
            inv_val := by rw [← hχ_mul, inv_mul_cancel, hχ_one] }
        map_one' := Units.ext hχ_one
        map_mul' := fun g₁ g₂ ↦ Units.ext (hχ_mul g₁ g₂) }
    have hχ_holo : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun g ↦ (χ g : ℂ)) :=
      (ℓ.comp (ContinuousLinearMap.apply ℂ (Fin n → ℂ) v)).differentiable.mdifferentiable.comp hρ
    have hv_sub : ((ρ z : EndV) - 1) v ∈ (F i.castSucc).toSubmodule := by
      have hd := hdecomp z
      have h1 : ℓ ((ρ z : EndV) v) = 1 := congrArg Units.val (hz χ hχ_holo)
      rw [h1, one_smul] at hd; exact hd
    intro u hu
    rw [hspan] at hu
    rcases Submodule.mem_sup.mp hu with ⟨w, hw, y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_add, map_smul]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (hρ_inv i.castSucc z w hw) hw)
      (Submodule.smul_mem _ c hv_sub)
  have hpow_van : ∀ (k : ℕ) (hk : k ≤ n), ∀ u ∈ (F ⟨k, Nat.lt_succ_of_le hk⟩).toSubmodule,
      (((ρ z : EndV) - 1) ^ k) u = 0 := by
    intro k; induction k with
    | zero =>
      intro _ u hu
      have hu0 : u ∈ (⊥ : LieSubmodule ℂ Lc (Fin n → ℂ)).toSubmodule := by simpa [hF0] using hu
      simpa using hu0
    | succ k ih =>
      intro hk u hu
      rw [pow_succ]
      exact ih (Nat.le_of_succ_le hk) _ (hstep_sub ⟨k, hk⟩ u hu)
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  exact hpow_van n le_rfl u (by rw [hlast, hFtop]; trivial)

end SolvableUnipotent

/-! ### 5. Complex-linearity from finitely generated discrete kernel -/

section SolvableLinearizer

private lemma eq_one_of_pow_eq_one_of_sub_one_pow_eq_zero {A : Type*} [Ring A] [Algebra ℂ A]
    {u : A} {M n : ℕ} (hM : 0 < M) (hpow : u ^ M = 1) (hunip : (u - 1) ^ n = 0) : u = 1 := by
  by_contra hne
  let N : A := u - 1
  have hN_ne : N ≠ 0 := sub_ne_zero.mpr hne
  have hu_eq : u = 1 + N := by simp [N]
  have hP_ex : ∃ k, N ^ (k + 1) = 0 := by
    cases n with
    | zero =>
      simp only [pow_zero] at hunip
      exact absurd (show N = 0 by rw [← mul_one N, hunip, mul_zero]) hN_ne
    | succ n' => exact ⟨n', hunip⟩
  classical
  let p := Nat.find hP_ex
  have hp_zero : N ^ (p + 1) = 0 := Nat.find_spec hP_ex
  have hp_pos : 1 ≤ p := by
    by_contra hp0; rw [show p = 0 by omega, zero_add, pow_one] at hp_zero; exact hN_ne hp_zero
  let q := p - 1
  have hq_succ : q + 1 = p := by omega
  have hq_zero : N ^ (q + 2) = 0 := by rwa [show q + 2 = p + 1 by omega]
  have hq_ne : N ^ p ≠ 0 := by
    have hmin : N ^ (q + 1) ≠ 0 := Nat.find_min hP_ex (show q < p by omega); rwa [hq_succ] at hmin
  have hpow_ge : ∀ j : ℕ, 2 ≤ j → N ^ j * N ^ q = 0 := fun j hj ↦ by
    rw [← pow_add, show j + q = (q + 2) + (j - 2) by omega, pow_add, hq_zero, zero_mul]
  have hbin : (1 + N) ^ M = ∑ j ∈ Finset.range (M + 1), (M.choose j : A) * N ^ j := by
    rw [add_comm, (Commute.one_right N).add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, Nat.cast_comm]
  have hsplit : ∑ j ∈ Finset.range (M + 1), (M.choose j : A) * N ^ j * N ^ q =
      N ^ q + (M : A) * N ^ p := by
    cases M with
    | zero => omega
    | succ M' =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, zero_add,
        Nat.choose_one_right, pow_one]
      have hrest : ∑ x ∈ Finset.range M',
          (((M' + 1).choose (x + 2) : A) * N ^ (x + 2) * N ^ q) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by rw [mul_assoc, hpow_ge (x + 2) (by omega), mul_zero]
      rw [hrest, zero_add, mul_assoc, ← pow_succ', hq_succ, add_comm]
  have hM_mul : (M : ℂ) • N ^ p = 0 := by
    rw [Algebra.smul_def, map_natCast,
      show (M : A) * N ^ p = ((1 + N) ^ M - 1) * N ^ q by
        rw [sub_mul, one_mul, hbin, Finset.sum_mul, hsplit, add_sub_cancel_left],
      ← hu_eq, hpow, sub_self, zero_mul]
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hq_ne (by simpa [hM_ne] using congrArg ((M : ℂ)⁻¹ • ·) hM_mul)

private lemma isComplexLinearLieGroup_multiplicative_fin :
    ∀ m : ℕ, IsComplexLinearLieGroup (Fin m → ℂ) (Multiplicative (Fin m → ℂ))
  | 0 => isComplexLinearLieGroup_iff.mpr
      ⟨0, 1, mdifferentiable_const, fun a b _ ↦ Subsingleton.elim a b⟩
  | m + 1 =>
    (complexLieEquivMultiplicativeFinSucc m).isComplexLinearLieGroup_iff.mpr
      (isComplexLinearLieGroup_prod (isComplexLinearLieGroup_multiplicative_fin m)
        isComplexLinearLieGroup_multiplicative_complex)

private lemma morimotoSubgroup_eq_bot_of_forall_char_ker {E A : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace A] [ChartedSpace E A] [Group A] [LieGroup 𝓘(ℂ, E) ω A]
    [ConnectedSpace A]
    (hsep : ∀ a : A, (∀ (χ : A →* ℂˣ),
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun x ↦ (χ x : ℂ)) → χ a = 1) → a = 1) :
    morimotoSubgroup E A = ⊥ := by
  rw [eq_bot_iff]; intro a ha; rw [Subgroup.mem_bot]
  refine hsep a fun χ hχ ↦ ?_
  have hχ' : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) χ := mdifferentiable_units_val_iff_loc.mpr hχ
  let K := χ.ker
  have hK : IsComplexLieSubgroup E K := isComplexLieSubgroup_ker χ hχ'
  let dχ := complexLieHomOfHolomorphic χ hχ'
  by_cases hd0 : dχ = 0
  · have hle : (⊤ : Subgroup A) ≤ K := by
      rw [← closure_range_complexLieExp_eq_top (E := E) (G := A), Subgroup.closure_le]
      rintro _ ⟨X, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_complexLieExp_hom χ hχ' X]
      change complexLieExp (dχ X) = 1
      simp [hd0, complexLieExp_zero]
    exact MonoidHom.mem_ker.mp (hle (Subgroup.mem_top a))
  · obtain ⟨X₀, hX₀⟩ : ∃ X, dχ X ≠ 0 := by
      by_contra hall; push Not at hall; exact hd0 (LieHom.ext hall)
    have hdim_units : Module.finrank ℂ (GroupLieAlgebra 𝓘(ℂ, ℂ) ℂˣ) = 1 := by
      change Module.finrank ℂ (TangentSpace 𝓘(ℂ, ℂ) (1 : ℂˣ)) = 1
      rw [LinearEquiv.finrank_eq (tangentSpaceCastModel 𝓘(ℂ, ℂ) (1 : ℂˣ)).toLinearEquiv]
      exact Module.finrank_self ℂ
    have hd_surj : Function.Surjective dχ.toLinearMap := by
      have hne_range : LinearMap.range dχ.toLinearMap ≠ ⊥ := fun hbot ↦
        hX₀ (by have hmem : dχ X₀ ∈ (⊥ : Submodule ℂ _) := by rw [← hbot]; exact ⟨X₀, rfl⟩
                exact hmem)
      have hpos : 0 < Module.finrank ℂ (LinearMap.range dχ.toLinearMap) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne_range)
      have hle : Module.finrank ℂ (LinearMap.range dχ.toLinearMap) ≤ 1 :=
        calc Module.finrank ℂ (LinearMap.range dχ.toLinearMap)
            ≤ Module.finrank ℂ (GroupLieAlgebra 𝓘(ℂ, ℂ) ℂˣ) := Submodule.finrank_le _
          _ = 1 := hdim_units
      exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
    have _ : ConnectedSpace ℂˣ :=
      Function.Surjective.connectedSpace (α := ℂ)
        (f := fun z ↦ Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z))
        (fun u ↦ ⟨Complex.log (u : ℂ), Units.ext (Complex.exp_log u.ne_zero)⟩)
        (Units.isEmbedding_val₀.isInducing.continuous_iff.mpr Complex.continuous_exp)
    have hχ_surj : Function.Surjective χ := by
      have hle : (⊤ : Subgroup ℂˣ) ≤ χ.range := by
        rw [← closure_range_complexLieExp_eq_top (E := ℂ) (G := ℂˣ), Subgroup.closure_le]
        rintro _ ⟨Y, rfl⟩
        obtain ⟨X, hXY⟩ := hd_surj Y
        exact ⟨complexLieExp X, by rw [map_complexLieExp_hom χ hχ' X]; exact congrArg _ hXY⟩
      exact fun u ↦ hle (Subgroup.mem_top u)
    let _ := hK.quotientChartedSpace
    let _ := hK.quotientLieGroup
    let f : A ⧸ K →* ℂˣ := QuotientGroup.lift K χ le_rfl
    have hf_holo : MDifferentiable 𝓘(ℂ, E ⧸ hK.modelSubmodule) 𝓘(ℂ, ℂ) f :=
      mdifferentiable_quotientGroup_lift hK χ hχ' le_rfl
    have hf_bij : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_one f).mpr fun q hq ↦ ?_, fun u ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
        exact (QuotientGroup.eq_one_iff _).mpr hq
      · obtain ⟨x, rfl⟩ := hχ_surj u
        exact ⟨QuotientGroup.mk' K x, rfl⟩
    have hker_eq : hK.complexLieIdeal.toSubmodule = LinearMap.ker dχ.toLinearMap := by
      ext X
      change X ∈ hK.complexLieIdeal ↔ X ∈ LinearMap.ker dχ.toLinearMap
      rw [IsComplexLieSubgroup.mem_complexLieIdeal_iff, mem_complexLieSubalgebra_iff,
        LinearMap.mem_ker]
      constructor
      · intro hX
        have hexp1 : ∀ z : ℂ, complexLieExp (E := ℂ) (G := ℂˣ) (z • dχ X) = 1 := fun z ↦ by
          rw [← map_smul, ← map_complexLieExp_hom χ hχ' (z • X)]
          exact MonoidHom.mem_ker.mp (hX z)
        have hderiv0 : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
            (fun z : ℂ ↦ complexLieExp (E := ℂ) (G := ℂˣ) (z • dχ X)) 0 = 0 := by
          have hconst : (fun z : ℂ ↦ complexLieExp (E := ℂ) (G := ℂˣ) (z • dχ X)) =
              fun _ ↦ complexLieExp (E := ℂ) (G := ℂˣ) ((0 : ℂ) • dχ X) :=
            funext fun z ↦ (hexp1 z).trans (hexp1 0).symm
          rw [hconst, mfderiv_const]
        have h0 := mfderiv_complexLieExp_smul_zero (E := ℂ) (G := ℂˣ) (dχ X)
        rw [hderiv0] at h0
        simp only [zero_apply, map_zero] at h0; exact h0.symm
      · intro hX z
        rw [MonoidHom.mem_ker, map_complexLieExp_hom χ hχ' (z • X), map_smul]
        change complexLieExp (E := ℂ) (G := ℂˣ) (z • dχ X) = 1
        rw [show dχ X = 0 from hX, smul_zero, complexLieExp_zero]
    have hf_deriv_surj : Function.Surjective
        (mfderiv 𝓘(ℂ, E ⧸ hK.modelSubmodule) 𝓘(ℂ, ℂ) f 1) := by
      intro w
      obtain ⟨X, hX⟩ := hd_surj (tangentSpaceCast 𝓘(ℂ, ℂ) (f 1) 1 w)
      have hcomp := mfderiv_comp (I := 𝓘(ℂ, E)) (I' := 𝓘(ℂ, E ⧸ hK.modelSubmodule))
        (I'' := 𝓘(ℂ, ℂ)) (1 : A)
        (by simpa [map_one] using hf_holo (1 : A ⧸ K)) (hK.mdifferentiable_quotientMk (1 : A))
      rw [show f ∘ QuotientGroup.mk' K = χ from funext fun _ ↦ rfl] at hcomp
      have h1 : mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) χ 1 X =
          mfderiv 𝓘(ℂ, E ⧸ hK.modelSubmodule) 𝓘(ℂ, ℂ) f (QuotientGroup.mk' K 1)
            (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hK.modelSubmodule) (QuotientGroup.mk' K) 1 X) :=
        DFunLike.congr_fun hcomp X
      refine ⟨mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hK.modelSubmodule) (QuotientGroup.mk' K) 1 X, ?_⟩
      have hX' : (tangentSpaceCast 𝓘(ℂ, ℂ) (χ 1) 1) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) χ 1 X) =
          tangentSpaceCast 𝓘(ℂ, ℂ) (f 1) 1 w := by
        simpa only [dχ, LieHom.coe_toLinearMap, complexLieHomOfHolomorphic_apply] using hX
      apply (tangentSpaceCast 𝓘(ℂ, ℂ) (f 1) 1).injective
      have hcast : ∀ {a b : ℂˣ} (hab : a = b) (ξ : TangentSpace 𝓘(ℂ, ℂ) a),
          tangentSpaceCast 𝓘(ℂ, ℂ) a 1 ξ = tangentSpaceCast 𝓘(ℂ, ℂ) b 1 (hab ▸ ξ) := by
        rintro _ _ rfl _; rfl
      have hχf : χ 1 = f 1 := (map_one χ).trans (map_one f).symm
      rw [← hX']
      change tangentSpaceCast 𝓘(ℂ, ℂ) (f 1) 1
          (mfderiv 𝓘(ℂ, E ⧸ hK.modelSubmodule) 𝓘(ℂ, ℂ) f (QuotientGroup.mk' K 1)
            (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E ⧸ hK.modelSubmodule) (QuotientGroup.mk' K) 1 X)) = _
      rw [← h1]
      exact (hcast hχf _).symm
    have hdim_quot : Module.finrank ℂ (TangentSpace 𝓘(ℂ, E ⧸ hK.modelSubmodule) (1 : A ⧸ K)) =
        Module.finrank ℂ (TangentSpace 𝓘(ℂ, ℂ) (f 1)) := by
      have h1 : Module.finrank ℂ (TangentSpace 𝓘(ℂ, E ⧸ hK.modelSubmodule) (1 : A ⧸ K)) =
          Module.finrank ℂ (E ⧸ hK.modelSubmodule) :=
        LinearEquiv.finrank_eq (tangentSpaceCastModel 𝓘(ℂ, E ⧸ hK.modelSubmodule) 1).toLinearEquiv
      have h2 : Module.finrank ℂ (TangentSpace 𝓘(ℂ, ℂ) (f 1)) = 1 := by
        rw [LinearEquiv.finrank_eq (tangentSpaceCastModel 𝓘(ℂ, ℂ) (f 1)).toLinearEquiv]
        exact Module.finrank_self ℂ
      have h3 : Module.finrank ℂ (E ⧸ hK.modelSubmodule) =
          Module.finrank ℂ (GroupLieAlgebra 𝓘(ℂ, E) A ⧸ hK.complexLieIdeal.toSubmodule) := by
        rw [← h1]; exact (LinearEquiv.finrank_eq hK.quotientLieAlgebraEquiv.toLinearEquiv).symm
      have h4 : Module.finrank ℂ
          (GroupLieAlgebra 𝓘(ℂ, E) A ⧸ hK.complexLieIdeal.toSubmodule) = 1 := by
        rw [hker_eq, LinearEquiv.finrank_eq (dχ.toLinearMap.quotKerEquivOfSurjective hd_surj)]
        exact hdim_units
      rw [h1, h2, h3, h4]
    have hf_deriv : Function.Bijective (mfderiv 𝓘(ℂ, E ⧸ hK.modelSubmodule) 𝓘(ℂ, ℂ) f 1) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_quot).mpr hf_deriv_surj,
        hf_deriv_surj⟩
    let _ := AlgebraicGeometry.isSteinManifold_units_complex
    exact MonoidHom.mem_ker.mp (morimotoSubgroup_le hK
      (AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
        (complexLieEquivOfBijectiveMfderivOne f hf_holo hf_bij hf_deriv)) ha)

/-- A connected finite-dimensional complex analytic Lie group `R` with solvable complex Lie algebra,
trivial complex linearizer, and a holomorphic representation with discrete finitely generated kernel
is complex-linear. -/
theorem isComplexLinearLieGroup_of_exists_fg_discrete_ker {E R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace R] [ChartedSpace E R] [Group R] [LieGroup 𝓘(ℂ, E) ω R]
    [ConnectedSpace R] [LieAlgebra.IsSolvable (GroupLieAlgebra 𝓘(ℂ, E) R)]
    (hlin : complexLinearizer E R = ⊥)
    {n₀ : ℕ} (ρ₀ : R →* ((Fin n₀ → ℂ) →L[ℂ] (Fin n₀ → ℂ))ˣ)
    (hρ₀ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n₀ → ℂ) →L[ℂ] (Fin n₀ → ℂ))
      (fun g ↦ (ρ₀ g : (Fin n₀ → ℂ) →L[ℂ] (Fin n₀ → ℂ))))
    [DiscreteTopology ρ₀.ker] [Group.FG ρ₀.ker] :
    IsComplexLinearLieGroup E R := by
  let _ : IsTopologicalGroup R := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ω
  have hcent : ρ₀.ker ≤ Subgroup.center R := le_center_of_discrete_normal
  let _ : CommGroup ρ₀.ker :=
    { (inferInstance : Group ρ₀.ker) with
      mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hcent a.property) b.val).symm }
  obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG ρ₀.ker)
  let _ : Fintype S := hS_fin.fintype
  let r := Fintype.card S
  let eS : Fin r ≃ S := (Fintype.equivFin S).symm
  let π : (Fin r → ℤ) →+ Additive ρ₀.ker :=
    { toFun := fun v ↦ ∑ i : Fin r, v i • Additive.ofMul (eS i).val
      map_zero' := by simp
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib] }
  have hπ_surj : Function.Surjective π := by
    intro y
    have hy : Additive.toMul y ∈ Subgroup.closure S := hS_gen ▸ Subgroup.mem_top _
    refine Subgroup.closure_induction
      (p := fun x _ ↦ Additive.ofMul x ∈ Set.range π) ?_ ?_ ?_ ?_ hy
    · intro x hx
      refine ⟨Pi.single (M := fun _ ↦ ℤ) (eS.symm ⟨x, hx⟩) (1 : ℤ), ?_⟩
      change ∑ i : Fin r,
          Pi.single (M := fun _ ↦ ℤ) (eS.symm ⟨x, hx⟩) (1 : ℤ) i • Additive.ofMul (eS i).val = _
      rw [Finset.sum_eq_single (eS.symm ⟨x, hx⟩)]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact ⟨0, map_zero π⟩
    · rintro a b _ _ ⟨u, hu⟩ ⟨v, hv⟩; exact ⟨u + v, by rw [map_add, hu, hv]; rfl⟩
    · rintro a _ ⟨u, hu⟩; exact ⟨-u, by rw [map_neg, hu]; rfl⟩
  let toRat : (Fin r → ℤ) →+ (Fin r → ℚ) :=
    { toFun := fun v i ↦ (v i : ℚ), map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp }
  let Wsub : Subgroup R → Submodule ℚ (Fin r → ℚ) := fun D ↦
    Submodule.span ℚ (toRat '' { v : Fin r → ℤ | (Additive.toMul (π v) : ρ₀.ker).val ∈ D })
  let Q : ℕ → Prop := fun d ↦
    ∃ (n : ℕ) (ρ : R →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
        (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧
      ρ.ker ≤ ρ₀.ker ∧ Module.finrank ℚ (Wsub ρ.ker) = d
  have hQ_ne : ∃ d, Q d := ⟨_, n₀, ρ₀, hρ₀, le_rfl, rfl⟩
  classical
  let d₁ := Nat.find hQ_ne
  obtain ⟨n₁, ρ₁, hρ₁, hle₀, hd₁⟩ := Nat.find_spec hQ_ne
  have hmin : ∀ d, Q d → d₁ ≤ d := fun d hd ↦ Nat.find_min' hQ_ne hd
  have hfin_order : ∀ z ∈ ρ₁.ker, ∀ (m : ℕ) (ρ : R →* ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ))ˣ),
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
        (fun g ↦ (ρ g : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ))) →
      ∃ M : ℕ, 0 < M ∧ (ρ z) ^ M = 1 := by
    intro z hz m ρ hρ
    obtain ⟨k, σ, hσ, hker⟩ := exists_directSum_holomorphic_rep ρ₁ hρ₁ ρ hρ
    have hσ_le : σ.ker ≤ ρ₁.ker := by rw [hker]; exact inf_le_left
    have hW_le : Wsub σ.ker ≤ Wsub ρ₁.ker :=
      Submodule.span_mono (Set.image_mono fun _ hv ↦ hσ_le hv)
    have hW_eq : Wsub σ.ker = Wsub ρ₁.ker :=
      Submodule.eq_of_le_of_finrank_eq hW_le (le_antisymm (Submodule.finrank_mono hW_le)
        (hd₁ ▸ hmin _ ⟨k, σ, hσ, hσ_le.trans hle₀, rfl⟩))
    obtain ⟨v, hv⟩ := hπ_surj (Additive.ofMul ⟨z, hle₀ hz⟩)
    have hv_mem : (Additive.toMul (π v) : ρ₀.ker).val ∈ ρ₁.ker := by
      have : Additive.toMul (π v) = ⟨z, hle₀ hz⟩ := by rw [hv]; rfl
      rw [this]; exact hz
    have htoRat_mem : toRat v ∈ Wsub σ.ker := by
      rw [hW_eq]; exact Submodule.subset_span ⟨v, hv_mem, rfl⟩
    obtain ⟨l, hl_supp, hl_eq⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).mp htoRat_mem
    let s := l.support
    let M : ℕ := ∏ w ∈ s, (l w).den
    have hM_pos : 0 < M := Finset.prod_pos fun w _ ↦ (l w).pos
    have hM_mul : ∀ w ∈ s, ∃ a : ℤ, (M : ℚ) * l w = (a : ℚ) := fun w hw ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun u ↦ (l u).den) hw
      refine ⟨(l w).num * (q : ℤ), ?_⟩
      have hden_ne : ((l w).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (l w).den_nz
      calc (M : ℚ) * l w = ((l w).den : ℚ) * (q : ℚ) * ((l w).num / (l w).den) := by
            rw [show (M : ℚ) = ((l w).den : ℚ) * (q : ℚ) by exact_mod_cast hq, Rat.num_div_den]
        _ = ((l w).num : ℚ) * (q : ℚ) := by field_simp
        _ = (((l w).num * (q : ℤ) : ℤ) : ℚ) := by push_cast; ring
    choose a ha using hM_mul
    let v' : Fin r → ℤ := ∑ w ∈ s.attach, a w.val w.property • w.val
    have hv'_eq : (M : ℤ) • v = v' := by
      ext i; apply Int.cast_injective (α := ℚ)
      have hsum : ∑ w ∈ s, l w • toRat w = toRat v := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, s] using hl_eq
      have hMi : (M : ℚ) * toRat v i = (M : ℚ) * (∑ w ∈ s, l w • toRat w) i := by rw [hsum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, toRat,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hMi
      simp only [v', Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast, Int.cast_sum]
      rw [hMi, ← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← mul_assoc, ha w.val w.property]
      simp [Pi.mul_apply]
    have hv'_mem : (Additive.toMul (π v') : ρ₀.ker).val ∈ σ.ker := by
      have hsum_mem (t : Finset s) :
          (Additive.toMul (π (∑ w ∈ t, a w.val w.property • w.val)) : ρ₀.ker).val ∈ σ.ker := by
        induction t using Finset.cons_induction with
        | empty => simp
        | cons w t hw ih =>
          rw [Finset.sum_cons, map_add, map_zsmul]
          exact Subgroup.mul_mem σ.ker
            (Subgroup.zpow_mem σ.ker (hl_supp w.property) (a w.val w.property)) ih
      exact hsum_mem s.attach
    have hzM : z ^ M ∈ σ.ker := by
      have h1 : (Additive.toMul (π ((M : ℤ) • v)) : ρ₀.ker).val = z ^ M := by
        rw [map_zsmul, hv]; exact zpow_natCast z M
      rw [← h1, hv'_eq]; exact hv'_mem
    rw [hker] at hzM
    exact ⟨M, hM_pos, by rw [← map_pow]; exact MonoidHom.mem_ker.mp hzM.2⟩
  let H : Subgroup R :=
    ⨅ (χ : R →* ℂˣ) (_ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun g ↦ (χ g : ℂ))), χ.ker
  have hH_mem : ∀ g : R, g ∈ H ↔
      ∀ (χ : R →* ℂˣ), MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun x ↦ (χ x : ℂ)) → χ g = 1 :=
    fun g ↦ by simp [H]
  have _ : H.Normal := ⟨fun x hx g ↦ (hH_mem _).mpr fun χ hχ ↦ by simp [(hH_mem x).mp hx χ hχ]⟩
  have hH_sub : IsComplexLieSubgroup E H := by
    have hSH : H = sInf { K | ∃ (χ : R →* ℂˣ),
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) (fun x ↦ (χ x : ℂ)) ∧ K = χ.ker } := by
      ext g; simp only [hH_mem, Subgroup.mem_sInf, Set.mem_ofPred_eq]
      exact ⟨fun hg K ⟨χ, hχ, hK⟩ ↦ hK ▸ MonoidHom.mem_ker.mpr (hg χ hχ),
        fun hg χ hχ ↦ MonoidHom.mem_ker.mp (hg χ.ker ⟨χ, hχ, rfl⟩)⟩
    rw [hSH]
    exact isComplexLieSubgroup_sInf fun K ⟨χ, hχ, hK⟩ ↦
      hK.symm ▸ isComplexLieSubgroup_ker χ (mdifferentiable_units_val_iff_loc.mpr hχ)
  have hdisj : ρ₁.ker ⊓ H = ⊥ := by
    rw [eq_bot_iff]; intro z ⟨hz1, hzH⟩; rw [Subgroup.mem_bot]
    have hmem_lin : z ∈ complexLinearizer E R := mem_complexLinearizer_iff.mpr fun m ρ hρ ↦ by
      obtain ⟨M, hM_pos, hpow⟩ := hfin_order z hz1 m ρ hρ
      exact Units.ext (eq_one_of_pow_eq_one_of_sub_one_pow_eq_zero hM_pos
        (by simpa using congrArg Units.val hpow)
        (isUnipotent_of_mem_characterKer_of_isSolvable ρ hρ ((hH_mem z).mp hzH)))
    rwa [hlin, Subgroup.mem_bot] at hmem_lin
  let _ := hH_sub.quotientChartedSpace; let _ := hH_sub.quotientLieGroup
  have _ : ConnectedSpace (R ⧸ H) :=
    (QuotientGroup.mk'_surjective H).connectedSpace hH_sub.mdifferentiable_quotientMk.continuous
  have _ : IsMulCommutative (R ⧸ H) := ⟨⟨fun a b ↦ by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective H a
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective H b
    rw [← map_mul, ← map_mul]; apply QuotientGroup.eq.mpr
    rw [hH_mem]; intro χ _; simp only [map_mul, map_inv]
    rw [mul_comm (χ g₂) (χ g₁), inv_mul_cancel]⟩⟩
  have hM_bot : morimotoSubgroup (E ⧸ hH_sub.modelSubmodule) (R ⧸ H) = ⊥ := by
    refine morimotoSubgroup_eq_bot_of_forall_char_ker fun a ha ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H a
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hH_mem]; intro χ hχ
    have hleH : H ≤ χ.ker := fun x hx ↦ MonoidHom.mem_ker.mpr ((hH_mem x).mp hx χ hχ)
    let χbar : R ⧸ H →* ℂˣ := QuotientGroup.lift H χ hleH
    have hχbar : MDifferentiable 𝓘(ℂ, E ⧸ hH_sub.modelSubmodule) 𝓘(ℂ, ℂ)
        (fun q ↦ (χbar q : ℂ)) :=
      mdifferentiable_units_val_iff_loc.mp (mdifferentiable_quotientGroup_lift hH_sub χ
        (mdifferentiable_units_val_iff_loc.mpr hχ) hleH)
    exact ha χbar hχbar
  obtain ⟨k, m, ⟨eA⟩⟩ :=
    morimoto_abelian_decomposition_unconditional (E := E ⧸ hH_sub.modelSubmodule) (A := R ⧸ H)
  let hM := isComplexLieSubgroup_morimotoSubgroup (E := E ⧸ hH_sub.modelSubmodule) (G := R ⧸ H)
  let _ := hM.chartedSpace
  have hM_sub : Subsingleton (morimotoSubgroup (E ⧸ hH_sub.modelSubmodule) (R ⧸ H)) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx : x.val ∈ (⊥ : Subgroup (R ⧸ H)) := hM_bot ▸ x.property
      have hy : y.val ∈ (⊥ : Subgroup (R ⧸ H)) := hM_bot ▸ y.property
      exact (Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hy).symm⟩
  have hM_lin : IsComplexLinearLieGroup hM.modelSubmodule
      (morimotoSubgroup (E ⧸ hH_sub.modelSubmodule) (R ⧸ H)) :=
    isComplexLinearLieGroup_iff.mpr ⟨0, 1, mdifferentiable_const, fun x y _ ↦ Subsingleton.elim x y⟩
  have hA_lin : IsComplexLinearLieGroup (E ⧸ hH_sub.modelSubmodule) (R ⧸ H) :=
    eA.isComplexLinearLieGroup_iff.mpr (isComplexLinearLieGroup_prod
      (isComplexLinearLieGroup_prod hM_lin (isComplexLinearLieGroup_pi_units_complex k))
      (isComplexLinearLieGroup_multiplicative_fin m))
  obtain ⟨p, ρA, hρA, hρA_inj⟩ := isComplexLinearLieGroup_iff.mp hA_lin
  let ρ₂ : R →* ((Fin p → ℂ) →L[ℂ] (Fin p → ℂ))ˣ := ρA.comp (QuotientGroup.mk' H)
  have hρ₂_ker : ρ₂.ker = H := by
    ext g; simp only [MonoidHom.mem_ker, ρ₂, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    exact ⟨fun h ↦ (QuotientGroup.eq_one_iff g).mp (hρA_inj (h.trans (map_one ρA).symm)),
      fun h ↦ by rw [(QuotientGroup.eq_one_iff g).mpr h, map_one]⟩
  obtain ⟨N, ρ_fin, hρ_fin, hker_fin⟩ :=
    exists_directSum_holomorphic_rep ρ₁ hρ₁ ρ₂ (hρA.comp hH_sub.mdifferentiable_quotientMk)
  refine isComplexLinearLieGroup_iff.mpr
    ⟨N, ρ_fin, hρ_fin, (injective_iff_map_eq_one ρ_fin).mpr fun g hg ↦ ?_⟩
  exact Subgroup.mem_bot.mp (by rw [← hdisj, ← hρ₂_ker, ← hker_fin]; exact MonoidHom.mem_ker.mpr hg)

end SolvableLinearizer

end PaperLib.ComplexLieGroup
