/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.SpectralFlow.Hilbertable
public import PaperLib.LinearAlgebra.Grassmannian.Lagrangian
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Module.Complemented
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Continuous Symplectic Forms and the Hilbertable Lagrangian Grassmannian

This module develops strongly non-degenerate continuous symplectic forms on real normed and
Hilbertable Banach spaces, compatible complex structures via polar decomposition of bounded
operators, and the Hilbertable Lagrangian Grassmannian with its orthogonal-projection topology and
Banach graph charts.

## Main declarations

* `SpectralFlow.ContinuousSymplecticForm`,
  `SpectralFlow.ContinuousSymplecticForm.toSymplecticForm`,
  `SpectralFlow.ContinuousSymplecticForm.congr`,
  `SpectralFlow.ContinuousSymplecticForm.isClosed_orthogonal`,
  `SpectralFlow.ContinuousSymplecticForm.isClosed_of_isLagrangian`,
  `SpectralFlow.ContinuousSymplecticForm.exists_compatible_complex_structure`: strongly
  non-degenerate continuous symplectic forms, bridge to `TauCeti.SymplecticForm`, automatic
  closedness of Lagrangian subspaces, and compatible complex structures via polar decomposition.
* `SpectralFlow.HilbertableLagrangianGrassmannian`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.graphChartDomain`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.bilinOfGraphOp`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.graphOp`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.graphBilinForm`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.exists_isCompl_lagrangian`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.isOpen_graphChartDomain`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.isSymm_graphBilinForm`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.graphChartHomeomorph`,
  `SpectralFlow.HilbertableLagrangianGrassmannian.isEmbedding_starProjection`:
  Hilbertable Lagrangian Grassmannian, orthogonal-projection topology, graph charts, and
  complementary Lagrangians.

## References

* Henrique Vitório, *The Spectral Flow of a Restriction to a Subspace and the Maslov Indices in
  a Symplectic Reduction*, arXiv:2410.06930 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

universe u v

namespace SpectralFlow

/-! ## Section 1: Continuous Symplectic Forms and Compatible Complex Structures -/

/-- A strongly non-degenerate continuous symplectic form on a real normed space `E`: a
skew-symmetric continuous bilinear form `ω : E →L[ℝ] E →L[ℝ] ℝ` whose musical map
`E →L[ℝ] StrongDual ℝ E` is invertible (`ContinuousLinearMap.IsInvertible`). -/
structure ContinuousSymplecticForm (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  /-- The underlying continuous bilinear form `E →L[ℝ] E →L[ℝ] ℝ`. -/
  toContinuousBilin : E →L[ℝ] E →L[ℝ] ℝ
  /-- Skew-symmetry `ω(x, y) = -ω(y, x)`. -/
  skew_symm : ∀ x y : E, toContinuousBilin x y = -toContinuousBilin y x
  /-- Strong non-degeneracy: the musical map `E →L[ℝ] StrongDual ℝ E` is invertible. -/
  isInvertible : toContinuousBilin.IsInvertible

private theorem eq_orthogonal_of_isLagrangian {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} (hL : ω.IsLagrangian L) :
    ω.orthogonal L = L :=
  le_antisymm (TauCeti.SymplecticForm.isCoisotropic_iff_le.mp hL.isCoisotropic)
    (TauCeti.SymplecticForm.isIsotropic_iff_le.mp hL.isIsotropic)

private theorem isLagrangian_iff_eq_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V} :
    ω.IsLagrangian L ↔ ω.orthogonal L = L :=
  ⟨eq_orthogonal_of_isLagrangian, fun h ↦ TauCeti.SymplecticForm.isLagrangian_iff.mpr
    ⟨TauCeti.SymplecticForm.isIsotropic_iff_le.mpr h.symm.le,
     TauCeti.SymplecticForm.isCoisotropic_iff_le.mpr h.le⟩⟩

private theorem isUnit_clm_iff_isInvertible {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (T : H →L[ℝ] H) :
    IsUnit T ↔ T.IsInvertible :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨ContinuousLinearEquiv.unitsEquiv ℝ H u, by ext x; exact DFunLike.congr_fun hu x⟩,
   fun ⟨e, he⟩ ↦ ⟨(ContinuousLinearEquiv.unitsEquiv ℝ H).symm e,
     by ext x; exact DFunLike.congr_fun he x⟩⟩

private theorem continuousAt_inv_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {T₀ : G →L[ℝ] G} (hT₀ : T₀.IsInvertible) :
    ContinuousAt ContinuousLinearMap.inverse T₀ := by
  by_cases hG : Subsingleton G
  · exact (continuous_const (y := (0 : G →L[ℝ] G)).congr
      fun _ ↦ Subsingleton.elim 0 _).continuousAt
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hG
    obtain ⟨e, he⟩ := hT₀
    rw [← he, ← ContinuousLinearMap.ringInverse_eq_inverse]
    exact NormedRing.inverse_continuousAt ((ContinuousLinearEquiv.unitsEquiv ℝ G).symm e)

private noncomputable abbrev hasOrthProjOfClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Submodule ℝ H} (hK : IsClosed (K : Set H)) :
    K.HasOrthogonalProjection :=
  let _ : CompleteSpace K := hK.completeSpace_coe
  inferInstance

namespace ContinuousSymplecticForm

section Basic
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem toContinuousBilin_injective :
    Function.Injective
      (toContinuousBilin : ContinuousSymplecticForm E → (E →L[ℝ] E →L[ℝ] ℝ)) := by
  rintro ⟨B, _, _⟩ ⟨B', _, _⟩ h; subst h; rfl

@[ext] theorem ext {ω₁ ω₂ : ContinuousSymplecticForm E}
    (h : ω₁.toContinuousBilin = ω₂.toContinuousBilin) : ω₁ = ω₂ :=
  toContinuousBilin_injective h

instance instCoeFun : CoeFun (ContinuousSymplecticForm E) fun _ ↦ E → E → ℝ :=
  ⟨fun ω x y ↦ ω.toContinuousBilin x y⟩

@[simp] theorem coe_apply (ω : ContinuousSymplecticForm E) (x y : E) :
    ω x y = ω.toContinuousBilin x y := rfl

@[simp] theorem self_eq_zero (ω : ContinuousSymplecticForm E) (x : E) : ω x x = 0 := by
  have h := ω.skew_symm x x; linarith

theorem neg_eq (ω : ContinuousSymplecticForm E) (x y : E) : -ω x y = ω y x := by
  rw [coe_apply, coe_apply, ω.skew_symm x y, neg_neg]

/-- Algebraic `TauCeti.SymplecticForm E` underlying a `ContinuousSymplecticForm E`. -/
@[expose] def toSymplecticForm (ω : ContinuousSymplecticForm E) : TauCeti.SymplecticForm E where
  toBilinForm := ω.toContinuousBilin.toBilinForm
  isAlt x := ω.self_eq_zero x
  nondegenerate :=
    ⟨fun _ hx ↦ ω.isInvertible.injective ((ContinuousLinearMap.ext hx).trans (map_zero _).symm),
     fun y hy ↦ ω.isInvertible.injective ((ContinuousLinearMap.ext fun x ↦ by
       have h1 : ω.toContinuousBilin x y = 0 := hy x
       change ω.toContinuousBilin y x = (0 : StrongDual ℝ E) x
       rw [ω.skew_symm, h1, neg_zero]; rfl).trans
        (map_zero _).symm)⟩

@[simp, grind =] theorem coe_toSymplecticForm (ω : ContinuousSymplecticForm E) (x y : E) :
    ω.toSymplecticForm x y = ω x y := rfl

/-- Pullback of a continuous symplectic form along `e : F ≃L[ℝ] E`. -/
@[expose] def congr (e : F ≃L[ℝ] E) (ω : ContinuousSymplecticForm E) :
    ContinuousSymplecticForm F where
  toContinuousBilin := ω.toContinuousBilin.congrBilin e
  skew_symm x y := ω.skew_symm (e x) (e y)
  isInvertible := (ContinuousLinearMap.isInvertible_congrBilin_iff e ω.toContinuousBilin).mpr
    ω.isInvertible

@[simp, grind =] theorem congr_apply (e : F ≃L[ℝ] E) (ω : ContinuousSymplecticForm E) (x y : F) :
    ω.congr e x y = ω (e x) (e y) := rfl

/-- Congruence along `e : F ≃L[ℝ] E` preserves Lagrangian subspaces. -/
theorem isLagrangian_congr_iff (e : F ≃L[ℝ] E) (ω : ContinuousSymplecticForm E)
    (L : Submodule ℝ F) :
    (ω.congr e).toSymplecticForm.IsLagrangian L ↔
      ω.toSymplecticForm.IsLagrangian (L.map (e : F →ₗ[ℝ] E)) := by
  rw [isLagrangian_iff_eq_orthogonal, isLagrangian_iff_eq_orthogonal]
  refine ⟨fun h ↦ Submodule.ext fun y ↦ ?_, fun h ↦ Submodule.ext fun x ↦ ?_⟩
  · rw [TauCeti.SymplecticForm.mem_orthogonal_iff, Submodule.mem_map]
    have hy : e.symm y ∈ L ↔ ∀ u ∈ L, ω (e u) y = 0 := by
      have h0 := (Submodule.ext_iff.mp h (e.symm y)).symm
      simpa [TauCeti.SymplecticForm.mem_orthogonal_iff] using h0
    refine ⟨fun hall ↦ ⟨e.symm y, hy.mpr fun u hu ↦
        hall (e u) ⟨u, hu, rfl⟩, e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (hy.mp (by simpa using hu)) v hv
  · rw [TauCeti.SymplecticForm.mem_orthogonal_iff]
    have hx : e x ∈ L.map (e : F →ₗ[ℝ] E) ↔ ∀ u ∈ L, ω (e u) (e x) = 0 := by
      have h0 := (Submodule.ext_iff.mp h (e x)).symm
      rw [TauCeti.SymplecticForm.mem_orthogonal_iff] at h0
      exact h0.trans ⟨fun hall u hu ↦ hall (e u) ⟨u, hu, rfl⟩,
        fun hall _ ⟨u, hu, hux⟩ ↦ hux ▸ hall u hu⟩
    refine ⟨fun hall ↦ ?_, fun hxL u hu ↦ hx.mp ⟨x, hxL, rfl⟩ u hu⟩
    obtain ⟨u, hu, hux⟩ := hx.mpr hall
    exact e.injective hux ▸ hu

/-- The symplectic orthogonal `ω.toSymplecticForm.orthogonal L` of any submodule `L` is closed. -/
theorem isClosed_orthogonal (ω : ContinuousSymplecticForm E) (L : Submodule ℝ E) :
    IsClosed (ω.toSymplecticForm.orthogonal L : Set E) := by
  have heq : (ω.toSymplecticForm.orthogonal L : Set E) =
      ⋂ y : L, (fun x : E ↦ ω.toContinuousBilin y.val x) ⁻¹' {0} := by
    ext x; simp [TauCeti.SymplecticForm.mem_orthogonal_iff]
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_singleton.preimage (ω.toContinuousBilin y.val).continuous

/-- Every Lagrangian subspace of a continuous symplectic form is closed. -/
theorem isClosed_of_isLagrangian {ω : ContinuousSymplecticForm E} {L : Submodule ℝ E}
    (hL : ω.toSymplecticForm.IsLagrangian L) : IsClosed (L : Set E) :=
  eq_orthogonal_of_isLagrangian hL ▸ ω.isClosed_orthogonal L

end Basic

section CompatibleComplexStructure
open scoped InnerProductSpace
open ContinuousLinearMap

/-- Polar decomposition of `ω.toContinuousBilin.rieszOp` produces a compatible complex structure
`J : H ≃L[ℝ] H` (`J² = -1`, `J† = -J`) and a self-adjoint equivalence `Φ : H ≃L[ℝ] H` commuting
with `J` such that `ω(x, y) = ⟪Φ (J x), Φ y⟫_ℝ`. -/
theorem exists_compatible_complex_structure
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ω : ContinuousSymplecticForm H) :
    ∃ (Φ J : H ≃L[ℝ] H),
      (∀ x : H, J (J x) = -x) ∧
      (J : H →L[ℝ] H).adjoint = -(J : H →L[ℝ] H) ∧
      (Φ : H →L[ℝ] H).adjoint = (Φ : H →L[ℝ] H) ∧
      (∀ x : H, J (Φ x) = Φ (J x)) ∧
      (∀ x y : H, ω x y = ⟪Φ (J x), Φ y⟫_ℝ) := by
  let J₀ : H →L[ℝ] H := ω.toContinuousBilin.rieszOp
  have hJ₀_adj : J₀.adjoint = -J₀ :=
    (adjoint_rieszOp_eq_neg_iff ω.toContinuousBilin).mpr ω.skew_symm
  have hJ₀_inv : J₀.IsInvertible :=
    (isInvertible_rieszOp_iff ω.toContinuousBilin).mpr ω.isInvertible
  let P : H →L[ℝ] H := J₀.modulus
  let J_clm : H →L[ℝ] H := J₀.polarFactor
  have hJP_comp : J_clm * P = J₀ := J₀.polarFactor_comp_modulus
  have hPP : P * P = -(J₀ * J₀) := by
    rw [ContinuousLinearMap.mul_def, J₀.modulus_comp_modulus, hJ₀_adj]; ext x; simp
  have hcomm_gram : Commute J₀ (J₀.adjoint ∘L J₀) := by
    rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, hJ₀_adj]
    ext x; simp
  have hP_comm : Commute J₀ P := J₀.commute_modulus_of_commute hcomm_gram
  have hP_pos := J₀.isStrictlyPositive_modulus_of_isInvertible hJ₀_inv
  have hJP : J_clm * P = P * J_clm := hP_pos.isUnit.mul_right_cancel <| by
    have h1 : J_clm * P * P = J₀ * P := by rw [hJP_comp]
    have h2 : P * (J_clm * P) = P * J₀ := by rw [hJP_comp]
    exact h1.trans (hP_comm.trans h2.symm)
  have hJJ : J_clm * J_clm = -1 := (hP_pos.isUnit.mul hP_pos.isUnit).mul_left_cancel <| by
    have h1 : (P * P) * (J_clm * J_clm) = (J_clm * P) * (J_clm * P) := by
      calc (P * P) * (J_clm * J_clm) = P * ((P * J_clm) * J_clm) := by simp only [mul_assoc]
        _ = (P * (J_clm * P)) * J_clm := by rw [← hJP]; simp only [mul_assoc]
        _ = (J_clm * P) * (J_clm * P) := by rw [← mul_assoc P J_clm P, hJP, mul_assoc]
    rw [h1, hJP_comp, hPP]; ext x; simp
  have hJ_adj : J_clm.adjoint = -J_clm := by
    have hneg_pol : (-J₀).polarFactor = -J_clm :=
      (eq_polarFactor (by rw [J₀.modulus_neg, neg_comp, ← ContinuousLinearMap.mul_def, hJP_comp])
        fun x hx ↦ by
          rw [LinearMap.mem_ker, coe_coe, neg_apply, neg_eq_zero] at hx
          rw [neg_apply, J₀.polarFactor_apply_of_mem_ker hx, neg_zero]).symm
    rw [← J₀.polarFactor_adjoint, hJ₀_adj, hneg_pol]
  let Φ_clm : H →L[ℝ] H := CFC.sqrt P
  have hΦ_sa : Φ_clm.adjoint = Φ_clm := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact (CFC.sqrt_nonneg P).isSelfAdjoint.star_eq
  have hΦΦ : Φ_clm * Φ_clm = P := CFC.sqrt_mul_sqrt_self P J₀.modulus_nonneg
  have hJΦ : J_clm * Φ_clm = Φ_clm * J_clm :=
    (Commute.cfcₙ_nnreal (hJP.symm : Commute P J_clm) NNReal.sqrt).symm
  obtain ⟨Φ, hΦ_coe⟩ := (isUnit_clm_iff_isInvertible Φ_clm).mp
    ((CFC.isUnit_sqrt_iff P J₀.modulus_nonneg).mpr hP_pos.isUnit)
  have hJJ_apply (x : H) : J_clm (J_clm x) = -x := DFunLike.congr_fun hJJ x
  let J : H ≃L[ℝ] H := ContinuousLinearEquiv.ofContinuousLinearMap J_clm (-J_clm)
    (by ext x; simp [hJJ_apply]) (by ext x; simp [hJJ_apply])
  refine ⟨Φ, J, hJJ_apply, by ext u; exact DFunLike.congr_fun hJ_adj u,
    by rw [hΦ_coe]; exact hΦ_sa, fun x ↦ ?_, fun x y ↦ ?_⟩
  · change J_clm ((Φ : H →L[ℝ] H) x) = (Φ : H →L[ℝ] H) (J_clm x)
    rw [hΦ_coe]; exact DFunLike.congr_fun hJΦ x
  · calc ω x y = ⟪J₀ x, y⟫_ℝ := (inner_rieszOp_left ω.toContinuousBilin x y).symm
      _ = ⟪(J_clm * P) x, y⟫_ℝ := by rw [hJP_comp]
      _ = ⟪P (J_clm x), y⟫_ℝ := congrArg (⟪·, y⟫_ℝ) (DFunLike.congr_fun hJP x)
      _ = ⟪Φ_clm.adjoint (Φ_clm (J_clm x)), y⟫_ℝ := by rw [hΦ_sa, ← hΦΦ]; rfl
      _ = ⟪Φ_clm (J_clm x), Φ_clm y⟫_ℝ := adjoint_inner_left Φ_clm y (Φ_clm (J_clm x))
      _ = ⟪Φ (J x), Φ y⟫_ℝ := by
          change ⟪Φ_clm (J_clm x), Φ_clm y⟫_ℝ = ⟪(Φ : H →L[ℝ] H) (J_clm x), (Φ : H →L[ℝ] H) y⟫_ℝ
          rw [hΦ_coe]

end CompatibleComplexStructure
end ContinuousSymplecticForm

/-! ## Section 2: Hilbertable Lagrangian Grassmannian and Graph Charts -/

/-- The Hilbertable Lagrangian Grassmannian of a strongly non-degenerate continuous symplectic
form `ω` on a real Hilbertable Banach space `E`: the subtype of Lagrangian submodules equipped with
the topology induced by orthogonal projections in `HilbertableModel ℝ E`. -/
abbrev HilbertableLagrangianGrassmannian {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : ContinuousSymplecticForm E) : Type u :=
  {L : Submodule ℝ E // ω.toSymplecticForm.IsLagrangian L}

private noncomputable def shearEquiv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {W₀ C : Submodule ℝ A} (hTop : W₀.IsTopCompl C) (f : W₀ →L[ℝ] C) : A ≃L[ℝ] A :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (ContinuousLinearMap.id ℝ A + C.subtypeL ∘L f ∘L W₀.projectionOntoL C hTop)
    (ContinuousLinearMap.id ℝ A - C.subtypeL ∘L f ∘L W₀.projectionOntoL C hTop)
    (by ext x; simp [Submodule.projectionOnto_apply_right])
    (by ext x; simp [Submodule.projectionOnto_apply_right])

private theorem map_shearEquiv_left {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {W₀ C : Submodule ℝ A} (hTop : W₀.IsTopCompl C) (f : W₀ →L[ℝ] C) :
    W₀.map (shearEquiv hTop f : A →ₗ[ℝ] A) = CodimGrassmannian.graphSubmodule f := by
  ext x; simp only [Submodule.mem_map, CodimGrassmannian.mem_graphSubmodule_iff]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨⟨u, hu⟩, by
      simpa [shearEquiv, Submodule.projectionOnto_apply_of_mem_left hTop.isCompl hu] using hux⟩,
    fun ⟨u, hux⟩ ↦ ⟨u.val, u.property, by
      simpa [shearEquiv, Submodule.projectionOnto_apply_left hTop.isCompl u] using hux⟩⟩

private theorem map_shearEquiv_right {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {W₀ C : Submodule ℝ A} (hTop : W₀.IsTopCompl C) (f : W₀ →L[ℝ] C) :
    C.map (shearEquiv hTop f : A →ₗ[ℝ] A) = C := by
  ext x; simp only [Submodule.mem_map]
  refine ⟨fun ⟨c, hc, hcx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, ?_⟩⟩
  · have hfix : (shearEquiv hTop f : A →ₗ[ℝ] A) c = c := by
      simp [shearEquiv, Submodule.projectionOnto_apply_of_mem_right hTop.isCompl hc]
    rwa [← hcx, hfix]
  · simp [shearEquiv, Submodule.projectionOnto_apply_of_mem_right hTop.isCompl hx]

private theorem isCompl_graphSubmodule_of_isTopCompl {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {W₀ C : Submodule ℝ A} (hWC : IsCompl W₀ C) (hTop : W₀.IsTopCompl C)
    (f : W₀ →L[ℝ] C) : IsCompl (CodimGrassmannian.graphSubmodule f) C := by
  have h := Submodule.isCompl_map (shearEquiv hTop f).toLinearEquiv hWC
  rwa [map_shearEquiv_left, map_shearEquiv_right] at h

private theorem isClosed_graphSubmodule_of_isTopCompl {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {W₀ C : Submodule ℝ A} (hW₀ : IsClosed (W₀ : Set A))
    (hTop : W₀.IsTopCompl C) (f : W₀ →L[ℝ] C) :
    IsClosed (CodimGrassmannian.graphSubmodule f : Set A) := by
  rw [← map_shearEquiv_left hTop f, Submodule.map_coe]
  exact (shearEquiv hTop f).toHomeomorph.isClosed_image.mpr hW₀

namespace HilbertableLagrangianGrassmannian

section Basic
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : ContinuousSymplecticForm E}

@[ext] theorem ext {L₁ L₂ : HilbertableLagrangianGrassmannian ω} (h : L₁.val = L₂.val) : L₁ = L₂ :=
  Subtype.ext h

instance instIsClosedVal (L : HilbertableLagrangianGrassmannian ω) : IsClosed (L.val : Set E) :=
  ω.isClosed_of_isLagrangian L.property

/-- Functorial equivalence `HilbertableLagrangianGrassmannian (ω.congr e) ≃
HilbertableLagrangianGrassmannian ω` induced by `e : F ≃L[ℝ] E`. -/
@[expose] def mapEquiv (e : F ≃L[ℝ] E) (ω : ContinuousSymplecticForm E) :
    HilbertableLagrangianGrassmannian (ω.congr e) ≃ HilbertableLagrangianGrassmannian ω where
  toFun L := ⟨L.val.map (e : F →ₗ[ℝ] E), (ω.isLagrangian_congr_iff e L.val).mp L.property⟩
  invFun L' := ⟨L'.val.map (e.symm : E →ₗ[ℝ] F), (ω.isLagrangian_congr_iff e _).mpr <| by
    have hmap : (L'.val.map (e.symm : E →ₗ[ℝ] F)).map (e : F →ₗ[ℝ] E) = L'.val := by ext x; simp
    rw [hmap]; exact L'.property⟩
  left_inv L := by ext x; simp
  right_inv L' := by ext y; simp

@[simp, grind =] theorem coe_mapEquiv_apply (e : F ≃L[ℝ] E) (ω : ContinuousSymplecticForm E)
    (L : HilbertableLagrangianGrassmannian (ω.congr e)) :
    (mapEquiv e ω L).val = L.val.map (e : F →ₗ[ℝ] E) := rfl

end Basic

section HilbertModel
open scoped InnerProductSpace
open ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ω : ContinuousSymplecticForm H}

instance instHasOrthogonalProjectionVal (L : HilbertableLagrangianGrassmannian ω) :
    L.val.HasOrthogonalProjection :=
  let _ : CompleteSpace L.val := L.instIsClosedVal.completeSpace_coe
  inferInstance

private theorem exists_isCompl_lagrangian_hilbert (L : HilbertableLagrangianGrassmannian ω) :
    ∃ L₁ : HilbertableLagrangianGrassmannian ω, IsCompl L.val L₁.val := by
  obtain ⟨Φ, J, hJJ, hJadj, _, hJΦ, hωΦ⟩ := ω.exists_compatible_complex_structure
  have hL_orth : ω.toSymplecticForm.orthogonal L.val = L.val :=
      eq_orthogonal_of_isLagrangian L.property
  have hJ_inner (x y : H) : ⟪J x, J y⟫_ℝ = ⟪x, y⟫_ℝ := by
    have ha := (ContinuousLinearMap.adjoint_inner_right (J : H →L[ℝ] H) x (J y)).symm
    rw [hJadj] at ha; change ⟪J x, J y⟫_ℝ = ⟪x, -(J (J y))⟫_ℝ at ha; rwa [hJJ, neg_neg] at ha
  let L₁M : Submodule ℝ H := L.val.map (J : H →ₗ[ℝ] H)
  have hL₁_lag : ω.toSymplecticForm.IsLagrangian L₁M := by
    rw [isLagrangian_iff_eq_orthogonal]
    refine Submodule.ext fun y ↦ ?_
    rw [TauCeti.SymplecticForm.mem_orthogonal_iff, Submodule.mem_map]
    refine ⟨fun hall ↦ ?_, fun ⟨u, hu, huy⟩ _ ⟨v, hv, hvy⟩ ↦ ?_⟩
    · have hx_orth : J y ∈ ω.toSymplecticForm.orthogonal L.val := by
        rw [TauCeti.SymplecticForm.mem_orthogonal_iff]; intro u hu
        have h1 : ω.toSymplecticForm (J u) y = 0 := hall ((J : H →ₗ[ℝ] H) u) ⟨u, hu, rfl⟩
        change ω (J u) y = 0 at h1
        rw [hωΦ, hJJ, map_neg, inner_neg_left, neg_eq_zero] at h1
        change ω u (J y) = 0
        rw [hωΦ, ← hJΦ u, ← hJΦ y, hJ_inner, h1]
      exact ⟨-(J y), L.val.neg_mem (by rw [← hL_orth]; exact hx_orth),
        by change J (-(J y)) = y; rw [map_neg, hJJ, neg_neg]⟩
    · rw [← huy, ← hvy]; change ω (J v) (J u) = 0
      rw [hωΦ, ← hJΦ (J v), ← hJΦ u, hJ_inner]
      have hvu : ω.toSymplecticForm v u = 0 :=
        (TauCeti.SymplecticForm.mem_orthogonal_iff.mp (by rw [hL_orth]; exact hu)) v hv
      change ω v u = 0 at hvu
      rwa [hωΦ] at hvu
  refine ⟨⟨L₁M, hL₁_lag⟩,
    disjoint_iff.mpr ((Submodule.eq_bot_iff _).mpr fun x ⟨hxL, u, hu, hJu⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
  · have hx_orth : x ∈ ω.toSymplecticForm.orthogonal L.val := by rw [hL_orth]; exact hxL
    have h0 := (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hx_orth) u hu
    rw [← hJu] at h0; change ω u (J u) = 0 at h0
    rw [hωΦ, inner_self_eq_zero] at h0
    have hu0 : u = 0 :=
      J.injective (Φ.injective (h0.trans (map_zero Φ).symm) |>.trans (map_zero J).symm)
    rw [← hJu, hu0, map_zero]
  · let L' : Submodule ℝ H := L.val.map (Φ : H →ₗ[ℝ] H)
    have hL'_cl : IsClosed (L' : Set H) := by
      rw [Submodule.map_coe]; exact Φ.toHomeomorph.isClosed_image.mpr L.instIsClosedVal
    have : L'.HasOrthogonalProjection := hasOrthProjOfClosed hL'_cl
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := L') (Φ z)
    obtain ⟨u, hu, huΦ⟩ := Submodule.mem_map.mp (L'.starProjection_apply_mem (Φ z))
    let y' : H := L'ᗮ.starProjection (Φ z)
    let w : H := Φ.symm (-(J y'))
    have hΦw : Φ w = -(J y') := Φ.apply_symm_apply _
    have hwL : w ∈ L.val := by
      rw [← hL_orth, TauCeti.SymplecticForm.mem_orthogonal_iff]; intro v hv
      change ω.toContinuousBilin v w = 0
      rw [ω.skew_symm, neg_eq_zero]
      change ω w v = 0
      rw [hωΦ, ← hJΦ, hΦw, map_neg, hJJ, neg_neg, real_inner_comm]
      exact (L'ᗮ.starProjection_apply_mem (Φ z)) (Φ v) ⟨v, hv, rfl⟩
    have hy'_eq : y' = Φ (J w) := by
      change y' = Φ (J (Φ.symm (-(J y'))))
      rw [← hJΦ, Φ.apply_symm_apply, map_neg, hJJ, neg_neg]
    have huΦ' : Φ u = L'.starProjection (Φ z) := huΦ
    have hz_eq : z = u + J w := Φ.injective (by
      rw [map_add, huΦ', ← hy'_eq]; exact hsum.symm)
    rw [hz_eq]; exact Submodule.add_mem_sup hu ⟨w, hwL, rfl⟩

private noncomputable def complOrthEquiv {W C : Submodule ℝ H}
    (hW : IsClosed (W : Set H)) (hC : IsClosed (C : Set H)) (hWC : IsCompl W C) :
    C ≃L[ℝ] Wᗮ := by
  have : CompleteSpace C := hC.completeSpace_coe
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  have : W.HasOrthogonalProjection := hasOrthProjOfClosed hW
  have : Wᗮ.HasOrthogonalProjection := hasOrthProjOfClosed W.isClosed_orthogonal
  let T : C →L[ℝ] Wᗮ :=
    Wᗮ.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - W.starProjection) ∘L C.subtypeL
  have h1 : ContinuousLinearMap.id ℝ H - W.starProjection = Wᗮ.starProjection :=
    (Submodule.starProjection_orthogonal' W).symm
  have hT_apply (c : C) : (T c : H) = Wᗮ.starProjection (c : H) := by
    change Wᗮ.starProjection ((ContinuousLinearMap.id ℝ H - W.starProjection) (c : H)) = _
    rw [h1]; exact Submodule.starProjection_eq_self_iff.mpr (Wᗮ.starProjection_apply_mem (c : H))
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun c hc ↦ by
    have h0 : Wᗮ.starProjection (c : H) = 0 := by rw [← hT_apply c, hc, Submodule.coe_zero]
    have hcW := (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mp h0
    rw [Submodule.orthogonal_orthogonal] at hcW
    exact Subtype.ext (hWC.disjoint.le_bot ⟨hcW, c.property⟩)
  have hsurj : Function.Surjective T := fun y ↦ by
    have hy_top : (y : H) ∈ W ⊔ C := by rw [hWC.sup_eq_top]; trivial
    obtain ⟨w, hw, c, hc, hsum⟩ := Submodule.mem_sup.mp hy_top
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    have hw0 : Wᗮ.starProjection w = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mpr
        ((Submodule.orthogonal_orthogonal W).symm ▸ hw)
    rw [hT_apply]; change Wᗮ.starProjection c = (y : H)
    have hadd : Wᗮ.starProjection w + Wᗮ.starProjection c = (y : H) := by
      rw [← map_add, hsum]; exact Submodule.starProjection_eq_self_iff.mpr y.property
    rw [hw0, zero_add] at hadd; exact hadd
  exact ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)

private theorem isInvertible_proj_sub_of_isCompl_hilbert {W C : Submodule ℝ H}
    (hW : IsClosed (W : Set H)) (hC : IsClosed (C : Set H)) (hWC : IsCompl W C) :
    let _ : W.HasOrthogonalProjection := hasOrthProjOfClosed hW
    let _ : C.HasOrthogonalProjection := hasOrthProjOfClosed hC
    (C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - W.starProjection) ∘L
      C.subtypeL).IsInvertible := by
  have : W.HasOrthogonalProjection := hasOrthProjOfClosed hW
  have : C.HasOrthogonalProjection := hasOrthProjOfClosed hC
  have : CompleteSpace C := hC.completeSpace_coe
  have : CompleteSpace Wᗮ := W.isClosed_orthogonal.completeSpace_coe
  let S : C →L[ℝ] C :=
    C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - W.starProjection) ∘L C.subtypeL
  let eCW : C ≃L[ℝ] Wᗮ := complOrthEquiv hW hC hWC
  let P_CW : Wᗮ →L[ℝ] C := C.orthogonalProjectionOnto ∘L Wᗮ.subtypeL
  have h1 : ContinuousLinearMap.id ℝ H - W.starProjection = Wᗮ.starProjection :=
    (Submodule.starProjection_orthogonal' W).symm
  have hPadj : P_CW.adjoint = eCW.toContinuousLinearMap := by
    ext c; apply ext_inner_right ℝ; intro w
    have hL : ⟪(P_CW.adjoint c : H), w⟫_ℝ = ⟪c, P_CW (Wᗮ.orthogonalProjectionOnto w)⟫_ℝ := by
      rw [← Submodule.starProjection_eq_self_iff.mpr (P_CW.adjoint c).property,
        Submodule.inner_starProjection_left_eq_right Wᗮ (P_CW.adjoint c) w]
      exact ContinuousLinearMap.adjoint_inner_left P_CW (Wᗮ.orthogonalProjectionOnto w) c
    rw [hL]
    change ⟪(c : H), C.starProjection (Wᗮ.starProjection w)⟫_ℝ =
      ⟪(Wᗮ.orthogonalProjectionOnto ((ContinuousLinearMap.id ℝ H - W.starProjection)
        (c : H)) : H), (w : H)⟫_ℝ
    rw [h1, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (Wᗮ.starProjection_apply_mem (c : H)),
      ← Submodule.inner_starProjection_left_eq_right C (c : H) (Wᗮ.starProjection w),
      Submodule.starProjection_eq_self_iff.mpr c.property,
      ← Submodule.inner_starProjection_left_eq_right Wᗮ (c : H) w]
  let P_CW_inv : C →L[ℝ] Wᗮ := (eCW.symm.toContinuousLinearMap).adjoint
  have hS_eq : S = P_CW ∘L eCW.toContinuousLinearMap := by
    ext c
    change C.starProjection ((ContinuousLinearMap.id ℝ H - W.starProjection) (c : H)) =
      C.starProjection ((Wᗮ.orthogonalProjectionOnto
        ((ContinuousLinearMap.id ℝ H - W.starProjection) (c : H)) : H))
    rw [h1, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_eq_self_iff.mpr (Wᗮ.starProjection_apply_mem (c : H))]
  have hcomp_l : P_CW_inv ∘L P_CW = ContinuousLinearMap.id ℝ Wᗮ := by
    have h2 : P_CW.adjoint ∘L eCW.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ Wᗮ := by
      rw [hPadj]; ext z; simp
    rw [← ContinuousLinearMap.adjoint_id, ← h2, adjoint_comp, adjoint_adjoint]
  have hcomp_r : P_CW ∘L P_CW_inv = ContinuousLinearMap.id ℝ C := by
    have h2 : eCW.symm.toContinuousLinearMap ∘L P_CW.adjoint = ContinuousLinearMap.id ℝ C := by
      rw [hPadj]; ext u; simp
    rw [← ContinuousLinearMap.adjoint_id, ← h2, adjoint_comp, adjoint_adjoint]
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap S
    (eCW.symm.toContinuousLinearMap ∘L P_CW_inv)
    (by
      ext1 c
      change S (eCW.symm (P_CW_inv c)) = c; rw [hS_eq]
      change P_CW (eCW (eCW.symm (P_CW_inv c))) = c
      rw [eCW.apply_symm_apply]; exact DFunLike.congr_fun hcomp_r c)
    (by
      ext1 c
      change eCW.symm (P_CW_inv (S c)) = c; rw [hS_eq]
      change eCW.symm ((P_CW_inv ∘L P_CW) (eCW c)) = c
      rw [hcomp_l, id_apply, eCW.symm_apply_apply]), by ext; rfl⟩

private theorem isCompl_lagrangian_iff_isInvertible_starProjection
    (L L₁ : HilbertableLagrangianGrassmannian ω) :
    IsCompl L.val L₁.val ↔
      (L₁.val.orthogonalProjectionOnto ∘L
        (ContinuousLinearMap.id ℝ H - L.val.starProjection) ∘L L₁.val.subtypeL).IsInvertible := by
  have : CompleteSpace L.val := L.instIsClosedVal.completeSpace_coe
  have : CompleteSpace L₁.val := L₁.instIsClosedVal.completeSpace_coe
  let S := L₁.val.orthogonalProjectionOnto ∘L
    (ContinuousLinearMap.id ℝ H - L.val.starProjection) ∘L L₁.val.subtypeL
  refine ⟨fun h ↦ isInvertible_proj_sub_of_isCompl_hilbert L.instIsClosedVal L₁.instIsClosedVal h,
    fun hInv ↦ ?_⟩
  obtain ⟨eS, heS⟩ := hInv
  have h1 : ContinuousLinearMap.id ℝ H - L.val.starProjection = L.valᗮ.starProjection :=
    (Submodule.starProjection_orthogonal' L.val).symm
  have hdisj : Disjoint L.val L₁.val := disjoint_iff.mpr <|
      (Submodule.eq_bot_iff _).mpr fun x ⟨hxL, hx₁⟩ ↦ by
    have h0 : S ⟨x, hx₁⟩ = 0 := by
      ext
      change L₁.val.starProjection (x - L.val.starProjection x) = 0
      rw [Submodule.starProjection_eq_self_iff.mpr hxL, sub_self, map_zero]
    exact congrArg Subtype.val (eS.injective ((DFunLike.congr_fun heS ⟨x, hx₁⟩).trans
      (h0.trans (map_zero eS).symm)))
  have hsum_cl : IsClosed ((L.val ⊔ L₁.val : Submodule ℝ H) : Set H) := by
    let φ : L.val × L₁.val →L[ℝ] H := L.val.subtypeL.coprod L₁.val.subtypeL
    let K_b : ℝ := 1 + ‖(eS.symm : L₁.val →L[ℝ] L₁.val)‖
    have hbound (p : L.val × L₁.val) : ‖p‖ ≤ K_b * ‖φ p‖ := by
      have hc1 : p.2 = eS.symm (S p.2) := by
        rw [← DFunLike.congr_fun heS p.2]; exact (eS.symm_apply_apply p.2).symm
      have hc_le : ‖p.2‖ ≤ ‖(eS.symm : L₁.val →L[ℝ] L₁.val)‖ * ‖φ p‖ := by
        rw [hc1]; refine ((eS.symm : L₁.val →L[ℝ] L₁.val).le_opNorm (S p.2)).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        have hSc : (S p.2 : H) = L₁.val.starProjection (L.valᗮ.starProjection (φ p)) := by
          have hpL : L.valᗮ.starProjection (p.1 : H) = 0 :=
            (Submodule.starProjection_apply_eq_zero_iff L.valᗮ).mpr
              ((Submodule.orthogonal_orthogonal L.val).symm ▸ p.1.property)
          change L₁.val.starProjection
            ((ContinuousLinearMap.id ℝ H - L.val.starProjection) (p.2 : H)) = _
          rw [h1, ← zero_add (L.valᗮ.starProjection (p.2 : H)), ← hpL, ← map_add]; rfl
        change ‖(S p.2 : H)‖ ≤ ‖φ p‖; rw [hSc]
        exact (L₁.val.norm_starProjection_apply_le _).trans (L.valᗮ.norm_starProjection_apply_le _)
      have hu_le : ‖p.1‖ ≤ K_b * ‖φ p‖ := by
        have hu1 : (p.1 : H) = φ p - (p.2 : H) := eq_sub_of_add_eq rfl
        change ‖(p.1 : H)‖ ≤ K_b * ‖φ p‖; rw [hu1]
        calc ‖φ p - (p.2 : H)‖ ≤ ‖φ p‖ + ‖(p.2 : H)‖ := norm_sub_le _ _
          _ ≤ ‖φ p‖ + ‖(eS.symm : L₁.val →L[ℝ] L₁.val)‖ * ‖φ p‖ := add_le_add_right hc_le _
          _ = K_b * ‖φ p‖ := by dsimp only [K_b]; ring
      rw [Prod.norm_def]; refine max_le hu_le (hc_le.trans ?_)
      dsimp only [K_b]; linarith [norm_nonneg (φ p)]
    have hrange : ((L.val ⊔ L₁.val : Submodule ℝ H) : Set H) = Set.range φ := by
      ext x; simp only [SetLike.mem_coe, Submodule.mem_sup, Set.mem_range, Prod.exists]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩, fun ⟨a, b, h⟩ ↦ ⟨a.val, a.property,
          b.val, b.property, h⟩⟩
    rw [hrange]
    refine isSeqClosed_iff_isClosed.mp fun u x hu_mem hu_lim ↦ ?_
    choose p hp using hu_mem
    have hp_cauchy : CauchySeq p := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      have hK : 0 < K_b := by dsimp only [K_b]; positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq (ε / K_b) (div_pos hε hK)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      calc ‖p m - p n‖ ≤ K_b * ‖φ (p m - p n)‖ := hbound _
        _ = K_b * dist (u m) (u n) := by rw [map_sub, hp m, hp n, dist_eq_norm]
        _ < K_b * (ε / K_b) := mul_lt_mul_of_pos_left (hN m hm n hn) hK
        _ = ε := mul_div_cancel₀ ε hK.ne'
    obtain ⟨p₀, hp₀⟩ := cauchySeq_tendsto_of_complete hp_cauchy
    have hu_lim' : Filter.Tendsto u Filter.atTop (nhds (φ p₀)) := by
      convert (φ.continuous.tendsto p₀).comp hp₀ using 1
      ext n; exact (hp n).symm
    exact ⟨p₀, tendsto_nhds_unique hu_lim' hu_lim⟩
  have horth_bot : (L.val ⊔ L₁.val)ᗮ = ⊥ := by
    obtain ⟨Φ, J, _, _, hΦ_sa, _, hωΦ⟩ := ω.exists_compatible_complex_structure
    refine (Submodule.eq_bot_iff _).mpr fun z hz ↦ ?_
    let w : H := J.symm (Φ.symm (Φ.symm z))
    have hΦJw : Φ (J w) = Φ.symm z := by dsimp only [w]; rw [J.apply_symm_apply, Φ.apply_symm_apply]
    have hw_orth_of {W : Submodule ℝ H} (hW : ω.toSymplecticForm.IsLagrangian W)
        (hzW : z ∈ Wᗮ) : w ∈ W := by
      rw [← eq_orthogonal_of_isLagrangian hW, TauCeti.SymplecticForm.mem_orthogonal_iff]
      intro y hy
      change ω.toContinuousBilin y w = 0
      rw [ω.skew_symm, neg_eq_zero, ← ContinuousSymplecticForm.coe_apply ω, hωΦ, hΦJw]
      change ⟪Φ.symm z, (Φ : H →L[ℝ] H) y⟫_ℝ = 0
      rw [← ContinuousLinearMap.adjoint_inner_left (Φ : H →L[ℝ] H), hΦ_sa]
      change ⟪Φ (Φ.symm z), y⟫_ℝ = 0
      rw [Φ.apply_symm_apply, real_inner_comm]
      exact hzW y hy
    have hw0 : w = 0 := hdisj.le_bot
      ⟨hw_orth_of L.property (fun y hy ↦ hz y (Submodule.mem_sup_left hy)),
       hw_orth_of L₁.property (fun y hy ↦ hz y (Submodule.mem_sup_right hy))⟩
    have h1 := congrArg (fun x : H ↦ Φ (Φ (J x))) hw0
    rw [hΦJw, Φ.apply_symm_apply, map_zero, map_zero, map_zero] at h1; exact h1
  have : (L.val ⊔ L₁.val).HasOrthogonalProjection := hasOrthProjOfClosed hsum_cl
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  rw [← (L.val ⊔ L₁.val).orthogonal_orthogonal, horth_bot, Submodule.bot_orthogonal_eq_top]

end HilbertModel

section HilbertGraphRecovery
open scoped InnerProductSpace
open ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def recoverGraphOpLagrangian {W₀ C : Submodule ℝ H}
    [C.HasOrthogonalProjection] (P : H →L[ℝ] H) : W₀ →L[ℝ] C :=
  -((C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L C.subtypeL).inverse ∘L
    C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L W₀.subtypeL)

private theorem continuousAt_recoverGraphOpLagrangian {W₀ C : Submodule ℝ H}
    [C.HasOrthogonalProjection] (hC : IsClosed (C : Set H)) {P : H →L[ℝ] H}
    (hInv : (C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L
      C.subtypeL).IsInvertible) :
    ContinuousAt (recoverGraphOpLagrangian (W₀ := W₀) (C := C)) P := by
  have : CompleteSpace C := hC.completeSpace_coe
  have hS : Continuous fun Q : H →L[ℝ] H ↦
      C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - Q) ∘L C.subtypeL := by fun_prop
  have hT : Continuous fun Q : H →L[ℝ] H ↦
      C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - Q) ∘L W₀.subtypeL := by fun_prop
  exact (((ContinuousAt.comp_of_eq (continuousAt_inv_clm hInv) hS.continuousAt rfl).clm_comp
    hT.continuousAt).neg).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private theorem recoverGraphOpLagrangian_starProjection_eq {W₀ C : Submodule ℝ H}
    (hW₀ : IsClosed (W₀ : Set H)) (hC : IsClosed (C : Set H)) (hWC : IsCompl W₀ C)
    (f : W₀ →L[ℝ] C) :
    let _ : C.HasOrthogonalProjection := hasOrthProjOfClosed hC
    let _ : (CodimGrassmannian.graphSubmodule f).HasOrthogonalProjection :=
      hasOrthProjOfClosed (isClosed_graphSubmodule_of_isTopCompl hW₀
        (Submodule.IsCompl.isTopCompl_of_isClosed hWC hW₀ hC) f)
    recoverGraphOpLagrangian (W₀ := W₀) (C := C)
      (CodimGrassmannian.graphSubmodule f).starProjection = f := by
  have : C.HasOrthogonalProjection := hasOrthProjOfClosed hC
  let hTop := Submodule.IsCompl.isTopCompl_of_isClosed hWC hW₀ hC
  let Wf := CodimGrassmannian.graphSubmodule f
  have hWf_cl : IsClosed (Wf : Set H) := isClosed_graphSubmodule_of_isTopCompl hW₀ hTop f
  have : Wf.HasOrthogonalProjection := hasOrthProjOfClosed hWf_cl
  set P := Wf.starProjection
  set S := C.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ H - P) ∘L C.subtypeL
  have hInvS := isInvertible_proj_sub_of_isCompl_hilbert hWf_cl hC
    (isCompl_graphSubmodule_of_isTopCompl hWC hTop f)
  change S.IsInvertible at hInvS
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hmem : (u : H) + (f u : H) ∈ Wf := ⟨u, rfl⟩
  have hkill : (ContinuousLinearMap.id ℝ H - P) ((u : H) + (f u : H)) = 0 := by
    simp only [id_apply, sub_apply, P, Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  have h1 := congrArg (fun x : H ↦ (C.orthogonalProjectionOnto x : H)) hkill
  have hSf :
      S (f u) = -(C.orthogonalProjectionOnto ((ContinuousLinearMap.id ℝ H - P) (u : H))) := by
    apply Subtype.ext
    have h2 : (C.orthogonalProjectionOnto ((ContinuousLinearMap.id ℝ H - P) (u : H)) : H) +
        (S (f u) : H) = 0 := by
      simpa [S, comp_apply, map_add] using h1
    simpa [Submodule.coe_neg] using eq_neg_of_add_eq_zero_right h2
  have hdef : recoverGraphOpLagrangian (W₀ := W₀) (C := C) P u =
      -(S.inverse (C.orthogonalProjectionOnto ((ContinuousLinearMap.id ℝ H - P) (u : H)))) := rfl
  rw [hdef, ← map_neg S.inverse, ← hSf, hInvS.inverse_apply_self]

private theorem continuous_starProjection_graphSubmodule {W₀ C : Submodule ℝ H}
    (hW₀ : IsClosed (W₀ : Set H)) (hC : IsClosed (C : Set H)) (hWC : IsCompl W₀ C) :
    Continuous fun f : W₀ →L[ℝ] C ↦
      have : (CodimGrassmannian.graphSubmodule f).HasOrthogonalProjection :=
        hasOrthProjOfClosed (isClosed_graphSubmodule_of_isTopCompl hW₀
          (Submodule.IsCompl.isTopCompl_of_isClosed hWC hW₀ hC) f)
      (CodimGrassmannian.graphSubmodule f).starProjection := by
  have : CompleteSpace W₀ := hW₀.completeSpace_coe
  let hTop := Submodule.IsCompl.isTopCompl_of_isClosed hWC hW₀ hC
  let B : (W₀ →L[ℝ] C) → (W₀ →L[ℝ] H) := fun f ↦ W₀.subtypeL + C.subtypeL ∘L f
  have hB_cont : Continuous B := continuous_const.add (continuous_const.clm_comp continuous_id)
  have hBadj_cont : Continuous fun f : W₀ →L[ℝ] C ↦ adjoint (B f) := by fun_prop
  have hBB_cont := hBadj_cont.clm_comp hB_cont
  have hGram_inv (f : W₀ →L[ℝ] C) : (adjoint (B f) ∘L B f).IsInvertible := by
    let Wf := CodimGrassmannian.graphSubmodule f
    have hWf_cl : IsClosed (Wf : Set H) := isClosed_graphSubmodule_of_isTopCompl hW₀ hTop f
    have : CompleteSpace Wf := hWf_cl.completeSpace_coe
    let B_W : W₀ →L[ℝ] Wf := Wf.orthogonalProjectionOnto ∘L B f
    have hBW_val (u : W₀) : (B_W u : H) = B f u :=
      Submodule.starProjection_eq_self_iff.mpr (⟨u, rfl⟩ : (u : H) + (f u : H) ∈ Wf)
    have hinj : Function.Injective B_W := (injective_iff_map_eq_zero B_W).mpr fun u hu ↦ by
      have h0 : (u : H) + (f u : H) = 0 := by
        have h1 := hBW_val u; rw [hu, Submodule.coe_zero] at h1; exact h1.symm
      exact Subtype.ext (hWC.disjoint.le_bot ⟨u.property, by
        rw [eq_neg_of_add_eq_zero_left h0]; exact C.neg_mem (f u).property⟩)
    have hsurj : Function.Surjective B_W := fun y ↦ by
      obtain ⟨u, hu⟩ := y.property; exact ⟨u, Subtype.ext ((hBW_val u).trans hu)⟩
    let eW : W₀ ≃L[ℝ] Wf := ContinuousLinearEquiv.ofBijective B_W
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
    have hGram_eq : adjoint (B f) ∘L B f =
        adjoint eW.toContinuousLinearMap ∘L eW.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
      rw [comp_apply, ContinuousLinearMap.adjoint_inner_left,
        comp_apply, ContinuousLinearMap.adjoint_inner_left]
      change ⟪B f u, B f w⟫_ℝ = ⟪(B_W u : H), (B_W w : H)⟫_ℝ; rw [hBW_val, hBW_val]
    have hcomp_l :
        (eW.symm.toContinuousLinearMap).adjoint ∘L adjoint eW.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ Wf := by
      have hid : eW.toContinuousLinearMap ∘L eW.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ Wf := by ext y; simp
      rw [← ContinuousLinearMap.adjoint_id, ← hid, adjoint_comp]
    have hcomp_r :
        adjoint eW.toContinuousLinearMap ∘L (eW.symm.toContinuousLinearMap).adjoint =
          ContinuousLinearMap.id ℝ W₀ := by
      have hid : eW.symm.toContinuousLinearMap ∘L eW.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ W₀ := by ext u; simp
      rw [← ContinuousLinearMap.adjoint_id, ← hid, adjoint_comp]
    refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap (adjoint (B f) ∘L B f)
      (eW.symm.toContinuousLinearMap ∘L (eW.symm.toContinuousLinearMap).adjoint)
      (by
        ext1 u
        change (adjoint (B f) ∘L B f) (eW.symm ((eW.symm.toContinuousLinearMap).adjoint u)) = u
        rw [hGram_eq, comp_apply]; change (eW.toContinuousLinearMap).adjoint (eW (eW.symm _)) = u
        rw [eW.apply_symm_apply]; exact DFunLike.congr_fun hcomp_r u)
      (by
        ext1 u
        change eW.symm ((eW.symm.toContinuousLinearMap).adjoint ((adjoint (B f) ∘L B f) u)) = u
        rw [hGram_eq]; change eW.symm
          (((eW.symm.toContinuousLinearMap).adjoint ∘L adjoint eW.toContinuousLinearMap) (eW u)) = u
        rw [hcomp_l, id_apply, eW.symm_apply_apply]), by ext; rfl⟩
  have hGram_cont : Continuous fun f : W₀ →L[ℝ] C ↦ (adjoint (B f) ∘L B f).inverse :=
    continuous_iff_continuousAt.mpr fun f ↦
      ContinuousAt.comp_of_eq (continuousAt_inv_clm (hGram_inv f)) hBB_cont.continuousAt rfl
  have hform :
      (fun f : W₀ →L[ℝ] C ↦
        have : (CodimGrassmannian.graphSubmodule f).HasOrthogonalProjection :=
          hasOrthProjOfClosed (isClosed_graphSubmodule_of_isTopCompl hW₀ hTop f)
        (CodimGrassmannian.graphSubmodule f).starProjection) =
      fun f : W₀ →L[ℝ] C ↦ B f ∘L (adjoint (B f) ∘L B f).inverse ∘L adjoint (B f) := by
    funext f
    let Wf := CodimGrassmannian.graphSubmodule f
    have : Wf.HasOrthogonalProjection :=
      hasOrthProjOfClosed (isClosed_graphSubmodule_of_isTopCompl hW₀ hTop f)
    ext x; refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (⟨_, rfl⟩ : _ ∈ Wf)
      fun w hw ↦ ?_
    obtain ⟨z, rfl⟩ := hw
    have hcancel : adjoint (B f) ((B f ∘L (adjoint (B f) ∘L B f).inverse ∘L adjoint (B f)) x) =
        adjoint (B f) x := (hGram_inv f).self_apply_inverse _
    change ⟪x - (B f ∘L (adjoint (B f) ∘L B f).inverse ∘L adjoint (B f)) x, (B f) z⟫_ℝ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, hcancel, sub_self, inner_zero_left]
  rw [hform]; exact (hB_cont.clm_comp hGram_cont).clm_comp hBadj_cont

end HilbertGraphRecovery

section HilbertableCharts
open scoped InnerProductSpace
open ContinuousLinearMap

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [IsHilbertable ℝ E] {ω : ContinuousSymplecticForm E}

instance instHasOrthogonalProjectionModelMap (L : HilbertableLagrangianGrassmannian ω) :
    (L.val.map
      (IsHilbertable.modelEquiv ℝ E : E →ₗ[ℝ] HilbertableModel ℝ E)).HasOrthogonalProjection :=
  let _ : CompleteSpace
      (L.val.map (IsHilbertable.modelEquiv ℝ E : E →ₗ[ℝ] HilbertableModel ℝ E)) :=
    (by
      rw [Submodule.map_coe]
      exact (IsHilbertable.modelEquiv ℝ E).toHomeomorph.isClosed_image.mpr
        L.instIsClosedVal : IsClosed _).completeSpace_coe
  inferInstance

/-- Topological space structure on `HilbertableLagrangianGrassmannian ω`, induced by orthogonal
projection in `HilbertableModel ℝ E` along `IsHilbertable.modelEquiv ℝ E`. -/
instance instTopologicalSpace :
    TopologicalSpace (HilbertableLagrangianGrassmannian ω) :=
  TopologicalSpace.induced (fun L : HilbertableLagrangianGrassmannian ω ↦
    (L.val.map (IsHilbertable.modelEquiv ℝ E : E →ₗ[ℝ] HilbertableModel ℝ E)).starProjection)
    inferInstance

/-- Graph chart domain `{L | IsCompl L.1 L₁.1}` of Lagrangians complementary to `L₁`. -/
@[expose] def graphChartDomain (L₁ : HilbertableLagrangianGrassmannian ω) :
    Set (HilbertableLagrangianGrassmannian ω) :=
  {L | IsCompl L.val L₁.val}

omit [CompleteSpace E] [IsHilbertable ℝ E] in
@[simp, grind =] theorem mem_graphChartDomain_iff {L₁ L : HilbertableLagrangianGrassmannian ω} :
    L ∈ graphChartDomain L₁ ↔ IsCompl L.val L₁.val := Iff.rfl

private theorem isCompl_map_clm_iff {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) (W C : Submodule ℝ A) :
    IsCompl (W.map (e : A →ₗ[ℝ] B)) (C.map (e : A →ₗ[ℝ] B)) ↔ IsCompl W C :=
  ⟨fun h ↦ by
    have hm := Submodule.isCompl_map e.symm.toLinearEquiv h
    have hW : (W.map (e : A →ₗ[ℝ] B)).map (e.symm : B →ₗ[ℝ] A) = W := by ext x; simp
    have hC : (C.map (e : A →ₗ[ℝ] B)).map (e.symm : B →ₗ[ℝ] A) = C := by ext x; simp
    rwa [hW, hC] at hm, fun h ↦ Submodule.isCompl_map e.toLinearEquiv h⟩

omit [CompleteSpace E] in
/-- Every graph chart domain `graphChartDomain L₁` is open in
`HilbertableLagrangianGrassmannian ω`. -/
theorem isOpen_graphChartDomain (L₁ : HilbertableLagrangianGrassmannian ω) :
    IsOpen (graphChartDomain L₁) := by
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let L₁' : HilbertableLagrangianGrassmannian (ω.congr e.symm) := (mapEquiv e.symm ω).symm L₁
  have : CompleteSpace L₁'.val := L₁'.instIsClosedVal.completeSpace_coe
  let S_op : (M →L[ℝ] M) → (L₁'.val →L[ℝ] L₁'.val) := fun P ↦
    L₁'.val.orthogonalProjectionOnto ∘L (ContinuousLinearMap.id ℝ M - P) ∘L L₁'.val.subtypeL
  have hS_cont : Continuous S_op := by fun_prop
  rw [isOpen_induced_iff]
  refine ⟨S_op ⁻¹' {T : L₁'.val →L[ℝ] L₁'.val | T.IsInvertible},
    isOpen_setOfPred_isInvertible.preimage hS_cont, ?_⟩
  ext L
  have hL_eq : ((mapEquiv e.symm ω).symm L).val.map (e.symm : M →ₗ[ℝ] E) = L.val :=
    congrArg Subtype.val ((mapEquiv e.symm ω).apply_symm_apply L)
  have hL₁_eq : L₁'.val.map (e.symm : M →ₗ[ℝ] E) = L₁.val :=
    congrArg Subtype.val ((mapEquiv e.symm ω).apply_symm_apply L₁)
  have hiff := isCompl_map_clm_iff e.symm ((mapEquiv e.symm ω).symm L).val L₁'.val
  rw [hL_eq, hL₁_eq] at hiff
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, graphChartDomain]
  change (S_op ((L.val.map (e : E →ₗ[ℝ] M)).starProjection)).IsInvertible ↔ IsCompl L.val L₁.val
  have hmapL : ((mapEquiv e.symm ω).symm L).val = L.val.map (e : E →ₗ[ℝ] M) := by
    ext x; simp [mapEquiv]
  have hstar : (L.val.map (e : E →ₗ[ℝ] M)).starProjection =
      ((mapEquiv e.symm ω).symm L).val.starProjection := by
    refine ContinuousLinearMap.ext fun v ↦ Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hmapL ▸ (L.val.map (e : E →ₗ[ℝ] M)).starProjection_apply_mem v) fun w hw ↦ ?_
    rw [← hmapL] at hw
    have hsum := Submodule.starProjection_add_starProjection_orthogonal
      (K := ((mapEquiv e.symm ω).symm L).val) v
    rw [← eq_sub_of_add_eq' hsum, real_inner_comm]
    exact (((mapEquiv e.symm ω).symm L).valᗮ.starProjection_apply_mem v) w hw
  rw [hiff, hstar]
  exact (isCompl_lagrangian_iff_isInvertible_starProjection
    ((mapEquiv e.symm ω).symm L) L₁').symm

omit [CompleteSpace E] in
/-- Every Lagrangian `L : HilbertableLagrangianGrassmannian ω` admits a complementary Lagrangian
`L₁ : HilbertableLagrangianGrassmannian ω` (`IsCompl L.1 L₁.1`). -/
theorem exists_isCompl_lagrangian (L : HilbertableLagrangianGrassmannian ω) :
    ∃ L₁ : HilbertableLagrangianGrassmannian ω, IsCompl L.val L₁.val := by
  let e := IsHilbertable.modelEquiv ℝ E
  let L' : HilbertableLagrangianGrassmannian (ω.congr e.symm) := (mapEquiv e.symm ω).symm L
  obtain ⟨L₁', hC'⟩ := exists_isCompl_lagrangian_hilbert L'
  refine ⟨mapEquiv e.symm ω L₁', ?_⟩
  have hL : (mapEquiv e.symm ω L').val = L.val :=
    congrArg Subtype.val ((mapEquiv e.symm ω).apply_symm_apply L)
  rw [← hL]; exact Submodule.isCompl_map e.symm.toLinearEquiv hC'

omit [CompleteSpace E] [IsHilbertable ℝ E] in
/-- Continuous linear map sending a graph operator `T : L₀.1 →L[ℝ] L₁.1` to the continuous
bilinear form `(u, v) ↦ ω (T u) v` on `L₀.1`. -/
@[expose] def bilinOfGraphOp (L₀ L₁ : HilbertableLagrangianGrassmannian ω) :
    (L₀.val →L[ℝ] L₁.val) →L[ℝ] (L₀.val →L[ℝ] L₀.val →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦
        LinearMap.mkContinuous₂
          { toFun := fun u ↦
              { toFun := fun v ↦ ω.toContinuousBilin (T u : E) (v : E)
                map_add' := fun v₁ v₂ ↦ map_add (ω.toContinuousBilin (T u : E)) _ _
                map_smul' := fun c v ↦ map_smul (ω.toContinuousBilin (T u : E)) c _ }
            map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
                Submodule.coe_add, add_apply]
            map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
                smul_eq_mul, map_smul, SetLike.val_smul, smul_apply] }
          (‖ω.toContinuousBilin‖ * ‖T‖) fun u v ↦ by
            change |ω.toContinuousBilin (T u : E) (v : E)| ≤ _
            calc |ω.toContinuousBilin (T u : E) (v : E)|
              _ ≤ ‖ω.toContinuousBilin (T u : E)‖ * ‖(v : E)‖ :=
                  (ω.toContinuousBilin (T u : E)).le_opNorm _
              _ ≤ (‖ω.toContinuousBilin‖ * ‖(T u : E)‖) * ‖(v : E)‖ :=
                  mul_le_mul_of_nonneg_right (ω.toContinuousBilin.le_opNorm _) (norm_nonneg _)
              _ ≤ (‖ω.toContinuousBilin‖ * (‖T‖ * ‖u‖)) * ‖v‖ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _))
                    le_rfl (norm_nonneg _) (by positivity)
              _ = ‖ω.toContinuousBilin‖ * ‖T‖ * ‖u‖ * ‖v‖ := by ring
      map_add' := fun T₁ T₂ ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_add, Submodule.coe_add, add_apply]
      map_smul' := fun c T ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, smul_eq_mul, map_smul, SetLike.val_smul, smul_apply] }
    ‖ω.toContinuousBilin‖ fun T ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
          change |ω.toContinuousBilin (T u : E) (v : E)| ≤ ‖ω.toContinuousBilin‖ * ‖T‖ * ‖u‖ * ‖v‖
          calc |ω.toContinuousBilin (T u : E) (v : E)|
            _ ≤ ‖ω.toContinuousBilin (T u : E)‖ * ‖(v : E)‖ :=
                (ω.toContinuousBilin (T u : E)).le_opNorm _
            _ ≤ (‖ω.toContinuousBilin‖ * ‖(T u : E)‖) * ‖(v : E)‖ :=
                mul_le_mul_of_nonneg_right (ω.toContinuousBilin.le_opNorm _) (norm_nonneg _)
            _ ≤ (‖ω.toContinuousBilin‖ * (‖T‖ * ‖u‖)) * ‖v‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _))
                  le_rfl (norm_nonneg _) (by positivity)
            _ = ‖ω.toContinuousBilin‖ * ‖T‖ * ‖u‖ * ‖v‖ := by ring

omit [CompleteSpace E] [IsHilbertable ℝ E] in
@[simp, grind =] theorem bilinOfGraphOp_apply (L₀ L₁ : HilbertableLagrangianGrassmannian ω)
    (T : L₀.val →L[ℝ] L₁.val) (u v : L₀.val) :
    bilinOfGraphOp L₀ L₁ T u v = ω.toContinuousBilin (T u : E) (v : E) := rfl

omit [IsHilbertable ℝ E] in
/-- For complementary Lagrangians `(L₀, L₁)` and `T : L₀.1 →L[ℝ] L₁.1`, `graphSubmodule T` is
Lagrangian iff `bilinOfGraphOp L₀ L₁ T` is symmetric. -/
theorem isLagrangian_graphSubmodule_iff {L₀ L₁ : HilbertableLagrangianGrassmannian ω}
    (hL : IsCompl L₀.val L₁.val) (T : L₀.val →L[ℝ] L₁.val) :
    ω.toSymplecticForm.IsLagrangian (CodimGrassmannian.graphSubmodule T) ↔
      (bilinOfGraphOp L₀ L₁ T).toBilinForm.IsSymm := by
  have hL₀_orth : ω.toSymplecticForm.orthogonal L₀.val = L₀.val :=
      eq_orthogonal_of_isLagrangian L₀.property
  have hL₁_orth : ω.toSymplecticForm.orthogonal L₁.val = L₁.val :=
      eq_orthogonal_of_isLagrangian L₁.property
  have hω₀ (u v : L₀.val) : ω.toContinuousBilin (u : E) (v : E) = 0 :=
    (TauCeti.SymplecticForm.mem_orthogonal_iff.mp
      (by rw [hL₀_orth]; exact v.property)) (u : E) u.property
  have hω₁ (w₁ w₂ : L₁.val) : ω.toContinuousBilin (w₁ : E) (w₂ : E) = 0 :=
    (TauCeti.SymplecticForm.mem_orthogonal_iff.mp
      (by rw [hL₁_orth]; exact w₂.property)) (w₁ : E) w₁.property
  have hsymm_iff : (bilinOfGraphOp L₀ L₁ T).toBilinForm.IsSymm ↔
      ∀ u v : L₀.val, ω ((u : E) + (T u : E)) ((v : E) + (T v : E)) = 0 := by
    refine ⟨fun hs u v ↦ ?_, fun hiso ↦ ⟨fun u v ↦ ?_⟩⟩
    · simp only [ContinuousSymplecticForm.coe_apply, map_add, add_apply]
      have hs' : ω.toContinuousBilin (T u : E) (v : E) = ω.toContinuousBilin (T v : E) (u : E) :=
        hs.eq u v
      rw [hω₀ u v, hω₁ (T u) (T v), ω.skew_symm (u : E) (T v : E), hs']; ring
    · have h0 := hiso u v
      simp only [ContinuousSymplecticForm.coe_apply, map_add, add_apply] at h0
      rw [hω₀ u v, hω₁ (T u) (T v), ω.skew_symm (u : E) (T v : E)] at h0
      change ω.toContinuousBilin (T u : E) (v : E) = ω.toContinuousBilin (T v : E) (u : E)
      linarith
  rw [hsymm_iff]
  refine ⟨fun hG u v ↦ ?_, fun hiso ↦ ?_⟩
  · have hG_orth : ω.toSymplecticForm.orthogonal (CodimGrassmannian.graphSubmodule T) =
        CodimGrassmannian.graphSubmodule T := eq_orthogonal_of_isLagrangian hG
    have hv_mem : (v : E) + (T v : E) ∈
        ω.toSymplecticForm.orthogonal (CodimGrassmannian.graphSubmodule T) := by
      rw [hG_orth]; exact ⟨v, rfl⟩
    exact (TauCeti.SymplecticForm.mem_orthogonal_iff.mp hv_mem) _ ⟨u, rfl⟩
  · rw [isLagrangian_iff_eq_orthogonal]
    refine le_antisymm (fun x hx ↦ ?_) fun _ hxu ↦
      TauCeti.SymplecticForm.mem_orthogonal_iff.mpr fun _ hxv ↦ by
        obtain ⟨u, rfl⟩ := hxu; obtain ⟨v, rfl⟩ := hxv; exact hiso v u
    have hTop := Submodule.IsCompl.isTopCompl_of_isClosed hL L₀.instIsClosedVal L₁.instIsClosedVal
    have hGL₁ := isCompl_graphSubmodule_of_isTopCompl hL hTop T
    have hx_top : x ∈ CodimGrassmannian.graphSubmodule T ⊔ L₁.val := by
        rw [hGL₁.sup_eq_top]; trivial
    obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.mp hx_top
    have hg_orth : g ∈ ω.toSymplecticForm.orthogonal (CodimGrassmannian.graphSubmodule T) :=
      TauCeti.SymplecticForm.mem_orthogonal_iff.mpr fun _ hxv ↦ by
        obtain ⟨u, rfl⟩ := hg; obtain ⟨v, rfl⟩ := hxv; exact hiso v u
    have hw_orth : w ∈ ω.toSymplecticForm.orthogonal (CodimGrassmannian.graphSubmodule T) := by
      simpa using
        (ω.toSymplecticForm.orthogonal (CodimGrassmannian.graphSubmodule T)).sub_mem hx hg_orth
    have hw0 : w = 0 := by
      refine ω.toSymplecticForm.nondegenerate.1 w fun z ↦ ?_
      have hz_top : z ∈ L₀.val ⊔ L₁.val := by rw [hL.sup_eq_top]; trivial
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz_top
      have hwu := TauCeti.SymplecticForm.mem_orthogonal_iff.mp hw_orth _ ⟨⟨u, hu⟩, rfl⟩
      change ω.toContinuousBilin ((u : E) + (T ⟨u, hu⟩ : E)) w = 0 at hwu
      rw [map_add, add_apply,
        show ω.toContinuousBilin (T ⟨u, hu⟩ : E) w = 0 from hω₁ (T ⟨u, hu⟩) ⟨w, hw⟩,
        add_zero] at hwu
      have hwu' : ω.toContinuousBilin w u = 0 := by rw [ω.skew_symm, hwu, neg_zero]
      change ω.toContinuousBilin w (u + v) = 0
      rw [map_add, hwu', zero_add]; exact hω₁ ⟨w, hw⟩ ⟨v, hv⟩
    rw [hw0, add_zero]; exact hg

omit [CompleteSpace E] [IsHilbertable ℝ E] in
/-- Pairing map `L₁.1 →L[ℝ] StrongDual ℝ L₀.1` induced by `ω` for complementary Lagrangians. -/
@[expose] def pairingCLM (L₀ L₁ : HilbertableLagrangianGrassmannian ω) :
    L₁.val →L[ℝ] StrongDual ℝ L₀.val :=
  LinearMap.mkContinuous₂
    { toFun := fun w ↦
        { toFun := fun u ↦ ω.toContinuousBilin (w : E) (u : E)
          map_add' := fun u₁ u₂ ↦ map_add (ω.toContinuousBilin (w : E)) _ _
          map_smul' := fun c u ↦ map_smul (ω.toContinuousBilin (w : E)) c _ }
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          Submodule.coe_add, add_apply]
      map_smul' := fun c w ↦ LinearMap.ext fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, map_smul, SetLike.val_smul, smul_apply] }
    ‖ω.toContinuousBilin‖ fun w u ↦ by
      change |ω.toContinuousBilin (w : E) (u : E)| ≤ _
      calc |ω.toContinuousBilin (w : E) (u : E)| ≤ ‖ω.toContinuousBilin (w : E)‖ * ‖(u : E)‖ :=
            (ω.toContinuousBilin (w : E)).le_opNorm _
        _ ≤ (‖ω.toContinuousBilin‖ * ‖(w : E)‖) * ‖(u : E)‖ :=
            mul_le_mul_of_nonneg_right (ω.toContinuousBilin.le_opNorm _) (norm_nonneg _)
        _ = ‖ω.toContinuousBilin‖ * ‖w‖ * ‖u‖ := rfl

omit [CompleteSpace E] [IsHilbertable ℝ E] in
@[simp, grind =] theorem pairingCLM_apply (L₀ L₁ : HilbertableLagrangianGrassmannian ω)
    (w : L₁.val) (u : L₀.val) : pairingCLM L₀ L₁ w u = ω.toContinuousBilin (w : E) (u : E) := rfl

omit [IsHilbertable ℝ E] in
/-- For complementary Lagrangians `(L₀, L₁)`, `pairingCLM L₀ L₁` is invertible. -/
theorem isInvertible_pairingCLM {L₀ L₁ : HilbertableLagrangianGrassmannian ω}
    (hL : IsCompl L₀.val L₁.val) : (pairingCLM L₀ L₁).IsInvertible := by
  have : CompleteSpace L₁.val := L₁.instIsClosedVal.completeSpace_coe
  have hL₁_orth : ω.toSymplecticForm.orthogonal L₁.val = L₁.val :=
      eq_orthogonal_of_isLagrangian L₁.property
  have hω₁ (w₁ w₂ : L₁.val) : ω (w₁ : E) (w₂ : E) = 0 :=
    (TauCeti.SymplecticForm.mem_orthogonal_iff.mp
      (by rw [hL₁_orth]; exact w₂.property)) (w₁ : E) w₁.property
  have hinj : Function.Injective (pairingCLM L₀ L₁) :=
    (injective_iff_map_eq_zero _).mpr fun w hw ↦ Subtype.ext <| by
      refine ω.toSymplecticForm.nondegenerate.1 (w : E) fun z ↦ ?_
      have hz_top : z ∈ L₀.val ⊔ L₁.val := by rw [hL.sup_eq_top]; trivial
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz_top
      have h2 : ω.toContinuousBilin (w : E) u = 0 := by
        simpa [pairingCLM_apply] using DFunLike.congr_fun hw ⟨u, hu⟩
      change ω.toContinuousBilin (w : E) (u + v) = 0
      rw [map_add, h2, zero_add]; exact hω₁ w ⟨v, hv⟩
  have hsurj : Function.Surjective (pairingCLM L₀ L₁) := fun φ ↦ by
    have hTop := Submodule.IsCompl.isTopCompl_of_isClosed hL L₀.instIsClosedVal L₁.instIsClosedVal
    obtain ⟨eω, heω⟩ := ω.isInvertible
    let x : E := eω.symm (φ ∘L L₀.val.projectionOntoL L₁.val hTop)
    have hx_apply (z : E) : ω x z = φ (L₀.val.projectionOntoL L₁.val hTop z) := by
      have h1 : eω x = φ ∘L L₀.val.projectionOntoL L₁.val hTop := eω.apply_symm_apply _
      have h2 : ω.toContinuousBilin x = eω x := (DFunLike.congr_fun heω x).symm
      exact DFunLike.congr_fun (h2.trans h1) z
    have hx_top : x ∈ L₀.val ⊔ L₁.val := by rw [hL.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hx_top
    have hu_orth : u ∈ ω.toSymplecticForm.orthogonal L₁.val :=
      TauCeti.SymplecticForm.mem_orthogonal_iff.mpr fun v hv ↦ by
        have h1 := hx_apply v
        rw [Submodule.projectionOntoL_apply_right hTop ⟨v, hv⟩, map_zero, ← hsum,
          ContinuousSymplecticForm.coe_apply, map_add, add_apply] at h1
        rw [show ω.toContinuousBilin w v = 0 from hω₁ ⟨w, hw⟩ ⟨v, hv⟩, add_zero] at h1
        change ω.toContinuousBilin v u = 0; rw [ω.skew_symm, h1, neg_zero]
    have hu0 : u = 0 := hL.disjoint.le_bot ⟨hu, hL₁_orth ▸ hu_orth⟩
    rw [← hsum, hu0, zero_add] at hx_apply
    refine ⟨⟨w, hw⟩, ContinuousLinearMap.ext fun u' ↦ ?_⟩
    rw [pairingCLM_apply]
    exact (hx_apply u').trans (by rw [Submodule.projectionOntoL_apply_left hTop u'])
  exact ⟨ContinuousLinearEquiv.ofBijective (pairingCLM L₀ L₁)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj), by ext; rfl⟩

omit [IsHilbertable ℝ E] in
/-- Graph operator `L₀.1 →L[ℝ] L₁.1` representing `L ∈ graphChartDomain L₁` over `(L₀, L₁)`. -/
@[expose] def graphOp (L₀ L₁ L : HilbertableLagrangianGrassmannian ω) : L₀.val →L[ℝ] L₁.val := by
  classical
  exact if h : IsCompl L.val L₁.val then
    -(L₁.val.projectionOntoL L.val
        (Submodule.IsCompl.isTopCompl_of_isClosed h L.instIsClosedVal L₁.instIsClosedVal).symm ∘L
      L₀.val.subtypeL)
  else 0

omit [IsHilbertable ℝ E] in
/-- Symmetric graph bilinear form `L₀.1 →L[ℝ] L₀.1 →L[ℝ] ℝ` associated to `L` in chart
`(L₀, L₁)`. -/
@[expose] def graphBilinForm (L₀ L₁ L : HilbertableLagrangianGrassmannian ω) :
    L₀.val →L[ℝ] L₀.val →L[ℝ] ℝ :=
  bilinOfGraphOp L₀ L₁ (graphOp L₀ L₁ L)

omit [IsHilbertable ℝ E] in
@[simp, grind =] theorem graphBilinForm_apply (L₀ L₁ L : HilbertableLagrangianGrassmannian ω)
    (u v : L₀.val) :
    graphBilinForm L₀ L₁ L u v = ω.toContinuousBilin (graphOp L₀ L₁ L u : E) (v : E) := rfl

omit [IsHilbertable ℝ E] in
/-- For `L ∈ graphChartDomain L₁` over complementary Lagrangians `(L₀, L₁)`,
`CodimGrassmannian.graphSubmodule (graphOp L₀ L₁ L) = L.1`. -/
theorem graphSubmodule_graphOp_eq {L₀ L₁ L : HilbertableLagrangianGrassmannian ω}
    (hL₀ : IsCompl L₀.val L₁.val) (hL : IsCompl L.val L₁.val) :
    CodimGrassmannian.graphSubmodule (graphOp L₀ L₁ L) = L.val := by
  classical
  have hTop := Submodule.IsCompl.isTopCompl_of_isClosed hL L.instIsClosedVal L₁.instIsClosedVal
  have hop : graphOp L₀ L₁ L = -(L₁.val.projectionOntoL L.val hTop.symm ∘L L₀.val.subtypeL) := by
    rw [graphOp]; split_ifs; rfl
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨u, rfl⟩
    have hdecomp := Submodule.projectionL_add_projectionL_eq_self hTop (u : E)
    have hfu : (graphOp L₀ L₁ L u : E) = -(L₁.val.projectionL L.val hTop.symm (u : E)) := by
      rw [hop]; rfl
    have hsub : (u : E) + (graphOp L₀ L₁ L u : E) = L.val.projectionL L₁.val hTop (u : E) := by
      rw [hfu, ← sub_eq_add_neg]; symm; rw [eq_sub_iff_add_eq]; exact hdecomp
    change (u : E) + (graphOp L₀ L₁ L u : E) ∈ L.val; rw [hsub]
    exact Submodule.projectionL_apply_mem hTop _
  · have hx_top : x ∈ L₀.val ⊔ L₁.val := by rw [hL₀.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hx_top
    have hpx : L₁.val.projectionOntoL L.val hTop.symm x = 0 :=
      Submodule.projectionOntoL_apply_right hTop.symm ⟨x, hx⟩
    rw [← hsum, map_add, Submodule.projectionOntoL_apply_left hTop.symm ⟨w, hw⟩] at hpx
    have hw_eq : (⟨w, hw⟩ : L₁.val) = graphOp L₀ L₁ L ⟨u, hu⟩ := by
      rw [hop]; exact eq_neg_of_add_eq_zero_right hpx
    refine ⟨⟨u, hu⟩, ?_⟩
    change (u : E) + (graphOp L₀ L₁ L ⟨u, hu⟩ : E) = x; rw [← hw_eq]; exact hsum

omit [IsHilbertable ℝ E] in
/-- For complementary Lagrangians `(L₀, L₁)` and `T : L₀.1 →L[ℝ] L₁.1`, `graphSubmodule T` is
complementary to `L₁.1`. -/
theorem isCompl_graphSubmodule {L₀ L₁ : HilbertableLagrangianGrassmannian ω}
    (hL₀ : IsCompl L₀.val L₁.val) (T : L₀.val →L[ℝ] L₁.val) :
    IsCompl (CodimGrassmannian.graphSubmodule T) L₁.val :=
  isCompl_graphSubmodule_of_isTopCompl hL₀
    (Submodule.IsCompl.isTopCompl_of_isClosed hL₀ L₀.instIsClosedVal L₁.instIsClosedVal) T

omit [IsHilbertable ℝ E] in
/-- Recovering the graph operator from `CodimGrassmannian.graphSubmodule T`. -/
theorem graphOp_graphSubmodule {L₀ L₁ : HilbertableLagrangianGrassmannian ω}
    (hL₀ : IsCompl L₀.val L₁.val) {T : L₀.val →L[ℝ] L₁.val}
    (hSymm : (bilinOfGraphOp L₀ L₁ T).toBilinForm.IsSymm) :
    graphOp L₀ L₁ ⟨CodimGrassmannian.graphSubmodule T,
      (isLagrangian_graphSubmodule_iff hL₀ T).mpr hSymm⟩ = T := by
  classical
  let L_T : HilbertableLagrangianGrassmannian ω :=
    ⟨CodimGrassmannian.graphSubmodule T, (isLagrangian_graphSubmodule_iff hL₀ T).mpr hSymm⟩
  change graphOp L₀ L₁ L_T = T
  have hCL : IsCompl L_T.val L₁.val := isCompl_graphSubmodule hL₀ T
  have hTop := Submodule.IsCompl.isTopCompl_of_isClosed hCL L_T.instIsClosedVal L₁.instIsClosedVal
  ext1 u
  have hp : L₁.val.projectionOntoL L_T.val hTop.symm ((u : E) + (T u : E)) = 0 :=
    Submodule.projectionOntoL_apply_right hTop.symm ⟨_, ⟨u, rfl⟩⟩
  rw [map_add, Submodule.projectionOntoL_apply_left hTop.symm (T u)] at hp
  have hop : graphOp L₀ L₁ L_T u = -(L₁.val.projectionOntoL L_T.val hTop.symm (u : E)) := by
    simp only [graphOp, hCL, ↓reduceDIte]; rfl
  rw [hop]
  exact (eq_neg_of_add_eq_zero_right hp).symm

omit [IsHilbertable ℝ E] in
/-- For any complementary Lagrangians `(L₀, L₁)` and `L ∈ graphChartDomain L₁`,
`graphBilinForm L₀ L₁ L` is symmetric. -/
theorem isSymm_graphBilinForm {L₀ L₁ L : HilbertableLagrangianGrassmannian ω}
    (hL₀ : IsCompl L₀.val L₁.val) (hL : IsCompl L.val L₁.val) :
    (graphBilinForm L₀ L₁ L).toBilinForm.IsSymm :=
  (isLagrangian_graphSubmodule_iff hL₀ (graphOp L₀ L₁ L)).mp
    (by rw [graphSubmodule_graphOp_eq hL₀ hL]; exact L.property)

private noncomputable def graphChartOpHomeomorph (L₀ L₁ : HilbertableLagrangianGrassmannian ω)
    (hL₀ : IsCompl L₀.val L₁.val) :
    graphChartDomain L₁ ≃ₜ
      {T : L₀.val →L[ℝ] L₁.val // (bilinOfGraphOp L₀ L₁ T).toBilinForm.IsSymm} := by
  let e := IsHilbertable.modelEquiv ℝ E
  let M := HilbertableModel ℝ E
  let W₀' := L₀.val.map (e : E →ₗ[ℝ] M)
  let C' := L₁.val.map (e : E →ₗ[ℝ] M)
  have hW₀' : IsClosed (W₀' : Set M) := by
    rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr L₀.instIsClosedVal
  have hC' : IsClosed (C' : Set M) := by
    rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr L₁.instIsClosedVal
  have hWC' : IsCompl W₀' C' := Submodule.isCompl_map e.toLinearEquiv hL₀
  let eW := ContinuousLinearEquiv.submoduleMap e L₀.val
  let eC := ContinuousLinearEquiv.submoduleMap e L₁.val
  let conj : (L₀.val →L[ℝ] L₁.val) ≃L[ℝ] (W₀' →L[ℝ] C') :=
    { toFun := fun f ↦ eC.toContinuousLinearMap ∘L f ∘L eW.symm.toContinuousLinearMap
      invFun := fun g ↦ eC.symm.toContinuousLinearMap ∘L g ∘L eW.toContinuousLinearMap
      left_inv := fun f ↦ by ext1 u; simp [eW, eC]
      right_inv := fun g ↦ by ext1 u'; simp [eW, eC]
      map_add' := fun _ _ ↦ by ext1; exact map_add eC _ _
      map_smul' := fun c _ ↦ by ext1; exact map_smul eC c _
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hmap_graph (f : L₀.val →L[ℝ] L₁.val) :
      (CodimGrassmannian.graphSubmodule f).map (e : E →ₗ[ℝ] M) =
        CodimGrassmannian.graphSubmodule (conj f) := by
    ext y; simp only [Submodule.mem_map, CodimGrassmannian.mem_graphSubmodule_iff]
    refine ⟨fun ⟨x, ⟨u, hux⟩, hxy⟩ ↦ ⟨eW u, ?_⟩, fun ⟨u', hu'⟩ ↦ ?_⟩
    · rw [← hxy, ← hux, map_add]
      have h2 : ((conj f (eW u) : C') : M) = e (f u : E) := by
        change e (f (eW.symm (eW u)) : E) = e (f u : E); rw [eW.symm_apply_apply]
      change (eW u : M) + (conj f (eW u) : M) = e u + e (f u); rw [h2]; rfl
    · refine ⟨(eW.symm u' : E) + (f (eW.symm u') : E), ⟨eW.symm u', rfl⟩, ?_⟩
      rw [map_add, ← hu']; congr 1; exact congrArg Subtype.val (eW.apply_symm_apply u')
  refine
    { toFun := fun L ↦ ⟨graphOp L₀ L₁ L.val, isSymm_graphBilinForm hL₀ L.property⟩
      invFun := fun T ↦ ⟨⟨CodimGrassmannian.graphSubmodule T.val,
        (isLagrangian_graphSubmodule_iff hL₀ T.val).mpr T.property⟩, isCompl_graphSubmodule hL₀
            T.val⟩
      left_inv := fun L ↦ Subtype.ext (HilbertableLagrangianGrassmannian.ext
        (graphSubmodule_graphOp_eq hL₀ L.property))
      right_inv := fun T ↦ Subtype.ext (graphOp_graphSubmodule hL₀ T.property)
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun L ↦ ?_) _
    have hproj : Continuous fun X : graphChartDomain L₁ ↦
        (X.val.val.map (e : E →ₗ[ℝ] M)).starProjection :=
      (continuous_induced_dom : Continuous fun Y : HilbertableLagrangianGrassmannian ω ↦
        (Y.val.map (e : E →ₗ[ℝ] M)).starProjection).comp continuous_subtypeVal
    have hW' : IsClosed ((L.val.val.map (e : E →ₗ[ℝ] M)) : Set M) := by
      rw [Submodule.map_coe]; exact e.toHomeomorph.isClosed_image.mpr L.val.instIsClosedVal
    have hInv := isInvertible_proj_sub_of_isCompl_hilbert hW' hC'
      (Submodule.isCompl_map e.toLinearEquiv L.property)
    have heq : (fun X : graphChartDomain L₁ ↦ graphOp L₀ L₁ X.val) =
        fun X ↦ conj.symm (recoverGraphOpLagrangian (W₀ := W₀') (C := C')
          (X.val.val.map (e : E →ₗ[ℝ] M)).starProjection) := by
      funext X
      have hsub : CodimGrassmannian.graphSubmodule (conj (graphOp L₀ L₁ X.val)) =
          X.val.val.map (e : E →ₗ[ℝ] M) := by
        rw [← hmap_graph (graphOp L₀ L₁ X.val), graphSubmodule_graphOp_eq hL₀ X.property]
      have hrec := recoverGraphOpLagrangian_starProjection_eq hW₀' hC' hWC'
        (conj (graphOp L₀ L₁ X.val))
      have hrec' : recoverGraphOpLagrangian (W₀ := W₀') (C := C')
          (X.val.val.map (e : E →ₗ[ℝ] M)).starProjection = conj (graphOp L₀ L₁ X.val) := by
        simpa only [hsub] using hrec
      rw [hrec', conj.symm_apply_apply]
    rw [heq]
    have hprojAt : ContinuousAt (fun X : graphChartDomain L₁ ↦
        (X.val.val.map (e : E →ₗ[ℝ] M)).starProjection) L := hproj.continuousAt
    exact conj.symm.continuous.continuousAt.comp
      ((continuousAt_recoverGraphOpLagrangian (P := (L.val.val.map (e : E →ₗ[ℝ] M)).starProjection)
        hC' hInv).comp_of_eq hprojAt rfl)
  · have h_op : ∀ T : {T : L₀.val →L[ℝ] L₁.val // (bilinOfGraphOp L₀ L₁ T).toBilinForm.IsSymm},
        ((CodimGrassmannian.graphSubmodule T.val).map (e : E →ₗ[ℝ] M)).HasOrthogonalProjection :=
      fun T ↦ hasOrthProjOfClosed (by
        rw [Submodule.map_coe]
        exact e.toHomeomorph.isClosed_image.mpr (isClosed_graphSubmodule_of_isTopCompl
          L₀.instIsClosedVal
          (Submodule.IsCompl.isTopCompl_of_isClosed hL₀ L₀.instIsClosedVal L₁.instIsClosedVal)
          T.val))
    refine Continuous.subtype_mk ?_ _
    rw [continuous_induced_rng]; dsimp only [Function.comp_def]
    have hcomp :
        (fun T : {T : L₀.val →L[ℝ] L₁.val // (bilinOfGraphOp L₀ L₁ T).toBilinForm.IsSymm} ↦
          ((CodimGrassmannian.graphSubmodule T.val).map (e : E →ₗ[ℝ] M)).starProjection) =
        (fun g : W₀' →L[ℝ] C' ↦
          have : (CodimGrassmannian.graphSubmodule g).HasOrthogonalProjection :=
            hasOrthProjOfClosed (isClosed_graphSubmodule_of_isTopCompl hW₀'
              (Submodule.IsCompl.isTopCompl_of_isClosed hWC' hW₀' hC') g)
          (CodimGrassmannian.graphSubmodule g).starProjection) ∘
        (fun T ↦ conj T.val) := by
      funext T
      have : (CodimGrassmannian.graphSubmodule (conj T.val)).HasOrthogonalProjection :=
        hasOrthProjOfClosed (isClosed_graphSubmodule_of_isTopCompl hW₀'
          (Submodule.IsCompl.isTopCompl_of_isClosed hWC' hW₀' hC') (conj T.val))
      dsimp only [Function.comp_apply]; congr 1; exact hmap_graph T.val
    rw [show (fun T : {T : L₀.val →L[ℝ] L₁.val // (bilinOfGraphOp L₀ L₁ T).toBilinForm.IsSymm} ↦
        ((⟨CodimGrassmannian.graphSubmodule T.val,
          (isLagrangian_graphSubmodule_iff hL₀ T.val).mpr T.property⟩ :
            HilbertableLagrangianGrassmannian ω).val.map (e : E →ₗ[ℝ] M)).starProjection) =
        (fun T ↦ ((CodimGrassmannian.graphSubmodule T.val).map
          (e : E →ₗ[ℝ] M)).starProjection) from rfl, hcomp]
    exact (continuous_starProjection_graphSubmodule hW₀' hC' hWC').comp
      (conj.continuous.comp continuous_subtypeVal)

private noncomputable def bilinOfGraphOpSymmHomeomorph (L₀ L₁ : HilbertableLagrangianGrassmannian ω)
    (hL₀ : IsCompl L₀.val L₁.val) :
    {T : L₀.val →L[ℝ] L₁.val // (bilinOfGraphOp L₀ L₁ T).toBilinForm.IsSymm} ≃ₜ
      {B : L₀.val →L[ℝ] L₀.val →L[ℝ] ℝ // B.toBilinForm.IsSymm} := by
  have : CompleteSpace L₀.val := L₀.instIsClosedVal.completeSpace_coe
  have : CompleteSpace L₁.val := L₁.instIsClosedVal.completeSpace_coe
  let hex := isInvertible_pairingCLM hL₀
  let ePair := Classical.choose hex
  have hePair : (ePair : L₁.val →L[ℝ] StrongDual ℝ L₀.val) = pairingCLM L₀ L₁ :=
    Classical.choose_spec hex
  let bilinCLE : (L₀.val →L[ℝ] L₁.val) ≃L[ℝ] (L₀.val →L[ℝ] L₀.val →L[ℝ] ℝ) :=
    { toFun := bilinOfGraphOp L₀ L₁
      invFun := fun B ↦ ePair.symm.toContinuousLinearMap ∘L B
      left_inv := fun T ↦ ContinuousLinearMap.ext fun u ↦ ePair.injective <|
        ContinuousLinearMap.ext fun v ↦ by
          have h1 : ePair (T u) v = pairingCLM L₀ L₁ (T u) v :=
            DFunLike.congr_fun (DFunLike.congr_fun hePair (T u)) v
          change ePair (ePair.symm (bilinOfGraphOp L₀ L₁ T u)) v = ePair (T u) v
          rw [DFunLike.congr_fun (ePair.apply_symm_apply (bilinOfGraphOp L₀ L₁ T u)) v, h1,
            pairingCLM_apply, bilinOfGraphOp_apply]
      right_inv := fun B ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
        have h1 : pairingCLM L₀ L₁ (ePair.symm (B u)) v = ePair (ePair.symm (B u)) v :=
          (DFunLike.congr_fun (DFunLike.congr_fun hePair (ePair.symm (B u))) v).symm
        change bilinOfGraphOp L₀ L₁ (ePair.symm.toContinuousLinearMap ∘L B) u v = B u v
        rw [bilinOfGraphOp_apply]
        exact h1.trans (DFunLike.congr_fun (ePair.apply_symm_apply (B u)) v)
      map_add' := map_add _
      map_smul' := map_smul _
      continuous_toFun := (bilinOfGraphOp L₀ L₁).continuous
      continuous_invFun := by fun_prop }
  exact
    { toFun := fun T ↦ ⟨bilinCLE T.val, T.property⟩
      invFun := fun B ↦ ⟨bilinCLE.symm B.val, by
        have h1 : bilinOfGraphOp L₀ L₁ (bilinCLE.symm B.val) = B.val :=
            bilinCLE.apply_symm_apply B.val
        change (bilinOfGraphOp L₀ L₁ (bilinCLE.symm B.val)).toBilinForm.IsSymm
        rw [h1]; exact B.property⟩
      left_inv := fun T ↦ Subtype.ext (bilinCLE.symm_apply_apply T.val)
      right_inv := fun B ↦ Subtype.ext (bilinCLE.apply_symm_apply B.val)
      continuous_toFun := Continuous.subtype_mk
        (bilinCLE.continuous.comp continuous_subtypeVal) fun T ↦ T.property
      continuous_invFun := Continuous.subtype_mk
        (bilinCLE.symm.continuous.comp continuous_subtypeVal) fun B ↦ by
          simpa only [Function.comp_apply] using
            (show (bilinOfGraphOp L₀ L₁ (bilinCLE.symm B.val)).toBilinForm.IsSymm from by
              have h1 : bilinOfGraphOp L₀ L₁ (bilinCLE.symm B.val) = B.val :=
                bilinCLE.apply_symm_apply B.val
              rw [h1]; exact B.property) }

/-- Banach graph chart homeomorphism from `graphChartDomain L₁` onto the space of continuous
symmetric bilinear forms on `L₀.1` for any complementary Lagrangians `(L₀, L₁)`. -/
def graphChartHomeomorph (L₀ L₁ : HilbertableLagrangianGrassmannian ω)
    (hL₀ : IsCompl L₀.val L₁.val) :
    graphChartDomain L₁ ≃ₜ {B : L₀.val →L[ℝ] L₀.val →L[ℝ] ℝ // B.toBilinForm.IsSymm} :=
  (graphChartOpHomeomorph L₀ L₁ hL₀).trans (bilinOfGraphOpSymmHomeomorph L₀ L₁ hL₀)

@[simp, grind =] theorem graphChartHomeomorph_coe
    (L₀ L₁ : HilbertableLagrangianGrassmannian ω) (hL₀ : IsCompl L₀.val L₁.val)
    (L : graphChartDomain L₁) :
    (graphChartHomeomorph L₀ L₁ hL₀ L : L₀.val →L[ℝ] L₀.val →L[ℝ] ℝ) =
      graphBilinForm L₀ L₁ L.val := by
  dsimp only [graphChartHomeomorph, graphChartOpHomeomorph, bilinOfGraphOpSymmHomeomorph,
    graphBilinForm]
  exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl

omit [CompleteSpace E] in
/-- The orthogonal-projection map `L ↦ (L.1.map e).starProjection` on `HilbertableModel ℝ E`
is a topological embedding of `HilbertableLagrangianGrassmannian ω`. -/
theorem isEmbedding_starProjection :
    Topology.IsEmbedding (fun L : HilbertableLagrangianGrassmannian ω ↦
      (L.val.map
        (IsHilbertable.modelEquiv ℝ E : E →ₗ[ℝ] HilbertableModel ℝ E)).starProjection) where
  eq_induced := rfl
  injective L₁ L₂ h := by
    let e := IsHilbertable.modelEquiv ℝ E
    have hmap : L₁.val.map (e : E →ₗ[ℝ] HilbertableModel ℝ E) =
        L₂.val.map (e : E →ₗ[ℝ] HilbertableModel ℝ E) := by
      have h1 : (L₁.val.map (e : E →ₗ[ℝ] HilbertableModel ℝ E)).starProjection =
          (L₂.val.map (e : E →ₗ[ℝ] HilbertableModel ℝ E)).starProjection := h
      rw [← Submodule.range_starProjection (L₁.val.map (e : E →ₗ[ℝ] HilbertableModel ℝ E)),
        ← Submodule.range_starProjection (L₂.val.map (e : E →ₗ[ℝ] HilbertableModel ℝ E)), h1]
    ext x
    exact ⟨fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap ▸ Submodule.mem_map_of_mem hx)
      exact e.injective hyx ▸ hy,
     fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ Submodule.mem_map_of_mem hx)
      exact e.injective hyx ▸ hy⟩

end HilbertableCharts
end HilbertableLagrangianGrassmannian

end SpectralFlow
